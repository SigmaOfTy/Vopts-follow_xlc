package vopts.math

import vopts.utils._
import chisel3._
import chisel3.util._

/*
 *   MUL    a_signed=x  b_signed=x  takeHigh=0  → 低 dw 位
 *   MULH   a_signed=1  b_signed=1  takeHigh=1  → 有符号×有符号高位
 *   MULHU  a_signed=0  b_signed=0  takeHigh=1  → 无符号×无符号高位
 *   MULHSU a_signed=1  b_signed=0  takeHigh=1  → 有符号×无符号高位
 */
class Multiplier(dw: Int, pipelineStages: Int = 1) extends Module {
  require(dw > 0, "dw 必须大于 0")
  require(pipelineStages >= 1, "pipelineStages 必须 >= 1（最小为 1，即仅 a_reg 一级）")

  override def desiredName: String =
    s"booth_4_wallace_tree_mul_${dw}_s$pipelineStages"

  // ── IO ───────────────────────────────────────────────────────────────────
  val multiplicand = IO(Input(UInt(dw.W)))
  val multiplier   = IO(Input(UInt(dw.W)))
  val start        = IO(Input(Bool()))  // 发起乘法请求（valid）
  val kill         = IO(Input(Bool()))  // flush/mispredict 时取消在途请求
  val a_signed     = IO(Input(Bool()))  // multiplicand 是否为有符号数
  val b_signed     = IO(Input(Bool()))  // multiplier   是否为有符号数
  val takeHigh     = IO(Input(Bool()))  // 1=取高dw位(MULH*)，0=取低dw位(MUL)
  val result       = IO(Output(UInt(dw.W)))
  val busy         = IO(Output(Bool())) // 流水线中有在途请求（可观测，不阻塞）
  val done         = IO(Output(Bool())) // 本拍 result 有效

  // ── 握手：全流水，恒接受 ──────────────────────────────────────────────────
  val in_fire = start && !kill

  // ── 第 0 级寄存器：输入锁存 ───────────────────────────────────────────────
  // 这一级计入总延迟，因此 Wallace 树只需再插 (pipelineStages - 1) 个 RegNext
  val a_reg        = Reg(UInt(dw.W))
  val b_reg        = Reg(UInt(dw.W))
  val a_signed_reg = Reg(Bool())
  val b_signed_reg = Reg(Bool())
  val takeHigh_reg = Reg(Bool())
  when(in_fire) {
    a_reg        := multiplicand
    b_reg        := multiplier
    a_signed_reg := a_signed
    b_signed_reg := b_signed
    takeHigh_reg := takeHigh
  }

  // ── Stage 1：Booth-4 部分积生成（组合逻辑，基于已锁存的 a_reg/b_reg）────
  val extDW = dw + 1
  val a_ext = Cat(Mux(a_signed_reg, a_reg(dw - 1), 0.U), a_reg)
  val b_ext = Cat(Mux(b_signed_reg, b_reg(dw - 1), 0.U), b_reg)

  val ppGen = Module(new PartialProductGen(extDW))
  ppGen.multiplicand       := a_ext
  ppGen.multiplier         := b_ext
  ppGen.multiplicandSigned := a_signed_reg
  ppGen.multiplierSigned   := b_signed_reg

  val fullWidthPPs = ppGen.partialProducts
  val finalWidth   = 2 * dw

  // ── Stage 2：Wallace 树压缩 ───────────────────────────────────────────────
  // Wallace 树内需插入的 RegNext 数 = pipelineStages - 1（扣除 a_reg 那一级）
  val wallaceTargetStages = pipelineStages - 1

  val (r1, r2, actualWallaceStages) =
    if (wallaceTargetStages > 0)
      wallaceTreeReducePipelined(fullWidthPPs, wallaceTargetStages, finalWidth)
    else {
      // pipelineStages == 1：Wallace 树为纯组合逻辑
      val p = wallaceTreeReduce(fullWidthPPs, finalWidth)
      (p._1, p._2, 0)
    }

  // 数据路径实际总延迟（a_reg 1级 + Wallace 实际插入级数）
  val actualDelay = actualWallaceStages + 1

  // vld 链：
  //   vld(0) ← in_fire
  //   vld(i) ← vld(i-1)
  //   done   = vld.last  （第 actualDelay 拍拉高）
  //
  // takeHigh 对齐：
  //   takeHigh_reg     已是第 1 级（与 a_reg 同拍锁存）
  //   takeHigh_pipe    额外再打 actualDelay-1 拍
  //   takeHigh_aligned = takeHigh_pipe.last，与 done 同拍
  //
  val vld = RegInit(VecInit(Seq.fill(actualDelay)(false.B)))
  when(reset.asBool) {
    vld.foreach(_ := false.B)
  }.otherwise {
    vld(0) := in_fire
    for (i <- 1 until vld.length) vld(i) := vld(i - 1)
  }

  val takeHigh_aligned: Bool = if (actualDelay > 1) {
    val p = RegInit(VecInit(Seq.fill(actualDelay - 1)(false.B)))
    when(reset.asBool) {
      p.foreach(_ := false.B)
    }.otherwise {
      p(0) := takeHigh_reg
      for (i <- 1 until p.length) p(i) := p(i - 1)
    }
    p.last
  } else {
    // actualDelay == 1：takeHigh_reg 与 vld(0) 同拍，直接使用
    takeHigh_reg
  }

  done := vld.last
  busy := vld.asUInt.orR

  // ── Stage 3：最终加法与结果截取 ──────────────────────────────────────────
  val fullResult = r1 + r2
  result := Mux(
    takeHigh_aligned,
    fullResult((2 * dw) - 1, dw), // MULH / MULHSU / MULHU：取高 dw 位
    fullResult(dw - 1, 0)          // MUL：取低 dw 位
  )
  // Wallace 树实现
  /** 无流水线 Wallace 树：纯组合逻辑，压缩至 2 个向量后返回 */
  def wallaceTreeReduce(inputs: Seq[UInt], width: Int): (UInt, UInt) = {
    var currentLayer = inputs
    while (currentLayer.length > 2) {
      val nextLayer = scala.collection.mutable.ArrayBuffer[UInt]()
      var i = 0
      while (i < currentLayer.length)
        if (i + 2 < currentLayer.length) {
          val (s, c) = fullAdder(currentLayer(i), currentLayer(i + 1), currentLayer(i + 2), width)
          nextLayer += s; nextLayer += c; i += 3
        } else if (i + 1 < currentLayer.length) {
          val (s, c) = halfAdder(currentLayer(i), currentLayer(i + 1), width)
          nextLayer += s; nextLayer += c; i += 2
        } else {
          nextLayer += currentLayer(i); i += 1
        }
      currentLayer = nextLayer.toSeq
    }
    if (currentLayer.length == 2)   (currentLayer(0), currentLayer(1))
    else if (currentLayer.nonEmpty) (currentLayer(0), 0.U(width.W))
    else                            (0.U(width.W), 0.U(width.W))
  }

  /**
   * 流水线 Wallace 树
   *
   * 精确插入 stages 个 RegNext，实现分两步：
   *
   *   Step-1  纯 Scala 整数运算，模拟每层输出向量数量，统计总层数。
   *           不创建任何 Chisel 节点，零硬件开销，编译期完成。
   *
   *   Step-2  真正的 Chisel 综合遍历（只走一遍），
   *           在均匀分布的切割点处插 RegNext，其余层直接传递。
   *           若切割点因整除碰撞导致数量不足，在末尾补齐缺失的寄存器。
   */
  def wallaceTreeReducePipelined(
    inputs: Seq[UInt],
    stages: Int,
    width:  Int
  ): (UInt, UInt, Int) = {

    // ── Step-1：纯 Scala 模拟，统计总层数，编译期完成，零硬件开销 ───────────
    var mockCount   = inputs.length
    var totalLayers = 0
    while (mockCount > 2) {
      val fa   = mockCount / 3
      val ha   = (mockCount % 3) / 2
      val pass = mockCount % 3 % 2
      mockCount = fa * 2 + ha * 2 + pass
      totalLayers += 1
    }

    // 超出总层数时截断，打印警告，行为仍然正确
    val actualStages = stages.min(totalLayers)
    if (stages > totalLayers)
      println(
        s"[WARN] Multiplier(dw=$dw): " +
        s"pipelineStages=${pipelineStages} 要求 Wallace 树插入 $stages 个寄存器，" +
        s"但总层数仅为 $totalLayers，实际总延迟将为 ${actualStages + 1} 拍。" +
        s"建议将 pipelineStages 降低至 ${totalLayers + 1} 以内。"
      )

    // 切割点：在第 layerIdx 层输出处插 RegNext
    // 公式 (i * totalLayers) / (actualStages + 1) 将切割点均匀散开
    // filter(_ > 0)：过滤整除为 0 的点（layerIdx 从 1 开始，0 永远不会被命中）
    val cutPoints: Set[Int] = (1 to actualStages)
      .map(i => (i * totalLayers) / (actualStages + 1))
      .filter(_ > 0)
      .toSet

    //Step-2：Chisel 综合遍历，只走一遍 
    var currentLayer = inputs
    var layerIdx     = 0
    while (currentLayer.length > 2) {
      val nextLayer = scala.collection.mutable.ArrayBuffer[UInt]()
      var i = 0
      while (i < currentLayer.length)
        if (i + 2 < currentLayer.length) {
          val (s, c) = fullAdder(currentLayer(i), currentLayer(i + 1), currentLayer(i + 2), width)
          nextLayer += s; nextLayer += c; i += 3
        } else if (i + 1 < currentLayer.length) {
          val (s, c) = halfAdder(currentLayer(i), currentLayer(i + 1), width)
          nextLayer += s; nextLayer += c; i += 2
        } else {
          nextLayer += currentLayer(i); i += 1
        }

      layerIdx += 1
      currentLayer =
        if (cutPoints.contains(layerIdx)) nextLayer.map(x => RegNext(x)).toSeq
        else                              nextLayer.toSeq
    }

    // 补齐因整除碰撞导致的缺失寄存器
    // 在末尾对最终的 2 个向量补打，不影响运算正确性
    val missing = actualStages - cutPoints.size
    if (missing > 0)
      currentLayer = (0 until missing).foldLeft(currentLayer) {
        (layer, _) => layer.map(x => RegNext(x))
      }

    val (out1, out2) =
      if (currentLayer.length == 2)   (currentLayer(0), currentLayer(1))
      else if (currentLayer.nonEmpty) (currentLayer(0), 0.U(width.W))
      else                            (0.U(width.W), 0.U(width.W))

    (out1, out2, actualStages)
  }

  // 基本运算单元
  //全加器（Carry-Save 形式）

  def fullAdder(a: UInt, b: UInt, c: UInt, width: Int): (UInt, UInt) = {
    val sum   = (a ^ b ^ c)(width - 1, 0)
    val carry = Cat((a & b) | (a & c) | (b & c), 0.U(1.W))(width - 1, 0)
    (sum, carry)
  }

  /** 半加器（Carry-Save 形式） */
  def halfAdder(a: UInt, b: UInt, width: Int): (UInt, UInt) = {
    val sum   = (a ^ b)(width - 1, 0)
    val carry = Cat(a & b, 0.U(1.W))(width - 1, 0)
    (sum, carry)
  }
}

// ── 生成入口 
object TestMultiplier extends App {
  VerilogEmitter.parse(
    new Multiplier(32, 2), 
    "booth_4_wallace_tree_mul.sv"
  )
}