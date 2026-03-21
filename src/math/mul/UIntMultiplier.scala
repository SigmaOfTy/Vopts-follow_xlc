package vopts.math

import vopts.utils._
import chisel3._
import chisel3.util._
import _root_.circt.stage.ChiselStage
class UIntMultiplier(dw: Int, pipelineStages: Int = 0) extends Module {
  override def desiredName: String = s"booth_4_wallace_tree_mul_${dw}_s$pipelineStages"

  val multiplicand  = IO(Input(UInt(dw.W)))
  val multiplier    = IO(Input(UInt(dw.W)))
  val start         = IO(Input(Bool()))  //发起乘法请求
  val kill          = IO(Input(Bool()))  //flush/mispredict 时取消在途乘法
  val a_signed      = IO(Input(Bool()))
  val b_signed      = IO(Input(Bool()))
  val takeHigh      = IO(Input(Bool())) 
  val result        = IO(Output(UInt(dw.W)))
  val busy          = IO(Output(Bool()))
  val done          = IO(Output(Bool()))  //输出有效

  /*控制信号：全流水不阻塞，in_ready 恒为真*/
  val in_valid = start && !kill
  val in_ready = true.B
  val in_fire  = in_valid && in_ready
  /*寄存器组*/
  val a_reg         = Reg(UInt(dw.W))
  val b_reg         = Reg(UInt(dw.W))
  val a_signed_reg  = Reg(Bool())
  val b_signed_reg  = Reg(Bool())
  val takeHigh_reg  = Reg(Bool())
  when (in_fire) {
  a_reg        := multiplicand
  b_reg        := multiplier
  a_signed_reg := a_signed
  b_signed_reg := b_signed
  takeHigh_reg := takeHigh
 }
  val extDW = dw + 1
  val a_ext =  Cat(Mux(a_signed_reg, a_reg(dw-1), 0.U), a_reg)
  val b_ext =  Cat(Mux(b_signed_reg, b_reg(dw-1), 0.U), b_reg)

  // Stage 1: Partial product generation
  val ppGen = Module(new PartialProductGen(extDW))
  ppGen.multiplicand       := a_ext
  ppGen.multiplier         := b_ext
  ppGen.multiplicandSigned := a_signed_reg
  ppGen.multiplierSigned   := b_signed_reg

  val fullWidthPPs = ppGen.partialProducts
  val finalWidth   = 2 * dw

  // Stage 2: Wallace tree reduction
  val (r1, r2, actualWallaceStages) = if (pipelineStages > 0) {
    wallaceTreeReducePipelined(fullWidthPPs, pipelineStages, finalWidth)
  } else {
    val p = wallaceTreeReduce(fullWidthPPs, finalWidth)
    (p._1, p._2, 0)   // 无流水线时 Wallace 级数为 0
  }

  val actualDelay = actualWallaceStages + 1
 
  val vld = RegInit(VecInit(Seq.fill(actualDelay)(false.B)))
  when (reset.asBool) {
    vld.foreach(_ := false.B)
  }.otherwise {
    vld(0) := in_fire
    for (i <- 1 until vld.length) {
      vld(i) := vld(i-1)
    }
  }

  val takeHigh_pipe = RegInit(VecInit(Seq.fill(actualDelay-1)(false.B)))  
  when (reset.asBool) {
    takeHigh_pipe.foreach(_ := false.B)
  }.otherwise {
    takeHigh_pipe(0) := takeHigh_reg
    for (i <- 1 until takeHigh_pipe.length) {
      takeHigh_pipe(i) := takeHigh_pipe(i-1)
    }
  }
  val takeHigh_aligned = takeHigh_pipe.last

  done := vld.last
  busy := vld.asUInt.orR  // 可作为观测，但不阻塞注入

  // Stage 3: Final addition & Result Truncation
  val fullResult = r1 + r2 
  result := Mux(
    takeHigh_aligned,
    fullResult((2 * dw) - 1, dw),  // MULH, MULHSU, MULHU 取高32位
    fullResult(dw - 1, 0)          // MUL 取低32位
  )
  // Wallace Tree Logic
  def wallaceTreeReduce(inputs: Seq[UInt], width: Int): (UInt, UInt) = {
    var currentLayer = inputs
    while (currentLayer.length > 2) {
      val nextLayer = scala.collection.mutable.ArrayBuffer[UInt]()
      var i         = 0
      while (i < currentLayer.length)
        if (i + 2 < currentLayer.length) {
          val (sum, carry) = fullAdder(currentLayer(i), currentLayer(i + 1), currentLayer(i + 2), width)
          nextLayer += sum
          nextLayer += carry
          i += 3
        } else if (i + 1 < currentLayer.length) {
          val (sum, carry) = halfAdder(currentLayer(i), currentLayer(i + 1), width)
          nextLayer += sum
          nextLayer += carry
          i += 2
        } else {
          nextLayer += currentLayer(i)
          i += 1
        }
      currentLayer = nextLayer.toSeq
    }
    if (currentLayer.length == 2) (currentLayer(0), currentLayer(1))
    else if (currentLayer.nonEmpty) (currentLayer(0), 0.U(width.W))
    else (0.U(width.W), 0.U(width.W))
  }

  def wallaceTreeReducePipelined(inputs: Seq[UInt], stages: Int, width: Int): (UInt, UInt, Int) = {
    var currentLayer   = inputs
    var stageCounter   = 0
    val layersPerStage = scala.math.ceil(scala.math.log(inputs.length) / scala.math.log(1.5) / stages).toInt.max(1)
    var layersSinceReg = 0

    while (currentLayer.length > 2) {
      val nextLayer = scala.collection.mutable.ArrayBuffer[UInt]()
      var i         = 0
      while (i < currentLayer.length)
        if (i + 2 < currentLayer.length) {
          val (sum, carry) = fullAdder(currentLayer(i), currentLayer(i + 1), currentLayer(i + 2), width)
          nextLayer += sum
          nextLayer += carry
          i += 3
        } else if (i + 1 < currentLayer.length) {
          val (sum, carry) = halfAdder(currentLayer(i), currentLayer(i + 1), width)
          nextLayer += sum
          nextLayer += carry
          i += 2
        } else {
          nextLayer += currentLayer(i)
          i += 1
        }

      layersSinceReg += 1

      if (layersSinceReg >= layersPerStage && stageCounter < stages && nextLayer.length > 2) {
        currentLayer = nextLayer.map(x => RegNext(x)).toSeq
        layersSinceReg = 0
        stageCounter += 1
      } else {
        currentLayer = nextLayer.toSeq
      }
    }
     val (out1, out2) =
      if (currentLayer.length == 2) (currentLayer(0), currentLayer(1))
      else if (currentLayer.nonEmpty) (currentLayer(0), 0.U(width.W))
      else (0.U(width.W), 0.U(width.W))
    // 返回实际插入的级数，让调用方可以据此对齐控制路径
    (out1, out2, stageCounter)
  }

  def fullAdder(a: UInt, b: UInt, c: UInt, width: Int): (UInt, UInt) = {
    val sumRaw = a ^ b ^ c
    val sum    = sumRaw(width - 1, 0)

    val carryRaw = Cat((a & b) | (a & c) | (b & c), 0.U(1.W))
    val carry    = carryRaw(width - 1, 0)

    (sum, carry)
  }

  def halfAdder(a: UInt, b: UInt, width: Int): (UInt, UInt) = {
    val sumRaw = a ^ b
    val sum    = sumRaw(width - 1, 0)

    val carryRaw = Cat(a & b, 0.U(1.W))
    val carry    = carryRaw(width - 1, 0)

    (sum, carry)
  }
}

object TestUIntMultiplier extends App {
  VerilogEmitter.parse(
    new UIntMultiplier(32, 2),
    "booth_4_wallace_tree_mul.sv"
  )
}

/*
object TestUIntMultiplier extends App {
  _root_.circt.stage.ChiselStage.emitSystemVerilog(
    gen = new UIntMultiplier(32, 4),
    args = Array.empty[String],      // 删掉 --split-verilog，恢复单文件输出
    firtoolOpts = Array(
      "-o", "build/booth_4_wallace_tree_mul.sv", // 直接指定输出文件名
      // 开启“降级”模式，把 automatic logic 彻底干掉
      "--lowering-options=disallowLocalVariables,disallowPackedArrays,locationInfoStyle=none"
    )
  )
}
*/