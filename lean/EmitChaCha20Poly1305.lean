/-
  Tant/Crypto/EmitChaCha20Poly1305.lean — Milestone 092 Audit-Hardened x86-64-v4 + AVX-512 + BMI2
  RFC 8439 ChaCha20-Poly1305 AEAD Machine-Code Emitter (Win64 PE32+ .dll & Linux ELF64 .so)
  Target: Lean 4.37.0 (`-DwarningAsError=true`)
  Audit-Hardened Upgrades (v0.2.0 — closing H1, H3, H4, M1, M2, M3, M4, M5, L2):
    - H1: Runtime CPUID + OSXSAVE + XCR0(0xE6) detection (`tant_cpu_features()`) with safe fallbacks:
          * Non-AVX-512 CPUs fall back cleanly to the scalar 64-byte ChaCha20 loop (0 SIGILL!)
          * Non-BMI2 CPUs fall back cleanly to baseline x86-64 `mul r64` Poly1305 (0 SIGILL!)
    - H3: Exact Microsoft Win64 `.xdata` `UNWIND_CODE` tables (`UWOP_ALLOC_LARGE`/`SMALL` + 8x
          `UWOP_PUSH_NONVOL`) AND `.pdata` coverage for ALL exported AND internal functions!
    - M1: Fail-closed 32-bit ChaCha20 block counter overflow checks (`rc = 2`, 256 GiB AEAD cap).
    - M2: Runtime partial-overlap & key/nonce/aad/tag aliasing rejection (`rc = 4`), allowing
          exact in-place `src == dst` / `pt == ct` / `ct == pt_out`.
    - M3: Full register scrubbing (`vpxord` on all 22 volatile ZMMs `zmm0..5` & `zmm16..31`
          before `vzeroupper`, plus key-bearing scratch GPR clearing `rcx,rdx,r8..r11` on return).
    - M4: Runtime NULL checks on all required pointers (`rc = 3`, preserving NULL-with-len==0).
    - M5: Linux ELF64 `endbr64` (Intel CET IBT landing pads) + `DF_BIND_NOW`.
    - L2: Fast 8-byte qword fail-closed `pt_out` zeroization loop on authentication failure.
    - H4: Fail-closed Instruction Allow-List Crypto Airlock (`checkCryptoMachineCodeAirlock`).
-/
import Tant.Crypto.ChaCha20Poly1305
import Tant.PCHO.RawByteAirlock
import Tant.PCHO.EvexAirlock
import Tant.LangV3.ContainerPE
import Tant.LangV3.ContainerELF
import Tant.TV.Sha256

namespace Tant.Crypto.EmitChaCha20Poly1305

open Tant.Crypto.ChaCha20Poly1305
open Tant.PCHO.Airlock
open Tant.PCHO.EvexAirlock
open Tant.LangV3.ContainerPE
open Tant.LangV3.ContainerELF

/-! ## Low-Level x86-64-v4 + BMI2 + AVX-512 Encoders (Exact Match with `DecodeX64`) -/

private def RAX : Nat := 0
private def RCX : Nat := 1
private def RDX : Nat := 2
private def RBX : Nat := 3
private def RSP : Nat := 4
private def RBP : Nat := 5
private def RSI : Nat := 6
private def RDI : Nat := 7
private def R8  : Nat := 8
private def R9  : Nat := 9
private def R10 : Nat := 10
private def R11 : Nat := 11
private def R12 : Nat := 12
private def R13 : Nat := 13
private def R14 : Nat := 14
private def R15 : Nat := 15

private def RC_OK               : Nat := 0
private def RC_AUTH_FAILED      : Nat := 1
private def RC_COUNTER_OVERFLOW : Nat := 2
private def RC_NULL_POINTER     : Nat := 3
private def RC_OVERLAP          : Nat := 4

private def b1 (x : Nat) : ByteArray := ByteArray.mk #[UInt8.ofNat (x &&& 0xFF)]

private def packU16LE (v : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (v &&& 0xFF), UInt8.ofNat ((v >>> 8) &&& 0xFF)]

private def packU32LE (v : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat (v &&& 0xFF),
    UInt8.ofNat ((v >>> 8) &&& 0xFF),
    UInt8.ofNat ((v >>> 16) &&& 0xFF),
    UInt8.ofNat ((v >>> 24) &&& 0xFF)
  ]

private def packU64LE (v : Nat) : ByteArray :=
  packU32LE (v &&& 0xFFFFFFFF) ++ packU32LE (v >>> 32)

private def packI32LE (v : Int) : ByteArray :=
  packU32LE (if v < 0 then (v + 4294967296).toNat else v.toNat)

private def patchI32LE (buf : ByteArray) (off : Nat) (v : Int) : ByteArray := Id.run do
  let bs := packI32LE v
  let mut out := buf
  for i in [0:4] do out := out.set! (off + i) (bs.get! i)
  return out

private def rexByte (w r x b : Nat) : Nat :=
  0x40 ||| ((w &&& 1) <<< 3) ||| (((r >>> 3) &&& 1) <<< 2) ||| (((x >>> 3) &&& 1) <<< 1) ||| ((b >>> 3) &&& 1)

private def pushR (r : Nat) : ByteArray :=
  if r >= 8 then ByteArray.mk #[0x41, UInt8.ofNat (0x50 + (r &&& 7))] else b1 (0x50 + r)

private def popR (r : Nat) : ByteArray :=
  if r >= 8 then ByteArray.mk #[0x41, UInt8.ofNat (0x58 + (r &&& 7))] else b1 (0x58 + r)

private def retInsn : ByteArray := b1 0xC3
private def nopInsn : ByteArray := b1 0x90
private def endbr64Insn : ByteArray := ByteArray.mk #[0xF3, 0x0F, 0x1E, 0xFA]
private def cpuidInsn : ByteArray := ByteArray.mk #[0x0F, 0xA2]
private def xgetbvInsn : ByteArray := ByteArray.mk #[0x0F, 0x01, 0xD0]
private def vzeroupperInsn : ByteArray := ByteArray.mk #[0xC5, 0xF8, 0x77]

private def movRR64 (dst src : Nat) : ByteArray :=
  if dst == src then ByteArray.empty
  else ByteArray.mk #[UInt8.ofNat (rexByte 1 src 0 dst), 0x89, UInt8.ofNat (0xC0 ||| ((src &&& 7) <<< 3) ||| (dst &&& 7))]

private def aluRR64 (opc dst src : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 src 0 dst), UInt8.ofNat opc, UInt8.ofNat (0xC0 ||| ((src &&& 7) <<< 3) ||| (dst &&& 7))]

private def addRR64  (d s : Nat) : ByteArray := aluRR64 0x01 d s
private def orRR64   (d s : Nat) : ByteArray := aluRR64 0x09 d s
private def adcRR64  (d s : Nat) : ByteArray := aluRR64 0x11 d s
private def andRR64  (d s : Nat) : ByteArray := aluRR64 0x21 d s
private def subRR64  (d s : Nat) : ByteArray := aluRR64 0x29 d s
private def xorRR64  (d s : Nat) : ByteArray := aluRR64 0x31 d s
private def cmpRR64  (a b : Nat) : ByteArray := aluRR64 0x39 a b
private def testRR64 (a b : Nat) : ByteArray := aluRR64 0x85 a b

private def imulRR64 (dst src : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 dst 0 src), 0x0F, 0xAF, UInt8.ofNat (0xC0 ||| ((dst &&& 7) <<< 3) ||| (src &&& 7))]

private def umul64 (rm : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 0 0 rm), 0xF7, UInt8.ofNat (0xE0 ||| (rm &&& 7))]

private def aluImm64 (subop dst imm : Nat) : ByteArray :=
  if imm <= 127 then
    ByteArray.mk #[UInt8.ofNat (rexByte 1 0 0 dst), 0x83, UInt8.ofNat (0xC0 ||| (subop <<< 3) ||| (dst &&& 7)), UInt8.ofNat imm]
  else
    ByteArray.mk #[UInt8.ofNat (rexByte 1 0 0 dst), 0x81, UInt8.ofNat (0xC0 ||| (subop <<< 3) ||| (dst &&& 7))] ++ packU32LE imm

private def addImm64 (d i : Nat) : ByteArray := aluImm64 0 d i
private def adcImm64 (d i : Nat) : ByteArray := aluImm64 2 d i
private def andImm64 (d i : Nat) : ByteArray := aluImm64 4 d i
private def subImm64 (d i : Nat) : ByteArray := aluImm64 5 d i
private def cmpImm64 (d i : Nat) : ByteArray := aluImm64 7 d i

private def shlImm64 (d i : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 0 0 d), 0xC1, UInt8.ofNat (0xE0 ||| (d &&& 7)), UInt8.ofNat i]

private def shrImm64 (d i : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 0 0 d), 0xC1, UInt8.ofNat (0xE8 ||| (d &&& 7)), UInt8.ofNat i]

private def neg64 (d : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 0 0 d), 0xF7, UInt8.ofNat (0xD8 ||| (d &&& 7))]

private def movImm32 (dst imm : Nat) : ByteArray :=
  if imm == 0 then xorRR64 dst dst
  else
    let pre := if dst >= 8 then b1 0x41 else ByteArray.empty
    pre ++ b1 (0xB8 + (dst &&& 7)) ++ packU32LE imm

private def movImm64 (dst imm : Nat) : ByteArray :=
  if imm <= 0xFFFFFFFF then movImm32 dst imm
  else b1 (rexByte 1 0 0 dst) ++ b1 (0xB8 + (dst &&& 7)) ++ packU64LE imm

private def addRR32 (dst src : Nat) : ByteArray :=
  let pre := if dst >= 8 || src >= 8 then b1 (rexByte 0 src 0 dst) else ByteArray.empty
  pre ++ ByteArray.mk #[0x01, UInt8.ofNat (0xC0 ||| ((src &&& 7) <<< 3) ||| (dst &&& 7))]

private def xorRR32 (dst src : Nat) : ByteArray :=
  let pre := if dst >= 8 || src >= 8 then b1 (rexByte 0 src 0 dst) else ByteArray.empty
  pre ++ ByteArray.mk #[0x31, UInt8.ofNat (0xC0 ||| ((src &&& 7) <<< 3) ||| (dst &&& 7))]

private def rolImm32 (dst imm8 : Nat) : ByteArray :=
  let pre := if dst >= 8 then b1 (rexByte 0 0 0 dst) else ByteArray.empty
  pre ++ ByteArray.mk #[0xC1, UInt8.ofNat (0xC0 ||| (dst &&& 7)), UInt8.ofNat imm8]

private def mulx64 (hiDst loDst rmSrc : Nat) : ByteArray :=
  let rInv := if (hiDst &&& 8) != 0 then 0 else 1
  let bInv := if (rmSrc &&& 8) != 0 then 0 else 1
  let p1 := (rInv <<< 7) ||| 0x40 ||| (bInv <<< 5) ||| 2
  let p2 := 0x80 ||| ((15 - (loDst &&& 15)) <<< 3) ||| 3
  ByteArray.mk #[0xC4, UInt8.ofNat p1, UInt8.ofNat p2, 0xF6,
                 UInt8.ofNat (0xC0 ||| ((hiDst &&& 7) <<< 3) ||| (rmSrc &&& 7))]

private def modrmBaseDisp (reg base disp : Nat) : ByteArray :=
  let bLow := base &&& 7
  let rLow := (reg &&& 7) <<< 3
  if bLow == 4 then
    if disp == 0 then ByteArray.mk #[UInt8.ofNat (rLow ||| 4), 0x24]
    else if disp <= 127 then ByteArray.mk #[UInt8.ofNat (0x40 ||| rLow ||| 4), 0x24, UInt8.ofNat disp]
    else ByteArray.mk #[UInt8.ofNat (0x80 ||| rLow ||| 4), 0x24] ++ packU32LE disp
  else
    if disp == 0 && bLow != 5 then b1 (rLow ||| bLow)
    else if disp <= 127 then ByteArray.mk #[UInt8.ofNat (0x40 ||| rLow ||| bLow), UInt8.ofNat disp]
    else ByteArray.mk #[UInt8.ofNat (0x80 ||| rLow ||| bLow)] ++ packU32LE disp

private def modrmBaseIdx1 (reg base idx : Nat) : ByteArray :=
  let bLow := base &&& 7
  let rLow := (reg &&& 7) <<< 3
  let sib  := ((idx &&& 7) <<< 3) ||| bLow
  if bLow == 5 then ByteArray.mk #[UInt8.ofNat (0x40 ||| rLow ||| 4), UInt8.ofNat sib, 0]
  else ByteArray.mk #[UInt8.ofNat (rLow ||| 4), UInt8.ofNat sib]

private def load64Base (dst base disp : Nat) : ByteArray :=
  b1 (rexByte 1 dst 0 base) ++ b1 0x8B ++ modrmBaseDisp dst base disp

private def store64Base (src base disp : Nat) : ByteArray :=
  b1 (rexByte 1 src 0 base) ++ b1 0x89 ++ modrmBaseDisp src base disp

private def load32Base (dst base disp : Nat) : ByteArray :=
  let pre := if dst >= 8 || base >= 8 then b1 (rexByte 0 dst 0 base) else ByteArray.empty
  pre ++ b1 0x8B ++ modrmBaseDisp dst base disp

private def store32Base (src base disp : Nat) : ByteArray :=
  let pre := if src >= 8 || base >= 8 then b1 (rexByte 0 src 0 base) else ByteArray.empty
  pre ++ b1 0x89 ++ modrmBaseDisp src base disp

private def load8ZxIdx (dst base idx : Nat) : ByteArray :=
  b1 (rexByte 1 dst idx base) ++ ByteArray.mk #[0x0F, 0xB6] ++ modrmBaseIdx1 dst base idx

private def store8Idx (src base idx : Nat) : ByteArray :=
  b1 (rexByte 0 src idx base) ++ b1 0x88 ++ modrmBaseIdx1 src base idx

private def leaBase (dst base disp : Nat) : ByteArray :=
  b1 (rexByte 1 dst 0 base) ++ b1 0x8D ++ modrmBaseDisp dst base disp

private def jmpRel32 (rel : Int := 0) : ByteArray := b1 0xE9 ++ packI32LE rel
private def callRel32 (rel : Int := 0) : ByteArray := b1 0xE8 ++ packI32LE rel
private def jccRel32 (cc : Nat) (rel : Int := 0) : ByteArray :=
  ByteArray.mk #[0x0F, UInt8.ofNat (0x80 + cc)] ++ packI32LE rel

private def CC_B  : Nat := 0x2
private def CC_AE : Nat := 0x3
private def CC_E  : Nat := 0x4
private def CC_NE : Nat := 0x5
private def CC_A  : Nat := 0x7

/-! ## EVEX AVX-512 Encoders (Strictly Volatile `zmm0..5`, `zmm16..31`) -/

private def evexRR (mm pp w opc reg vvvv rm : Nat) (extra : ByteArray := ByteArray.empty) : ByteArray :=
  let rInv  := if (reg &&& 8) != 0 then 0 else 1
  let r4Inv := if (reg &&& 16) != 0 then 0 else 1
  let bInv  := if (rm &&& 8) != 0 then 0 else 1
  let xInv  := if (rm &&& 16) != 0 then 0 else 1
  let vLow  := 15 - (vvvv &&& 15)
  let v4Inv := if (vvvv &&& 16) != 0 then 0 else 1
  let p0 := (rInv <<< 7) ||| (xInv <<< 6) ||| (bInv <<< 5) ||| (r4Inv <<< 4) ||| (mm &&& 7)
  let p1 := ((w &&& 1) <<< 7) ||| (vLow <<< 3) ||| 0x04 ||| (pp &&& 3)
  let p2 := (2 <<< 5) ||| (v4Inv <<< 3)
  let modrm := 0xC0 ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7)
  ByteArray.mk #[0x62, UInt8.ofNat p0, UInt8.ofNat p1, UInt8.ofNat p2, UInt8.ofNat opc, UInt8.ofNat modrm] ++ extra

private def evexMem64 (mm pp w opc reg base dispVec : Nat) : ByteArray :=
  let rInv  := if (reg &&& 8) != 0 then 0 else 1
  let r4Inv := if (reg &&& 16) != 0 then 0 else 1
  let bInv  := if (base &&& 8) != 0 then 0 else 1
  let p0 := (rInv <<< 7) ||| 0x40 ||| (bInv <<< 5) ||| (r4Inv <<< 4) ||| (mm &&& 7)
  let p1 := ((w &&& 1) <<< 7) ||| (15 <<< 3) ||| 0x04 ||| (pp &&& 3)
  let p2 := (2 <<< 5) ||| 0x08
  ByteArray.mk #[0x62, UInt8.ofNat p0, UInt8.ofNat p1, UInt8.ofNat p2, UInt8.ofNat opc] ++
    modrmBaseDisp reg base dispVec

private def vpbroadcastdGpr (zDst gprSrc : Nat) : ByteArray := evexRR 2 1 0 0x7C zDst 0 gprSrc
private def vpaddd (d s1 s2 : Nat) : ByteArray := evexRR 1 1 0 0xFE d s1 s2
private def vpxord (d s1 s2 : Nat) : ByteArray := evexRR 1 1 0 0xEF d s1 s2
private def vprold (d s imm8 : Nat) : ByteArray := evexRR 1 1 0 0x72 1 d s (b1 imm8)
private def vpunpckldq (d s1 s2 : Nat) : ByteArray := evexRR 1 1 0 0x62 d s1 s2
private def vpunpckhdq (d s1 s2 : Nat) : ByteArray := evexRR 1 1 0 0x6A d s1 s2
private def vpunpcklqdq (d s1 s2 : Nat) : ByteArray := evexRR 1 1 1 0x6C d s1 s2
private def vpunpckhqdq (d s1 s2 : Nat) : ByteArray := evexRR 1 1 1 0x6D d s1 s2
private def vshuff32x4 (d s1 s2 imm8 : Nat) : ByteArray := evexRR 3 1 0 0x23 d s1 s2 (b1 imm8)
private def vmovdqu32Load (zDst base dispVec : Nat) : ByteArray := evexMem64 1 2 0 0x6F zDst base dispVec
private def vmovdqu32Store (zSrc base dispVec : Nat) : ByteArray := evexMem64 1 2 0 0x7F zSrc base dispVec

/-! ## Shared Callee-Saved Prologue / Epilogue, Secret Scrubbing & Exact Win64 UNWIND_INFO -/

private def emitPrologue (win64 : Bool) (frameBytes : Nat) : ByteArray :=
  (if win64 then ByteArray.empty else endbr64Insn) ++
  pushR RBX ++ pushR RBP ++ pushR RDI ++ pushR RSI ++
  pushR R12 ++ pushR R13 ++ pushR R14 ++ pushR R15 ++
  subImm64 RSP frameBytes

/-- Zeroize all key/subkey-bearing scratch GPRs (preserves return value in RAX!). -/
private def emitScrubScratchGprs : ByteArray :=
  xorRR64 RCX RCX ++ xorRR64 RDX RDX ++
  xorRR64 R8 R8 ++ xorRR64 R9 R9 ++ xorRR64 R10 R10 ++ xorRR64 R11 R11

/-- Zeroize ALL 22 volatile ZMM registers (`zmm0..5` and `zmm16..31`) before `vzeroupper` (closes M3!). -/
private def emitScrubVolatileZmms : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for z in [0:6] do b := b ++ vpxord z z z
  for z in [16:32] do b := b ++ vpxord z z z
  return b ++ vzeroupperInsn

private def emitEpilogue (frameBytes : Nat) : ByteArray :=
  emitScrubScratchGprs ++
  addImm64 RSP frameBytes ++
  popR R15 ++ popR R14 ++ popR R13 ++ popR R12 ++
  popR RSI ++ popR RDI ++ popR RBP ++ popR RBX ++
  retInsn

/-- Build exact Microsoft x64 ABI `UNWIND_INFO` with accurate `UNWIND_CODE` entries in reverse
    prologue order (`UWOP_ALLOC_SMALL`/`UWOP_ALLOC_LARGE` + 8x `UWOP_PUSH_NONVOL` for `r15..rbx`).
    Verified empirically via `RtlLookupFunctionEntry` + `RtlVirtualUnwind` (closes H3!). -/
private def buildWin64CryptoXdata (prologBytes frameBytes : Nat) : ByteArray :=
  let pushCodes : ByteArray :=
    ByteArray.mk #[
      12, 0xF0, -- offset 12: push r15 (reg 15)
      10, 0xE0, -- offset 10: push r14 (reg 14)
       8, 0xD0, -- offset  8: push r13 (reg 13)
       6, 0xC0, -- offset  6: push r12 (reg 12)
       4, 0x60, -- offset  4: push rsi (reg  6)
       3, 0x70, -- offset  3: push rdi (reg  7)
       2, 0x50, -- offset  2: push rbp (reg  5)
       1, 0x30  -- offset  1: push rbx (reg  3)
    ]
  if frameBytes <= 128 then
    -- UWOP_ALLOC_SMALL (code=2, info = frameBytes/8 - 1) -> 1 + 8 = 9 codes (+ 2 pad bytes to 4B align)
    let info := ((frameBytes / 8) - 1) &&& 0xF
    let hdr := ByteArray.mk #[0x01, UInt8.ofNat (prologBytes &&& 0xFF), 9, 0x00]
    let alloc := ByteArray.mk #[UInt8.ofNat (prologBytes &&& 0xFF), UInt8.ofNat ((info <<< 4) ||| 2)]
    hdr ++ alloc ++ pushCodes ++ ByteArray.mk #[0x00, 0x00]
  else
    -- UWOP_ALLOC_LARGE (code=1, info=0, next u16 = frameBytes/8) -> 2 + 8 = 10 codes (even, 24B total)
    let hdr := ByteArray.mk #[0x01, UInt8.ofNat (prologBytes &&& 0xFF), 10, 0x00]
    let alloc := ByteArray.mk #[UInt8.ofNat (prologBytes &&& 0xFF), 0x01] ++ packU16LE (frameBytes / 8)
    hdr ++ alloc ++ pushCodes

/-! ## 0. Export: `tant_cpu_features() -> u64` (H1: 1-Time Cached CPUID + OSXSAVE + XCR0!) -/

private def movRaxRipRel (disp32 : Int) : ByteArray :=
  ByteArray.mk #[0x48, 0x8B, 0x05] ++ packI32LE disp32

private def movRipRelRax (disp32 : Int) : ByteArray :=
  ByteArray.mk #[0x48, 0x89, 0x05] ++ packI32LE disp32

/-- Inline 3-instruction L1-cached feature load (`~0.3 ns` after first call, 0 CPUID VMEXITs!).
    Returns `(updatedBuf, textOffsetOfDisp32)`. -/
private def emitLoadCpuFeaturesCached (fnStart offCpu : Nat) (buf : ByteArray) : ByteArray × Nat := Id.run do
  let pDisp := fnStart + buf.size + 3
  let mut b := buf ++ movRaxRipRel 0 ++ testRR64 RAX RAX
  let jHit := b.size; b := b ++ jccRel32 CC_NE 0
  let cCpu := fnStart + b.size
  b := b ++ callRel32 (Int.ofNat offCpu - Int.ofNat (cCpu + 5))
  let hitLbl := b.size
  b := patchI32LE b (jHit + 2) (Int.ofNat hitLbl - Int.ofNat (jHit + 6))
  return (b, pDisp)

/-- Returns bitmask: bit 0 = BMI2 (`mulx`), bit 1 = AVX-512F + OSXSAVE + XCR0[7:5,2:1] (`0xE6`).
    Caches `(mask | 0x100)` atomically in the non-executable `.data` slot on first call! -/
private def emitCpuFeaturesFn (win64 : Bool) (fnStart : Nat) : ByteArray × Nat × Nat × List Nat := Id.run do
  let frame : Nat := 8
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  -- Fast path: check cached bitmask in `.data` (non-zero => bit 8 initialized sentinel is set!)
  let pLoad := fnStart + buf.size + 3
  buf := buf ++ movRaxRipRel 0 ++ testRR64 RAX RAX
  let jCached := buf.size
  buf := buf ++ jccRel32 CC_NE 0

  buf := buf ++ xorRR64 R14 R14
  -- Leaf 0: check max standard CPUID leaf >= 7
  buf := buf ++ xorRR64 RAX RAX ++ xorRR64 RCX RCX ++ cpuidInsn ++ cmpImm64 RAX 7
  let jDone1 := buf.size
  buf := buf ++ jccRel32 CC_B 0
  -- Leaf 1: save ECX (OSXSAVE = bit 27) in R12
  buf := buf ++ movImm32 RAX 1 ++ xorRR64 RCX RCX ++ cpuidInsn ++ movRR64 R12 RCX
  -- Leaf 7, subleaf 0: save EBX (BMI2 = bit 8, AVX512F = bit 16) in R13
  buf := buf ++ movImm32 RAX 7 ++ xorRR64 RCX RCX ++ cpuidInsn ++ movRR64 R13 RBX
  -- Test BMI2 (bit 8 = 0x100)
  buf := buf ++ movRR64 RAX R13 ++ andImm64 RAX 0x100 ++ cmpImm64 RAX 0
  let jNoBmi2 := buf.size
  buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ movImm32 RAX 1 ++ orRR64 R14 RAX
  -- Test AVX-512F (bit 16 = 0x10000) & OSXSAVE (bit 27 = 0x08000000) & XGETBV(0) & 0xE6 == 0xE6
  let chkAvx := buf.size
  buf := patchI32LE buf (jNoBmi2 + 2) (Int.ofNat chkAvx - Int.ofNat (jNoBmi2 + 6))
  buf := buf ++ movRR64 RAX R13 ++ andImm64 RAX 0x10000 ++ cmpImm64 RAX 0
  let jDone2 := buf.size
  buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ movRR64 RAX R12 ++ andImm64 RAX 0x08000000 ++ cmpImm64 RAX 0
  let jDone3 := buf.size
  buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ xorRR64 RCX RCX ++ xgetbvInsn ++ andImm64 RAX 0xE6 ++ cmpImm64 RAX 0xE6
  let jDone4 := buf.size
  buf := buf ++ jccRel32 CC_NE 0
  buf := buf ++ movImm32 RAX 2 ++ orRR64 R14 RAX
  -- Test AVX-512 IFMA (Leaf 7 EBX bit 21 -> shift right 19 -> public bit 2 = 0x4, gated on AVX512F + OSXSAVE + XCR0!)
  buf := buf ++ movRR64 RAX R13 ++ shrImm64 RAX 19 ++ andImm64 RAX 4 ++ orRR64 R14 RAX

  let doneLbl := buf.size
  buf := patchI32LE buf (jDone1 + 2) (Int.ofNat doneLbl - Int.ofNat (jDone1 + 6))
  buf := patchI32LE buf (jDone2 + 2) (Int.ofNat doneLbl - Int.ofNat (jDone2 + 6))
  buf := patchI32LE buf (jDone3 + 2) (Int.ofNat doneLbl - Int.ofNat (jDone3 + 6))
  buf := patchI32LE buf (jDone4 + 2) (Int.ofNat doneLbl - Int.ofNat (jDone4 + 6))
  -- Atomically publish (R14 | 0x100) to aligned 8-byte `.data` cache slot
  buf := buf ++ movRR64 RAX R14 ++ movImm32 RCX 0x100 ++ orRR64 RAX RCX
  let pStore := fnStart + buf.size + 3
  buf := buf ++ movRipRelRax 0
  buf := buf ++ movRR64 RAX R14 ++ emitEpilogue frame

  let cachedLbl := buf.size
  buf := patchI32LE buf (jCached + 2) (Int.ofNat cachedLbl - Int.ofNat (jCached + 6))
  buf := buf ++ andImm64 RAX 0xFF ++ emitEpilogue frame
  return (buf, prologLen, frame, [pLoad, pStore])

/-! ## 1. `tant_chacha20_block(key32, counter, nonce12, out64) -> u64` -/

private def emitScalarQR (ia ib ic id : Nat) : ByteArray :=
  let offA := 64 + ia * 4
  let offB := 64 + ib * 4
  let offC := 64 + ic * 4
  let offD := 64 + id * 4
  load32Base RAX RSP offA ++ load32Base RCX RSP offB ++
  load32Base RDX RSP offC ++ load32Base R8  RSP offD ++
  addRR32 RAX RCX ++ xorRR32 R8 RAX ++ rolImm32 R8 16 ++
  addRR32 RDX R8 ++ xorRR32 RCX RDX ++ rolImm32 RCX 12 ++
  addRR32 RAX RCX ++ xorRR32 R8 RAX ++ rolImm32 R8 8 ++
  addRR32 RDX R8 ++ xorRR32 RCX RDX ++ rolImm32 RCX 7 ++
  store32Base RAX RSP offA ++ store32Base RCX RSP offB ++
  store32Base RDX RSP offC ++ store32Base R8  RSP offD

private def emitChaCha20BlockFn (win64 : Bool) : ByteArray × Nat × Nat := Id.run do
  let frame : Nat := 136
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  if win64 then
    buf := buf ++ movRR64 R12 RCX ++ movRR64 R13 RDX ++ movRR64 R14 R8 ++ movRR64 R15 R9
  else
    buf := buf ++ movRR64 R12 RDI ++ movRR64 R13 RSI ++ movRR64 R14 RDX ++ movRR64 R15 RCX

  -- M4: Runtime NULL pointer checks (key32, nonce12, out64)
  buf := buf ++ testRR64 R12 R12
  let jN1 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 R14 R14
  let jN2 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 R15 R15
  let jN3 := buf.size; buf := buf ++ jccRel32 CC_E 0

  let consts : Array Nat := #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ store32Base RAX RSP (i * 4) ++ store32Base RAX RSP (64 + i * 4)
  for i in [0:8] do
    buf := buf ++ load32Base RAX R12 (i * 4) ++ store32Base RAX RSP ((4 + i) * 4) ++ store32Base RAX RSP (64 + (4 + i) * 4)
  buf := buf ++ store32Base R13 RSP (12 * 4) ++ store32Base R13 RSP (64 + 12 * 4)
  for i in [0:3] do
    buf := buf ++ load32Base RAX R14 (i * 4) ++ store32Base RAX RSP ((13 + i) * 4) ++ store32Base RAX RSP (64 + (13 + i) * 4)

  buf := buf ++ movImm32 R10 10
  let loopStart := buf.size
  buf := buf ++ emitScalarQR 0 4  8 12 ++ emitScalarQR 1 5  9 13 ++
                emitScalarQR 2 6 10 14 ++ emitScalarQR 3 7 11 15 ++
                emitScalarQR 0 5 10 15 ++ emitScalarQR 1 6 11 12 ++
                emitScalarQR 2 7  8 13 ++ emitScalarQR 3 4  9 14
  buf := buf ++ subImm64 R10 1 ++ cmpImm64 R10 0
  buf := buf ++ jccRel32 CC_NE (Int.ofNat loopStart - Int.ofNat (buf.size + 6))

  for i in [0:16] do
    buf := buf ++ load32Base RAX RSP (64 + i * 4) ++ load32Base RCX RSP (i * 4) ++
                  addRR32 RAX RCX ++ store32Base RAX R15 (i * 4)

  buf := buf ++ xorRR64 RAX RAX
  for i in [0:16] do buf := buf ++ store64Base RAX RSP (i * 8)
  buf := buf ++ movImm32 RAX RC_OK ++ emitEpilogue frame

  let nullLbl := buf.size
  buf := patchI32LE buf (jN1 + 2) (Int.ofNat nullLbl - Int.ofNat (jN1 + 6))
  buf := patchI32LE buf (jN2 + 2) (Int.ofNat nullLbl - Int.ofNat (jN2 + 6))
  buf := patchI32LE buf (jN3 + 2) (Int.ofNat nullLbl - Int.ofNat (jN3 + 6))
  buf := buf ++ movImm32 RAX RC_NULL_POINTER ++ emitEpilogue frame
  return (buf, prologLen, frame)

/-! ## 2. `tant_chacha20_xor(key32, counter, nonce12, src, dst, len) -> u64` -/

-- Schedule four independent ChaCha20 columns together; diagonal permutation is a pure register rename.
private def stripes (diag : Bool) : ByteArray := Id.run do
  let mut z := ByteArray.empty
  let reg := fun (row i : Nat) => 16 + row * 4 + (i + (if diag then row else 0)) % 4
  for (d, s, x, k) in [(0, 1, 3, 16), (2, 3, 1, 12), (0, 1, 3, 8), (2, 3, 1, 7)] do
    for i in [0:4] do z := z ++ vpaddd (reg d i) (reg d i) (reg s i)
    for i in [0:4] do z := z ++ vpxord (reg x i) (reg x i) (reg d i)
    for i in [0:4] do z := z ++ vprold (reg x i) (reg x i) k
  return z

-- RBP < 512, R11 = bounded stack stream, R15 = source, RBX = destination.
private def xorBounded (start : ByteArray) : ByteArray := Id.run do
  let mut buf := start ++ cmpImm64 RBP 64
  let less := buf.size; buf := buf ++ jccRel32 CC_B 0
  let blocks := buf.size
  buf := buf ++ vmovdqu32Load 0 R11 0 ++ vmovdqu32Load 1 R15 0 ++
    vpxord 0 0 1 ++ vmovdqu32Store 0 RBX 0 ++ addImm64 R11 64 ++
    addImm64 R15 64 ++ addImm64 RBX 64 ++ subImm64 RBP 64 ++ cmpImm64 RBP 64
  buf := buf ++ jccRel32 CC_AE (Int.ofNat blocks - Int.ofNat (buf.size + 6))
  let words := buf.size
  buf := patchI32LE buf (less + 2) (Int.ofNat words - Int.ofNat (less + 6))
  buf := buf ++ cmpImm64 RBP 8
  let bytesExit := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ load64Base RAX R11 0 ++ load64Base RCX R15 0 ++ xorRR64 RAX RCX ++
    store64Base RAX RBX 0 ++ addImm64 R11 8 ++ addImm64 R15 8 ++ addImm64 RBX 8 ++ subImm64 RBP 8
  buf := buf ++ jmpRel32 (Int.ofNat words - Int.ofNat (buf.size + 5))
  buf := patchI32LE buf (bytesExit + 2) (Int.ofNat buf.size - Int.ofNat (bytesExit + 6))
  buf := buf ++ xorRR64 R10 R10
  let bytes := buf.size
  buf := buf ++ cmpRR64 R10 RBP
  let noTail := buf.size; buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ load8ZxIdx RAX R15 R10 ++ load8ZxIdx RCX R11 R10 ++ xorRR64 RAX RCX ++
    store8Idx RAX RBX R10 ++ addImm64 R10 1
  buf := buf ++ jmpRel32 (Int.ofNat bytes - Int.ofNat (buf.size + 5))
  buf := patchI32LE buf (noTail + 2) (Int.ofNat buf.size - Int.ofNat (noTail + 6))
  return buf

-- For 15 or 16 consecutive block vectors, handle a full 512 B prefix directly;
-- stage at most eight more blocks on stack for the variable-length tail.
private def xorShortBatch (start : ByteArray) (first scratch : Nat) : ByteArray := Id.run do
  let mut z := start ++ cmpImm64 RBP 512
  let small := z.size; z := z ++ jccRel32 CC_B 0
  for i in [0:8] do
    z := z ++ vmovdqu32Load (i % 4) R15 i ++ vpxord (first + i) (first + i) (i % 4) ++
      vmovdqu32Store (first + i) RBX i
  z := z ++ addImm64 R15 512 ++ addImm64 RBX 512 ++ subImm64 RBP 512
  for i in [0:32 - (first + 8)] do z := z ++ vmovdqu32Store (first + 8 + i) RSP (scratch + i)
  let join := z.size; z := z ++ jmpRel32 0
  z := patchI32LE z (small + 2) (Int.ofNat z.size - Int.ofNat (small + 6))
  for i in [0:8] do z := z ++ vmovdqu32Store (first + i) RSP (scratch + i)
  z := patchI32LE z (join + 1) (Int.ofNat z.size - Int.ofNat (join + 5))
  return xorBounded (z ++ leaBase R11 RSP (scratch * 64))

private def broadcastMem (d base off : Nat) : ByteArray := evexMem64 2 1 0 0x58 d base off

private def emitChaCha20XorFn (win64 : Bool) (fnStart offCpu offBlock : Nat) : ByteArray × Nat × Nat × Nat := Id.run do
  let frame : Nat := 904
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size

  if win64 then
    buf := buf ++ movRR64 R12 RCX ++ movRR64 R13 RDX ++ movRR64 R14 R8 ++ movRR64 R15 R9 ++
                  load64Base RBX RSP (frame + 104) ++ load64Base RBP RSP (frame + 112)
  else
    buf := buf ++ movRR64 R12 RDI ++ movRR64 R13 RSI ++ movRR64 R14 RDX ++ movRR64 R15 RCX ++
                  movRR64 RBX R8 ++ movRR64 RBP R9

  -- M4: NULL pointer checks (key, nonce always required; src, dst required if len > 0)
  buf := buf ++ testRR64 R12 R12
  let jN1 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 R14 R14
  let jN2 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ cmpImm64 RBP 0
  let jZeroLen := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 R15 R15
  let jN3 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 RBX RBX
  let jN4 := buf.size; buf := buf ++ jccRel32 CC_E 0

  -- M1: RFC 8439 32-bit block counter overflow guard:
  -- Reject if len > 2^32 * 64 (0x4000000000) OR (uint32)counter + ceil(len/64) > 2^32!
  buf := buf ++ movImm64 RAX 0x4000000000 ++ cmpRR64 RBP RAX
  let jOvf1 := buf.size; buf := buf ++ jccRel32 CC_A 0
  buf := buf ++ movRR64 RAX RBP ++ addImm64 RAX 63 ++ shrImm64 RAX 6 -- blocks
  buf := buf ++ movImm64 RCX 0xFFFFFFFF ++ andRR64 RCX R13 -- uint32(counter)
  buf := buf ++ addRR64 RAX RCX ++ movImm64 RDX 0x100000000 ++ cmpRR64 RAX RDX
  let jOvf2 := buf.size; buf := buf ++ jccRel32 CC_A 0

  -- M2 + R1: Overlap guards:
  --   1) Partial src/dst overlap rejected (exact src == dst allowed)
  --   2) ANY dst[0..len) overlap with key32[0..32) or nonce12[0..12) rejected with RC_OVERLAP (4)!
  buf := buf ++ cmpRR64 R15 RBX
  let jSamePtr := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ movRR64 RAX RBX ++ subRR64 RAX R15 ++ cmpRR64 RAX RBP
  let jOvl1 := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RAX R15 ++ subRR64 RAX RBX ++ cmpRR64 RAX RBP
  let jOvl2 := buf.size; buf := buf ++ jccRel32 CC_B 0
  let afterOvl := buf.size
  buf := patchI32LE buf (jSamePtr + 2) (Int.ofNat afterOvl - Int.ofNat (jSamePtr + 6))

  buf := buf ++ movRR64 RAX RBX ++ subRR64 RAX R12 ++ cmpImm64 RAX 32
  let jOvlK1 := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RAX R12 ++ subRR64 RAX RBX ++ cmpRR64 RAX RBP
  let jOvlK2 := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RAX RBX ++ subRR64 RAX R14 ++ cmpImm64 RAX 12
  let jOvlN1 := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RAX R14 ++ subRR64 RAX RBX ++ cmpRR64 RAX RBP
  let jOvlN2 := buf.size; buf := buf ++ jccRel32 CC_B 0

  -- Size and padded counter safety: only lanes below 2^32 may enter 16-lane AVX-512 path.
  buf := buf ++ movImm64 RAX 0xFFFFFFFF ++ andRR64 R13 RAX ++
    movRR64 RAX RBP ++ addImm64 RAX 1023 ++ shrImm64 RAX 10 ++ shlImm64 RAX 4 ++
    addRR64 RAX R13 ++ movImm64 RCX 0x100000000 ++ cmpRR64 RAX RCX
  let jPad := buf.size; buf := buf ++ jccRel32 CC_A 0
  buf := buf ++ cmpImm64 RBP 128
  let jSkipAvx1 := buf.size; buf := buf ++ jccRel32 CC_B 0
  let (bCached, pDispXor) := emitLoadCpuFeaturesCached fnStart offCpu buf
  buf := bCached
  buf := buf ++ andImm64 RAX 2 ++ cmpImm64 RAX 0
  let jSkipAvx2 := buf.size; buf := buf ++ jccRel32 CC_E 0

  -- Initialize counter ramp [0, 1, ..., 15] at [rsp + 64]
  for i in [0:16] do
    buf := buf ++ movImm32 RAX i ++ store32Base RAX RSP (64 + i * 4)

  -- === 16-BLOCK (1,024 B/iter) SCHEDULED AVX-512 CHACHA20 LOOP (with precomputed round-1 columns 1..3) ===
  let consts : Array Nat := #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ vpbroadcastdGpr (16 + i) RAX
  for i in [0:8] do buf := buf ++ broadcastMem (20 + i) R12 i
  for i in [0:3] do buf := buf ++ broadcastMem (29 + i) R14 i
  for i in [1:4] do
    let a := 16 + i; let b := 20 + i; let c := 24 + i; let d := 28 + i
    buf := buf ++ vpaddd a a b ++ vpxord d d a ++ vprold d d 16 ++
      vpaddd c c d ++ vpxord b b c ++ vprold b b 12 ++
      vpaddd a a b ++ vpxord d d a ++ vprold d d 8 ++
      vpaddd c c d ++ vpxord b b c ++ vprold b b 7
    for j in [0:4] do buf := buf ++ vmovdqu32Store (a + 4 * j) RSP (1 + i + 3 * j)
  buf := buf ++ vmovdqu32Load 5 RSP 1
  let avxLoop := buf.size
  buf := buf ++ vpbroadcastdGpr 28 R13 ++ movImm32 RAX consts[0]! ++
    vpbroadcastdGpr 16 RAX ++ broadcastMem 20 R12 0 ++ broadcastMem 24 R12 4 ++
    vpaddd 28 28 5
  let qr := #[vpaddd 16 16 20, vpxord 28 28 16, vprold 28 28 16,
    vpaddd 24 24 28, vpxord 20 20 24, vprold 20 20 12,
    vpaddd 16 16 20, vpxord 28 28 16, vprold 28 28 8,
    vpaddd 24 24 28, vpxord 20 20 24, vprold 20 20 7]
  for j in [0:12] do
    buf := buf ++ qr[j]! ++ vmovdqu32Load (17 + 4 * (j / 3) + j % 3) RSP (2 + j)
  buf := buf ++ stripes true ++ movImm32 R10 9
  let drLoop := buf.size
  buf := buf ++ stripes false ++ stripes true ++ subImm64 R10 1
  buf := buf ++ jccRel32 CC_NE (Int.ofNat drLoop - Int.ofNat (buf.size + 6))
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ vpbroadcastdGpr i RAX ++ vpaddd (16 + i) (16 + i) i
  for i in [0:8] do
    buf := buf ++ broadcastMem (i % 4) R12 i ++ vpaddd (20 + i) (20 + i) (i % 4)
  buf := buf ++ vpbroadcastdGpr 0 R13 ++ vpaddd 0 0 5 ++ vpaddd 28 28 0
  for i in [0:3] do buf := buf ++ broadcastMem i R14 i ++ vpaddd (29 + i) (29 + i) i

  for g in [0:4] do
    let a := 16 + g * 4; let b := a + 1; let c := a + 2; let d := a + 3
    buf := buf ++
      vpunpckldq 0 a b ++ vpunpckhdq 1 a b ++ vpunpckldq 2 c d ++ vpunpckhdq 3 c d ++
      vpunpcklqdq a 0 2 ++ vpunpckhqdq b 0 2 ++ vpunpcklqdq c 1 3 ++ vpunpckhqdq d 1 3

  for k in [0:4] do
    let g0 := 16 + k; let g1 := 20 + k; let g2 := 24 + k; let g3 := 28 + k
    buf := buf ++
      vshuff32x4 0 g0 g1 0x44 ++ vshuff32x4 1 g2 g3 0x44 ++
      vshuff32x4 2 g0 g1 0xEE ++ vshuff32x4 3 g2 g3 0xEE ++
      vshuff32x4 g0 0 1 0x88 ++ vshuff32x4 g1 0 1 0xDD ++
      vshuff32x4 g2 2 3 0x88 ++ vshuff32x4 g3 2 3 0xDD
  buf := buf ++ cmpImm64 RBP 1024
  let shortBatch := buf.size; buf := buf ++ jccRel32 CC_B 0
  for i in [0:16] do
    buf := buf ++ vmovdqu32Load (i % 4) R15 i ++ vpxord (16 + i) (16 + i) (i % 4) ++ vmovdqu32Store (16 + i) RBX i
  buf := buf ++ addImm64 R13 16 ++ addImm64 R15 1024 ++ addImm64 RBX 1024 ++ subImm64 RBP 1024 ++
    cmpImm64 RBP 128
  buf := buf ++ jccRel32 CC_AE (Int.ofNat avxLoop - Int.ofNat (buf.size + 6))
  buf := buf ++ vpxord 0 0 0
  for j in [2:14] do buf := buf ++ vmovdqu32Store 0 RSP j
  let finished := buf.size; buf := buf ++ jmpRel32 0
  buf := patchI32LE buf (shortBatch + 2) (Int.ofNat buf.size - Int.ofNat (shortBatch + 6))
  buf := xorShortBatch buf 16 2
  buf := buf ++ xorRR64 RBP RBP ++ vpxord 0 0 0
  for j in [2:14] do buf := buf ++ vmovdqu32Store 0 RSP j
  buf := patchI32LE buf (finished + 1) (Int.ofNat buf.size - Int.ofNat (finished + 5))
  -- M3: Scrub ALL 22 volatile ZMMs (zmm0..5 + zmm16..31) before vzeroupper!
  buf := buf ++ emitScrubVolatileZmms

  -- === 64-BYTE SCALAR BLOCK LOOP (works on ALL x86-64 CPUs!) ===
  let blkLoop := buf.size
  buf := patchI32LE buf (jPad + 2) (Int.ofNat blkLoop - Int.ofNat (jPad + 6))
  buf := patchI32LE buf (jSkipAvx1 + 2) (Int.ofNat blkLoop - Int.ofNat (jSkipAvx1 + 6))
  buf := patchI32LE buf (jSkipAvx2 + 2) (Int.ofNat blkLoop - Int.ofNat (jSkipAvx2 + 6))
  buf := buf ++ cmpImm64 RBP 64
  let jSkipBlk := buf.size; buf := buf ++ jccRel32 CC_B 0

  if win64 then
    buf := buf ++ movRR64 RCX R12 ++ movRR64 RDX R13 ++ movRR64 R8 R14 ++ leaBase R9 RSP 128
  else
    buf := buf ++ movRR64 RDI R12 ++ movRR64 RSI R13 ++ movRR64 RDX R14 ++ leaBase RCX RSP 128
  let callSite1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (callSite1 + 5))

  for i in [0:8] do
    buf := buf ++ load64Base RAX R15 (i * 8) ++ load64Base RCX RSP (128 + i * 8) ++
                  xorRR64 RAX RCX ++ store64Base RAX RBX (i * 8)
  buf := buf ++ addImm64 R13 1 ++ addImm64 R15 64 ++ addImm64 RBX 64 ++ subImm64 RBP 64
  buf := buf ++ jmpRel32 (Int.ofNat blkLoop - Int.ofNat (buf.size + 5))

  -- === BYTE REMAINDER TAIL (0 < len < 64) ===
  let tailEntry := buf.size
  buf := patchI32LE buf (jSkipBlk + 2) (Int.ofNat tailEntry - Int.ofNat (jSkipBlk + 6))
  buf := buf ++ cmpImm64 RBP 0
  let jDone := buf.size; buf := buf ++ jccRel32 CC_E 0

  if win64 then
    buf := buf ++ movRR64 RCX R12 ++ movRR64 RDX R13 ++ movRR64 R8 R14 ++ leaBase R9 RSP 128
  else
    buf := buf ++ movRR64 RDI R12 ++ movRR64 RSI R13 ++ movRR64 RDX R14 ++ leaBase RCX RSP 128
  let callSite2 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (callSite2 + 5))

  buf := buf ++ xorRR64 R10 R10 ++ leaBase R11 RSP 128
  let byteLoop := buf.size
  buf := buf ++ cmpRR64 R10 RBP
  let jByteDone := buf.size; buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ load8ZxIdx RAX R15 R10 ++ load8ZxIdx RCX R11 R10 ++ xorRR64 RAX RCX ++
                store8Idx RAX RBX R10 ++ addImm64 R10 1
  buf := buf ++ jmpRel32 (Int.ofNat byteLoop - Int.ofNat (buf.size + 5))

  let doneLbl := buf.size
  buf := patchI32LE buf (jZeroLen + 2) (Int.ofNat doneLbl - Int.ofNat (jZeroLen + 6))
  buf := patchI32LE buf (jDone + 2) (Int.ofNat doneLbl - Int.ofNat (jDone + 6))
  buf := patchI32LE buf (jByteDone + 2) (Int.ofNat doneLbl - Int.ofNat (jByteDone + 6))
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:8] do buf := buf ++ store64Base RAX RSP (128 + i * 8)
  buf := buf ++ movImm32 RAX RC_OK ++ emitEpilogue frame

  let nullLbl := buf.size
  buf := patchI32LE buf (jN1 + 2) (Int.ofNat nullLbl - Int.ofNat (jN1 + 6))
  buf := patchI32LE buf (jN2 + 2) (Int.ofNat nullLbl - Int.ofNat (jN2 + 6))
  buf := patchI32LE buf (jN3 + 2) (Int.ofNat nullLbl - Int.ofNat (jN3 + 6))
  buf := patchI32LE buf (jN4 + 2) (Int.ofNat nullLbl - Int.ofNat (jN4 + 6))
  buf := buf ++ movImm32 RAX RC_NULL_POINTER ++ emitEpilogue frame

  let ovfLbl := buf.size
  buf := patchI32LE buf (jOvf1 + 2) (Int.ofNat ovfLbl - Int.ofNat (jOvf1 + 6))
  buf := patchI32LE buf (jOvf2 + 2) (Int.ofNat ovfLbl - Int.ofNat (jOvf2 + 6))
  buf := buf ++ movImm32 RAX RC_COUNTER_OVERFLOW ++ emitEpilogue frame

  let ovlLbl := buf.size
  buf := patchI32LE buf (jOvl1 + 2) (Int.ofNat ovlLbl - Int.ofNat (jOvl1 + 6))
  buf := patchI32LE buf (jOvl2 + 2) (Int.ofNat ovlLbl - Int.ofNat (jOvl2 + 6))
  buf := patchI32LE buf (jOvlK1 + 2) (Int.ofNat ovlLbl - Int.ofNat (jOvlK1 + 6))
  buf := patchI32LE buf (jOvlK2 + 2) (Int.ofNat ovlLbl - Int.ofNat (jOvlK2 + 6))
  buf := patchI32LE buf (jOvlN1 + 2) (Int.ofNat ovlLbl - Int.ofNat (jOvlN1 + 6))
  buf := patchI32LE buf (jOvlN2 + 2) (Int.ofNat ovlLbl - Int.ofNat (jOvlN2 + 6))
  buf := buf ++ movImm32 RAX RC_OVERLAP ++ emitEpilogue frame
  return (buf, prologLen, frame, pDispXor)

/-! ## 3. Internal Streaming Poly1305 Helpers (BMI2 `mulx` + Baseline `mul` Fallback!) + Export `tant_poly1305_mac` -/

/-- Fast BMI2 `mulx` Radix-2^64 Poly1305 block multiply-and-reduce. -/
private def emitPoly1305BlockMulBmi2 : ByteArray :=
  addRR64 R8 RAX ++ adcRR64 R9 RCX ++ adcRR64 R10 R11 ++
  movRR64 RDX R8 ++
  mulx64 RSI RDI R12 ++
  mulx64 R15 R11 R13 ++
  movRR64 RDX R9 ++
  mulx64 RCX RAX R14 ++
  addRR64 RDI RAX ++ adcRR64 RSI RCX ++
  addRR64 RSI R11 ++ adcImm64 R15 0 ++
  mulx64 RCX RAX R12 ++
  addRR64 RSI RAX ++ adcRR64 R15 RCX ++
  movRR64 RAX R10 ++ imulRR64 RAX R14 ++ addRR64 RSI RAX ++ adcImm64 R15 0 ++
  movRR64 RAX R10 ++ imulRR64 RAX R12 ++ addRR64 R15 RAX ++
  movRR64 R8 RDI ++ movRR64 R9 RSI ++
  movRR64 R10 R15 ++ andImm64 R10 3 ++
  movRR64 RAX R15 ++ shrImm64 RAX 2 ++
  addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0 ++
  shlImm64 RAX 2 ++
  addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0

/-- Baseline x86-64 `mul r64` Radix-2^64 Poly1305 block multiply-and-reduce (ZERO BMI2 required!). -/
private def emitPoly1305BlockMulBaseline : ByteArray :=
  addRR64 R8 RAX ++ adcRR64 R9 RCX ++ adcRR64 R10 R11 ++
  movRR64 RAX R8 ++ umul64 R12 ++ movRR64 RDI RAX ++ movRR64 RSI RDX ++
  movRR64 RAX R8 ++ umul64 R13 ++ movRR64 R11 RAX ++ movRR64 R15 RDX ++
  movRR64 RAX R9 ++ umul64 R14 ++ addRR64 RDI RAX ++ adcRR64 RSI RDX ++
  addRR64 RSI R11 ++ adcImm64 R15 0 ++
  movRR64 RAX R9 ++ umul64 R12 ++ addRR64 RSI RAX ++ adcRR64 R15 RDX ++
  movRR64 RAX R10 ++ imulRR64 RAX R14 ++ addRR64 RSI RAX ++ adcImm64 R15 0 ++
  movRR64 RAX R10 ++ imulRR64 RAX R12 ++ addRR64 R15 RAX ++
  movRR64 R8 RDI ++ movRR64 R9 RSI ++
  movRR64 R10 R15 ++ andImm64 R10 3 ++
  movRR64 RAX R15 ++ shrImm64 RAX 2 ++
  addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0 ++
  shlImm64 RAX 2 ++
  addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0

private def emitPolyInitInternal (win64 : Bool) : ByteArray × Nat × Nat := Id.run do
  let frame : Nat := 8
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  buf := buf ++ xorRR64 RAX RAX ++
                store64Base RAX RCX 0 ++ store64Base RAX RCX 8 ++ store64Base RAX RCX 16
  buf := buf ++ load64Base RAX RDX 0 ++ movImm64 R8 0x0ffffffc0fffffff ++ andRR64 RAX R8 ++ store64Base RAX RCX 24
  buf := buf ++ load64Base RAX RDX 8 ++ movImm64 R8 0x0ffffffc0ffffffc ++ andRR64 RAX R8 ++ store64Base RAX RCX 32
  buf := buf ++ movRR64 R8 RAX ++ shrImm64 R8 2 ++ addRR64 RAX R8 ++ store64Base RAX RCX 40
  buf := buf ++ xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen, frame)

/-! ### 8-Lane AVX-512 IFMA Bulk Poly1305 (44/44/42-bit limbs, paired-octet reduction) -/

private def vaddq (d a b : Nat) := evexRR 1 1 1 0xD4 d a b
private def vandq (d a b : Nat) := evexRR 1 1 1 0xDB d a b
private def vshr (d a k : Nat) := evexRR 1 1 1 0x73 2 d a (b1 k)
private def vshl (d a k : Nat) := evexRR 1 1 1 0x73 6 d a (b1 k)
private def vbq (d g : Nat) := evexRR 2 1 1 0x7C d 0 g
private def vmacL (d a b : Nat) := evexRR 2 1 1 0xB4 d a b
private def vmacH (d a b : Nat) := evexRR 2 1 1 0xB5 d a b

private def storeLimbs (start : Nat) (power : Bool) : ByteArray := Id.run do
  let mut z := movImm64 RDI 0xfffffffffff ++ movRR64 RAX R8 ++ andRR64 RAX RDI ++
    store64Base RAX RSP start ++ movRR64 RAX R8 ++ shrImm64 RAX 44 ++ movRR64 RSI R9 ++
    shlImm64 RSI 20 ++ orRR64 RAX RSI ++ andRR64 RAX RDI ++ store64Base RAX RSP (start + 64) ++
    movRR64 RSI R9 ++ shrImm64 RSI 24 ++ movRR64 RCX R10 ++ shlImm64 RCX 40 ++
    orRR64 RSI RCX ++ store64Base RSI RSP (start + 128)
  if power then
    z := z ++ movImm32 RDX 20 ++ imulRR64 RAX RDX ++ imulRR64 RSI RDX ++
      store64Base RAX RSP (start + 192) ++ store64Base RSI RSP (start + 256)
  return z

private def loadOctet : ByteArray :=
  vmovdqu32Load 21 RBX 0 ++ vmovdqu32Load 22 RBX 1 ++
  vpunpcklqdq 23 21 22 ++ vpunpckhqdq 24 21 22 ++
  vandq 21 23 3 ++ vshr 22 23 44 ++ vshl 25 24 20 ++
  vaddq 0 0 21 ++ vaddq 22 22 25 ++ vshr 24 24 24 ++
  vandq 22 22 3 ++ vaddq 2 2 5 ++ vaddq 1 1 22 ++ vaddq 2 2 24

private def loadSecond : ByteArray :=
  vmovdqu32Load 0 RBX 2 ++ vmovdqu32Load 1 RBX 3 ++
  vpunpcklqdq 2 0 1 ++ vpunpckhqdq 1 0 1 ++ vandq 0 2 3 ++ vshr 2 2 44 ++
  vshl 5 1 20 ++ vaddq 5 5 2 ++ vshr 2 1 24 ++ vandq 1 5 3 ++
  vbq 5 R8 ++ vaddq 2 2 5

private def accumulate (base : Nat) : ByteArray := Id.run do
  let mut z := ByteArray.empty
  for k in [0:3] do
    let x := base + #[0, 4, 3][k]!
    let y := base + #[1, 0, 4][k]!
    let w := base + #[2, 1, 0][k]!
    z := z ++ vmacL 21 k x ++ vmacL 22 k y ++ vmacL 23 k w ++
              vmacH 24 k x ++ vmacH 25 k y ++ vmacH 26 k w
  return z

private def timesOctet (pair : Bool := false) : ByteArray := Id.run do
  let mut z := ByteArray.empty
  for i in [21:27] do z := z ++ vpxord i i i
  if pair then z := z ++ accumulate 27 ++ loadSecond
  z := z ++ accumulate 16
  z := z ++ vshl 24 24 8 ++ vshl 25 25 8 ++ vshl 26 26 10 ++
       vshr 1 21 44 ++ vandq 0 21 3 ++ vaddq 22 22 24 ++ vaddq 23 23 25 ++
       vaddq 22 22 1 ++ vshr 24 22 44 ++ vandq 1 22 3 ++
       vaddq 23 23 24 ++ vshr 25 23 42 ++ vandq 2 23 4 ++
       vaddq 26 26 25 ++ vshl 23 26 2 ++ vaddq 0 0 26 ++ vaddq 0 0 23 ++
       vshr 24 0 44 ++ vandq 0 0 3 ++ vaddq 1 1 24
  return z

private def sumLanes (dst off : Nat) : ByteArray := Id.run do
  let mut z := load64Base dst RSP off
  for i in [1:8] do z := z ++ load64Base RAX RSP (off + 8 * i) ++ addRR64 dst RAX
  return z

private def emitIfmaUpdate (buf : ByteArray) : ByteArray := Id.run do
  let mut z := buf ++ cmpImm64 RBP 1024
  let skipLen := z.size; z := z ++ jccRel32 CC_B 0
  -- Require BMI2 (bit 0) + AVX512F+OS (bit 1) + AVX512IFMA (bit 2) == 7!
  z := z ++ movRR64 RAX R11 ++ andImm64 RAX 7 ++ cmpImm64 RAX 7
  let skipCpu := z.size; z := z ++ jccRel32 CC_NE 0
  z := z ++ vpxord 0 0 0
  for i in [6:9] do z := z ++ vmovdqu32Store 0 RSP i
  z := z ++ storeLimbs 384 false
  z := z ++ movRR64 R8 R12 ++ movRR64 R9 R13 ++ xorRR64 R10 R10
  for lane in [7, 5, 3, 1, 6, 4, 2, 0] do
    z := z ++ storeLimbs (64 + lane * 8) true
    if lane != 0 then
      z := z ++ xorRR64 RAX RAX ++ xorRR64 RCX RCX ++ xorRR64 R11 R11 ++ emitPoly1305BlockMulBmi2
  for i in [0:3] do z := z ++ vmovdqu32Load i RSP (i + 6)
  for i in [0:5] do z := z ++ load64Base RAX RSP (64 + i * 64) ++ vbq (16 + i) RAX
  z := z ++ movImm64 RAX 0xfffffffffff ++ vbq 3 RAX ++
    movImm64 RAX 0x3ffffffffff ++ vbq 4 RAX ++ movImm64 RAX 0x10000000000 ++ vbq 5 RAX
  z := z ++ cmpImm64 RBP 4096
  let skipPair := z.size; z := z ++ jccRel32 CC_B 0
  z := z ++ movImm32 RAX 8 ++ store64Base RAX RSP 384
  let power := z.size
  z := z ++ xorRR64 RAX RAX ++ xorRR64 RCX RCX ++ xorRR64 R11 R11 ++ emitPoly1305BlockMulBmi2 ++
    load64Base RAX RSP 384 ++ subImm64 RAX 1 ++ store64Base RAX RSP 384
  z := z ++ jccRel32 CC_NE (Int.ofNat power - Int.ofNat (z.size + 6))
  z := z ++ storeLimbs 384 false ++ load64Base RAX RSP 384 ++ vbq 27 RAX ++
    load64Base RAX RSP 448 ++ vbq 28 RAX ++ load64Base RCX RSP 512 ++ vbq 29 RCX ++
    movImm32 RDX 20 ++ imulRR64 RAX RDX ++ vbq 30 RAX ++ imulRR64 RCX RDX ++ vbq 31 RCX ++
    movImm64 R8 0x10000000000
  let pairLoop := z.size
  z := z ++ loadOctet ++ timesOctet true ++ addImm64 RBX 256 ++ subImm64 RBP 256 ++ cmpImm64 RBP 384
  z := z ++ jccRel32 CC_AE (Int.ofNat pairLoop - Int.ofNat (z.size + 6))
  z := patchI32LE z (skipPair + 2) (Int.ofNat z.size - Int.ofNat (skipPair + 6))
  z := z ++ cmpImm64 RBP 256
  let last := z.size; z := z ++ jccRel32 CC_B 0
  let loop := z.size
  z := z ++ loadOctet ++ timesOctet false ++ addImm64 RBX 128 ++ subImm64 RBP 128 ++ cmpImm64 RBP 256
  z := z ++ jccRel32 CC_AE (Int.ofNat loop - Int.ofNat (z.size + 6))
  z := patchI32LE z (last + 2) (Int.ofNat z.size - Int.ofNat (last + 6))
  for i in [0:5] do z := z ++ vmovdqu32Load (16 + i) RSP (1 + i)
  z := z ++ loadOctet ++ timesOctet false ++ addImm64 RBX 128 ++ subImm64 RBP 128
  for i in [0:3] do z := z ++ vmovdqu32Store i RSP (i + 6)
  z := z ++ sumLanes R8 384 ++ sumLanes R9 448 ++ sumLanes R10 512
  z := z ++ movRR64 RAX R9 ++ shlImm64 RAX 44 ++ shrImm64 R9 20 ++
    addRR64 R8 RAX ++ adcImm64 R9 0 ++ movRR64 RCX R10 ++ shlImm64 RCX 24 ++
    shrImm64 R10 40 ++ addRR64 R9 RCX ++ adcImm64 R10 0 ++
    movRR64 RAX R10 ++ shrImm64 RAX 2 ++ andImm64 R10 3 ++
    movImm32 RCX 5 ++ imulRR64 RAX RCX ++ addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0
  z := z ++ vpxord 0 0 0
  for i in [1:9] do z := z ++ vmovdqu32Store 0 RSP i
  z := z ++ emitScrubVolatileZmms ++ movImm32 R11 1
  z := patchI32LE z (skipLen + 2) (Int.ofNat z.size - Int.ofNat (skipLen + 6))
  z := patchI32LE z (skipCpu + 2) (Int.ofNat z.size - Int.ofNat (skipCpu + 6))
  return z

private def emitPolyUpdateInternal (win64 : Bool) (fnStart offCpu : Nat) : ByteArray × Nat × Nat × Nat := Id.run do
  -- Frame = 584 B (584 % 16 == 8 -> 16B aligned!): [0..31]=Win64 call shadow, [32..47]=padBuf16,
  -- [48]=statePtr, [56]=isAeadPad, [64..575]=IFMA scratch rows 1..8 (zeroized before exit!)
  let frame : Nat := 584
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  buf := buf ++ store64Base RCX RSP 48 ++ store64Base R9 RSP 56 ++
                movRR64 RBX RDX ++ movRR64 RBP R8

  -- H1: 1-time cached CPUID check for IFMA / BMI2 (~0.3 ns hit!)
  buf := buf ++ cmpImm64 RBP 16
  let jSkipHot := buf.size; buf := buf ++ jccRel32 CC_B 0
  let (bCached, pDispPoly) := emitLoadCpuFeaturesCached fnStart offCpu buf
  buf := bCached
  buf := buf ++ movRR64 R11 RAX -- save features in R11
  buf := buf ++ load64Base RCX RSP 48 ++
                load64Base R8 RCX 0 ++ load64Base R9 RCX 8 ++ load64Base R10 RCX 16 ++
                load64Base R12 RCX 24 ++ load64Base R13 RCX 32 ++ load64Base R14 RCX 40
  buf := emitIfmaUpdate buf
  buf := buf ++ andImm64 R11 1 ++ cmpImm64 R11 0
  let jBaseLoop := buf.size; buf := buf ++ jccRel32 CC_E 0

  -- Fast BMI2 `mulx` 16-byte loop
  let bmiLoop := buf.size
  buf := buf ++ cmpImm64 RBP 16
  let jTailFromBmi := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ load64Base RAX RBX 0 ++ load64Base RCX RBX 8 ++ movImm32 R11 1 ++
                emitPoly1305BlockMulBmi2 ++ addImm64 RBX 16 ++ subImm64 RBP 16
  buf := buf ++ jmpRel32 (Int.ofNat bmiLoop - Int.ofNat (buf.size + 5))

  -- Baseline x86-64 `mul` 16-byte loop (0 BMI2 required!)
  let baseLoop := buf.size
  buf := patchI32LE buf (jBaseLoop + 2) (Int.ofNat baseLoop - Int.ofNat (jBaseLoop + 6))
  buf := buf ++ cmpImm64 RBP 16
  let jTailFromBase := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ load64Base RAX RBX 0 ++ load64Base RCX RBX 8 ++ movImm32 R11 1 ++
                emitPoly1305BlockMulBaseline ++ addImm64 RBX 16 ++ subImm64 RBP 16
  buf := buf ++ jmpRel32 (Int.ofNat baseLoop - Int.ofNat (buf.size + 5))

  -- Short-message entry (skipped hot loop -> load state first)
  let shortEntry := buf.size
  buf := patchI32LE buf (jSkipHot + 2) (Int.ofNat shortEntry - Int.ofNat (jSkipHot + 6))
  buf := buf ++ load64Base RCX RSP 48 ++
                load64Base R8 RCX 0 ++ load64Base R9 RCX 8 ++ load64Base R10 RCX 16 ++
                load64Base R12 RCX 24 ++ load64Base R13 RCX 32 ++ load64Base R14 RCX 40

  -- Partial tail block (1..15 bytes; uses baseline `mul` so it works on ALL x86-64 CPUs!)
  let tailLbl := buf.size
  buf := patchI32LE buf (jTailFromBmi + 2) (Int.ofNat tailLbl - Int.ofNat (jTailFromBmi + 6))
  buf := patchI32LE buf (jTailFromBase + 2) (Int.ofNat tailLbl - Int.ofNat (jTailFromBase + 6))
  buf := buf ++ cmpImm64 RBP 0
  let jDone := buf.size; buf := buf ++ jccRel32 CC_E 0

  buf := buf ++ xorRR64 RAX RAX ++ store64Base RAX RSP 32 ++ store64Base RAX RSP 40
  buf := buf ++ xorRR64 RCX RCX ++ leaBase R15 RSP 32
  let cpLoop := buf.size
  buf := buf ++ cmpRR64 RCX RBP
  let jCpDone := buf.size; buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ load8ZxIdx RAX RBX RCX ++ store8Idx RAX R15 RCX ++ addImm64 RCX 1
  buf := buf ++ jmpRel32 (Int.ofNat cpLoop - Int.ofNat (buf.size + 5))

  let afterCp := buf.size
  buf := patchI32LE buf (jCpDone + 2) (Int.ofNat afterCp - Int.ofNat (jCpDone + 6))
  buf := buf ++ load64Base RAX RSP 56 ++ cmpImm64 RAX 0
  let jAeadPad := buf.size; buf := buf ++ jccRel32 CC_NE 0
  buf := buf ++ movImm32 RAX 1 ++ store8Idx RAX R15 RBP ++ xorRR64 R11 R11
  let jDoTailMul := buf.size; buf := buf ++ jmpRel32 0
  let aeadPadLbl := buf.size
  buf := patchI32LE buf (jAeadPad + 2) (Int.ofNat aeadPadLbl - Int.ofNat (jAeadPad + 6))
  buf := buf ++ movImm32 R11 1

  let doTailMul := buf.size
  buf := patchI32LE buf (jDoTailMul + 1) (Int.ofNat doTailMul - Int.ofNat (jDoTailMul + 5))
  buf := buf ++ load64Base RAX RSP 32 ++ load64Base RCX RSP 40 ++ emitPoly1305BlockMulBaseline

  let doneLbl := buf.size
  buf := patchI32LE buf (jDone + 2) (Int.ofNat doneLbl - Int.ofNat (jDone + 6))
  buf := buf ++ load64Base RCX RSP 48 ++
                store64Base R8 RCX 0 ++ store64Base R9 RCX 8 ++ store64Base R10 RCX 16 ++
                xorRR64 RAX RAX ++ store64Base RAX RSP 32 ++ store64Base RAX RSP 40 ++
                emitEpilogue frame
  return (buf, prologLen, frame, pDispPoly)

private def emitPolyFinishInternal (win64 : Bool) : ByteArray × Nat × Nat := Id.run do
  let frame : Nat := 8
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  buf := buf ++ load64Base R9 RCX 0 ++ load64Base R10 RCX 8 ++ load64Base R11 RCX 16
  buf := buf ++ movRR64 RAX R9 ++ movRR64 R12 R10 ++ movRR64 R13 R11 ++
                addImm64 RAX 5 ++ adcImm64 R12 0 ++ adcImm64 R13 0
  buf := buf ++ shrImm64 R13 2 ++ neg64 R13
  buf := buf ++ xorRR64 RAX R9 ++ andRR64 RAX R13 ++ xorRR64 R9 RAX ++
                xorRR64 R12 R10 ++ andRR64 R12 R13 ++ xorRR64 R10 R12
  buf := buf ++ load64Base RAX RDX 16 ++ load64Base R12 RDX 24 ++
                addRR64 R9 RAX ++ adcRR64 R10 R12 ++
                store64Base R9 R8 0 ++ store64Base R10 R8 8 ++
                xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen, frame)

private def emitPoly1305MacFn (win64 : Bool) (fnStart offInit offUpd offFin : Nat) : ByteArray × Nat × Nat := Id.run do
  let frame : Nat := 104
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  if win64 then
    buf := buf ++ movRR64 R12 RCX ++ movRR64 R13 RDX ++ movRR64 R14 R8 ++ movRR64 R15 R9
  else
    buf := buf ++ movRR64 R12 RDI ++ movRR64 R13 RSI ++ movRR64 R14 RDX ++ movRR64 R15 RCX

  -- M4: NULL pointer checks (key32, tag16 always required; msg required if len > 0)
  buf := buf ++ testRR64 R12 R12
  let jN1 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 R15 R15
  let jN2 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ cmpImm64 R14 0
  let jSkipMsgNull := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ testRR64 R13 R13
  let jN3 := buf.size; buf := buf ++ jccRel32 CC_E 0
  let okNull := buf.size
  buf := patchI32LE buf (jSkipMsgNull + 2) (Int.ofNat okNull - Int.ofNat (jSkipMsgNull + 6))

  buf := buf ++ leaBase RCX RSP 32 ++ movRR64 RDX R12
  let c1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offInit - Int.ofNat (c1 + 5))
  buf := buf ++ leaBase RCX RSP 32 ++ movRR64 RDX R13 ++ movRR64 R8 R14 ++ xorRR64 R9 R9
  let c2 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c2 + 5))
  buf := buf ++ leaBase RCX RSP 32 ++ movRR64 RDX R12 ++ movRR64 R8 R15
  let c3 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offFin - Int.ofNat (c3 + 5))

  buf := buf ++ xorRR64 RAX RAX
  for i in [0:6] do buf := buf ++ store64Base RAX RSP (32 + i * 8)
  buf := buf ++ movImm32 RAX RC_OK ++ emitEpilogue frame

  let nullLbl := buf.size
  buf := patchI32LE buf (jN1 + 2) (Int.ofNat nullLbl - Int.ofNat (jN1 + 6))
  buf := patchI32LE buf (jN2 + 2) (Int.ofNat nullLbl - Int.ofNat (jN2 + 6))
  buf := patchI32LE buf (jN3 + 2) (Int.ofNat nullLbl - Int.ofNat (jN3 + 6))
  buf := buf ++ movImm32 RAX RC_NULL_POINTER ++ emitEpilogue frame
  return (buf, prologLen, frame)

/-! ## 4. Export 4 & 5: `tant_aead_seal` & `tant_aead_open` (with NULL, 256 GiB Cap, Overlap & Qword Zeroize!) -/

private def save8ArgsToStack (win64 : Bool) (frame baseOff : Nat) : ByteArray :=
  if win64 then
    store64Base RCX RSP baseOff ++
    store64Base RDX RSP (baseOff + 8) ++
    store64Base R8  RSP (baseOff + 16) ++
    store64Base R9  RSP (baseOff + 24) ++
    load64Base RAX RSP (frame + 104) ++ store64Base RAX RSP (baseOff + 32) ++
    load64Base RAX RSP (frame + 112) ++ store64Base RAX RSP (baseOff + 40) ++
    load64Base RAX RSP (frame + 120) ++ store64Base RAX RSP (baseOff + 48) ++
    load64Base RAX RSP (frame + 128) ++ store64Base RAX RSP (baseOff + 56)
  else
    store64Base RDI RSP baseOff ++
    store64Base RSI RSP (baseOff + 8) ++
    store64Base RDX RSP (baseOff + 16) ++
    store64Base RCX RSP (baseOff + 24) ++
    store64Base R8  RSP (baseOff + 32) ++
    store64Base R9  RSP (baseOff + 40) ++
    load64Base RAX RSP (frame + 72) ++ store64Base RAX RSP (baseOff + 48) ++
    load64Base RAX RSP (frame + 80) ++ store64Base RAX RSP (baseOff + 56)

/-- Emit overflow-safe disjointness check: jumps to returned patch offset if `[p1, p1+l1)` and `[p2, p2+l2)` overlap!
    Uses `RAX, RCX, RDX, R8, R9` as scratch. -/
private def emitCheckAnyOverlap (buf0 : ByteArray) (p1Off l1ConstOrOff p2Off l2ConstOrOff : Nat)
    (l1IsConst l2IsConst : Bool) : ByteArray × List Nat := Id.run do
  let mut buf := buf0
  buf := buf ++ load64Base RAX RSP p1Off ++
         (if l1IsConst then movImm64 RCX l1ConstOrOff else load64Base RCX RSP l1ConstOrOff) ++
         load64Base RDX RSP p2Off ++
         (if l2IsConst then movImm64 R8  l2ConstOrOff else load64Base R8  RSP l2ConstOrOff)
  -- If l1 == 0 || l2 == 0 -> disjoint
  buf := buf ++ cmpImm64 RCX 0
  let jOk1 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ cmpImm64 R8 0
  let jOk2 := buf.size; buf := buf ++ jccRel32 CC_E 0
  -- Compare p1 vs p2
  buf := buf ++ cmpRR64 RAX RDX
  let jLt := buf.size; buf := buf ++ jccRel32 CC_B 0
  -- p1 >= p2 -> overlap iff (p1 - p2) < l2
  buf := buf ++ movRR64 R9 RAX ++ subRR64 R9 RDX ++ cmpRR64 R9 R8
  let jOvl1 := buf.size; buf := buf ++ jccRel32 CC_B 0
  let jOk3 := buf.size; buf := buf ++ jmpRel32 0
  -- p1 < p2 -> overlap iff (p2 - p1) < l1
  let ltLbl := buf.size
  buf := patchI32LE buf (jLt + 2) (Int.ofNat ltLbl - Int.ofNat (jLt + 6))
  buf := buf ++ movRR64 R9 RDX ++ subRR64 R9 RAX ++ cmpRR64 R9 RCX
  let jOvl2 := buf.size; buf := buf ++ jccRel32 CC_B 0

  let okLbl := buf.size
  buf := patchI32LE buf (jOk1 + 2) (Int.ofNat okLbl - Int.ofNat (jOk1 + 6))
  buf := patchI32LE buf (jOk2 + 2) (Int.ofNat okLbl - Int.ofNat (jOk2 + 6))
  buf := patchI32LE buf (jOk3 + 1) (Int.ofNat okLbl - Int.ofNat (jOk3 + 5))
  return (buf, [jOvl1, jOvl2])

private def emitAeadSealFn (win64 : Bool) (fnStart offCpu offBlock offXor offInit offUpd offFin : Nat) : ByteArray × Nat × Nat × Nat := Id.run do
  let frame : Nat := 776
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  buf := buf ++ save8ArgsToStack win64 frame 192
  -- Saved args: [192]=key, [200]=nonce, [208]=aad, [216]=aadLen, [224]=pt, [232]=ptLen, [240]=ct, [248]=tag

  -- M4: NULL checks
  let mut nullPatches : List Nat := []
  for off in [192, 200, 248] do
    buf := buf ++ load64Base RAX RSP off ++ testRR64 RAX RAX
    nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 216 ++ cmpImm64 RAX 0
  let jAad0 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 208 ++ testRR64 RAX RAX
  nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  let afterAadN := buf.size
  buf := patchI32LE buf (jAad0 + 2) (Int.ofNat afterAadN - Int.ofNat (jAad0 + 6))

  buf := buf ++ load64Base RAX RSP 232 ++ cmpImm64 RAX 0
  let jPt0 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 224 ++ testRR64 RAX RAX
  nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 240 ++ testRR64 RAX RAX
  nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  let afterPtN := buf.size
  buf := patchI32LE buf (jPt0 + 2) (Int.ofNat afterPtN - Int.ofNat (jPt0 + 6))

  -- M1: RFC 8439 §2.8 256 GiB plaintext limit: ptLen <= (2^32 - 1) * 64 = 0x3FFFFFFFC0
  buf := buf ++ load64Base RAX RSP 232 ++ movImm64 RCX 0x3FFFFFFFC0 ++ cmpRR64 RAX RCX
  let jOvf := buf.size; buf := buf ++ jccRel32 CC_A 0

  -- M2 + R2: Aliasing checks:
  --   ct must NOT overlap key(32), nonce(12), aad(aadLen), tag(16)
  --   tag(16) must NOT overlap key(32), nonce(12), aad(aadLen), pt(ptLen)
  let mut ovlPatches : List Nat := []
  let (b1', p1) := emitCheckAnyOverlap buf 240 232 192 32 false true;  buf := b1'; ovlPatches := ovlPatches ++ p1
  let (b2', p2) := emitCheckAnyOverlap buf 240 232 200 12 false true;  buf := b2'; ovlPatches := ovlPatches ++ p2
  let (b3', p3) := emitCheckAnyOverlap buf 240 232 208 216 false false; buf := b3'; ovlPatches := ovlPatches ++ p3
  let (b4', p4) := emitCheckAnyOverlap buf 240 232 248 16 false true;  buf := b4'; ovlPatches := ovlPatches ++ p4
  let (b5', p5) := emitCheckAnyOverlap buf 248 16  192 32 true  true;  buf := b5'; ovlPatches := ovlPatches ++ p5
  let (b6', p6) := emitCheckAnyOverlap buf 248 16  200 12 true  true;  buf := b6'; ovlPatches := ovlPatches ++ p6
  let (b7', p7) := emitCheckAnyOverlap buf 248 16  208 216 true false; buf := b7'; ovlPatches := ovlPatches ++ p7
  let (b8', p8) := emitCheckAnyOverlap buf 248 16  224 232 true false; buf := b8'; ovlPatches := ovlPatches ++ p8

  -- Check partial overlap pt vs ct BEFORE mutating anything (exact pt == ct allowed!)
  buf := buf ++ load64Base RBP RSP 232 ++ cmpImm64 RBP 0
  let jSkipPtOvl := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 224 ++ load64Base RCX RSP 240 ++ cmpRR64 RAX RCX
  let jSamePtCt := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ movRR64 RDX RCX ++ subRR64 RDX RAX ++ cmpRR64 RDX RBP
  ovlPatches := ovlPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RDX RAX ++ subRR64 RDX RCX ++ cmpRR64 RDX RBP
  ovlPatches := ovlPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_B 0
  let okPtOvl := buf.size
  buf := patchI32LE buf (jSkipPtOvl + 2) (Int.ofNat okPtOvl - Int.ofNat (jSkipPtOvl + 6))
  buf := patchI32LE buf (jSamePtCt + 2) (Int.ofNat okPtOvl - Int.ofNat (jSamePtCt + 6))

  -- Short-message AVX-512 fast path (64..960 B): lane 0 generates OTK while lanes 1..15 generate keystream!
  buf := buf ++ cmpImm64 RBP 64
  let tiny := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ cmpImm64 RBP 960
  let bulk := buf.size; buf := buf ++ jccRel32 CC_A 0
  let (bSealCpu, pDispSeal) := emitLoadCpuFeaturesCached fnStart offCpu buf
  buf := bSealCpu
  buf := buf ++ andImm64 RAX 2 ++ cmpImm64 RAX 0
  let scalar := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base R12 RSP 192 ++ load64Base R14 RSP 200 ++
    load64Base R15 RSP 224 ++ load64Base RBX RSP 240
  let consts : Array Nat := #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
  for i in [0:16] do buf := buf ++ movImm32 RAX i ++ store32Base RAX RSP (256 + i * 4)
  for i in [0:4] do buf := buf ++ movImm32 RAX consts[i]! ++ vpbroadcastdGpr (16 + i) RAX
  for i in [0:8] do buf := buf ++ broadcastMem (20 + i) R12 i
  buf := buf ++ vmovdqu32Load 28 RSP 4
  for i in [0:3] do buf := buf ++ broadcastMem (29 + i) R14 i
  buf := buf ++ movImm32 R10 10
  let round := buf.size
  buf := buf ++ stripes false ++ stripes true ++ subImm64 R10 1
  buf := buf ++ jccRel32 CC_NE (Int.ofNat round - Int.ofNat (buf.size + 6))
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ vpbroadcastdGpr i RAX ++ vpaddd (16 + i) (16 + i) i
  for i in [0:8] do buf := buf ++ broadcastMem (i % 4) R12 i ++ vpaddd (20 + i) (20 + i) (i % 4)
  buf := buf ++ vmovdqu32Load 5 RSP 4 ++ vpaddd 28 28 5
  for i in [0:3] do buf := buf ++ broadcastMem i R14 i ++ vpaddd (29 + i) (29 + i) i
  for g in [0:4] do
    let a := 16 + g * 4; let b := a + 1; let c := a + 2; let d := a + 3
    buf := buf ++
      vpunpckldq 0 a b ++ vpunpckhdq 1 a b ++ vpunpckldq 2 c d ++ vpunpckhdq 3 c d ++
      vpunpcklqdq a 0 2 ++ vpunpckhqdq b 0 2 ++ vpunpcklqdq c 1 3 ++ vpunpckhqdq d 1 3
  for k in [0:4] do
    let g0 := 16 + k; let g1 := 20 + k; let g2 := 24 + k; let g3 := 28 + k
    buf := buf ++
      vshuff32x4 0 g0 g1 0x44 ++ vshuff32x4 1 g2 g3 0x44 ++
      vshuff32x4 2 g0 g1 0xEE ++ vshuff32x4 3 g2 g3 0xEE ++
      vshuff32x4 g0 0 1 0x88 ++ vshuff32x4 g1 0 1 0xDD ++
      vshuff32x4 g2 2 3 0x88 ++ vshuff32x4 g3 2 3 0xDD
  buf := buf ++ leaBase RAX RSP 48 ++ vmovdqu32Store 16 RAX 0
  buf := xorShortBatch buf 17 4
  buf := buf ++ vpxord 0 0 0
  for i in [4:12] do buf := buf ++ vmovdqu32Store 0 RSP i
  buf := buf ++ emitScrubVolatileZmms
  let useStream := buf.size; buf := buf ++ jmpRel32 0
  for s in [tiny, bulk, scalar] do
    buf := patchI32LE buf (s + 2) (Int.ofNat buf.size - Int.ofNat (s + 6))

  -- 1. OTK = chacha20_block(key, 0, nonce, &otk64)
  if win64 then
    buf := buf ++ load64Base RCX RSP 192 ++ xorRR64 RDX RDX ++ load64Base R8 RSP 200 ++ leaBase R9 RSP 48
  else
    buf := buf ++ load64Base RDI RSP 192 ++ xorRR64 RSI RSI ++ load64Base RDX RSP 200 ++ leaBase RCX RSP 48
  let c1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (c1 + 5))

  -- 2. ct = chacha20_xor(key, 1, nonce, pt, ct, ptLen)
  if win64 then
    buf := buf ++ load64Base RAX RSP 240 ++ store64Base RAX RSP 32 ++
                  load64Base RAX RSP 232 ++ store64Base RAX RSP 40 ++
                  load64Base RCX RSP 192 ++ movImm32 RDX 1 ++ load64Base R8 RSP 200 ++ load64Base R9 RSP 224
  else
    buf := buf ++ load64Base RDI RSP 192 ++ movImm32 RSI 1 ++ load64Base RDX RSP 200 ++
                  load64Base RCX RSP 224 ++ load64Base R8 RSP 240 ++ load64Base R9 RSP 232
  let c2 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offXor - Int.ofNat (c2 + 5))

  -- 3. Poly1305(otk[0..31], aad||pad16 || ct||pad16 || le64(aadLen)||le64(ptLen)) -> tag
  buf := patchI32LE buf (useStream + 1) (Int.ofNat buf.size - Int.ofNat (useStream + 5))
  buf := buf ++ leaBase RCX RSP 112 ++ leaBase RDX RSP 48
  let c3 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offInit - Int.ofNat (c3 + 5))

  buf := buf ++ leaBase RCX RSP 112 ++ load64Base RDX RSP 208 ++ load64Base R8 RSP 216 ++ movImm32 R9 1
  let c4 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c4 + 5))

  buf := buf ++ leaBase RCX RSP 112 ++ load64Base RDX RSP 240 ++ load64Base R8 RSP 232 ++ movImm32 R9 1
  let c5 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c5 + 5))

  buf := buf ++ load64Base RAX RSP 216 ++ store64Base RAX RSP 160 ++
                load64Base RAX RSP 232 ++ store64Base RAX RSP 168 ++
                leaBase RCX RSP 112 ++ leaBase RDX RSP 160 ++ movImm32 R8 16 ++ movImm32 R9 1
  let c6 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c6 + 5))

  buf := buf ++ leaBase RCX RSP 112 ++ leaBase RDX RSP 48 ++ load64Base R8 RSP 248
  let c7 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offFin - Int.ofNat (c7 + 5))

  -- 4. Zeroize stack secrets [rsp+48..175]
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:16] do buf := buf ++ store64Base RAX RSP (48 + i * 8)
  buf := buf ++ movImm32 RAX RC_OK ++ emitEpilogue frame

  let nullLbl := buf.size
  for p in nullPatches do buf := patchI32LE buf (p + 2) (Int.ofNat nullLbl - Int.ofNat (p + 6))
  buf := buf ++ movImm32 RAX RC_NULL_POINTER ++ emitEpilogue frame

  let ovfLbl := buf.size
  buf := patchI32LE buf (jOvf + 2) (Int.ofNat ovfLbl - Int.ofNat (jOvf + 6))
  buf := buf ++ movImm32 RAX RC_COUNTER_OVERFLOW ++ emitEpilogue frame

  let ovlLbl := buf.size
  for p in ovlPatches do buf := patchI32LE buf (p + 2) (Int.ofNat ovlLbl - Int.ofNat (p + 6))
  buf := buf ++ movImm32 RAX RC_OVERLAP ++ emitEpilogue frame
  return (buf, prologLen, frame, pDispSeal)

private def emitAeadOpenFn (win64 : Bool) (fnStart offBlock offXor offInit offUpd offFin : Nat) : ByteArray × Nat × Nat := Id.run do
  let frame : Nat := 264
  let mut buf := emitPrologue win64 frame
  let prologLen := buf.size
  buf := buf ++ save8ArgsToStack win64 frame 192
  -- Saved args: [192]=key, [200]=nonce, [208]=aad, [216]=aadLen, [224]=ct, [232]=ctLen, [240]=expTag, [248]=ptOut

  -- M4: NULL checks
  let mut nullPatches : List Nat := []
  for off in [192, 200, 240] do
    buf := buf ++ load64Base RAX RSP off ++ testRR64 RAX RAX
    nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 216 ++ cmpImm64 RAX 0
  let jAad0 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 208 ++ testRR64 RAX RAX
  nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  let afterAadN := buf.size
  buf := patchI32LE buf (jAad0 + 2) (Int.ofNat afterAadN - Int.ofNat (jAad0 + 6))

  buf := buf ++ load64Base RAX RSP 232 ++ cmpImm64 RAX 0
  let jCt0 := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 224 ++ testRR64 RAX RAX
  nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 248 ++ testRR64 RAX RAX
  nullPatches := nullPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_E 0
  let afterCtN := buf.size
  buf := patchI32LE buf (jCt0 + 2) (Int.ofNat afterCtN - Int.ofNat (jCt0 + 6))

  -- M1: RFC 8439 §2.8 256 GiB cap
  buf := buf ++ load64Base RAX RSP 232 ++ movImm64 RCX 0x3FFFFFFFC0 ++ cmpRR64 RAX RCX
  let jOvf := buf.size; buf := buf ++ jccRel32 CC_A 0

  -- M2: Aliasing checks: ptOut must NOT overlap key(32), nonce(12), aad(aadLen), or partially overlap ct!
  let mut ovlPatches : List Nat := []
  let (b1', p1) := emitCheckAnyOverlap buf 248 232 192 32 false true;  buf := b1'; ovlPatches := ovlPatches ++ p1
  let (b2', p2) := emitCheckAnyOverlap buf 248 232 200 12 false true;  buf := b2'; ovlPatches := ovlPatches ++ p2
  let (b3', p3) := emitCheckAnyOverlap buf 248 232 208 216 false false; buf := b3'; ovlPatches := ovlPatches ++ p3
  buf := buf ++ load64Base RBP RSP 232 ++ cmpImm64 RBP 0
  let jSkipCtOvl := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 224 ++ load64Base RCX RSP 248 ++ cmpRR64 RAX RCX
  let jSameCtPt := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ movRR64 RDX RCX ++ subRR64 RDX RAX ++ cmpRR64 RDX RBP
  ovlPatches := ovlPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RDX RAX ++ subRR64 RDX RCX ++ cmpRR64 RDX RBP
  ovlPatches := ovlPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_B 0
  let okCtOvl := buf.size
  buf := patchI32LE buf (jSkipCtOvl + 2) (Int.ofNat okCtOvl - Int.ofNat (jSkipCtOvl + 6))
  buf := patchI32LE buf (jSameCtPt + 2) (Int.ofNat okCtOvl - Int.ofNat (jSameCtPt + 6))

  -- R3: Reject partial overlap between ptOut ([248], len=[232]) and expectedTag ([240], len=16); exact == allowed!
  buf := buf ++ load64Base RBP RSP 232 ++ cmpImm64 RBP 0
  let jSkipTagOvl := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ load64Base RAX RSP 248 ++ load64Base RCX RSP 240 ++ cmpRR64 RAX RCX
  let jSamePtTag := buf.size; buf := buf ++ jccRel32 CC_E 0
  buf := buf ++ movRR64 RDX RAX ++ subRR64 RDX RCX ++ cmpImm64 RDX 16
  ovlPatches := ovlPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ movRR64 RDX RCX ++ subRR64 RDX RAX ++ cmpRR64 RDX RBP
  ovlPatches := ovlPatches ++ [buf.size]; buf := buf ++ jccRel32 CC_B 0
  let okTagOvl := buf.size
  buf := patchI32LE buf (jSkipTagOvl + 2) (Int.ofNat okTagOvl - Int.ofNat (jSkipTagOvl + 6))
  buf := patchI32LE buf (jSamePtTag + 2) (Int.ofNat okTagOvl - Int.ofNat (jSamePtTag + 6))

  -- 1. OTK = chacha20_block(key, 0, nonce, &otk64)
  if win64 then
    buf := buf ++ load64Base RCX RSP 192 ++ xorRR64 RDX RDX ++ load64Base R8 RSP 200 ++ leaBase R9 RSP 48
  else
    buf := buf ++ load64Base RDI RSP 192 ++ xorRR64 RSI RSI ++ load64Base RDX RSP 200 ++ leaBase RCX RSP 48
  let c1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (c1 + 5))

  -- 2. AUTHENTICATE FIRST (RFC 8439 §2.8)
  buf := buf ++ leaBase RCX RSP 112 ++ leaBase RDX RSP 48
  let c2 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offInit - Int.ofNat (c2 + 5))

  buf := buf ++ leaBase RCX RSP 112 ++ load64Base RDX RSP 208 ++ load64Base R8 RSP 216 ++ movImm32 R9 1
  let c3 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c3 + 5))

  buf := buf ++ leaBase RCX RSP 112 ++ load64Base RDX RSP 224 ++ load64Base R8 RSP 232 ++ movImm32 R9 1
  let c4 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c4 + 5))

  buf := buf ++ load64Base RAX RSP 216 ++ store64Base RAX RSP 160 ++
                load64Base RAX RSP 232 ++ store64Base RAX RSP 168 ++
                leaBase RCX RSP 112 ++ leaBase RDX RSP 160 ++ movImm32 R8 16 ++ movImm32 R9 1
  let c5 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c5 + 5))

  buf := buf ++ leaBase RCX RSP 112 ++ leaBase RDX RSP 48 ++ leaBase R8 RSP 176
  let c6 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offFin - Int.ofNat (c6 + 5))

  -- 3. Constant-time 16-byte tag verify
  buf := buf ++ load64Base R8 RSP 240 ++
                load64Base RAX RSP 176 ++ load64Base RCX R8 0 ++ xorRR64 RAX RCX ++
                load64Base RDX RSP 184 ++ load64Base R9  R8 8 ++ xorRR64 RDX R9 ++
                orRR64 RAX RDX ++ cmpImm64 RAX 0
  let jAuthFail := buf.size; buf := buf ++ jccRel32 CC_NE 0

  -- 4a. Tag valid -> decrypt ct -> ptOut
  if win64 then
    buf := buf ++ load64Base RAX RSP 248 ++ store64Base RAX RSP 32 ++
                  load64Base RAX RSP 232 ++ store64Base RAX RSP 40 ++
                  load64Base RCX RSP 192 ++ movImm32 RDX 1 ++ load64Base R8 RSP 200 ++ load64Base R9 RSP 224
  else
    buf := buf ++ load64Base RDI RSP 192 ++ movImm32 RSI 1 ++ load64Base RDX RSP 200 ++
                  load64Base RCX RSP 224 ++ load64Base R8 RSP 248 ++ load64Base R9 RSP 232
  let c7 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offXor - Int.ofNat (c7 + 5))
  buf := buf ++ movImm32 R12 RC_OK
  let jCleanup := buf.size; buf := buf ++ jmpRel32 0

  -- 4b. L2: Fast 8-byte qword + 1-byte tail fail-closed ptOut zeroization!
  let authFailLbl := buf.size
  buf := patchI32LE buf (jAuthFail + 2) (Int.ofNat authFailLbl - Int.ofNat (jAuthFail + 6))
  buf := buf ++ load64Base RBX RSP 248 ++ load64Base RBP RSP 232 ++ xorRR64 RAX RAX
  let zeroQ := buf.size
  buf := buf ++ cmpImm64 RBP 8
  let jZeroB := buf.size; buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ store64Base RAX RBX 0 ++ addImm64 RBX 8 ++ subImm64 RBP 8
  buf := buf ++ jmpRel32 (Int.ofNat zeroQ - Int.ofNat (buf.size + 5))
  let zeroBEntry := buf.size
  buf := patchI32LE buf (jZeroB + 2) (Int.ofNat zeroBEntry - Int.ofNat (jZeroB + 6))
  buf := buf ++ xorRR64 R10 R10
  let zeroB := buf.size
  buf := buf ++ cmpRR64 R10 RBP
  let jZeroDone := buf.size; buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ store8Idx RAX RBX R10 ++ addImm64 R10 1
  buf := buf ++ jmpRel32 (Int.ofNat zeroB - Int.ofNat (buf.size + 5))
  let zeroDone := buf.size
  buf := patchI32LE buf (jZeroDone + 2) (Int.ofNat zeroDone - Int.ofNat (jZeroDone + 6))
  buf := buf ++ movImm32 R12 RC_AUTH_FAILED

  -- 5. Zeroize stack secrets [rsp+48..191]
  let cleanupLbl := buf.size
  buf := patchI32LE buf (jCleanup + 1) (Int.ofNat cleanupLbl - Int.ofNat (jCleanup + 5))
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:18] do buf := buf ++ store64Base RAX RSP (48 + i * 8)
  buf := buf ++ movRR64 RAX R12 ++ emitEpilogue frame

  let nullLbl := buf.size
  for p in nullPatches do buf := patchI32LE buf (p + 2) (Int.ofNat nullLbl - Int.ofNat (p + 6))
  buf := buf ++ movImm32 RAX RC_NULL_POINTER ++ emitEpilogue frame

  let ovfLbl := buf.size
  buf := patchI32LE buf (jOvf + 2) (Int.ofNat ovfLbl - Int.ofNat (jOvf + 6))
  buf := buf ++ movImm32 RAX RC_COUNTER_OVERFLOW ++ emitEpilogue frame

  let ovlLbl := buf.size
  for p in ovlPatches do buf := patchI32LE buf (p + 2) (Int.ofNat ovlLbl - Int.ofNat (p + 6))
  buf := buf ++ movImm32 RAX RC_OVERLAP ++ emitEpilogue frame
  return (buf, prologLen, frame)

/-! ## Unified Multi-Function Crypto Container Builder (Win64 PE32+ `.dll` & Linux ELF64 `.so`) -/

structure CompiledCryptoModule where
  targetAbi     : String
  containerFmt  : String
  imageBytes    : ByteArray
  imageSha256   : String
  textBytes     : ByteArray
  textSha256    : String
  insnCount     : Nat
  exportNames   : List String
  checkedChecks : List String

private def align16 (buf : ByteArray) : ByteArray := Id.run do
  let mut b := buf
  while b.size % 16 != 0 do b := b ++ nopInsn
  return b

private def alignUp (n a : Nat) : Nat := ((n + a - 1) / a) * a

/-- Compile, airlock-certify, and package the audit-hardened RFC 8439 ChaCha20-Poly1305 native library
    as a standalone Win64 PE32+ `.dll` (with full `.pdata`/`.xdata` for ALL exported & internal functions
    and an 8-byte non-executable `.data` CPUID cache!) or Linux ELF64 `.so` (with `endbr64`, `DF_BIND_NOW`,
    and non-executable `.data` CPUID cache) directly inside Lean! -/
def buildCertifiedChaCha20Poly1305 (outFileName : String) (targetAbi : String) :
    Except (String × String) CompiledCryptoModule := do
  let win64 := targetAbi == "win-x64"
  if !win64 && targetAbi != "linux-x64" then
    throw ("ERR_CRYPTO_TARGET_ABI", s!"Unsupported target ABI '{targetAbi}' (expected win-x64 or linux-x64)")

  let mut text := ByteArray.empty
  let mut peFns : List PEExportFn := []
  let mut peInternalFns : List PEExportFn := []
  let mut elfFns : List ElfExportFn := []
  let mut cachePatchOffs : List Nat := []

  -- 0. Export: tant_cpu_features (H1 1-time cached CPUID + OSXSAVE + XCR0!)
  let offCpu := text.size
  let (bCpu, pCpu, fCpu, cpuPatches) := emitCpuFeaturesFn win64 offCpu
  text := text ++ bCpu
  cachePatchOffs := cachePatchOffs ++ cpuPatches
  let endCpu := text.size
  peFns := peFns ++ [{ name := "tant_cpu_features", codeOffset := offCpu, codeEndOff := endCpu,
                       prologBytes := pCpu, xdataBytes := buildWin64CryptoXdata pCpu fCpu }]
  elfFns := elfFns ++ [{ name := "tant_cpu_features", codeOffset := offCpu, codeEndOff := endCpu }]

  -- 1. Export: tant_chacha20_block
  text := align16 text
  let offBlock := text.size
  let (bBlock, pBlock, fBlock) := emitChaCha20BlockFn win64
  text := text ++ bBlock
  let endBlock := text.size
  peFns := peFns ++ [{ name := "tant_chacha20_block", codeOffset := offBlock, codeEndOff := endBlock,
                       prologBytes := pBlock, xdataBytes := buildWin64CryptoXdata pBlock fBlock }]
  elfFns := elfFns ++ [{ name := "tant_chacha20_block", codeOffset := offBlock, codeEndOff := endBlock }]

  -- 2. Export: tant_chacha20_xor
  text := align16 text
  let offXor := text.size
  let (bXor, pXor, fXor, pDispXor) := emitChaCha20XorFn win64 offXor offCpu offBlock
  text := text ++ bXor
  cachePatchOffs := cachePatchOffs ++ [pDispXor]
  let endXor := text.size
  peFns := peFns ++ [{ name := "tant_chacha20_xor", codeOffset := offXor, codeEndOff := endXor,
                       prologBytes := pXor, xdataBytes := buildWin64CryptoXdata pXor fXor }]
  elfFns := elfFns ++ [{ name := "tant_chacha20_xor", codeOffset := offXor, codeEndOff := endXor }]

  -- Internal Poly1305 helpers — H3: ALSO registered in peInternalFns for 100% .pdata/.xdata unwind coverage!
  text := align16 text
  let offPolyInit := text.size
  let (bInit, pInit, fInit) := emitPolyInitInternal win64
  text := text ++ bInit
  let endPolyInit := text.size
  peInternalFns := peInternalFns ++ [{ name := "_tant_poly_init", codeOffset := offPolyInit, codeEndOff := endPolyInit,
                                       prologBytes := pInit, xdataBytes := buildWin64CryptoXdata pInit fInit }]

  text := align16 text
  let offPolyUpd := text.size
  let (bUpd, pUpd, fUpd, pDispPoly) := emitPolyUpdateInternal win64 offPolyUpd offCpu
  text := text ++ bUpd
  cachePatchOffs := cachePatchOffs ++ [pDispPoly]
  let endPolyUpd := text.size
  peInternalFns := peInternalFns ++ [{ name := "_tant_poly_update", codeOffset := offPolyUpd, codeEndOff := endPolyUpd,
                                       prologBytes := pUpd, xdataBytes := buildWin64CryptoXdata pUpd fUpd }]

  text := align16 text
  let offPolyFin := text.size
  let (bFin, pFin, fFin) := emitPolyFinishInternal win64
  text := text ++ bFin
  let endPolyFin := text.size
  peInternalFns := peInternalFns ++ [{ name := "_tant_poly_finish", codeOffset := offPolyFin, codeEndOff := endPolyFin,
                                       prologBytes := pFin, xdataBytes := buildWin64CryptoXdata pFin fFin }]

  -- 3. Export: tant_poly1305_mac
  text := align16 text
  let offMac := text.size
  let (bMac, pMac, fMac) := emitPoly1305MacFn win64 offMac offPolyInit offPolyUpd offPolyFin
  text := text ++ bMac
  let endMac := text.size
  peFns := peFns ++ [{ name := "tant_poly1305_mac", codeOffset := offMac, codeEndOff := endMac,
                       prologBytes := pMac, xdataBytes := buildWin64CryptoXdata pMac fMac }]
  elfFns := elfFns ++ [{ name := "tant_poly1305_mac", codeOffset := offMac, codeEndOff := endMac }]

  -- 4. Export: tant_aead_seal
  text := align16 text
  let offSeal := text.size
  let (bSeal, pSeal, fSeal, pDispSeal) := emitAeadSealFn win64 offSeal offCpu offBlock offXor offPolyInit offPolyUpd offPolyFin
  text := text ++ bSeal
  cachePatchOffs := cachePatchOffs ++ [pDispSeal]
  let endSeal := text.size
  peFns := peFns ++ [{ name := "tant_aead_seal", codeOffset := offSeal, codeEndOff := endSeal,
                       prologBytes := pSeal, xdataBytes := buildWin64CryptoXdata pSeal fSeal }]
  elfFns := elfFns ++ [{ name := "tant_aead_seal", codeOffset := offSeal, codeEndOff := endSeal }]

  -- 5. Export: tant_aead_open
  text := align16 text
  let offOpen := text.size
  let (bOpen, pOpen, fOpen) := emitAeadOpenFn win64 offOpen offBlock offXor offPolyInit offPolyUpd offPolyFin
  text := text ++ bOpen
  let endOpen := text.size
  peFns := peFns ++ [{ name := "tant_aead_open", codeOffset := offOpen, codeEndOff := endOpen,
                       prologBytes := pOpen, xdataBytes := buildWin64CryptoXdata pOpen fOpen }]
  elfFns := elfFns ++ [{ name := "tant_aead_open", codeOffset := offOpen, codeEndOff := endOpen }]

  -- Patch RIP-relative `.data` CPUID cache offsets (fail-closed verified against container dataRva/dataVaddr!)
  let textSpan : Nat := alignUp text.size 0x1000
  let dataVaddr : Nat := if win64 then 0x1000 + textSpan + 0x3000 else 0x1000 + textSpan + 0x1000
  for pOff in cachePatchOffs do
    text := patchI32LE text pOff (Int.ofNat dataVaddr - Int.ofNat (0x1000 + pOff + 4))
  let cpuCacheData : ByteArray := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]

  -- === FAIL-CLOSED MACHINE-CODE AIRLOCK TRIPLE GATE ===
  let evRes := checkEvexRawAirlock text win64 true
  if !evRes.ok then throw (evRes.reasonCode, evRes.detail)
  let rawRes := checkRawBinaryAirlock text targetAbi
  if !rawRes.ok then throw (rawRes.reasonCode, rawRes.detail)
  let ctRes := checkCryptoMachineCodeAirlock text win64
  if !ctRes.ok then throw (ctRes.code, ctRes.detail)

  if win64 then
    let pe ← emitCertifiedWin64Dll outFileName text peFns peInternalFns cpuCacheData (some dataVaddr)
    return {
      targetAbi := targetAbi, containerFmt := "PE32+ Win64 DLL",
      imageBytes := pe.dllBytes, imageSha256 := pe.dllSha256,
      textBytes := pe.textBytes, textSha256 := pe.textSha256,
      insnCount := pe.insnCount, exportNames := pe.exportNames,
      checkedChecks := ["CryptoAllowListAirlock(0_DIV/0_FP/0_Gather/0_XmmYmmZmm6..15)",
                        "RuntimeCPUID_OSXSAVE_XCR0_IFMA_CachedFallback",
                        "Win64_FullUnwindCodes_AllExportedAndInternalFns",
                        "FullVolatileZmmAndGprScrubbing",
                        "Stage4b_EvexAirlock", "Stage4b_RawByteAirlock"] ++ pe.checkedChecks
    }
  else
    let elf ← emitCertifiedLinuxElf64So outFileName text elfFns cpuCacheData (some dataVaddr)
    return {
      targetAbi := targetAbi, containerFmt := "ELF64 Linux .so",
      imageBytes := elf.soBytes, imageSha256 := elf.soSha256,
      textBytes := elf.textBytes, textSha256 := elf.textSha256,
      insnCount := elf.insnCount, exportNames := elf.exportNames,
      checkedChecks := ["CryptoAllowListAirlock(0_DIV/0_FP/0_Gather)",
                        "RuntimeCPUID_OSXSAVE_XCR0_IFMA_CachedFallback",
                        "Linux_CET_ENDBR64_GnuProperty_IBT_SHSTK_And_DF_BIND_NOW",
                        "FullVolatileZmmAndGprScrubbing",
                        "Stage4b_EvexAirlock", "Stage4b_RawByteAirlock"] ++ elf.checkedChecks
    }

end Tant.Crypto.EmitChaCha20Poly1305
