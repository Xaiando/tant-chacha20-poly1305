/-
  Tant/Crypto/EmitChaCha20Poly1305.lean — Milestone 091 Native x86-64-v4 + AVX-512 + BMI2
  RFC 8439 ChaCha20-Poly1305 AEAD Machine-Code Emitter (Win64 PE32+ .dll & Linux ELF64 .so)
  Target: Lean 4.37.0 (`-DwarningAsError=true`)
  Emits ALL 5 standard C-ABI RFC 8439 exports directly from Lean with ZERO LLVM/GCC/MSVC/linker:
    1. `tant_chacha20_block(key32, counter, nonce12, out64) -> u64`
    2. `tant_chacha20_xor(key32, counter, nonce12, src, dst, len) -> u64`
         - 16-block (1,024 B/iter) in-register AVX-512 ChaCha20 engine (`zmm16..31` state,
           `zmm0..4` scratch, 4-stage 16x16 transpose, ZERO Win64 ZMM6..15 clobbers!)
         - 64-byte scalar block loop + exact byte remainder tail + stack keystream zeroization
    3. `tant_poly1305_mac(key32, msg, len, tag16) -> u64`
         - Constant-time Radix-2^64 (3-limb) using BMI2 `mulx` + `add`/`adc`, exact branchless
           final reduction mod (2^130 - 5) via `g = h + 5`, `mask = -(g2 >> 2)`
    4. `tant_aead_seal(key32, nonce12, aad, aadLen, pt, ptLen, ct, tag16) -> u64`
         - Streaming RFC 8439 §2.8 AEAD Seal (zero heap allocation, OTK stack zeroization)
    5. `tant_aead_open(key32, nonce12, aad, aadLen, ct, ctLen, expectedTag16, ptOut) -> u64`
         - Streaming RFC 8439 §2.8 authenticate-then-decrypt, constant-time 16-byte tag check,
           fail-closed `ptOut` zeroization on authentication failure!
  Unconditionally gated by:
    - `Tant.TV.DecodeX64.decode` (100% byte coverage)
    - `Tant.PCHO.Airlock.checkRawBinaryAirlock` (AllTraceOnBoundaries + VEX/RSP safety)
    - `Tant.PCHO.EvexAirlock.checkEvexRawAirlock` (0 ZMM6..15 clobbers, 0 relaxed FP)
    - `Tant.Crypto.ChaCha20Poly1305.checkCryptoMachineCodeAirlock` (0 DIV/IDIV, 0 FP)
    - `ContainerPE.emitCertifiedWin64Dll` / `ContainerELF.emitCertifiedLinuxElf64So` (strict W^X)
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

private def b1 (x : Nat) : ByteArray := ByteArray.mk #[UInt8.ofNat (x &&& 0xFF)]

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
private def vzeroupperInsn : ByteArray := ByteArray.mk #[0xC5, 0xF8, 0x77]

private def movRR64 (dst src : Nat) : ByteArray :=
  if dst == src then ByteArray.empty
  else ByteArray.mk #[UInt8.ofNat (rexByte 1 src 0 dst), 0x89, UInt8.ofNat (0xC0 ||| ((src &&& 7) <<< 3) ||| (dst &&& 7))]

private def aluRR64 (opc dst src : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 src 0 dst), UInt8.ofNat opc, UInt8.ofNat (0xC0 ||| ((src &&& 7) <<< 3) ||| (dst &&& 7))]

private def addRR64 (d s : Nat) : ByteArray := aluRR64 0x01 d s
private def orRR64  (d s : Nat) : ByteArray := aluRR64 0x09 d s
private def adcRR64 (d s : Nat) : ByteArray := aluRR64 0x11 d s
private def andRR64 (d s : Nat) : ByteArray := aluRR64 0x21 d s
private def subRR64 (d s : Nat) : ByteArray := aluRR64 0x29 d s
private def xorRR64 (d s : Nat) : ByteArray := aluRR64 0x31 d s
private def cmpRR64 (a b : Nat) : ByteArray := aluRR64 0x39 a b

private def imulRR64 (dst src : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (rexByte 1 dst 0 src), 0x0F, 0xAF, UInt8.ofNat (0xC0 ||| ((dst &&& 7) <<< 3) ||| (src &&& 7))]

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
  if bLow == 4 then -- RSP / R12 requires SIB 0x24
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
  -- Always emit REX (even 0x40) so regs 4..7 encode spl/bpl/sil/dil, never ah/ch/dh/bh!
  b1 (rexByte 0 src idx base) ++ b1 0x88 ++ modrmBaseIdx1 src base idx

private def store8Base (src base disp : Nat) : ByteArray :=
  b1 (rexByte 0 src 0 base) ++ b1 0x88 ++ modrmBaseDisp src base disp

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

/-! ## Shared Callee-Saved Prologue / Epilogue (Identical Win64 + SysV, 16-byte Aligned!) -/

private def emitPrologue (frameBytes : Nat) : ByteArray :=
  pushR RBX ++ pushR RBP ++ pushR RDI ++ pushR RSI ++
  pushR R12 ++ pushR R13 ++ pushR R14 ++ pushR R15 ++
  subImm64 RSP frameBytes

private def emitEpilogue (frameBytes : Nat) : ByteArray :=
  addImm64 RSP frameBytes ++
  popR R15 ++ popR R14 ++ popR R13 ++ popR R12 ++
  popR RSI ++ popR RDI ++ popR RBP ++ popR RBX ++
  retInsn

private def buildWin64CryptoXdata (prologBytes : Nat) : ByteArray :=
  ByteArray.mk #[0x01, UInt8.ofNat (prologBytes &&& 0xFF), 0x00, 0x00]

/-! ## 1. `tant_chacha20_block(key32, counter, nonce12, out64) -> u64` -/

private def emitScalarQR (ia ib ic id : Nat) : ByteArray :=
  let offA := 64 + ia * 4
  let offB := 64 + ib * 4
  let offC := 64 + ic * 4
  let offD := 64 + id * 4
  load32Base RAX RSP offA ++ load32Base RCX RSP offB ++
  load32Base RDX RSP offC ++ load32Base R8  RSP offD ++
  -- a += b; d ^= a; d <<<= 16
  addRR32 RAX RCX ++ xorRR32 R8 RAX ++ rolImm32 R8 16 ++
  -- c += d; b ^= c; b <<<= 12
  addRR32 RDX R8 ++ xorRR32 RCX RDX ++ rolImm32 RCX 12 ++
  -- a += b; d ^= a; d <<<= 8
  addRR32 RAX RCX ++ xorRR32 R8 RAX ++ rolImm32 R8 8 ++
  -- c += d; b ^= c; b <<<= 7
  addRR32 RDX R8 ++ xorRR32 RCX RDX ++ rolImm32 RCX 7 ++
  store32Base RAX RSP offA ++ store32Base RCX RSP offB ++
  store32Base RDX RSP offC ++ store32Base R8  RSP offD

private def emitChaCha20BlockFn (win64 : Bool) : ByteArray × Nat := Id.run do
  let frame : Nat := 136 -- [0..63] = s0[16], [64..127] = x[16], 136 % 16 == 8 -> rsp aligned!
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  -- Normalize 4 args -> r12=key32, r13=counter, r14=nonce12, r15=out64
  if win64 then
    buf := buf ++ movRR64 R12 RCX ++ movRR64 R13 RDX ++ movRR64 R14 R8 ++ movRR64 R15 R9
  else
    buf := buf ++ movRR64 R12 RDI ++ movRR64 R13 RSI ++ movRR64 R14 RDX ++ movRR64 R15 RCX

  -- Init constants "expand 32-byte k" into s0[0..3] and x[0..3]
  let consts : Array Nat := #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ store32Base RAX RSP (i * 4) ++ store32Base RAX RSP (64 + i * 4)
  -- Init key[0..7] into s0[4..11] and x[4..11]
  for i in [0:8] do
    buf := buf ++ load32Base RAX R12 (i * 4) ++ store32Base RAX RSP ((4 + i) * 4) ++ store32Base RAX RSP (64 + (4 + i) * 4)
  -- Init counter into s0[12] and x[12]
  buf := buf ++ store32Base R13 RSP (12 * 4) ++ store32Base R13 RSP (64 + 12 * 4)
  -- Init nonce[0..2] into s0[13..15] and x[13..15]
  for i in [0:3] do
    buf := buf ++ load32Base RAX R14 (i * 4) ++ store32Base RAX RSP ((13 + i) * 4) ++ store32Base RAX RSP (64 + (13 + i) * 4)

  -- 10 double-rounds (fixed trip count 10, zero secret branches!)
  buf := buf ++ movImm32 R10 10
  let loopStart := buf.size
  buf := buf ++ emitScalarQR 0 4  8 12 ++ emitScalarQR 1 5  9 13 ++
                emitScalarQR 2 6 10 14 ++ emitScalarQR 3 7 11 15 ++
                emitScalarQR 0 5 10 15 ++ emitScalarQR 1 6 11 12 ++
                emitScalarQR 2 7  8 13 ++ emitScalarQR 3 4  9 14
  buf := buf ++ subImm64 R10 1 ++ cmpImm64 R10 0
  buf := buf ++ jccRel32 CC_NE (Int.ofNat loopStart - Int.ofNat (buf.size + 6))

  -- Add initial state s0[0..15] + x[0..15] -> out64[0..15]
  for i in [0:16] do
    buf := buf ++ load32Base RAX RSP (64 + i * 4) ++ load32Base RCX RSP (i * 4) ++
                  addRR32 RAX RCX ++ store32Base RAX R15 (i * 4)

  -- Zeroize stack state [rsp+0..127]
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:16] do
    buf := buf ++ store64Base RAX RSP (i * 8)

  buf := buf ++ xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen)

/-! ## 2. `tant_chacha20_xor(key32, counter, nonce12, src, dst, len) -> u64` (16-block AVX-512 + Scalar Tail!) -/

private def emitAvx512QR (a b c d : Nat) : ByteArray :=
  vpaddd a a b ++ vpxord d d a ++ vprold d d 16 ++
  vpaddd c c d ++ vpxord b b c ++ vprold b b 12 ++
  vpaddd a a b ++ vpxord d d a ++ vprold d d 8  ++
  vpaddd c c d ++ vpxord b b c ++ vprold b b 7

private def emitChaCha20XorFn (win64 : Bool) (fnStart offBlock : Nat) : ByteArray × Nat := Id.run do
  -- Frame = 200 B (200 % 16 == 8 -> rsp 16-byte aligned!):
  --   [0..31]   : Win64 call shadow space
  --   [64..127] : 64-byte counter ramp [0, 1, 2, ..., 15] (dispVec = 1 for EVEX compressed disp8!)
  --   [128..191]: 64-byte scalar keystream buffer
  let frame : Nat := 200
  let mut buf := emitPrologue frame
  let prologLen := buf.size

  -- Normalize 6 args -> r12=key, r13=counter, r14=nonce, r15=src, rbx=dst, rbp=len
  if win64 then
    buf := buf ++ movRR64 R12 RCX ++ movRR64 R13 RDX ++ movRR64 R14 R8 ++ movRR64 R15 R9 ++
                  load64Base RBX RSP (frame + 104) ++ load64Base RBP RSP (frame + 112)
  else
    buf := buf ++ movRR64 R12 RDI ++ movRR64 R13 RSI ++ movRR64 R14 RDX ++ movRR64 R15 RCX ++
                  movRR64 RBX R8 ++ movRR64 RBP R9

  -- Fast-path check: if len < 1024 skip AVX-512 16-block engine
  buf := buf ++ cmpImm64 RBP 1024
  let jSkipAvx := buf.size
  buf := buf ++ jccRel32 CC_B 0

  -- Initialize counter ramp [0, 1, ..., 15] at [rsp + 64]
  for i in [0:16] do
    buf := buf ++ movImm32 RAX i ++ store32Base RAX RSP (64 + i * 4)

  -- === 16-BLOCK (1,024 B/iter) IN-REGISTER AVX-512 CHACHA20 LOOP ===
  -- Uses ONLY volatile zmm16..31 (state) & zmm0..4 (scratch) -> 0 Win64 ZMM6..15 clobbers!
  let avxLoop := buf.size
  let consts : Array Nat := #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ vpbroadcastdGpr (16 + i) RAX
  for i in [0:8] do
    buf := buf ++ load32Base RAX R12 (i * 4) ++ vpbroadcastdGpr (20 + i) RAX
  -- zmm28 = broadcast(counter) + [0..15]
  buf := buf ++ vpbroadcastdGpr 28 R13 ++ vmovdqu32Load 5 RSP 1 ++ vpaddd 28 28 5
  for i in [0:3] do
    buf := buf ++ load32Base RAX R14 (i * 4) ++ vpbroadcastdGpr (29 + i) RAX

  -- 10 double-rounds across all 16 blocks simultaneously in zmm16..31!
  buf := buf ++ movImm32 R10 10
  let drLoop := buf.size
  buf := buf ++ emitAvx512QR 16 20 24 28 ++ emitAvx512QR 17 21 25 29 ++
                emitAvx512QR 18 22 26 30 ++ emitAvx512QR 19 23 27 31 ++
                emitAvx512QR 16 21 26 31 ++ emitAvx512QR 17 22 27 28 ++
                emitAvx512QR 18 23 24 29 ++ emitAvx512QR 19 20 25 30
  buf := buf ++ subImm64 R10 1 ++ cmpImm64 R10 0
  buf := buf ++ jccRel32 CC_NE (Int.ofNat drLoop - Int.ofNat (buf.size + 6))

  -- Add initial state back into zmm16..31 using zmm0
  for i in [0:4] do
    buf := buf ++ movImm32 RAX consts[i]! ++ vpbroadcastdGpr 0 RAX ++ vpaddd (16 + i) (16 + i) 0
  for i in [0:8] do
    buf := buf ++ load32Base RAX R12 (i * 4) ++ vpbroadcastdGpr 0 RAX ++ vpaddd (20 + i) (20 + i) 0
  buf := buf ++ vpbroadcastdGpr 0 R13 ++ vpaddd 0 0 5 ++ vpaddd 28 28 0
  for i in [0:3] do
    buf := buf ++ load32Base RAX R14 (i * 4) ++ vpbroadcastdGpr 0 RAX ++ vpaddd (29 + i) (29 + i) 0

  -- Stage 1 & 2 of in-register 16x16 u32 transpose (each group of 4 rows in-place!)
  for g in [0:4] do
    let a := 16 + g * 4
    let b := a + 1; let c := a + 2; let d := a + 3
    buf := buf ++
      vpunpckldq 0 a b ++ vpunpckhdq 1 a b ++ vpunpckldq 2 c d ++ vpunpckhdq 3 c d ++
      vpunpcklqdq a 0 2 ++ vpunpckhqdq b 0 2 ++ vpunpcklqdq c 1 3 ++ vpunpckhqdq d 1 3

  -- Stage 3 & 4 of 16x16 transpose + immediate XOR with src & store to dst (1,024 bytes!)
  for k in [0:4] do
    let g0 := 16 + k; let g1 := 20 + k; let g2 := 24 + k; let g3 := 28 + k
    buf := buf ++
      vshuff32x4 0 g0 g1 0x44 ++ vshuff32x4 1 g2 g3 0x44 ++
      vshuff32x4 2 g0 g1 0xEE ++ vshuff32x4 3 g2 g3 0xEE ++
      vshuff32x4 g0 0 1 0x88 ++ vshuff32x4 g1 0 1 0xDD ++
      vshuff32x4 g2 2 3 0x88 ++ vshuff32x4 g3 2 3 0xDD ++
      vmovdqu32Load 4 R15 k        ++ vpxord g0 g0 4 ++ vmovdqu32Store g0 RBX k ++
      vmovdqu32Load 4 R15 (k + 4)  ++ vpxord g1 g1 4 ++ vmovdqu32Store g1 RBX (k + 4) ++
      vmovdqu32Load 4 R15 (k + 8)  ++ vpxord g2 g2 4 ++ vmovdqu32Store g2 RBX (k + 8) ++
      vmovdqu32Load 4 R15 (k + 12) ++ vpxord g3 g3 4 ++ vmovdqu32Store g3 RBX (k + 12)

  -- Advance pointers: counter += 16, src += 1024, dst += 1024, len -= 1024
  buf := buf ++ addImm64 R13 16 ++ addImm64 R15 1024 ++ addImm64 RBX 1024 ++ subImm64 RBP 1024 ++
                cmpImm64 RBP 1024
  buf := buf ++ jccRel32 CC_AE (Int.ofNat avxLoop - Int.ofNat (buf.size + 6))
  buf := buf ++ vzeroupperInsn

  -- === 64-BYTE SCALAR BLOCK LOOP (len >= 64) ===
  let blkLoop := buf.size
  buf := patchI32LE buf (jSkipAvx + 2) (Int.ofNat blkLoop - Int.ofNat (jSkipAvx + 6))
  buf := buf ++ cmpImm64 RBP 64
  let jSkipBlk := buf.size
  buf := buf ++ jccRel32 CC_B 0

  -- Call tant_chacha20_block(r12, r13, r14, rsp + 128)
  if win64 then
    buf := buf ++ movRR64 RCX R12 ++ movRR64 RDX R13 ++ movRR64 R8 R14 ++ leaBase R9 RSP 128
  else
    buf := buf ++ movRR64 RDI R12 ++ movRR64 RSI R13 ++ movRR64 RDX R14 ++ leaBase RCX RSP 128
  let callSite1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (callSite1 + 5))

  -- XOR 8 x u64 (64 bytes)
  for i in [0:8] do
    buf := buf ++ load64Base RAX R15 (i * 8) ++ load64Base RCX RSP (128 + i * 8) ++
                  xorRR64 RAX RCX ++ store64Base RAX RBX (i * 8)
  buf := buf ++ addImm64 R13 1 ++ addImm64 R15 64 ++ addImm64 RBX 64 ++ subImm64 RBP 64
  buf := buf ++ jmpRel32 (Int.ofNat blkLoop - Int.ofNat (buf.size + 5))

  -- === BYTE REMAINDER TAIL (0 < len < 64) ===
  let tailEntry := buf.size
  buf := patchI32LE buf (jSkipBlk + 2) (Int.ofNat tailEntry - Int.ofNat (jSkipBlk + 6))
  buf := buf ++ cmpImm64 RBP 0
  let jDone := buf.size
  buf := buf ++ jccRel32 CC_E 0

  if win64 then
    buf := buf ++ movRR64 RCX R12 ++ movRR64 RDX R13 ++ movRR64 R8 R14 ++ leaBase R9 RSP 128
  else
    buf := buf ++ movRR64 RDI R12 ++ movRR64 RSI R13 ++ movRR64 RDX R14 ++ leaBase RCX RSP 128
  let callSite2 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (callSite2 + 5))

  buf := buf ++ xorRR64 R10 R10 ++ leaBase R11 RSP 128
  let byteLoop := buf.size
  buf := buf ++ cmpRR64 R10 RBP
  let jByteDone := buf.size
  buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ load8ZxIdx RAX R15 R10 ++ load8ZxIdx RCX R11 R10 ++ xorRR64 RAX RCX ++
                store8Idx RAX RBX R10 ++ addImm64 R10 1
  buf := buf ++ jmpRel32 (Int.ofNat byteLoop - Int.ofNat (buf.size + 5))

  -- Cleanup: zeroize 64-byte scalar keystream at [rsp + 128..191]
  let doneLbl := buf.size
  buf := patchI32LE buf (jDone + 2) (Int.ofNat doneLbl - Int.ofNat (jDone + 6))
  buf := patchI32LE buf (jByteDone + 2) (Int.ofNat doneLbl - Int.ofNat (jByteDone + 6))
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:8] do
    buf := buf ++ store64Base RAX RSP (128 + i * 8)
  buf := buf ++ xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen)

/-! ## 3. Internal Streaming Poly1305 Helpers + Export `tant_poly1305_mac` -/

/-- Emit 1 constant-time Radix-2^64 Poly1305 multiply-and-reduce block:
    Inputs: `m0` in RAX, `m1` in RCX, `hibit` in R11 (`0` or `1`);
            `(h0, h1, h2)` in `(R8, R9, R10)`; `(r0, r1, s1)` in `(R12, R13, R14)`.
    Preserves `RBX`, `RBP`, `R12`, `R13`, `R14` and updates `(R8, R9, R10)` in-place! -/
private def emitPoly1305BlockMul : ByteArray :=
  -- h += m
  addRR64 R8 RAX ++ adcRR64 R9 RCX ++ adcRR64 R10 R11 ++
  -- d0 = rdi, d1 = rsi, d2 = r15
  movRR64 RDX R8 ++
  mulx64 RSI RDI R12 ++ -- rsi:rdi = h0 * r0
  mulx64 R15 R11 R13 ++ -- r15:r11 = h0 * r1
  movRR64 RDX R9 ++
  mulx64 RCX RAX R14 ++ -- rcx:rax = h1 * s1
  addRR64 RDI RAX ++ adcRR64 RSI RCX ++
  addRR64 RSI R11 ++ adcImm64 R15 0 ++
  mulx64 RCX RAX R12 ++ -- rcx:rax = h1 * r0
  addRR64 RSI RAX ++ adcRR64 R15 RCX ++
  -- h2 terms (r10 <= 6 -> 64-bit imul exact, zero overflow!)
  movRR64 RAX R10 ++ imulRR64 RAX R14 ++ addRR64 RSI RAX ++ adcImm64 R15 0 ++
  movRR64 RAX R10 ++ imulRR64 RAX R12 ++ addRR64 R15 RAX ++
  -- Partial carry reduction mod (2^130 - 5): c = d2 >> 2; h2 = d2 & 3; h += c + 4*c
  movRR64 R8 RDI ++ movRR64 R9 RSI ++
  movRR64 R10 R15 ++ andImm64 R10 3 ++
  movRR64 RAX R15 ++ shrImm64 RAX 2 ++
  addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0 ++
  shlImm64 RAX 2 ++
  addRR64 R8 RAX ++ adcImm64 R9 0 ++ adcImm64 R10 0

/-- Internal helper `poly1305_init(statePtr=RCX, key32=RDX)` (unified internal ABI). -/
private def emitPolyInitInternal : ByteArray × Nat := Id.run do
  let frame : Nat := 8
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  -- h0 = h1 = h2 = 0
  buf := buf ++ xorRR64 RAX RAX ++
                store64Base RAX RCX 0 ++ store64Base RAX RCX 8 ++ store64Base RAX RCX 16
  -- r0 = key[0..7] & 0x0ffffffc0fffffff
  buf := buf ++ load64Base RAX RDX 0 ++ movImm64 R8 0x0ffffffc0fffffff ++ andRR64 RAX R8 ++ store64Base RAX RCX 24
  -- r1 = key[8..15] & 0x0ffffffc0ffffffc
  buf := buf ++ load64Base RAX RDX 8 ++ movImm64 R8 0x0ffffffc0ffffffc ++ andRR64 RAX R8 ++ store64Base RAX RCX 32
  -- s1 = r1 + (r1 >> 2)
  buf := buf ++ movRR64 R8 RAX ++ shrImm64 R8 2 ++ addRR64 RAX R8 ++ store64Base RAX RCX 40
  buf := buf ++ xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen)

/-- Internal helper `poly1305_update(statePtr=RCX, dataPtr=RDX, len=R8, isAeadPad=R9)`.
    If `isAeadPad == 0`: RFC 8439 §2.5 partial tail gets `0x01` at `buf[rem]`, `hibit = 0`.
    If `isAeadPad != 0`: RFC 8439 §2.8 AEAD partial tail is zero-padded to 16 B, `hibit = 1` (`pad16`). -/
private def emitPolyUpdateInternal : ByteArray × Nat := Id.run do
  -- Frame = 40 B (40 % 16 == 8 -> aligned): [0..15] = padBuf16, [16] = statePtr, [24] = isAeadPad
  let frame : Nat := 40
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  buf := buf ++ store64Base RCX RSP 16 ++ store64Base R9 RSP 24 ++
                movRR64 RBX RDX ++ movRR64 RBP R8
  -- Load state: r8=h0, r9=h1, r10=h2, r12=r0, r13=r1, r14=s1
  buf := buf ++ load64Base R8 RCX 0 ++ load64Base R9 RCX 8 ++ load64Base R10 RCX 16 ++
                load64Base R12 RCX 24 ++ load64Base R13 RCX 32 ++ load64Base R14 RCX 40

  -- Full 16-byte block loop
  let blkLoop := buf.size
  buf := buf ++ cmpImm64 RBP 16
  let jTail := buf.size
  buf := buf ++ jccRel32 CC_B 0
  buf := buf ++ load64Base RAX RBX 0 ++ load64Base RCX RBX 8 ++ movImm32 R11 1 ++
                emitPoly1305BlockMul ++ addImm64 RBX 16 ++ subImm64 RBP 16
  buf := buf ++ jmpRel32 (Int.ofNat blkLoop - Int.ofNat (buf.size + 5))

  -- Partial tail block (1..15 bytes)
  let tailLbl := buf.size
  buf := patchI32LE buf (jTail + 2) (Int.ofNat tailLbl - Int.ofNat (jTail + 6))
  buf := buf ++ cmpImm64 RBP 0
  let jDone := buf.size
  buf := buf ++ jccRel32 CC_E 0

  -- Zero [rsp+0..15], copy `rbp` bytes from `rbx` -> `[rsp+0..rbp-1]`
  buf := buf ++ xorRR64 RAX RAX ++ store64Base RAX RSP 0 ++ store64Base RAX RSP 8
  buf := buf ++ xorRR64 RCX RCX
  let cpLoop := buf.size
  buf := buf ++ cmpRR64 RCX RBP
  let jCpDone := buf.size
  buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ load8ZxIdx RAX RBX RCX ++ store8Idx RAX RSP RCX ++ addImm64 RCX 1
  buf := buf ++ jmpRel32 (Int.ofNat cpLoop - Int.ofNat (buf.size + 5))

  let afterCp := buf.size
  buf := patchI32LE buf (jCpDone + 2) (Int.ofNat afterCp - Int.ofNat (jCpDone + 6))
  -- Check isAeadPad: if == 0 -> buf[rbp] = 1, hibit = 0; else hibit = 1 (zero-padded 16B!)
  buf := buf ++ load64Base RAX RSP 24 ++ cmpImm64 RAX 0
  let jAeadPad := buf.size
  buf := buf ++ jccRel32 CC_NE 0
  -- Standard Poly1305 §2.5 tail:
  buf := buf ++ movImm32 RAX 1 ++ store8Idx RAX RSP RBP ++ xorRR64 R11 R11
  let jDoTailMul := buf.size
  buf := buf ++ jmpRel32 0
  -- AEAD §2.8 pad16 tail:
  let aeadPadLbl := buf.size
  buf := patchI32LE buf (jAeadPad + 2) (Int.ofNat aeadPadLbl - Int.ofNat (jAeadPad + 6))
  buf := buf ++ movImm32 R11 1

  let doTailMul := buf.size
  buf := patchI32LE buf (jDoTailMul + 1) (Int.ofNat doTailMul - Int.ofNat (jDoTailMul + 5))
  buf := buf ++ load64Base RAX RSP 0 ++ load64Base RCX RSP 8 ++ emitPoly1305BlockMul

  -- Store updated (h0, h1, h2) back to statePtr & zeroize [rsp+0..15]
  let doneLbl := buf.size
  buf := patchI32LE buf (jDone + 2) (Int.ofNat doneLbl - Int.ofNat (jDone + 6))
  buf := buf ++ load64Base RCX RSP 16 ++
                store64Base R8 RCX 0 ++ store64Base R9 RCX 8 ++ store64Base R10 RCX 16 ++
                xorRR64 RAX RAX ++ store64Base RAX RSP 0 ++ store64Base RAX RSP 8 ++
                emitEpilogue frame
  return (buf, prologLen)

/-- Internal helper `poly1305_finish(statePtr=RCX, key32Ptr=RDX, tag16Ptr=R8)` (100% branchless!). -/
private def emitPolyFinishInternal : ByteArray × Nat := Id.run do
  let frame : Nat := 8
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  buf := buf ++ load64Base R9 RCX 0 ++ load64Base R10 RCX 8 ++ load64Base R11 RCX 16
  -- g = h + 5
  buf := buf ++ movRR64 RAX R9 ++ movRR64 R12 R10 ++ movRR64 R13 R11 ++
                addImm64 RAX 5 ++ adcImm64 R12 0 ++ adcImm64 R13 0
  -- mask = -(g2 >> 2)  (0 if h < p, 0xFFFF..FFFF if h >= p; ZERO branches!)
  buf := buf ++ shrImm64 R13 2 ++ neg64 R13
  -- h0 = h0 ^ ((h0 ^ g0) & mask); h1 = h1 ^ ((h1 ^ g1) & mask)
  buf := buf ++ xorRR64 RAX R9 ++ andRR64 RAX R13 ++ xorRR64 R9 RAX ++
                xorRR64 R12 R10 ++ andRR64 R12 R13 ++ xorRR64 R10 R12
  -- h += s (key[16..31]) mod 2^128
  buf := buf ++ load64Base RAX RDX 16 ++ load64Base R12 RDX 24 ++
                addRR64 R9 RAX ++ adcRR64 R10 R12 ++
                store64Base R9 R8 0 ++ store64Base R10 R8 8 ++
                xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen)

/-- Export 3: `tant_poly1305_mac(key32, msg, len, tag16) -> u64`. -/
private def emitPoly1305MacFn (win64 : Bool) (fnStart offInit offUpd offFin : Nat) : ByteArray × Nat := Id.run do
  -- Frame = 104 B (104 % 16 == 8): [0..31]=shadow, [32..79]=state(48B), [80..95]=spare
  let frame : Nat := 104
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  if win64 then
    buf := buf ++ movRR64 R12 RCX ++ movRR64 R13 RDX ++ movRR64 R14 R8 ++ movRR64 R15 R9
  else
    buf := buf ++ movRR64 R12 RDI ++ movRR64 R13 RSI ++ movRR64 R14 RDX ++ movRR64 R15 RCX

  -- poly1305_init(&state, key32)
  buf := buf ++ leaBase RCX RSP 32 ++ movRR64 RDX R12
  let c1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offInit - Int.ofNat (c1 + 5))
  -- poly1305_update(&state, msg, len, isAeadPad=0)
  buf := buf ++ leaBase RCX RSP 32 ++ movRR64 RDX R13 ++ movRR64 R8 R14 ++ xorRR64 R9 R9
  let c2 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offUpd - Int.ofNat (c2 + 5))
  -- poly1305_finish(&state, key32, tag16)
  buf := buf ++ leaBase RCX RSP 32 ++ movRR64 RDX R12 ++ movRR64 R8 R15
  let c3 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offFin - Int.ofNat (c3 + 5))

  -- Zeroize stack state [rsp+32..79]
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:6] do buf := buf ++ store64Base RAX RSP (32 + i * 8)
  buf := buf ++ xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen)

/-! ## 4. Export 4: `tant_aead_seal(key32, nonce12, aad, aadLen, pt, ptLen, ct, tag16) -> u64` -/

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

private def emitAeadSealFn (win64 : Bool) (fnStart offBlock offXor offInit offUpd offFin : Nat) : ByteArray × Nat := Id.run do
  -- Frame = 264 B (264 % 16 == 8 -> rsp 16B aligned):
  --   [0..47]   : shadow space (0..31) + outgoing arg5 (32) + arg6 (40)
  --   [48..111] : otk64 (64 B)
  --   [112..159]: polyState (48 B)
  --   [160..175]: lenBlock16 ([aadLen, ptLen])
  --   [192..255]: saved 8 args: [192]=key, [200]=nonce, [208]=aad, [216]=aadLen, [224]=pt, [232]=ptLen, [240]=ct, [248]=tag
  let frame : Nat := 264
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  buf := buf ++ save8ArgsToStack win64 frame 192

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

  -- 4. Zeroize stack secrets [rsp+48..175] (otk64 + polyState + lenBlock16)
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:16] do buf := buf ++ store64Base RAX RSP (48 + i * 8)
  buf := buf ++ xorRR64 RAX RAX ++ emitEpilogue frame
  return (buf, prologLen)

/-! ## 5. Export 5: `tant_aead_open(key32, nonce12, aad, aadLen, ct, ctLen, expectedTag16, ptOut) -> u64` -/

private def emitAeadOpenFn (win64 : Bool) (fnStart offBlock offXor offInit offUpd offFin : Nat) : ByteArray × Nat := Id.run do
  -- Same 264 B frame + [176..191] = computedTag16!
  -- Saved 8 args at [192..255]: [192]=key, [200]=nonce, [208]=aad, [216]=aadLen, [224]=ct, [232]=ctLen, [240]=expTag, [248]=ptOut
  let frame : Nat := 264
  let mut buf := emitPrologue frame
  let prologLen := buf.size
  buf := buf ++ save8ArgsToStack win64 frame 192

  -- 1. OTK = chacha20_block(key, 0, nonce, &otk64)
  if win64 then
    buf := buf ++ load64Base RCX RSP 192 ++ xorRR64 RDX RDX ++ load64Base R8 RSP 200 ++ leaBase R9 RSP 48
  else
    buf := buf ++ load64Base RDI RSP 192 ++ xorRR64 RSI RSI ++ load64Base RDX RSP 200 ++ leaBase RCX RSP 48
  let c1 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offBlock - Int.ofNat (c1 + 5))

  -- 2. AUTHENTICATE FIRST (RFC 8439 §2.8): Poly1305(otk, aad||pad16 || ct||pad16 || lens) -> [rsp+176..191]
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

  -- 3. Constant-time 16-byte tag verify (zero early-exit byte branches!)
  buf := buf ++ load64Base R8 RSP 240 ++
                load64Base RAX RSP 176 ++ load64Base RCX R8 0 ++ xorRR64 RAX RCX ++
                load64Base RDX RSP 184 ++ load64Base R9  R8 8 ++ xorRR64 RDX R9 ++
                orRR64 RAX RDX ++ cmpImm64 RAX 0
  let jAuthFail := buf.size
  buf := buf ++ jccRel32 CC_NE 0

  -- 4a. Tag valid -> decrypt ct -> ptOut via chacha20_xor(key, 1, nonce, ct, ptOut, ctLen)
  if win64 then
    buf := buf ++ load64Base RAX RSP 248 ++ store64Base RAX RSP 32 ++
                  load64Base RAX RSP 232 ++ store64Base RAX RSP 40 ++
                  load64Base RCX RSP 192 ++ movImm32 RDX 1 ++ load64Base R8 RSP 200 ++ load64Base R9 RSP 224
  else
    buf := buf ++ load64Base RDI RSP 192 ++ movImm32 RSI 1 ++ load64Base RDX RSP 200 ++
                  load64Base RCX RSP 224 ++ load64Base R8 RSP 248 ++ load64Base R9 RSP 232
  let c7 := fnStart + buf.size
  buf := buf ++ callRel32 (Int.ofNat offXor - Int.ofNat (c7 + 5))
  buf := buf ++ xorRR64 R12 R12 -- return code 0 (OK)
  let jCleanup := buf.size
  buf := buf ++ jmpRel32 0

  -- 4b. Tag INVALID (fail-closed!): zeroize entire ptOut[0..ctLen-1] so ZERO unauthenticated bytes survive!
  let authFailLbl := buf.size
  buf := patchI32LE buf (jAuthFail + 2) (Int.ofNat authFailLbl - Int.ofNat (jAuthFail + 6))
  buf := buf ++ load64Base RBX RSP 248 ++ load64Base RBP RSP 232 ++ xorRR64 R10 R10 ++ xorRR64 RAX RAX
  let zeroLoop := buf.size
  buf := buf ++ cmpRR64 R10 RBP
  let jZeroDone := buf.size
  buf := buf ++ jccRel32 CC_AE 0
  buf := buf ++ store8Idx RAX RBX R10 ++ addImm64 R10 1
  buf := buf ++ jmpRel32 (Int.ofNat zeroLoop - Int.ofNat (buf.size + 5))
  let zeroDone := buf.size
  buf := patchI32LE buf (jZeroDone + 2) (Int.ofNat zeroDone - Int.ofNat (jZeroDone + 6))
  buf := buf ++ movImm32 R12 1 -- return code 1 (ERR_AUTH_FAILED)

  -- 5. Zeroize stack secrets [rsp+48..191] (otk64 + polyState + lenBlock + computedTag)
  let cleanupLbl := buf.size
  buf := patchI32LE buf (jCleanup + 1) (Int.ofNat cleanupLbl - Int.ofNat (jCleanup + 5))
  buf := buf ++ xorRR64 RAX RAX
  for i in [0:18] do buf := buf ++ store64Base RAX RSP (48 + i * 8)
  buf := buf ++ movRR64 RAX R12 ++ emitEpilogue frame
  return (buf, prologLen)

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

/-- Compile, airlock-certify, and package the complete RFC 8439 ChaCha20-Poly1305 native library
    as a standalone Win64 PE32+ `.dll` or Linux ELF64 `.so` directly inside Lean! -/
def buildCertifiedChaCha20Poly1305 (outFileName : String) (targetAbi : String) :
    Except (String × String) CompiledCryptoModule := do
  let win64 := targetAbi == "win-x64"
  if !win64 && targetAbi != "linux-x64" then
    throw ("ERR_CRYPTO_TARGET_ABI", s!"Unsupported target ABI '{targetAbi}' (expected win-x64 or linux-x64)")

  let mut text := ByteArray.empty
  let mut peFns : List PEExportFn := []
  let mut elfFns : List ElfExportFn := []

  -- 1. Export: tant_chacha20_block
  let offBlock := text.size
  let (bBlock, pBlock) := emitChaCha20BlockFn win64
  text := text ++ bBlock
  let endBlock := text.size
  peFns := peFns ++ [{ name := "tant_chacha20_block", codeOffset := offBlock, codeEndOff := endBlock,
                       prologBytes := pBlock, xdataBytes := buildWin64CryptoXdata pBlock }]
  elfFns := elfFns ++ [{ name := "tant_chacha20_block", codeOffset := offBlock, codeEndOff := endBlock }]

  -- 2. Export: tant_chacha20_xor
  text := align16 text
  let offXor := text.size
  let (bXor, pXor) := emitChaCha20XorFn win64 offXor offBlock
  text := text ++ bXor
  let endXor := text.size
  peFns := peFns ++ [{ name := "tant_chacha20_xor", codeOffset := offXor, codeEndOff := endXor,
                       prologBytes := pXor, xdataBytes := buildWin64CryptoXdata pXor }]
  elfFns := elfFns ++ [{ name := "tant_chacha20_xor", codeOffset := offXor, codeEndOff := endXor }]

  -- Internal Poly1305 helpers (not exported, inside `.text`)
  text := align16 text
  let offPolyInit := text.size
  let (bInit, _) := emitPolyInitInternal
  text := text ++ bInit

  text := align16 text
  let offPolyUpd := text.size
  let (bUpd, _) := emitPolyUpdateInternal
  text := text ++ bUpd

  text := align16 text
  let offPolyFin := text.size
  let (bFin, _) := emitPolyFinishInternal
  text := text ++ bFin

  -- 3. Export: tant_poly1305_mac
  text := align16 text
  let offMac := text.size
  let (bMac, pMac) := emitPoly1305MacFn win64 offMac offPolyInit offPolyUpd offPolyFin
  text := text ++ bMac
  let endMac := text.size
  peFns := peFns ++ [{ name := "tant_poly1305_mac", codeOffset := offMac, codeEndOff := endMac,
                       prologBytes := pMac, xdataBytes := buildWin64CryptoXdata pMac }]
  elfFns := elfFns ++ [{ name := "tant_poly1305_mac", codeOffset := offMac, codeEndOff := endMac }]

  -- 4. Export: tant_aead_seal
  text := align16 text
  let offSeal := text.size
  let (bSeal, pSeal) := emitAeadSealFn win64 offSeal offBlock offXor offPolyInit offPolyUpd offPolyFin
  text := text ++ bSeal
  let endSeal := text.size
  peFns := peFns ++ [{ name := "tant_aead_seal", codeOffset := offSeal, codeEndOff := endSeal,
                       prologBytes := pSeal, xdataBytes := buildWin64CryptoXdata pSeal }]
  elfFns := elfFns ++ [{ name := "tant_aead_seal", codeOffset := offSeal, codeEndOff := endSeal }]

  -- 5. Export: tant_aead_open
  text := align16 text
  let offOpen := text.size
  let (bOpen, pOpen) := emitAeadOpenFn win64 offOpen offBlock offXor offPolyInit offPolyUpd offPolyFin
  text := text ++ bOpen
  let endOpen := text.size
  peFns := peFns ++ [{ name := "tant_aead_open", codeOffset := offOpen, codeEndOff := endOpen,
                       prologBytes := pOpen, xdataBytes := buildWin64CryptoXdata pOpen }]
  elfFns := elfFns ++ [{ name := "tant_aead_open", codeOffset := offOpen, codeEndOff := endOpen }]

  -- === FAIL-CLOSED MACHINE-CODE AIRLOCK TRIPLE GATE ===
  let evRes := checkEvexRawAirlock text win64 true -- isStrictFp = true!
  if !evRes.ok then throw (evRes.reasonCode, evRes.detail)
  let rawRes := checkRawBinaryAirlock text targetAbi
  if !rawRes.ok then throw (rawRes.reasonCode, rawRes.detail)
  let ctRes := checkCryptoMachineCodeAirlock text win64
  if !ctRes.ok then throw (ctRes.code, ctRes.detail)

  if win64 then
    let pe ← emitCertifiedWin64Dll outFileName text peFns
    return {
      targetAbi := targetAbi, containerFmt := "PE32+ Win64 DLL",
      imageBytes := pe.dllBytes, imageSha256 := pe.dllSha256,
      textBytes := pe.textBytes, textSha256 := pe.textSha256,
      insnCount := pe.insnCount, exportNames := pe.exportNames,
      checkedChecks := ["CryptoAirlock_0_DIV", "CryptoAirlock_0_FP", "CryptoAirlock_0_NonVolZMM",
                        "Stage4b_EvexAirlock", "Stage4b_RawByteAirlock"] ++ pe.checkedChecks
    }
  else
    let elf ← emitCertifiedLinuxElf64So outFileName text elfFns
    return {
      targetAbi := targetAbi, containerFmt := "ELF64 Linux .so",
      imageBytes := elf.soBytes, imageSha256 := elf.soSha256,
      textBytes := elf.textBytes, textSha256 := elf.textSha256,
      insnCount := elf.insnCount, exportNames := elf.exportNames,
      checkedChecks := ["CryptoAirlock_0_DIV", "CryptoAirlock_0_FP", "CryptoAirlock_0_NonVolZMM",
                        "Stage4b_EvexAirlock", "Stage4b_RawByteAirlock"] ++ elf.checkedChecks
    }

end Tant.Crypto.EmitChaCha20Poly1305
