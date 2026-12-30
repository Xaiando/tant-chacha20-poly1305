# Security Policy

## Scope & Status

`tant-chacha20-poly1305` is an experimental cryptographic artifact package demonstrating
zero-LLVM, direct-from-Lean native code emission of RFC 8439 ChaCha20-Poly1305 AEAD
with independent zero-axiom proof receipts.

While `v0.2.0` and `v0.3.0` close the runtime safety, ABI unwind, ELF CET, overlap-contract,
secret-hygiene, and airlock-precision issues identified across two rounds of independent
security audit, **do not deploy this library in high-assurance production systems** without
completing an independent audit of your deployment context and keeping the following explicit
trust boundaries in mind:

1. **Formally verified in Lean (`22/22` literal `[]` zero-axiom roots, `string_extension: false`):**
   - Pure RFC 8439 specification behavior (ChaCha20 §2.1.1/§2.3.2, Poly1305 §2.5.2, AEAD §2.8.2)
   - Universal ChaCha20 XOR involution, AEAD seal/open roundtrip, and pure-spec tamper fail-closed
   - Exhaustive all-256 `Byte8 <-> Nat` roundtrip AND universal all-65,536-pair `Byte8 x Byte8` XOR bridge
   - Exact worst-case Radix-$2^{64}$ Poly1305 limb non-overflow & final-subtraction bounds (`h_out < 2p`)
   - 8-lane AVX-512 IFMA Poly1305 paired-octet fusion, `VPUNPCK` lane-weight permutation, 44/42-bit carry identities, 52-bit operand fit, universal product bound, and 64-bit carry-chain budget
   - Structural machine-code allow-list gate properties
2. **Enforced by executable machine-code airlocks + live CI + hardware tests (not full ISA bisimulation):**
   - Full byte-coverage decoding (`DecodeX64`), W^X + NX container checks, fail-closed instruction
     allow-list (0 `DIV`/`IDIV`, 0 FP, 0 gather/scatter, 0 Win64 `XMM`/`YMM`/`ZMM6..15` clobbers)
   - Runtime cached CPUID/OSXSAVE/XCR0 dispatch for BMI2, AVX-512F, and AVX-512 IFMA with
     live-verified non-IFMA, non-AVX-512, and non-BMI2 fallbacks
   - Runtime 32-bit counter overflow (`rc=2`), NULL (`rc=3`), and complete buffer-overlap (`rc=4`)
     guards across all outputs (`dst`/`ct`/`tag16`/`pt_out`) and inputs (`key32`/`nonce12`/`aad`/`pt`/`ct`/`expected_tag16`)
   - Win64 `.pdata`/`.xdata` `RtlVirtualUnwind` compliance across all 9 functions
   - Linux ELF64 `endbr64` landing pads + `PT_GNU_PROPERTY` / `.note.gnu.property` (`GNU_PROPERTY_X86_FEATURE_1_IBT | SHSTK`) + `DF_BIND_NOW`
   - Explicit stack + volatile `zmm0..5`/`zmm16..31` + scratch GPR zeroization
   - Continuous CI proof replay via `leanprover/con-ron --verified` on every push
3. **Outside the formal proof boundary:**
   - Full x86-64 architectural semantics bisimulation between Lean spec and emitted bytes
   - Microarchitectural / physical side channels (power, EM, transient execution, frequency throttling)
   - Host OS / dynamic loader integrity

## Reporting a Vulnerability

Please report security issues privately via GitHub Security Advisories on this repository
(or open an issue for non-sensitive hardening suggestions). Include:
- Affected artifact (`dist/*.dll`, `dist/*.so`, `lean/*.lean`, or `src/tant_aead_cli.c`)
- Reproduction steps, platform/CPU details, and observed vs. expected return code/behavior
- Suggested fix or mitigation, if any
