# Tant ChaCha20-Poly1305 (RFC 8439) — Zero-Axiom Lean Proofs & Zero-LLVM Native x86-64-v4 AEAD

A standalone, from-scratch implementation of **RFC 8439 ChaCha20-Poly1305 Authenticated Encryption with Associated Data (AEAD)** compiled directly by **Tant (`tantc.exe`, Lean 4.37.0)** into native, zero-timestamp, OS-loadable **Win64 PE32+ `.dll` (`8,192 B`)** and **Linux ELF64 `.so` (`13,200 B`)** machine code:

- **Zero LLVM, zero GCC/Clang/MSVC, zero external assembler, zero linker** in the `.dll` / `.so` build path.
- **Zero Python `hashlib`, zero OpenSSL, zero Windows `bcrypt.dll`** — every byte of ChaCha20, Poly1305, AEAD Seal, and AEAD Open is emitted directly as x86-64-v4 + AVX-512 + BMI2 machine code from [lean/EmitChaCha20Poly1305.lean](lean/EmitChaCha20Poly1305.lean).
- **11 / 11 literal `[]` zero-axiom Lean 4.37.0 proofs** (`0 propext`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`) independently verified by **6 / 6 external proof checkers** (`nanoda_bin` with `permitted_axioms: []`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-ron`, `con-leche`).
- **Fail-closed Machine-Code Airlock**: every emitted instruction is decoded with full ModRM+SIB+RIP-rel coverage (`1,282` Win64 / `1,278` Linux instructions) and gated for **0 hardware `DIV`/`IDIV`**, **0 floating-point ops**, **0 Win64 non-volatile `ZMM6..15` clobbers**, **0 mid-instruction branch targets**, and strict **W^X** containers.

---

## Quick Start (Clone, Verify & Benchmark in 10 Seconds)

### Windows x86-64 (PowerShell)
```powershell
git clone https://github.com/Xaiando/tant-chacha20-poly1305.git
cd tant-chacha20-poly1305
powershell -ExecutionPolicy Bypass -File .\verify.ps1
```

### Linux x86-64 / WSL2
```bash
git clone https://github.com/Xaiando/tant-chacha20-poly1305.git
cd tant-chacha20-poly1305
chmod +x verify.sh && ./verify.sh
```

> **CPU Requirement:** The `>= 1 KiB` ChaCha20 fast path uses 16-block **AVX-512** (`zmm16..31`, `vprold`, `vpunpck*`, `vshuff32x4`) and Poly1305 uses **BMI2 (`mulx`)**. Tested on AMD Ryzen 9 9950X (Zen 4, AVX-512 + BMI2). Payloads `< 1 KiB` execute on the scalar x86-64 + BMI2 path.

---

## Measured Single-Thread Throughput (AMD Ryzen 9 9950X, Windows 11 x64)

Directly loading `dist/tant_chacha20_poly1305.dll` via `LoadLibraryA` / `GetProcAddress` (`bin/tant_aead_cli.exe --lib dist/tant_chacha20_poly1305.dll --verify --bench`):

| Payload | Tant ChaCha20 (16-blk AVX-512) | Tant Poly1305 (BMI2 `mulx`) | **Tant AEAD Seal** | **Tant AEAD Open** | Safe Rust (`-O3 -C target-cpu=native`) | C99 MSVC `/O2` | **Tant vs Rust** | **Tant vs C `/O2`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **64 B** | `0.59 GB/s` | `3.32 GB/s` | `0.26 GB/s` | `0.26 GB/s` | `0.29 GB/s` | `0.22 GB/s` | `0.90x` | `1.18x` |
| **1 KiB** | **`6.03 GB/s`** | `4.17 GB/s` | **`1.83 GB/s`** | **`1.83 GB/s`** | `0.51 GB/s` | `0.38 GB/s` | **`3.59x`** | **`4.85x`** |
| **16 KiB** | **`6.05 GB/s`** | `4.16 GB/s` | **`2.40 GB/s`** | **`2.40 GB/s`** | `0.52 GB/s` | `0.35 GB/s` | **`4.62x`** | **`6.82x`** |
| **64 KiB** | **`6.12 GB/s`** | `4.15 GB/s` | **`2.47 GB/s`** | **`2.44 GB/s`** | `0.54 GB/s` | `0.43 GB/s` | **`4.57x`** | **`5.74x`** |
| **1 MiB** | **`5.98 GB/s`** | **`4.23 GB/s`** | **`2.48 GB/s`** | **`2.47 GB/s`** | `0.56 GB/s` | `0.38 GB/s` | **`4.43x`** | **`6.57x`** |

*Baseline honesty note:* [bench/bench_rust.rs](bench/bench_rust.rs) uses fast idiomatic Safe Rust (`wrapping_add`/`rotate_left` + `u128` Radix-2^64 Poly1305 compiled with `rustc --edition 2021 -C opt-level=3 -C target-cpu=native`), which ties Tant on scalar Poly1305 (`4.21 GB/s` vs `4.23 GB/s`) while LLVM does not auto-vectorize ChaCha20 into 16 parallel AVX-512 blocks. Hand-tuned assembly libraries such as BoringSSL/OpenSSL also use explicit AVX-512/AVX2 assembly; feel free to benchmark `dist/tant_chacha20_poly1305.{dll,so}` directly against BoringSSL, OpenSSL, `ring`, or `libsodium` via [include/tant_chacha20_poly1305.h](include/tant_chacha20_poly1305.h)!

---

## Try to Break It (CLI & C ABI)

### 1. Run all 6 verification & tamper suites (`1,488 / 1,488` single-bit flips)
```powershell
.\bin\tant_aead_cli.exe --lib .\dist\tant_chacha20_poly1305.dll --verify --tamper-demo
```
Tests:
1. **RFC 8439 §2.3.2** ChaCha20 64-byte block test vector
2. **RFC 8439 §2.5.2** Poly1305 MAC (`a8061dc1305136c6c22b8baf0c0127a9`)
3. **RFC 8439 §2.8.2** Full 114-byte AEAD Seal + Open (`1ae10b594f09e26a7e902ecbd0600691`)
4. **163-case Differential Audit** vs an independent clean-room Radix-2^26 C reference across `0..65,536 B` (explicitly crossing `16 B`, `64 B`, `1,024 B`, and `2,048 B` AVX-512 boundaries + in-place `pt == ct` / `ct == pt_out`)
5. **1,488 / 1,488 Exhaustive Single-Bit Tamper Attacks** (every bit of key `256`, nonce `96`, AAD `96`, ciphertext `912`, and tag `128`): verifies `tant_aead_open` returns `1` **AND zeroes every single byte of `pt_out`** (zero unauthenticated plaintext leakage!)
6. **Poly1305 All-`0xFF` Carry-Overflow Stress** across 11 boundary lengths

### 2. Encrypt, Decrypt & Tamper-Test Arbitrary Messages
```powershell
.\bin\tant_aead_cli.exe --lib .\dist\tant_chacha20_poly1305.dll --seal `
  --key 808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f `
  --nonce 070000004041424344454647 --aad "header-v1" --pt "Hello Google Labs!"
```

### 3. Disassemble & Audit the Emitted Machine Code Directly
```powershell
# Windows (dumpbin / objdump):
dumpbin /exports /headers .\dist\tant_chacha20_poly1305.dll

# Linux (readelf / objdump):
readelf -lW -s dist/tant_chacha20_poly1305.so
objdump -d -M intel dist/tant_chacha20_poly1305.so
```

### 4. Independently Verify the Zero-Axiom Lean Proof Receipt (~2.8s)
```powershell
cd receipt
nanoda_bin nanoda_091_relative.json   # permitted_axioms: [] (hard error on ANY axiom!)
lean4lean --import tant_091_chacha20_poly1305_11roots.ndjson
```

---

## Explicit Trust Boundary (What IS and IS NOT Formally Proved)

We state the verification boundary explicitly:

- **Formally Proved in Zero-Axiom Lean 4.37.0 (`[]` — verified by 6/6 independent checkers in [receipt/checkers_091_crypto11.log](receipt/checkers_091_crypto11.log)):**
  1. Pure executable RFC 8439 ChaCha20, Poly1305, and AEAD Seal/Open specification ([lean/ChaCha20Poly1305.lean](lean/ChaCha20Poly1305.lean))
  2. Official RFC 8439 test vectors **§2.1.1**, **§2.3.2**, **§2.5.2**, and **§2.8.2** proved directly inside the Lean kernel (`rfc8439_quarter_round_exact`, `rfc8439_chacha20_block_exact`, `rfc8439_poly1305_vector_exact`, `rfc8439_aead_seal_open_exact`)
  3. Universal ChaCha20 XOR stream involution (`chacha20_xor_involution`), universal constant-time full-length tag equality (`ct_tag_eq_sound`), universal Poly1305 $\bmod (2^{130}-5)$ folding identity (`poly1305_mod_p_fold_exact`), universal AEAD Seal/Open roundtrip (`aead_seal_open_roundtrip`), and universal fail-closed tampered-tag rejection (`aead_open_tamper_fail_closed`)
  4. Constant-Time Machine-Code Airlock soundness (`crypto_ct_airlock_sound`, `crypto_ct_airlock_rejects_hw_div`), full-coverage x86-64 decoding, and W^X PE32+/ELF64 container invariants
- **Empirically Verified (Outside Formal Bisimulation):**
  - Full instruction-by-instruction functional equivalence between the x86-64-v4 + AVX-512 emitter ([lean/EmitChaCha20Poly1305.lean](lean/EmitChaCha20Poly1305.lean)) and the Lean specification is validated by the RFC 8439 vectors, the 163-case differential oracle, the 1,488 single-bit tamper attacks, and the all-`0xFF` Poly1305 carry stress suite — not by a full x86-64 ISA semantics bisimulation proof.
  - CPU microarchitectural side channels (e.g., speculative execution / power analysis) and OS loader behavior are outside the Lean TCB.

---

## Exported C ABI ([include/tant_chacha20_poly1305.h](include/tant_chacha20_poly1305.h))

All 5 functions are exported by both `dist/tant_chacha20_poly1305.dll` (Win64 x64 ABI) and `dist/tant_chacha20_poly1305.so` (System V AMD64 ABI):
- `uint64_t tant_chacha20_block(const uint8_t* key32, uint32_t counter, const uint8_t* nonce12, uint8_t* out64)`
- `uint64_t tant_chacha20_xor(const uint8_t* key32, uint32_t counter, const uint8_t* nonce12, const uint8_t* src, uint8_t* dst, uint64_t len)`
- `uint64_t tant_poly1305_mac(const uint8_t* key32, const uint8_t* msg, uint64_t len, uint8_t* tag16)`
- `uint64_t tant_aead_seal(const uint8_t* key32, const uint8_t* nonce12, const uint8_t* aad, uint64_t aad_len, const uint8_t* pt, uint64_t pt_len, uint8_t* ct, uint8_t* tag16)`
- `uint64_t tant_aead_open(const uint8_t* key32, const uint8_t* nonce12, const uint8_t* aad, uint64_t aad_len, const uint8_t* ct, uint64_t ct_len, const uint8_t* expected_tag16, uint8_t* pt_out)`
