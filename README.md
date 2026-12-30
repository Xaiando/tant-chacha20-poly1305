# Tant RFC 8439 ChaCha20-Poly1305 AEAD (`v0.2.0` — Audit-Hardened)

**Native Win64 PE32+ `.dll` (`11,776 B`, 0 external imports) and Linux ELF64 `.so` (`21,056 B`, 0 `NEEDED` libs) emitted directly from Lean 4.37.0 by `tantc.exe` — zero LLVM, zero GCC/MSVC/assembler/linker, zero OpenSSL, zero Windows `bcrypt.dll`, zero Python `hashlib` in the library build path.**

> **Packaging Scope Note (Reproducibility Transparency):** This repository is a **self-contained native binary + formal specification + proof-receipt artifact package** containing the `.tnt` contract, the ChaCha20-Poly1305 Lean specification and x86-64 emitter ([`lean/`](lean/)), the emitted `.dll`/`.so`/`.def` artifacts ([`dist/`](dist/)), the C99 9-suite verifier/benchmark CLI ([`src/tant_aead_cli.c`](src/tant_aead_cli.c)), the Safe Rust benchmark baseline ([`bench/bench_rust.rs`](bench/bench_rust.rs)), and the independently replayable zero-axiom proof export ([`receipt/`](receipt/)). The parent Tant compiler binary (`tantc.exe`) and its 7 shared compiler/container/decoder Lean modules (`Tant.SSA.Arith`, `Tant.TV.DecodeX64`, `Tant.PCHO.RawByteAirlock`, `Tant.PCHO.EvexAirlock`, `Tant.LangV3.ContainerPE`, `Tant.LangV3.ContainerELF`, `Tant.TV.Sha256`) live in the main Tant compiler repository and are not bundled here; third parties can independently audit the shipped binaries, C/Rust harnesses, and Lean proofs, and replay the committed NDJSON proof export with `nanoda_bin` / `lean4lean` / `leanchecker` / `con-ron` / `con-leche`.

---

## Quick Verification (One Command)

**Windows x64** (runs SHA-256 integrity check, all **9 live verification suites** including `RtlVirtualUnwind` on 9/9 functions + live `ZMM0..5`/`ZMM16..31 == 0` residue check, throughput benchmark, tamper demo, and optional proof replay):
```powershell
.\verify.ps1
```

**Linux x86-64** (verifies SHA-256, compiles `src/tant_aead_cli.c` with `-Wall -Wextra -Wpedantic -Wshadow -Wconversion -Werror` [or falls back to Python `ctypes.CDLL`], tests `dist/tant_chacha20_poly1305.so` live, and optionally replays the proof export):
```bash
bash ./verify.sh
```

**Interactive Seal / Open CLI:**
```powershell
# Encrypt & authenticate
.\bin\tant_aead_cli.exe --lib dist\tant_chacha20_poly1305.dll --seal `
  --key 808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f `
  --nonce 070000004041424344454647 --aad "hdr-v2" --pt "Hello from Tant AEAD!"

# Decrypt & verify (pass --hex for binary-safe hex plaintext output)
.\bin\tant_aead_cli.exe --lib dist\tant_chacha20_poly1305.dll --open `
  --key 808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f `
  --nonce 070000004041424344454647 --aad "hdr-v2" --ct <HEX_CT> --tag <HEX_TAG> --hex
```

---

## Live Benchmark Results (Exact Committed Logs)

Measured single-threaded on Windows 11 x64, AMD Ryzen 7 9800X3D (Zen 4/5, AVX-512 + BMI2). Every number below matches [`receipt/tant_092_crypto_silicon.log`](receipt/tant_092_crypto_silicon.log) and [`receipt/bench_rust_092.log`](receipt/bench_rust_092.log) verbatim:

| Payload | Tant ChaCha20 | Tant Poly1305 | Tant AEAD Seal | Tant AEAD Open | C99 Clang `-O2` (Radix-$2^{64}$) | Safe Rust `-O3 -C target-cpu=native` (Radix-$2^{64}$) | Speedup vs C-R64 / Safe Rust |
|---|---:|---:|---:|---:|---:|---:|---:|
| **64 B** | 0.57 GB/s | 3.36 GB/s | 0.22 GB/s | 0.17 GB/s | 0.25 GB/s | 0.28 GB/s | 0.88x / 0.79x |
| **1 KiB** | 5.67 GB/s | 3.98 GB/s | 1.66 GB/s | 1.66 GB/s | 0.57 GB/s | 0.51 GB/s | **2.93x / 3.25x** |
| **16 KiB** | 6.02 GB/s | 4.05 GB/s | 2.42 GB/s | 2.46 GB/s | 0.63 GB/s | 0.54 GB/s | **3.82x / 4.48x** |
| **64 KiB** | 6.07 GB/s | 4.20 GB/s | 2.48 GB/s | 2.42 GB/s | 0.55 GB/s | 0.54 GB/s | **4.54x / 4.59x** |
| **1 MiB** | 5.84 GB/s | 4.17 GB/s | 2.46 GB/s | 2.47 GB/s | 0.58 GB/s | 0.53 GB/s | **4.27x / 4.64x** |

*Notes:*
- Linux ELF64 `dist/tant_chacha20_poly1305.so` measured via live WSL2 `dlopen`: **2.53 GB/s** on 1 MiB AEAD Seal.
- The 64 B path runs the scalar `< 1 KiB` ChaCha20 fallback (where C/Rust outpace the unoptimized scalar stack-spilled QR loop). For `>= 1 KiB`, Tant dispatches into its 16-block in-register AVX-512 ChaCha20 loop via a 1-time cached CPUID/OSXSAVE/XCR0 probe (~0.3 ns hit overhead) and Radix-$2^{64}$ BMI2 `mulx` Poly1305 (with automatic scalar ChaCha20 & baseline `mul r64` Poly1305 fallbacks on non-AVX-512 / non-BMI2 CPUs).
- Both baselines use scalar ChaCha20 + Radix-$2^{64}$ Poly1305 with explicit optimization barriers (`volatile` sink / `std::hint::black_box`); production hand-tuned SIMD libraries (OpenSSL, BoringSSL, libsodium) also vectorize Poly1305 and stitch AEAD passes and will exceed ~2.5 GB/s.

---

## C ABI & Runtime Safety Contracts

See [`include/tant_chacha20_poly1305.h`](include/tant_chacha20_poly1305.h) (includes both dynamic-load typedefs and guarded direct prototypes) and [`dist/tant_chacha20_poly1305.def`](dist/tant_chacha20_poly1305.def) for Windows import library generation (`lib /def:dist\tant_chacha20_poly1305.def /machine:x64`).

| Export | Behavior & Safety Contract |
|---|---|
| `tant_cpu_features()` | Probes `CPUID` (leaves 0, 1, 7) + `OSXSAVE` + `XGETBV(0) & 0xE6 == 0xE6` once, caches `(mask \| 0x100)` atomically in non-executable `.data`, returns bitmask (`bit 0 = BMI2`, `bit 1 = AVX512F OS-enabled`). |
| `tant_chacha20_block` | RFC 8439 §2.3 64-byte block. Returns `0` (`TANT_OK`) or `3` (`TANT_ERR_NULL_POINTER`). |
| `tant_chacha20_xor` | RFC 8439 §2.4 stream XOR. Cached AVX-512F fast path (`len >= 1024`) with automatic scalar fallback. Rejects 32-bit counter wraparound (`rc=2`), invalid NULLs (`rc=3`), and partial overlaps (`rc=4`; exact `src == dst` allowed). Scrubs `zmm0..5`, `zmm16..31`, stack buffers, and scratch GPRs before return. |
| `tant_poly1305_mac` | RFC 8439 §2.5 16-byte MAC over $\mathbb{F}_{2^{130}-5}$. Cached BMI2 `mulx` loop with automatic baseline x86-64 `mul r64` fallback. |
| `tant_aead_seal` | RFC 8439 §2.8 encrypt-then-MAC. Enforces 256 GiB cap (`TANT_MAX_AEAD_BYTES`, `rc=2`), NULL rules (`rc=3`), and overlap rules (`rc=4`; exact `pt == ct` allowed; `ct`/`tag16` overlapping `key`/`nonce`/`aad` rejected). |
| `tant_aead_open` | RFC 8439 §2.8 authenticate-then-decrypt. Constant-time 16-byte tag compare; on mismatch (`rc=1`), fast 8-byte qword zeroizes `pt_out[0..ct_len-1]` before returning. Exact `ct == pt_out` and `pt_out == expected_tag16` allowed. |

---

## Formal Verification Scope (`14 / 14` Zero-Axiom Roots)

[`receipt/tant_092_chacha20_poly1305_14roots.ndjson`](receipt/tant_092_chacha20_poly1305_14roots.ndjson) exports all 14 standalone Lean 4.37.0 proof roots (`476` declarations, `0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`), verified by **6 independent external checkers** (see clean transcript in [`receipt/checkers_092_crypto14.log`](receipt/checkers_092_crypto14.log)):
- `nanoda_bin` (`permitted_axioms: []`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true` — standard fast literal extensions)
- `leanchecker` & `leanchecker-paranoid`
- `lean4lean` (`476 declarations`)
- `con-ron` & `con-leche` (`476 declarations --verified`)

**Exact scope of each root in [`lean/ChaCha20Poly1305.lean`](lean/ChaCha20Poly1305.lean):**
1. `chacha20_xor_involution` — universal double-XOR involution on equal-length `Byte8` lists.
2. `ct_tag_eq_sound` — functional equivalence of full-length accumulator `ctTagEq a b = true <-> a = b` (functional correctness; constant-time machine behavior is enforced by the emitter & allow-list gate).
3. `aead_seal_open_roundtrip` — universal pure-spec AEAD seal/open roundtrip.
4. `aead_open_tamper_fail_closed` — pure-spec `aeadOpenB` returns `none` for any mismatched tag (native `pt_out` zeroization is empirically verified by suites 5 & 7).
5. `poly1305_mod_p_fold_exact` — algebraic folding identity `lo + hi * (p + 5) = (lo + hi * 5) + hi * p` for `p = 2^130 - 5`.
6. `poly1305_radix64_limb_bounds_exact` *(new in v0.2.0)* — exact worst-case non-overflow bounds for every intermediate register in Radix-$2^{64}$ Poly1305 (`r1Max % 4 = 0`, `t0Max < 2^128`, `6*s1Max < 2^64`, `6*r0Max < 2^64`, `d2Max < 2^63`, `5*cMax < 2^64`, `hOutMax < 2*p`).
7. `byte8_nat_roundtrip_all_256` *(new in v0.2.0)* — exhaustive all-256 `Byte8 <-> Nat` roundtrip and `byte8Xor` / `xor8` consistency bridge.
8. `rfc8439_quarter_round_exact` — RFC 8439 §2.1.1 Quarter Round vector.
9. `rfc8439_chacha20_block_exact` — RFC 8439 §2.3.2 64-byte ChaCha20 block vector.
10. `rfc8439_poly1305_vector_exact` — RFC 8439 §2.5.2 Poly1305 MAC vector.
11. `rfc8439_aead_seal_open_exact` — RFC 8439 §2.8.2 full 114-byte Sunscreen AEAD vector.
12. `crypto_ct_airlock_sound` — structural conjunction soundness of `checkCryptoCtStream`.
13. `crypto_ct_airlock_rejects_hw_div` — concrete rejection witness on a flagged `DIV` entry.
14. `crypto_allowlist_rejects_unlisted_and_nonvol` *(new in v0.2.0)* — fail-closed instruction-class allow-list rejects `DIV`, FP, gather/scatter, bit-scan, unknown ops, and Win64 non-volatile `XMM`/`YMM`/`ZMM 6..15` indices.

**Explicit Trust Boundary:** Full x86-64 ISA bisimulation between the Lean spec and emitted machine code and microarchitectural timing/power side channels are outside the Lean proof and are instead audited via executable airlocks (`checkCryptoMachineCodeAirlock`, `EvexAirlock`, `RawByteAirlock`, `ContainerPE`/`ContainerELF` W^X checks) and the 9-suite live verification harness.

---

## `v0.2.0` Security Audit Hardening Changelog

Closes findings from the independent security & ABI audit of commit `38faa19`:

| Audit ID | Area | Resolution in `v0.2.0` |
|---|---|---|
| **H1** | Runtime CPUID / Fallbacks | Added cached `tant_cpu_features()` (`CPUID` leaves 0/1/7 + `OSXSAVE` + `XGETBV(0) & 0xE6 == 0xE6`) with automatic scalar ChaCha20 and baseline `mul r64` Poly1305 fallbacks (~0.3 ns L1-cached hit after first call). |
| **H2** | Reproducibility Framing | Explicitly documented packaging scope (native artifact + spec + proof-receipt release; parent compiler repo holds `tantc.exe` & shared `Tant.*` modules). |
| **H3** | Win64 `.pdata`/`.xdata` Unwind | Emitted exact `UNWIND_CODE` entries (`UWOP_ALLOC_SMALL`/`LARGE` + 8× `UWOP_PUSH_NONVOL`) for **all 9 functions** (6 exported + 3 internal Poly1305 helpers). Live-verified `9/9 PASS` via `RtlLookupFunctionEntry` + `RtlVirtualUnwind`. |
| **H4** | Airlock & Claim Precision | Converted `checkCryptoMachineCodeAirlock` to a fail-closed instruction allow-list + `XMM`/`YMM`/`ZMM 6..15` guard; tightened comments & `README.md`; added 3 zero-axiom roots (`14/14` total); disclosed `nat_extension`/`string_extension`. |
| **M1** | 32-Bit Counter Wraparound | Added runtime overflow checks (`rc = 2`) in `tant_chacha20_xor`, `tant_aead_seal`, and `tant_aead_open` (`TANT_MAX_AEAD_BYTES` = 256 GiB - 64 B). |
| **M2** | Buffer Aliasing Safety | Rejected all partial overlaps and output-vs-`key`/`nonce`/`aad`/`tag16` overlaps with `rc = 4` while preserving exact in-place and `pt_out == expected_tag16`. |
| **M3** | Register Secret Hygiene | Explicitly zeroized all 22 volatile ZMMs (`zmm0..5`, `zmm16..31`) before `vzeroupper` and scratch GPRs (`rcx`, `rdx`, `r8..r11`) before return. Live-verified `ZMM0..5/16..31 == 0` (`1,408/1,408` zero bytes). |
| **M4** | C ABI Header, NULL & `.def` | Added NULL checks (`rc = 3`, preserving NULL-with-0-len), direct prototypes, size/status constants, full aliasing/CPUID docs in `include/tant_chacha20_poly1305.h`, and `dist/tant_chacha20_poly1305.def`. |
| **M5** | Binary Hardening & `verify.sh` | Added Linux `endbr64` CET entry pads, `DT_FLAGS = DF_BIND_NOW`, PE `MinorImageVersion = 92`, and proof-replay support in `verify.sh`. *(ELF `.eh_frame`/`DT_GNU_HASH` and PE `GUARD_CF` remain future roadmap items.)* |
| **M6** | CLI Bugs & AVX-512 Tamper Tests | Checked all `malloc()`s, non-zero exit on missing flags, binary-safe `--hex` output & ASCII escaping, endian-independent `store_le64`, **0 warnings** under `-Wall -Wextra -Wpedantic -Wshadow -Wconversion -Werror`, and added Suites 7–9 (0/1024/1088/2048/2500 B AVX-512 tamper + 64B guard canaries, safety contracts, unwind & ZMM check). |
| **L1** | Benchmark Parity & Sync | Synced README verbatim to committed logs, added `volatile` sink, upgraded C baseline to Radix-$2^{64}$, and noted SIMD baseline context. |
| **L2** | Fast Fail-Closed Zeroization | Upgraded `tant_aead_open` auth-failure `pt_out` zeroization to an 8-byte qword loop + byte tail. *(Register-resident scalar ChaCha20 & AVX-512 Poly1305 remain Phase 3 perf work.)* |
| **L3** | Hygiene, CI & Governance | Removed hardcoded author-local paths from `verify.ps1`, eliminated PowerShell stderr trace from `checkers_092_crypto14.log`, switched `bench_rust.rs` to `std::hint::black_box`, neutralized demo text, and added [`SECURITY.md`](SECURITY.md) & [`.github/workflows/ci.yml`](.github/workflows/ci.yml). |

---

## License

MIT License — see [`LICENSE`](LICENSE).
