# Tant RFC 8439 ChaCha20-Poly1305 AEAD (`v0.3.0` — AVX-512 IFMA + Round-2 Audit Complete)

**Native Win64 PE32+ `.dll` (`20,480 B`, 0 external imports) and Linux ELF64 `.so` (`29,336 B`, 0 `NEEDED` libs, CET `IBT + SHSTK`) emitted directly from Lean 4.37.0 by `tantc.exe` — zero LLVM, zero GCC/MSVC/assembler/linker, zero OpenSSL, zero Windows `bcrypt.dll`, zero Python `hashlib` in the library build path.**

**Performance highlight (`v0.3.0`):** Single-threaded **18.69 GB/s Poly1305** (8-lane AVX-512 IFMA 44/44/42-bit radix) and **4.94 GB/s AEAD Seal** (Win64 `.dll`) / **4.86 GB/s AEAD Seal** (Linux `.so`), beating **OpenSSL 3.0.13** (`EVP_chacha20_poly1305`) at every tested size from **64 B (+55.9%)** to **1 MiB (+4.9%)** on the same CPU while enforcing all runtime safety contracts and passing `22/22` literal `[]` zero-axiom proofs (`string_extension: false`) replayed live in CI via `con-ron --verified`.

> **Packaging Scope Note (Reproducibility Transparency):** This repository is a **self-contained native binary + formal specification + proof-receipt artifact package** containing the `.tnt` contract, the ChaCha20-Poly1305 Lean specification and x86-64 emitter ([`lean/`](lean/)), the emitted `.dll`/`.so`/`.def` artifacts ([`dist/`](dist/)), the C99 9-suite verifier/benchmark CLI ([`src/tant_aead_cli.c`](src/tant_aead_cli.c)), the Safe Rust benchmark baseline ([`bench/bench_rust.rs`](bench/bench_rust.rs)), and the independently replayable zero-axiom proof export ([`receipt/`](receipt/)). The parent Tant compiler binary (`tantc.exe`) and its 7 shared compiler/container/decoder Lean modules (`Tant.SSA.Arith`, `Tant.TV.DecodeX64`, `Tant.PCHO.RawByteAirlock`, `Tant.PCHO.EvexAirlock`, `Tant.LangV3.ContainerPE`, `Tant.LangV3.ContainerELF`, `Tant.TV.Sha256`) live in the main Tant compiler repository and are not bundled here; third parties can independently audit the shipped binaries, reproduce `.text` from `lean/EmitChaCha20Poly1305.lean`, run the C/Rust harnesses, and replay the committed NDJSON proof export with `nanoda_bin` / `con-ron` / `lean4lean` / `leanchecker` / `con-leche`.

---

## Quick Verification (One Command)

**Windows x64** (runs SHA-256 integrity check, all **9 live verification suites** including `RtlVirtualUnwind` on 9/9 functions + live `ZMM0..5`/`ZMM16..31 == 0` residue check + `R1–R3` overlap checks, throughput benchmark, tamper demo, and optional proof replay):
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
  --nonce 070000004041424344454647 --aad "hdr-v3" --pt "Hello from Tant AEAD!"

# Decrypt & verify (pass --hex for binary-safe hex plaintext output)
.\bin\tant_aead_cli.exe --lib dist\tant_chacha20_poly1305.dll --open `
  --key 808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f `
  --nonce 070000004041424344454647 --aad "hdr-v3" --ct <HEX_CT> --tag <HEX_TAG> --hex
```

---

## Live Benchmark Results (Exact Committed Logs)

### 1. Head-to-Head vs. OpenSSL 3.0.13 (Linux ELF64 `.so`, Single-Threaded)

Measured on the same pinned CPU core (`AMD Ryzen 5 7500X3D`, Zen 4, AVX-512 + AVX-512 IFMA + BMI2, WSL2 Ubuntu, `OpenSSL 3.0.13 30 Jan 2024`, 12-byte AAD, 11 rounds, medians in GB/s, with 900/900 seal/open/reject parity cases checked before timing). Every number below matches [`receipt/openssl_h2h_093.log`](receipt/openssl_h2h_093.log) verbatim:

| Payload | Tant `v0.2.0` (`092`) | OpenSSL 3.0.13 (`EVP-hot`) | OpenSSL 3.0.13 (`EVP-key`) | **Tant `v0.3.0` (`093`)** | **`v0.3.0` vs. Faster OpenSSL** |
|---|---:|---:|---:|---:|---:|
| **64 B** | 0.247 GB/s | 0.191 GB/s | 0.172 GB/s | **0.298 GB/s** | **1.559x (+55.9%)** |
| **256 B** | 0.401 GB/s | 0.716 GB/s | 0.645 GB/s | **0.972 GB/s** | **1.358x (+35.8%)** |
| **1,023 B** | 0.479 GB/s | 1.592 GB/s | 1.502 GB/s | **1.787 GB/s** | **1.123x (+12.3%)** |
| **1 KiB** | 1.835 GB/s | 2.118 GB/s | 1.968 GB/s | **2.401 GB/s** | **1.133x (+13.3%)** |
| **16 KiB** | 2.449 GB/s | 4.312 GB/s | 4.286 GB/s | **4.579 GB/s** | **1.062x (+6.2%)** |
| **64 KiB** | 2.482 GB/s | 4.563 GB/s | 4.554 GB/s | **4.836 GB/s** | **1.060x (+6.0%)** |
| **1 MiB** | 2.489 GB/s | 4.617 GB/s | 4.630 GB/s | **4.857 GB/s** | **1.049x (+4.9%)** |

### 2. Native Win64 `.dll` vs. C99 Clang `-O2` & Safe Rust `-O3 -C target-cpu=native`

Measured single-threaded on Windows 11 x64 on the same `AMD Ryzen 5 7500X3D` (Zen 4, AVX-512 + AVX-512 IFMA + BMI2). Every number below matches [`receipt/tant_093_crypto_silicon.log`](receipt/tant_093_crypto_silicon.log) and [`receipt/bench_rust_093.log`](receipt/bench_rust_093.log) verbatim:

| Payload | Tant ChaCha20 | Tant Poly1305 | Tant AEAD Seal | Tant AEAD Open | C99 Clang `-O2` (Radix-$2^{64}$) | Safe Rust `-O3 -C target-cpu=native` (Radix-$2^{64}$) | Speedup vs. C-R64 / Safe Rust |
|---|---:|---:|---:|---:|---:|---:|---:|
| **64 B** | 0.54 GB/s | 1.89 GB/s | **0.28 GB/s** | 0.17 GB/s | 0.24 GB/s | 0.29 GB/s | **1.13x** / 0.97x |
| **1 KiB** | 5.87 GB/s | **8.49 GB/s** | **2.41 GB/s** | 2.04 GB/s | 0.56 GB/s | 0.50 GB/s | **4.32x / 4.82x** |
| **16 KiB** | 6.67 GB/s | **17.37 GB/s** | **4.53 GB/s** | 4.51 GB/s | 0.50 GB/s | 0.52 GB/s | **9.03x / 8.71x** |
| **64 KiB** | 6.49 GB/s | **18.37 GB/s** | **4.80 GB/s** | 4.80 GB/s | 0.57 GB/s | 0.54 GB/s | **8.46x / 8.89x** |
| **1 MiB** | 6.71 GB/s | **18.69 GB/s** | **4.94 GB/s** | 4.87 GB/s | 0.60 GB/s | 0.52 GB/s | **8.21x / 9.50x** |

*What changed in `v0.3.0`:*
- **8-lane AVX-512 IFMA Poly1305 (`vpmadd52luq`/`vpmadd52huq`, 44/44/42-bit radix, paired-octet reduction):** lifted bulk Poly1305 from ~4.2 GB/s to **18.69 GB/s** (~4.4x faster), with automatic runtime fallback to BMI2 `mulx` or baseline x86-64 `mul r64` on non-IFMA CPUs.
- **Scheduled 4-column AVX-512 ChaCha20 + partial-batch (`128..1023 B`) vector path:** precomputes invariant round-1 columns 1..3 and vectorizes partial batches down to 128 B with padded-lane counter safety.
- **Single-pass short-message (`64..960 B`) vectorized `tant_aead_seal`:** computes the Poly1305 one-time key (lane 0) and payload keystream (lanes 1..15) in one AVX-512 pass.

---

## C ABI & Runtime Safety Contracts

See [`include/tant_chacha20_poly1305.h`](include/tant_chacha20_poly1305.h) (direct prototypes + dynamic-load typedefs) and [`dist/tant_chacha20_poly1305.def`](dist/tant_chacha20_poly1305.def) for Windows import library generation (`lib /def:dist\tant_chacha20_poly1305.def /machine:x64`).

| Export | Behavior & Safety Contract |
|---|---|
| `tant_cpu_features()` | Probes `CPUID` (leaves 0, 1, 7) + `OSXSAVE` + `XGETBV(0) & 0xE6 == 0xE6` once, caches `(mask \| 0x100)` atomically in non-executable `.data`, returns bitmask (`bit 0 = BMI2`, `bit 1 = AVX512F OS-enabled`, `bit 2 = AVX512IFMA OS-enabled`). All 5 runtime dispatch states (`0x100`, `0x101`, `0x102`, `0x103`, `0x107`) + cold probe live-verified byte-identical against RFC 8439. |
| `tant_chacha20_block` | RFC 8439 §2.3 64-byte block. Returns `0` (`TANT_OK`) or `3` (`TANT_ERR_NULL_POINTER`). |
| `tant_chacha20_xor` | RFC 8439 §2.4 stream XOR. Cached AVX-512F fast path (`len >= 128`) with automatic scalar fallback. Rejects 32-bit counter wraparound (`rc=2`), invalid NULLs (`rc=3`), partial `src`/`dst` overlaps (`rc=4`; exact `src == dst` allowed), AND `dst` overlapping `key32` or `nonce12` (`rc=4`). Scrubs `zmm0..5`, `zmm16..31`, stack buffers, and scratch GPRs before return. |
| `tant_poly1305_mac` | RFC 8439 §2.5 16-byte MAC over $\mathbb{F}_{2^{130}-5}$. Cached 8-lane AVX-512 IFMA bulk path with automatic BMI2 `mulx` and baseline x86-64 `mul r64` fallbacks. |
| `tant_aead_seal` | RFC 8439 §2.8 encrypt-then-MAC (single-pass short-message AVX-512 fast path for `64..960 B` + bulk AVX-512/IFMA path). Enforces 256 GiB cap (`TANT_MAX_AEAD_BYTES`, `rc=2`), NULL rules (`rc=3`), and full overlap rejection (`rc=4`; exact `pt == ct` allowed; `ct` or `tag16` overlapping `key`/`nonce`/`aad`/`pt` or each other rejected). |
| `tant_aead_open` | RFC 8439 §2.8 authenticate-then-decrypt. Constant-time 16-byte tag compare; on mismatch (`rc=1`), fast 8-byte qword zeroizes `pt_out[0..ct_len-1]` before returning. Exact `ct == pt_out` and exact `pt_out == expected_tag16` allowed; partial overlaps including partial `pt_out` vs `expected_tag16` rejected (`rc=4`). |

---

## Formal Verification Scope (`22 / 22` Zero-Axiom Roots, `string_extension: false`)

[`receipt/tant_093_chacha20_poly1305_22roots.ndjson`](receipt/tant_093_chacha20_poly1305_22roots.ndjson) exports all **22 standalone Lean 4.37.0 proof roots** (`546` declarations, `0` axioms, `0` `quot`, `0` `opaque`, `0` `strVal`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`), verified by **6 independent external checkers** (see [`receipt/checkers_093_crypto22.log`](receipt/checkers_093_crypto22.log)) and replayed continuously in GitHub Actions CI (`verify-proofs` job):
- `nanoda_bin` (`permitted_axioms: []`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, **`string_extension: false`**)
- `leanchecker` & `leanchecker-paranoid`
- `lean4lean` (`546 declarations`)
- `con-ron --verified` (`546 declarations`, also run live on every push in `.github/workflows/ci.yml`)
- `con-leche --verified` (`546 declarations`)

**Exact scope of all 22 roots in [`lean/ChaCha20Poly1305.lean`](lean/ChaCha20Poly1305.lean):**
1. `chacha20_xor_involution` — universal double-XOR involution on equal-length `Byte8` lists.
2. `ct_tag_eq_sound` — functional equivalence of full-length accumulator `ctTagEq a b = true <-> a = b`.
3. `aead_seal_open_roundtrip` — universal pure-spec AEAD seal/open roundtrip.
4. `aead_open_tamper_fail_closed` — pure-spec `aeadOpenB` returns `none` for any mismatched tag (native `pt_out` zeroization is empirically verified by suites 5 & 7).
5. `poly1305_mod_p_fold_exact` — algebraic folding identity `lo + hi * (p + 5) = (lo + hi * 5) + hi * p` for `p = 2^130 - 5`.
6. `poly1305_radix64_limb_bounds_exact` — exact worst-case non-overflow bounds for every intermediate register in Radix-$2^{64}$ Poly1305 (`h_out < 2p`).
7. `byte8_nat_roundtrip_all_256` — exhaustive all-256 `Byte8 <-> Nat` roundtrip bridge.
8. `byte8_xor_bridge_universal` *(new in v0.3.0)* — **universal `∀ a b : Byte8, byte8ToNat (byte8Xor a b) = xor8 (byte8ToNat a) (byte8ToNat b)`** covering all 65,536 byte pairs with 0 axioms.
9. `ifma_paired_octets_exact` *(new in v0.3.0)* — universal paired-octet Poly1305 fusion identity `((h + m) * r^8 + n) * r^8 = (h + m) * r^16 + n * r^8`.
10. `ifma_final_weights_exact` *(new in v0.3.0)* — final-octet `VPUNPCK` lane-weight permutation `[8,4,7,3,6,2,5,1]` and `storedAt` power ordering `[1..8]`.
11. `ifma_carry44_exact` *(new in v0.3.0)* — universal 44-bit IFMA column carry identity (`2^52 = 2^44 * 2^8`).
12. `ifma_carry42_exact` *(new in v0.3.0)* — universal 42-bit top IFMA column carry identity (`2^52 = 2^42 * 2^10`).
13. `ifma_operands_fit_exact` *(new in v0.3.0)* — 52-bit IFMA operand upper-bound verification (`< 2^46`, `< 2^49 < 2^52`).
14. `ifma_bounded_product` *(new in v0.3.0)* — universal product bound `x <= 2^46 ∧ y <= 2^49 -> x * y <= 2^95`.
15. `ifma_carry_budget_exact` *(new in v0.3.0)* — 64-bit carry-chain non-overflow and 8-lane sum budget for 44/44/42-bit IFMA reduction.
16. `rfc8439_quarter_round_exact` — RFC 8439 §2.1.1 Quarter Round vector.
17. `rfc8439_chacha20_block_exact` — RFC 8439 §2.3.2 64-byte ChaCha20 block vector.
18. `rfc8439_poly1305_vector_exact` — RFC 8439 §2.5.2 Poly1305 MAC vector.
19. `rfc8439_aead_seal_open_exact` — RFC 8439 §2.8.2 full 114-byte Sunscreen AEAD vector.
20. `crypto_ct_airlock_sound` — structural conjunction soundness of `checkCryptoCtStream`.
21. `crypto_ct_airlock_rejects_hw_div` — concrete rejection witness on a flagged `DIV` entry.
22. `crypto_allowlist_rejects_unlisted_and_nonvol` — algebraic `CryptoOpClass` / `Nat` fail-closed allow-list theorem (deliberately kept string-free so the exported NDJSON requires `string_extension: false`; runtime string-to-op enforcement is checked by `checkCryptoMachineCodeAirlock`).

**Explicit Trust Boundary:** Full x86-64 ISA bisimulation between the Lean spec and emitted machine code and microarchitectural timing/power side channels are outside the Lean proof and are instead audited via executable airlocks (`checkCryptoMachineCodeAirlock`, `EvexAirlock`, `RawByteAirlock`, `ContainerPE`/`ContainerELF` W^X checks) and the 9-suite live verification harness.

---

## `v0.3.0` Changelog (Round-2 Audit Closure + OpenSSL-Beating IFMA Upgrade)

Closes **every remaining finding (`R1–R4`, `F1`, + CI proof replay)** from the independent Round-2 audit of `v0.2.0` (`9bd1528`), while upgrading bulk AEAD throughput by ~2x:

| Item | Area | Resolution in `v0.3.0` |
|---|---|---|
| **R1** | `tant_chacha20_xor` overlap | Rejected `dst` overlapping `key32` or `nonce12` with `rc = 4` (`TANT_ERR_OVERLAP`) before entering AVX-512/scalar loops; regression-tested in Suite 8 and Linux Python fallback. |
| **R2** | `tant_aead_seal` `tag16` overlap | Rejected `tag16` overlapping `key32`, `nonce12`, `aad`, or `pt` with `rc = 4`; regression-tested in Suite 8 and Linux Python fallback. |
| **R3** | `tant_aead_open` partial tag overlap | Rejected partial `pt_out` overlap with `expected_tag16` (`rc = 4`) while preserving exact `pt_out == expected_tag16` (`rc = 0`); regression-tested in Suite 8 and Linux Python fallback. |
| **R4** | Linux ELF64 CET IBT/SHSTK note | Added 32-byte `.note.gnu.property` (`GNU_PROPERTY_X86_FEATURE_1_IBT \| SHSTK = 0x3`) + `PT_GNU_PROPERTY (0x6474e553)` program header to `dist/tant_chacha20_poly1305.so`, asserted via `readelf -W -l -n` in CI. |
| **F1** | Proof-scope precision | Added universal 65,536-pair `byte8_xor_bridge_universal` + 7 zero-axiom IFMA/lane-order/carry proofs (`22/22` roots total); locked `nanoda_093_relative.json` to `"string_extension": false` (0 `strVal` entries in NDJSON). |
| **CI** | Live Proof Replay | Added `verify-proofs` job in `.github/workflows/ci.yml` auditing 0 `axiom`/`quot`/`opaque`/`strVal` + all 22 root names and running upstream `leanprover/con-ron --verified` on every commit. |
| **Perf** | AVX-512 IFMA + Short-Msg AEAD | Integrated 8-lane AVX-512 IFMA Poly1305 (`18.69 GB/s`), scheduled 4-column AVX-512 ChaCha20 with `128..1023 B` partial batches, single-pass `64..960 B` vectorized `tant_aead_seal`, and public `TANT_CPU_FEATURE_AVX512IFMA` (`1 << 2`) with all 5 runtime fallback modes live-verified. |

*(Prior `v0.2.0` hardening — `H1–H4`, `M1–M6`, `L1–L3` — remains intact and regression-tested in Suites 1–9 and CI.)*

---

## License

MIT License — see [`LICENSE`](LICENSE).
