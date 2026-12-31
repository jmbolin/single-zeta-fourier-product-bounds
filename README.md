# Unconditional Lower Bounds on Simple On-Line and Distinct Zeros of the Riemann Zeta Function via All-R Matrix-Valued Fourier Product-Ansatz Certificates (Zero RH)

* **Author:** Jason Matthew Bolin (ORCID: 0009-0003-6792-0370)
* **Affiliation:** JBOSI LLC, Independent Research Division, Stuart and Juno Beach, Florida, USA
* **Release:** v2.0.0 (December 31, 2026 — cumulative upgrade preserving all v1.0.0 Track 12 baselines)
* **License:** Apache License, Version 2.0 (see `LICENSE` and `NOTICE`)
* **Publication Gate Notice:** Passed three independent automated hostile audits (Track 11R, Track 12R, and Track 12B-R) plus deterministic Lean v4.35.0 + Mathlib kernel verification across 71 theorems (`0 sorry`, `0 admit`, `0` global `axiom` declarations). It is released openly for full community reproduction and is **pending external human peer review**.

## 1. Headline Unconditional Results (Single Riemann Zeta Function, Zero RH)

Without assuming the Riemann Hypothesis, any zero-density hypothesis, or any unproven prime-side Large Sieve estimate, we establish two new unconditional lower bounds for the non-trivial zeros of the Riemann zeta function `zeta(s)`.

### 1.1 Release v2.0.0 Two-Envelope Records (Theorem 2.4, `q(t) = sin(pi t)`, `12` Harmonics)

* **Distinct Zeros (Target 2, `2 x 2` Matrix-Valued Two-Envelope Product Ansatz, Historic 84.00% Barrier Broken):**
  * Exact certified rational bound: **`liminf_(T -> infinity) N_dist(T) / N(T) >= 21001117 / 25000000 = 84.00446800%`**.
  * Pure 256-bit FLINT/Arb lower endpoint: `84.0044701414%`.
  * Conservative Gevrey-2 `C^infty` interior-support taper (`eps = 10^(-12)`): `>= 84.0044701176% > 21001117 / 25000000`.
  * Improvement: **`+0.019380 pp`** rational (`+0.019382 pp` Arb) above v1.0.0 Track 12 (`83.98508800%`), and **`+0.104008 pp`** rational (`+0.104010 pp` Arb) above Knausgaard's October 6, 2026 record (`arXiv:2610.08965`, `1645064 / 1960733 = 83.90045968%`).
* **Simple and On-Line Zeros (Target 1, Scalar Two-Envelope Product Ansatz):**
  * Exact certified rational bound: **`liminf_(T -> infinity) N_on^(1)(T) / N(T) >= 33693909 / 50000000 = 67.38781800%`**.
  * Pure 256-bit FLINT/Arb lower endpoint: `67.3878201275%`.
  * Conservative Gevrey-2 `C^infty` interior-support taper (`eps = 10^(-12)`): `>= 67.3878201197% > 33693909 / 50000000`.
  * Improvement: **`+0.003998 pp`** rational (`+0.004000 pp` Arb) above v1.0.0 Track 12 (`67.38382000%`), and **`+0.033998 pp`** rational (`+0.034000 pp` Arb) above Knausgaard Oct 6, 2026 (`1669159 / 2478195 = 67.35382002%`).

### 1.2 Preserved v1.0.0 Track 12 Baselines (Single-Envelope Product Ansatz)

* **Simple and On-Line Zeros (Target 1, Scalar All-R Product Ansatz, `M = 10` Harmonics):**
  * Exact certified rational bound: `liminf_(T -> infinity) N_on^(1)(T) / N(T) >= 3369191 / 5000000 = 67.38382000%`.
  * Pure 256-bit FLINT/Arb lower endpoint: `67.3838202544%`.
  * Explicit Gevrey-2 `C^infty` interior-support taper (`eps = 10^(-12)`): `>= 67.3838202470% > 3369191 / 5000000`.
  * Improvement: **`+0.030000 percentage points`** strictly above Kristian Muri Knausgaard's October 6, 2026 record (`arXiv:2610.08965`, `1669159 / 2478195 = 67.35382002%`) and `+0.009727 pp` above our prior Track 11 scalar benchmark (`67374093 / 100000000 = 67.37409300%`).
* **Distinct Zeros (Target 2, `2 x 2` Matrix-Valued All-R Product Ansatz, `M = 8` Harmonics):**
  * Exact certified rational bound: `liminf_(T -> infinity) N_dist(T) / N(T) >= 1312267 / 1562500 = 83.98508800%`.
  * Pure 256-bit FLINT/Arb lower endpoint: `83.9850884296%`.
  * Explicit Gevrey-2 `C^infty` interior-support taper (`eps = 10^(-12)`): `>= 83.9850884034% > 1312267 / 1562500` (Weyl operator-norm safety margin `8,303x`).
  * Improvement: **`+0.084628 percentage points`** (`+0.08462832 pp`) for the exact certified rational `1312267 / 1562500` (`+0.08462875 pp`, or `+0.084629 pp`, for the pure 256-bit Arb lower endpoint `83.98508843%`) strictly above Knausgaard's October 6, 2026 record (`1645064 / 1960733 = 83.90045968%`) and `+0.074932 pp` above our prior Track 11 benchmark (`20977539 / 25000000 = 83.91015600%`).

## 2. Repository Structure (Pure Source, Zero Bundled Binaries or Caches)

No compiled `.dll`/`.so` binaries and no `.lake` build caches are bundled in this release. Every mathematical proof, exact rational certificate, verification script, audit report, and Lean 4 source file is included in plain text:

* `README.md`: Overview, headline bounds, repository map, reproducibility commands, AI disclosure, and publication gate notice.
* `PREPRINT_UNCONDITIONAL_SINGLE_ZETA_FOURIER_PRODUCT_BOUNDS.md`: Complete camera-ready technical manuscript in plain-text Markdown.
* `PREPRINT_UNCONDITIONAL_SINGLE_ZETA_FOURIER_PRODUCT_BOUNDS.tex`: Complete camera-ready LaTeX manuscript (`article` class, standard AMS/booktabs/hyperref/geometry packages only).
* `CLAIM_LEDGER.md`: Strictly tiered five-level epistemic ledger separating Lean kernel proofs, 256-bit Arb plus `__int128` C continuous certificates, analytic proofs, empirical sanity audits, and explicit non-claims.
* `CITATION.cff`, `LICENSE`, `NOTICE`: Apache-2.0 license, software citation metadata, upstream attributions, and AI-assisted research disclosure.
* `RELEASE_NOTES_v2.0.0.md`: Complete changelog, v2.0.0 records, hardening summary, and epistemic disclosure.
* `src/fourier_audit_t12b.c`: Hardened cross-platform freestanding C11 zero-float `__int128` Two-Envelope engine (`AUDIT_EXPORT` macro, `r_hi_int < 0`, `m_begin < 0`, and `NULL` guards; zero warnings on Windows, Linux, and macOS).
* `src/verify_certificate_t12b.py`: Standalone zero-trust pure 256-bit FLINT/Arb Two-Envelope verifier with portable compiler detection and CLI overrides (`python src/verify_certificate_t12b.py`).
* `src/validate_two_envelope_admissibility.py`: Pure 256-bit Arb validation of `q(t) = sin(pi t)`, `Q_2 = q * q_tilde`, universal decay, and zero interlacing.
* `certificates/track12b_certificate.json`: Exact rational v2.0.0 Two-Envelope certificates (`p_S`, `p_D`, 28-term Beurling-Selberg majorants, `b_int`/`c_int`, and `2 x 2` matrix `b*_int`/`c*_int`).
* `audit/TRACK12B_TWO_ENVELOPE_84_REPORT.md`, `audit/TRACK12BR_HOSTILE_TWO_ENVELOPE_AUDIT_REPORT.md`, `audit/hostile_audit_t12b.py`, and `audit/hostile_audit_t12b_results.json`: Complete Track 12B report and Track 12B-R zero-shared-code hostile referee audit harness and results (PASS, 0 fatal defects).
* `src/fourier_audit.c`: Preserved v1.0.0 freestanding C11 zero-float `__int128` continuous interval verification engine (SHA-256 `a6822b817b1c382380bc4dc15223ee3ab7fa36f154f1296e3ee97496b2108a13`), implementing exact 2-endpoint affine Taylor plus PSD-cone concavity plus Gershgorin `E_2` Sylvester PD verification with portable `EXPORT_API` symbol visibility across Windows, Linux, and macOS.
* `src/verify_certificate_t12.py`: Standalone zero-trust pure 256-bit FLINT/Arb verifier re-checking all six certification stages, worst-box zero-C-table cross-checks, and explicit `eps = 10^(-12)` Gevrey-2 `C^infty` tapers in roughly 31 to 37 seconds.
* `src/track12_optimizer_and_certifier.py`: Full end-to-end sparse interior-point optimizer and certificate generator (reproduces `certificates/track12_certificate.json` from scratch in roughly 5 minutes).
* `certificates/track12_certificate.json`: Exact rational coefficients (`p_S`, `p_D`, 28-term Beurling-Selberg majorants, scalar `b_int` and `2 x 2` matrix `b11_int, b12_int, b22_int` integers scaled by `10^9`, rational `delta`, `tau`, `rho`, `rho_1`, `rho_2`) and SHA-256 verification receipts.
* `audit/TRACK12_WORLD_RECORD_PUSH_REPORT.md`: Complete Track 12 engineering and certification report.
* `audit/TRACK12R_HOSTILE_MATRIX_AUDIT_REPORT.md`: Complete Track 12R hostile referee audit report (PASS).
* `audit/hostile_audit_t12.py` and `audit/hostile_audit_t12_results.json`: Zero-shared-code independent adversarial audit harness (fresh 64-point Arb Gauss-Legendre quadrature, orthogonal direct eigenvalue certification on top-120 tightest boxes, 7 synthetic C trap tests, and 10,000 random `{1, 2}` ensembles) plus archived JSON output.
* `lean4/`: Complete Lean v4.35.0 + Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization covering 71 audited theorems (`0 sorry`, `0` global axioms): all 51 v1.0.0 Track 13 modules (`HuberInequality`, `ProductAnsatz`, `SideConditions`, `WorldRecordBounds`) plus 20 new Track 13B Two-Envelope theorems (`TwoEnvelopeAnsatz.lean`, `WorldRecordBounds2Env.lean`), `VerifyAxioms.lean`, `LEAN4_TRACK13B_TWO_ENVELOPE_RECEIPT.md`, and `verify_axioms_output.txt`.
* `SHA256SUMS.txt`: Alphabetical POSIX-path SHA-256 manifest covering every payload file in this release.

## 3. Step-by-Step Reproducibility Guide

### 3.1 Verify Package Checksums

On Linux/macOS:
```sh
sha256sum -c SHA256SUMS.txt
```

On Windows PowerShell:
```powershell
Get-Content SHA256SUMS.txt | ForEach-Object {
  $parts = $_ -split '  ', 2
  $actual = (Get-FileHash -LiteralPath $parts[1] -Algorithm SHA256).Hash.ToLower()
  if ($actual -ne $parts[0]) { throw "Mismatch: $($parts[1])" }
}
Write-Output "ALL SHA256SUMS VERIFIED"
```

### 3.2 Part A: Compile `src/fourier_audit.c` and Run the 33-Second Zero-Trust Pure-Arb Verifier

**Prerequisites:** Python 3.10+ with `python-flint>=0.9.0` (256-bit Arb) and `numpy` (plus `scipy>=1.14` only if re-running `track12_optimizer_and_certifier.py`), and a C11 compiler with `__int128` support (Clang 23.1.0 or GCC on 64-bit x86_64/arm64).

1. **Compile the freestanding zero-float C11 engine (from the repository root):**
   * Linux (`clang` or `gcc`):
     ```sh
     clang -O3 -march=native -Wall -Wextra -fPIC -shared -o src/libfourier_audit.so src/fourier_audit.c
     ```
     (or `gcc -O3 -march=native -Wall -Wextra -fPIC -shared -o src/libfourier_audit.so src/fourier_audit.c`).
   * macOS (`clang`):
     ```sh
     clang -O3 -march=native -Wall -Wextra -fPIC -shared -o src/libfourier_audit.dylib src/fourier_audit.c
     ```
   * Windows with standard LLVM Clang or MinGW-w64 GCC on `PATH`:
     ```powershell
     clang -O3 -march=native -Wall -Wextra -shared -o src/fourier_audit.dll src/fourier_audit.c
     ```
     (or `gcc -O3 -march=native -Wall -Wextra -shared -o src/fourier_audit.dll src/fourier_audit.c`).
   * Windows with Lean v4.35.0 bundled Clang 23.1.0 (explicitly passing its bundled clang headers and runtime library directory):
     ```powershell
     $tc = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.35.0"
     & "$tc\bin\clang.exe" -O3 -march=native -Wall -Wextra -shared "-I$tc\include\clang" "-L$tc\lib" -o src/fourier_audit.dll src/fourier_audit.c
     ```
2. **Run `src/verify_certificate_t12.py` directly from the repository root (zero file copying required):**
   `src/verify_certificate_t12.py` automatically resolves `certificates/track12_certificate.json`, `src/fourier_audit.c`, and the compiled platform shared library (`fourier_audit.dll` on Windows, `libfourier_audit.so` / `fourier_audit.so` on Linux, `libfourier_audit.dylib` / `fourier_audit.dylib` on macOS), strictly enforces the immutable C source SHA-256 (`compiled_engine.src_sha256`), and logs the locally compiled shared library SHA-256 for traceability (pass `--strict-binary-sha256` to enforce an exact reference binary match, or `--cert` / `--src` / `--lib` to override paths):
   ```sh
   python src/verify_certificate_t12.py
   ```
   Expected result: exit code `0` in approximately `31` to `37` seconds, certifying `N_on^(1)/N >= 3369191/5000000 = 67.38382000%` (Gevrey-2 `C^infty` taper `>= 67.3838202470%`) and `N_dist/N >= 1312267/1562500 = 83.98508800%` (Gevrey-2 `C^infty` taper `>= 83.9850884034%`).

### 3.3 Part B: Run the Independent Zero-Shared-Code Hostile Audit (`audit/hostile_audit_t12.py`)

`audit/hostile_audit_t12.py` resolves `certificates/track12_certificate.json`, `src/fourier_audit.c`, and the compiled platform shared library directly from the release tree with zero file copying. By default it prints the complete verification summary without overwriting the tracked `audit/hostile_audit_t12_results.json` so `SHA256SUMS.txt` remains intact on replay (pass `--output <path>` to save a replay JSON, or `--cert` / `--src` / `--lib` / `--strict-binary-sha256` as needed):

```sh
python audit/hostile_audit_t12.py
```

Expected result: exit code `0`, `TRACK 12R HOSTILE AUDIT VERDICT: PASS`, executing all six hostile audit stages (integrity plus 7 C trap tests, fresh 64-point Arb Gauss-Legendre cross-checks, Beurling-Selberg audit, top-120 orthogonal pure-Arb direct eigenvalue certification, Gevrey-2 Weyl taper audit, and 10,000 random `{1, 2}` ensembles) in approximately `124` to `135` seconds and matching every mathematical metric in `audit/hostile_audit_t12_results.json`.

### 3.4 Part C: Build and Verify the Lean v4.35.0 + Mathlib Formalization (`lean4/`)

**Prerequisites:** `elan` with Lean toolchain `leanprover/lean4:v4.35.0` (automatically selected by `lean4/lean-toolchain`). On Windows, clone or extract `lean4/` to a short directory path (for example `C:\t13`) to stay well below Windows `MAX_PATH` limits inside `.lake/packages/mathlib`.

```sh
cd lean4
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

Expected result:
* `lake build`: exit code `0`, `0` errors, `0` warnings across all 5 modules (`Track13.HuberInequality`, `Track13.ProductAnsatz`, `Track13.SideConditions`, `Track13.WorldRecordBounds`, `Track13`).
* `lake env lean VerifyAxioms.lean`: exit code `0`, printing all 51 audited theorem types and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` (`50` theorems on `[propext, Classical.choice, Quot.sound]` and `cluster_pair_density_nat` on `[propext, Quot.sound]`), matching `lean4/verify_axioms_output.txt`.

## 4. Transparent AI-Assisted Mathematical Engineering Disclosure

Mathematical optimization, formulation of the `2 x 2` matrix-valued all-`R` Fourier product ansatz (Theorem 2.3), C11 `__int128` affine-Taylor plus Gershgorin kernel design, zero-shared-code adversarial audit harness construction, and Lean v4.35.0 proof scripting were carried out by Jason Matthew Bolin using AI assistance (Google Gemini and Antigravity agent orchestration). No mathematical claim rests on trusting an AI system or floating-point solver: every numerical bound is independently certified from exact rational coefficients by deterministic 256-bit FLINT/Arb ball arithmetic and zero-float `__int128` C11 code, cross-audited by an independent zero-shared-code harness, and all algebraic, matrix-trace, convex, Sylvester/Gershgorin, side-condition, and rational certificate reductions are deterministically verified by the Lean v4.35.0 kernel.
