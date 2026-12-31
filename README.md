# Unconditional Lower Bounds on Simple On-Line (>=67.387818%) and Distinct (>=84.004468%) Zeros of the Riemann Zeta Function via All-R Two-Envelope Matrix-Valued Fourier Product-Ansatz Certificates (Zero RH)

* **Author:** Jason Matthew Bolin (ORCID: 0009-0003-6792-0370)
* **Affiliation:** JBOSI LLC, Independent Research Division, Stuart and Juno Beach, Florida, USA
* **Release:** v2.0.0 (December 31, 2026; Zenodo Concept DOI `10.5281/zenodo.25841206`, superseding v1.0.0 DOI `10.5281/zenodo.25841207`)
* **Repository:** `https://github.com/jmbolin/single-zeta-fourier-product-bounds`
* **License:** Apache License, Version 2.0 (see `LICENSE` and `NOTICE`)
* **Publication Gate Notice:** Passed independent zero-shared-code automated hostile referee audit (Track 12B-R PASS, 6/6 checkpoints, 9/9 synthetic C traps including hardened input-guard checks) plus deterministic Lean v4.35.0 + Mathlib kernel verification across **85 / 85** theorems (`--wfail`, `0` errors, `0` warnings, `0 sorry`, `0 admit`, `0` global `axiom` declarations, strictly `[propext, Classical.choice, Quot.sound]`). Released openly for full community reproduction and **pending external human peer review**. Neither this release nor any prior version assumes or claims to prove the Riemann Hypothesis.

## 1. Headline Unconditional Results (Single Riemann Zeta Function, Zero RH)

Without assuming the Riemann Hypothesis, any zero-density hypothesis, or any unproven prime-side Large Sieve estimate, Theorem 2.4 (Two-Envelope All-R Fourier Product Ansatz with odd interlaced auxiliary profile `q(t) = sin(pi t)`, `qhat(u) = +i * 4 u cos(pi u) / (pi (4 u^2 - 1))`, `qhat(0) = 0`, and mandatory terminal tail `c_K = 0`) breaks the historic `84.00%` unconditional distinct-zero barrier on the single Riemann zeta function `zeta(s)`:

* **Distinct Zeros (Target 2, `2 x 2` Matrix-Valued Two-Envelope Product Ansatz, `12` Harmonics, `> 84.00%` Barrier Broken):**
  * Exact certified rational bound: **`liminf_(T -> infinity) N_dist(T) / N(T) >= 21001117 / 25000000 = 84.00446800%`**.
  * Pure 256-bit FLINT/Arb lower endpoint: `84.0044701414%`.
  * Explicit Gevrey-2 `C^infty` interior-support taper (`eps = 10^(-12)`): `>= 84.0044701178%` (`>= 84.0044701176%` under conservative naive `|s - t| <= 1` taper bound), strictly above `21001117 / 25000000`.
  * Improvement: **`+0.104008 pp`** exact rational (`+0.104010 pp` Arb) strictly above Kristian Muri Knausgaard's October 6, 2026 record (`arXiv:2610.08965`, `1645064 / 1960733 = 83.90045968%`) and **`+0.019380 pp`** exact rational (`+0.019382 pp` Arb) strictly above our v1.0.0 release (`DOI 10.5281/zenodo.25841207`, `1312267 / 1562500 = 83.98508800%`).
* **Simple and On-Line Zeros (Target 1, Scalar Two-Envelope Product Ansatz, `12` Harmonics):**
  * Exact certified rational bound: **`liminf_(T -> infinity) N_on^(1)(T) / N(T) >= 33693909 / 50000000 = 67.38781800%`**.
  * Pure 256-bit FLINT/Arb lower endpoint: `67.3878201275%`.
  * Explicit Gevrey-2 `C^infty` interior-support taper (`eps = 10^(-12)`): `>= 67.3878201200%` (`>= 67.3878201197%` under conservative naive taper bound), strictly above `33693909 / 50000000`.
  * Improvement: **`+0.033998 pp`** exact rational (`+0.034000 pp` Arb) strictly above Knausgaard Oct 6, 2026 (`1669159 / 2478195 = 67.35382002%`) and **`+0.003998 pp`** exact rational (`+0.004000 pp` Arb) strictly above our v1.0.0 release (`3369191 / 5000000 = 67.38382000%`).

## 2. Repository Structure (100% Pure Source, Zero Bundled Binaries or Caches)

No compiled `.dll`, `.so`, or `.dylib` binaries and no `.lake` build caches or `__pycache__` directories are bundled in this release. Every verification script compiles `src/fourier_audit_t12b.c` into an isolated temporary directory so running any verifier leaves the repository tree 100% untouched and preserves `SHA256SUMS.txt`:

* `README.md`: Overview, headline v2.0.0 bounds, repository map, reproducibility guide, AI-assisted engineering disclosure, and publication gate notice.
* `CLAIM_LEDGER_SINGLE_ZETA_v2.md`: Strictly tiered five-level epistemic ledger separating Lean v4.35.0 kernel proofs (85/85 theorems), pure 256-bit Arb plus hardened `__int128` C11 certificates, analytic proofs, adversarial sanity audits, and explicit non-claims.
* `CITATION.cff`, `LICENSE`, `NOTICE`: Apache-2.0 license, software citation metadata (`doi: 10.5281/zenodo.25841206`), upstream attributions, and AI-assisted research disclosure.
* `paper/PREPRINT_UNCONDITIONAL_SINGLE_ZETA_TWO_ENVELOPE_v2.md` and `paper/PREPRINT_UNCONDITIONAL_SINGLE_ZETA_TWO_ENVELOPE_v2.tex`: Complete camera-ready v2.0.0 technical manuscript in plain-text Markdown and LaTeX (`article` class, standard AMS/booktabs/hyperref/geometry packages).
* `src/fourier_audit_t12b.c`: Hardened cross-platform freestanding C11 zero-float `__int128` Two-Envelope continuous interval verification engine (`EXPORT_API` under `#ifdef _WIN32`, defensive `r_hi_int < 0`, `m_begin < 0`, `m_begin >= m_end`, and `NULL` pointer guards across all 3 kernels; compiles with 0 warnings under portable `-O3 -Wall -Wextra -Werror` flags with zero host-specific ISA flags).
* `certificates/track12b_certificate.json`: Pure-source exact rational v2.0.0 Two-Envelope certificates (`p_S`, `p_D`, 28-term Beurling-Selberg majorants, scalar `b_int`/`c_int`, `2 x 2` matrix `b11_int`/`b12_int`/`b22_int`/`c11_int`/`c12_int`/`c22_int`, rational `delta`, `tau`, `rho`, `rho_1`, `rho_2`, and hardened `src_sha256`).
* `scripts/validate_two_envelope_admissibility.py`: Pure 256-bit Arb admissibility validator for `q(t) = sin(pi t)`, `qhat(u) = +i * 4 u cos(pi u) / (pi (4 u^2 - 1))`, autocorrelation `Q_2 = q * q_tilde`, universal decay `|qhat(u)| <= 2 / (1 + |u|)`, and zero-interlacing audit against the v2.0.0 champion kernels.
* `scripts/verify_certificate_t12b.py`: Standalone zero-trust pure 256-bit FLINT/Arb + `__int128` C11 verifier re-checking Checks 1 through 6, worst-box zero-C-table cross-checks, and explicit `eps = 10^(-12)` Gevrey-2 `C^infty` tapers in a clean temporary build directory.
* `scripts/hostile_audit_t12b.py`: Independent zero-shared-code adversarial referee audit harness (6 checkpoints: 64-point Arb Gauss-Legendre `qhat`/`Q_2`/`J_1`/`P_2`, 25-point Arb `c_K = 0` terminal tail check, 9 synthetic C traps including hardened input-guard tests, top-100 orthogonal 1st-order Weyl-MVT eigenvalue audit, 10,000 random `{1, 2}` ensembles, 50 finite `L = 300` mixed sequences, and portability hygiene scan).
* `lean4/`: Complete Lean v4.35.0 + Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `src/Track13B.lean`, `src/Track13B/HuberInequality.lean`, `src/Track13B/TwoEnvelopeAnsatz.lean`, `src/Track13B/SideConditions.lean`, `src/Track13B/WorldRecordBounds.lean`, `VerifyAxioms.lean`, `verify_axioms_output.txt`, and `LEAN4_TRACK12B_FORMALIZATION_RECEIPT.md`) covering **85 / 85** audited theorems with widened `>= 4.58e-10` Gevrey-2-safe rational boxes.
* `.github/workflows/ci.yml`: Portable Ubuntu CI workflow verifying checksums, `-O3 -Wall -Wextra -Werror` compilation, admissibility validation, zero-trust verification, and post-run checksum integrity.
* `SHA256SUMS.txt`: Alphabetical POSIX-path SHA-256 manifest covering every other file in this release.

## 3. Step-by-Step Clean-Room Reproducibility Guide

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

### 3.2 Run Pure 256-Bit Arb Admissibility, Zero-Trust Verifier, and Zero-Shared-Code Hostile Audit

**Prerequisites:** Python 3.10+ with `python-flint>=0.9.0` and `numpy`, plus a C11 compiler with `__int128` support (`clang`, `gcc`, or `cc` on `PATH` or via `CC`; on Windows, Lean v4.35.0 bundled Clang 23.1.0 under `~/.elan` is also detected automatically).

```sh
python -u scripts/validate_two_envelope_admissibility.py
python -u scripts/verify_certificate_t12b.py
python -u scripts/hostile_audit_t12b.py
```

All three scripts compile `src/fourier_audit_t12b.c` into temporary directories (with `-O3 -Wall -Wextra -Werror` and portable ISA flags) and write zero files into the repository tree unless `--output <path>` is passed, so `SHA256SUMS.txt` continues to pass 100% after execution.

### 3.3 Build and Verify the Lean v4.35.0 + Mathlib Formalization (`lean4/`)

**Prerequisites:** `elan` with Lean toolchain `leanprover/lean4:v4.35.0` (automatically selected by `lean4/lean-toolchain`). On Windows, extract or clone to a short path (for example `C:\cr_v2`) so `.lake/packages/mathlib` remains below Windows `MAX_PATH` limits.

```sh
cd lean4
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
```

Expected result:
* `lake build --wfail`: exit code `0`, `0` errors, `0` warnings across all 5 modules (`Track13B.HuberInequality`, `Track13B.TwoEnvelopeAnsatz`, `Track13B.SideConditions`, `Track13B.WorldRecordBounds`, `Track13B`).
* `lake env lean VerifyAxioms.lean`: exit code `0`, printing all **85 / 85** theorem types and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` (`84` theorems on `[propext, Classical.choice, Quot.sound]` and `cluster_pair_density_nat` on `[propext, Quot.sound]`), matching `lean4/verify_axioms_output.txt`.

## 4. Transparent AI-Assisted Mathematical Engineering Disclosure

Mathematical optimization, formulation of Theorem 2.4 (Two-Envelope All-R Fourier Product Ansatz with `q(t) = sin(pi t)`), C11 `__int128` affine-Taylor plus Gershgorin kernel hardening, zero-shared-code adversarial audit harness construction, and Lean v4.35.0 proof scripting were conducted by Jason Matthew Bolin using AI assistance (Google Gemini and Antigravity agent orchestration). No mathematical claim rests on trusting an AI system or floating-point solver: every numerical bound is independently certified from exact rational coefficients by deterministic 256-bit FLINT/Arb ball arithmetic and freestanding zero-float `__int128` C11 code, cross-audited by an independent zero-shared-code harness, and all 85 algebraic, matrix-trace, convex, Two-Envelope, Sylvester/Gershgorin, side-condition, and rational certificate reductions are deterministically verified by the Lean v4.35.0 kernel.
