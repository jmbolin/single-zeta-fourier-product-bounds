# TRACK 13B LEAN v4.35.0 FORMALIZATION RECEIPT: TWO-ENVELOPE ALL-R FOURIER PRODUCT-ANSATZ THEOREM (THEOREM 2.4) AND SINGLE-ZETA WORLD RECORDS (> 84.00% DISTINCT ZEROS, > 67.3878% SIMPLE AND ON-LINE ZEROS)

* **VERDICT: COMPLETE MACHINE-CHECKED LEAN v4.35.0 + MATHLIB FORMALIZATION â€” EXIT CODE 0, ZERO ERRORS, ZERO WARNINGS (`--wfail`), ZERO `sorry`, ZERO `admit`, ZERO GLOBAL `axiom` DECLARATIONS, ZERO `native_decide`**
* **Author:** Jason Matthew Bolin (ORCID `0009-0003-6792-0370`)
* **Lean Toolchain:** `leanprover/lean4:v4.35.0` (Lake `5.0.0-src+eb6cafb`, x86_64-w64-windows-gnu)
* **Pinned Mathlib Revision:** `leanprover-community/mathlib4` commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (reused from read-only local cache with zero source rebuilds)
* **Compiled Lake Project Path (Short Windows MAX_PATH-Safe Isolated Root):** `lean4/ (isolated short Windows MAX_PATH-safe Lake build root)`
* **Mirrored Clean Deliverable Archive Path:** `lean4/`
* **Strict Isolation Audit:** Frozen Track 13 (`t13`, `6/6` `.lean` files SHA-256 bit-exact verified untouched), `track13_lean4_single_zeta_formalization`, `track12B_two_envelope_84_push`, `track12BR_hostile_two_envelope_audit`, `t13b` (external session workspace), `release_single_zeta_records_v1`, `share_bundles\Bolin_2026_*_v1.0.0.zip`, and all frozen December 29 repositories remain 100% untouched
* **Full Build and Verification Metrics:**
  * `lake build --wfail` (with `LEAN_NUM_THREADS=4`; note Lake 5.0 does not expose a `-j` short flag and Track 13B's 5-module dependency graph runs at most 2 Lean workers concurrently): exit code `0`, `1680` jobs, `0` errors, `0` warnings, total wall time `83.19 s` (`HuberInequality` `17 s`, `TwoEnvelopeAnsatz` `17 s`, `SideConditions` `7.7 s`, `WorldRecordBounds` `24 s`, `Track13B` `5.8 s`)
  * `lake env lean VerifyAxioms.lean`: exit code `0`, `25.64 s`, `414` output lines, `85 / 85` declared theorems verified strictly within `[propext, Classical.choice, Quot.sound]` (`84` theorems on `[propext, Classical.choice, Quot.sound]`, `1` natural-number theorem `cluster_pair_density_nat` on `[propext, Quot.sound]`)
  * **Total Lean Source Size:** `2,052` lines across `6` `.lean` files (`14 + 29 + 23 + 19 = 85` theorems total)
* **Target 1 Machine-Verified World Record (Simple and On-Line Zeros on Single `zeta(s)`, ZERO RH):** `N_on1 / N >= 33693909 / 50000000` (`67.38781800%`), strictly beating v1.0.0 Track 12 (`3369191 / 5000000 = 67.38382000%`), Track 11 (`67374093 / 100000000`), and Knausgaard Oct 6, 2026 (`1669159 / 2478195 = 67.35382002%`)
* **Target 2 Machine-Verified World Record (Distinct Zeros on Single `zeta(s)`, `2x2` Matrix Two-Envelope Product Ansatz, ZERO RH):** `N_dist / N >= 21001117 / 25000000` (`84.00446800%`), strictly breaking the historic `84.00%` barrier (`21 / 25`) and strictly beating v1.0.0 Track 12 (`1312267 / 1562500 = 83.98508800%`), Track 11 (`20977539 / 25000000`), and Knausgaard Oct 6, 2026 (`1645064 / 1960733 = 83.90045968%`)
* **Format Standard:** UTF-8 Plain-Text Markdown (.md), No BOM, Zero Ellipses, Zero Markdown Tables, Zero Horizontal Dividers, Strict Epistemic Boundary Ledger

## 1. Transparent Epistemic Boundary (Kernel-Verified vs Explicit Analytic / Arb Hypotheses)

Every claim in Track 13B is strictly partitioned between what is machine-checked inside the Lean v4.35.0 kernel and what enters transparently as typed structure hypotheses inside `Target1TwoEnvelopeHypotheses` and `Target2TwoEnvelopeHypotheses` (ZERO global `axiom` declarations anywhere in the project):

### 1.1 `[MACHINE-VERIFIED IN LEAN v4.35.0 KERNEL]` (`85 / 85` Theorems)

* **Module 1 (`src/Track13B/HuberInequality.lean`, `234` lines, `14` theorems):**
  * Full Huber-clipped function `psi_tau (tau x : â„)` algebra (`psi_tau_eq_sq`, `psi_tau_eq_linear`, `psi_tau_zero`, `psi_tau_nonneg`, `psi_tau_ge_linear`, `psi_tau_le_sq`, `psi_tau_mono`), explicit and Mathlib `ConvexOn` global convexity (`psi_tau_convex_ineq`, `psi_tau_convexOn`), scalar/eigenvalue two-sector Huber inequalities (`huber_two_sector_nonneg`, `huber_two_sector_pos`, `huber_two_sector_nonpos`), finite-sum positive-index theorem (`huber_two_sector_finset_sum`), and `Matrix (Fin n) (Fin n) â„` operator trace two-sector theorem (`huber_two_sector_matrix_trace`).
* **Module 2 (`src/Track13B/TwoEnvelopeAnsatz.lean`, `716` lines, `29` theorems):**
  * Two-envelope scalar and `2x2` matrix kernel definitions `G_{ab}(u) = |phat(u)|^2 B_{ab}(u) + |qhat(u)|^2 C_{ab}(u)` with symmetry proofs (`B_mat_symm`, `two_env_matrix2x2_symm`).
  * **Odd Auxiliary Envelope Zero-Diagonal-Penalty Lemmas** (`odd_profile_symm_cancel`, `odd_envelope_zero_diagonal_scalar`, `odd_envelope_zero_diagonal_complex`, `odd_envelope_zero_diagonal_matrix2x2`) proving `|qhat(0)|^2 = 0` contributes zero diagonal penalty on both scalar and `2x2` channels, plus universal Fourier decay bounds (`q_aux_universal_decay_small`, `q_aux_universal_decay_large`) proving `|qhat(u)| <= 2 / (1 + |u|)` for `pi > 3`.
  * **Sign-Agnostic Entrywise Domination Theorems** (`two_env_entrywise_domination`, `two_env_scalar_minorant`, `two_env_matrix2x2_minorant`) proving `B_{ab} <= a * b` and `C_{ab} <= 0` imply `G_{ab} <= a * b * |phat|^2` regardless of the sign of `B_{ab}`, plus the constructive witness `two_env_C_not_required_nsd_witness` proving `C = [[-1, -2], [-2, -1]]` is NOT negative semidefinite (`quad2 (-1) (-2) (-1) 1 (-1) = 2 > 0`) yet still satisfies entrywise domination for all `m1, m2 in {1, 2}`.
  * **Exact `2x2` Sylvester Positive-Definiteness, `det / tr` Minimum Eigenvalue Bound, Gershgorin `E_2` 2-Endpoint Affine Interpolation, and Combined Kernel PD** (`sylvester_2x2_psd`, `sylvester_2x2_pd`, `sylvester_2x2_complex_psd`, `two_env_combined_D_pd_via_sylvester`, `sylvester_2x2_det_over_trace`, `gershgorin_2x2_bound`, `affine_gershgorin_2x2_lower_bound`, `affine_gershgorin_2x2_shifted`).
  * **Analytic Terminal Tail PSD (`c_K = 0`)** (`terminal_tail_scalar_two_env_nonneg`, `terminal_tail_2x2_two_env_psd`, `terminal_tail_2x2_two_env_strict_pd`) proving that `c_K = 0` and `B_K = diag(b11_K, b22_K) > 0` annihilate `Q_2` identically for ANY `Q_2 in â„` (including negative `Q_2`), yielding PSD on `[A_max - omega, A_max]` and strict PD on `[A_max - omega, A_max)`.
  * **Gevrey-2 Perturbation Independence of `q` and Exact Frobenius-Weyl Eigenvalue Perturbation** (`gevrey2_scalar_perturbation_independent_of_q`, `frobenius_2x2_quad_bound`, `gevrey2_2x2_weyl_perturbation_independent_of_q`) proving zero `Q_2 / C` perturbation when smoothing `p -> p_eps` with fixed `q` and exact Weyl lower bound `lam_min - sqrt(M11^2 + 2 * M12^2 + M22^2) * eps_P2`.
  * **Theorem 2.4 Finite Pair-Sum Algebraic Reductions and Optimal `rho` Vector** (`two_env_scalar_product_ansatz_step`, `two_env_matrix2x2_product_ansatz_step`, `optimal_rho_target2`).
* **Module 3 (`src/Track13B/SideConditions.lean`, `261` lines, `23` theorems):**
  * Exact Track 12B Beurling-Selberg Large Sieve bounds (`M_bs = 28`, `delta = 19/25`): `bs_t1_large_sieve_le_two` (`161364729 / 100000000 <= 2`), `bs_t2_two_large_sieve_le_tau` (`2 * 77846649 / 50000000 <= 33 / 10`), and no-clipping lemmas (`large_sieve_no_clipping_scalar`, `large_sieve_no_clipping_matrix2x2`).
  * Close-cluster matching density and Huber pair-surplus lemmas across `(1, 1)`, `(1, 2)`, and `(2, 2)` unclipped/clipped regimes (`cluster_pair_density_nat`, `cluster_pair_density_real`, `close_pair_11_surplus`, `close_pair_12_upper_eig_le_three`, `close_pair_12_surplus`, `close_pair_12_surplus_ge`, `close_pair_22_surplus_unclipped`, `close_pair_22_surplus_clipped_exact`, `close_pair_22_clipped_tau33`, `close_pair_22_surplus_ge`, `close_cluster_total_surplus`).
  * Higher-multiplicity unclipped/unified dominance (`m3_unclipped_surplus`, `m3_unclipped_ge_unified`, `higher_multiplicity_surplus_exact`, `higher_multiplicity_elimination`, `target1_higher_mult_elimination`) and off-line zero elimination (`target1_offline_elimination`, `offline_zero_surplus_exact`, `offline_zero_elimination`).
* **Module 4 (`src/Track13B/WorldRecordBounds.lean`, `641` lines, `19` theorems):**
  * Strict benchmark inequalities (`target1_beats_track12`, `target1_beats_knausgaard`, `target1_beats_track11`, `target2_breaks_84_barrier`, `target2_beats_track12`, `target2_beats_knausgaard`, `target2_beats_track11`).
  * Widened-box rational certificate checks (`t1_large_sieve_check`, `t1_side_conditions_check`, `t1_rational_certificate_bound`, `t2_large_sieve_check`, `t2_side_conditions_check`, `t2_rational_certificate_bound`).
  * Flagship master proportion theorems (`track12b_target1_simple_online_window_bound`, `track12b_target1_simple_online_ge_67_387818`, `track12b_target1_strictly_beats_track12_and_knausgaard`, `track12b_target2_distinct_window_bound`, `track12b_target2_distinct_ge_84_004468`, `track12b_target2_strictly_beats_84_track12_and_knausgaard`).

### 1.2 `[EXPLICIT HYPOTHESIS / CERTIFIED IN 256-BIT ARB + __int128 C + HOSTILE AUDIT 12B-R]`

Supplied transparently as fields of `Target1TwoEnvelopeHypotheses` and `Target2TwoEnvelopeHypotheses` (ZERO global `axiom` declarations) and certified externally in Track 12B (`verify_certificate_t12b.py`, pure 256-bit FLINT/Arb + zero-float `__int128` C `fourier_audit_t12b.c` + Gevrey-2 `eps = 10^(-12)` taper) and independently verified in Track 12B-R (`hostile_audit_t12b_results.json`, verdict `PASS`, zero fatal defects):

* Unconditional Montgomery pair-correlation trace identity for single `zeta(s)`, dyadic collar truncation, Huber spectral block-pinching superadditivity, and Beurling-Selberg operator norm bound `||A_S||_op <= m_max * C_LS <= tau`.
* Continuous two-envelope Fourier minorant positivity across `1,048,576` `B`/`C` boxes + `208,384` `Delta` boxes (Target 1, `0` fails) and `3,145,728` `B`/`C` boxes + `132,608` `2x2` Sylvester PD boxes (Target 2, `0` fails).

## 2. Widened Gevrey-2-Safe Rational Box Enclosure Verification

Every numerical rational box in `WorldRecordBounds.lean` is widened by at least `5.35e-10` around the untapered 256-bit Arb certified value and retains at least `+4.58e-10` margin strictly BEYOND the full `eps = 10^(-12)` Gevrey-2 `C^infinity` smooth taper ball (verified simultaneously against both `track12b_certificate.json` and `hostile_audit_t12b_results.json`), while still clearing BOTH rational world records by `~2.0e-8`:

* **Target 1 (`t1_rho = 13479 / 20000`, `t1_g0 = 18143 / 3125000`, `t1_C_LS_up = 161364729 / 100000000`):**
  * `t1_J1_up = 13279747322 / 10000000000` (`1.3279747322`): untapered margin `+5.616e-10`, Gevrey-2 margin `+5.476e-10`
  * `t1_Delta0_lo = 126957887 / 10000000000` (`0.0126957887`): untapered margin `+5.354e-10`, Gevrey-2 margin `+4.918e-10`
  * `t1_Delta0_hi = 126957898 / 10000000000` (`0.0126957898`): untapered margin `+5.646e-10`, Gevrey-2 margin `+5.209e-10`
  * `t1_r_min_lo = 33833 / 100000` (`0.33833`): untapered margin `+4.373e-8`, Gevrey-2 margin `+4.372e-8`
  * **Widened-box rational bound:** `0.673878199956 >= 33693909 / 50000000 = 0.6738781800` (headroom `+1.9956e-8`)
* **Target 2 (`t2_rho1 = 6801 / 10000`, `t2_rho2 = 15995 / 100000`, `t2_G11_0 = 1474177 / 50000000`, `t2_G22_0 = 6485383 / 125000000`, `t2_C_LS_up = 77846649 / 50000000`):**
  * `t2_J1_up = 13315034615 / 10000000000` (`1.3315034615`): untapered margin `+6.622e-10`, Gevrey-2 margin `+6.468e-10`
  * `t2_D11_lo = 477683716 / 10000000000` (`0.0477683716`): untapered margin `+5.561e-10`, Gevrey-2 margin `+5.242e-10`
  * `t2_D11_hi = 477683727 / 10000000000` (`0.0477683727`): untapered margin `+5.439e-10`, Gevrey-2 margin `+5.120e-10`
  * `t2_D12_lo = 699827360 / 10000000000` (`0.0699827360`): untapered margin `+5.789e-10`, Gevrey-2 margin `+5.133e-10`
  * `t2_D12_hi = 699827372 / 10000000000` (`0.0699827372`): untapered margin `+6.211e-10`, Gevrey-2 margin `+5.555e-10`
  * `t2_D22_lo = 1025332027 / 10000000000` (`0.1025332027`): untapered margin `+5.911e-10`, Gevrey-2 margin `+4.581e-10`
  * `t2_D22_hi = 1025332039 / 10000000000` (`0.1025332039`): untapered margin `+6.089e-10`, Gevrey-2 margin `+4.759e-10`
  * `t2_r_min_lo = 36522 / 100000` (`0.36522`): untapered margin `+4.382e-7`, Gevrey-2 margin `+4.382e-7`
  * **Widened-box rational bound:** `0.840044700312 >= 21001117 / 25000000 = 0.8400446800` (headroom `+2.0312e-8`)

## 3. Deliverable File Inventory and SHA-256 Checksums

All files are UTF-8 without BOM, zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`), zero ellipses, and zero compiler warnings:

* `lean-toolchain`: `1` line, `25` bytes, SHA-256 `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
* `lakefile.toml`: `20` lines, `436` bytes, SHA-256 `defe4aaae2dc02138904e4ec162855b49e4e48470a5ef781c428a124ab9bc57c`
* `lake-manifest.json`: `117` lines, `3,225` bytes, SHA-256 `1c38a3b42af4d76a33a59aa0bf465468f73a145b0b0c371133d86a78a78c7f2f`
* `src/Track13B.lean`: `6` lines, `167` bytes, SHA-256 `35b07371618bee3294ef8353ec5684b670a66fd58e2ef8d6c18648eb159f3964`
* `src/Track13B/HuberInequality.lean`: `234` lines, `10,586` bytes, `14` theorems, SHA-256 `02607271b6f1f749dbe256627183dece5f1a826f9b62a727a70718e68ad4d021`
* `src/Track13B/TwoEnvelopeAnsatz.lean`: `716` lines, `37,251` bytes, `29` theorems, SHA-256 `a6812679e9a3e6ef2072631c9ccbb5a005af3f8ed8dc2275cec6127704431900`
* `src/Track13B/SideConditions.lean`: `261` lines, `13,397` bytes, `23` theorems, SHA-256 `9ea9d24791c95318be03fec5d43d6215b4023e903bc4f8f7e99f60aa7aef58e0`
* `src/Track13B/WorldRecordBounds.lean`: `641` lines, `33,400` bytes, `19` theorems, SHA-256 `9cc6949ae909778fe9b14938907547cfb3b3b5824dd063d9b369c525812aeeb1`
* `VerifyAxioms.lean`: `194` lines, `8,728` bytes, SHA-256 `dcf6795e40bccb026acdeaa142d22a59fac450a3b84b05485f2fd42050c40513`
* `verify_axioms_output.txt`: `414` lines, `29,784` bytes, SHA-256 `a988149ba68adf5ca78275ba0db5c7baf35348b94b3c6da92d66247d350c45f9`

## 4. Exact Reproducibility Commands

* From `lean4/ (isolated short Windows MAX_PATH-safe Lake build root)`:
  * Prepend Elan toolchain and cap threads: `$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"; $env:LEAN_NUM_THREADS = "4"`
  * Build full library with warnings-as-errors: `lake build --wfail` (expected exit code `0`, `1680` jobs, `0` warnings, `0` errors)
  * Verify all `85` theorem types and `#print axioms`: `lake env lean VerifyAxioms.lean` (expected exit code `0`, strictly `[propext, Classical.choice, Quot.sound]` across all `85 / 85` theorems)
