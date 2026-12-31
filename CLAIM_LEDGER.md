# Master Claim Ledger (Release v2.0.0 — Cumulative with v1.0.0 Baselines)

* **Release:** Bolin 2026 Unconditional Single-Zeta Records Package v2.0.0
* **Author:** Jason Matthew Bolin (ORCID: 0009-0003-6792-0370, JBOSI LLC, Independent Research Division, Stuart and Juno Beach, Florida, USA)
* **Date:** December 31, 2026
* **Scope:** Unconditional lower bounds on simple on-line zeros and distinct zeros of the single Riemann zeta function (zero Riemann Hypothesis, zero zero-density hypothesis, zero unproven prime-side Large Sieve estimate).
* **Publication Gate Status:** Passed three independent automated hostile audits (Track 11R, Track 12R, and Track 12B-R) plus deterministic Lean v4.35.0 kernel verification across 71 theorems (51 Track 13 v1.0.0 + 20 Track 13B v2.0.0); pending external human peer review.

## Release v2.0.0 Addendum: Theorem 2.4 Two-Envelope >84.00% Records (Track 12B + 12B-R PASS + Track 13B Lean v4.35.0)

* **Target 2 (Distinct Zeros, `2 x 2` Matrix Two-Envelope, `q(t) = sin(pi t)`, `12` harmonics, lattice `20/240`):** `liminf N_dist(T)/N(T) >= 21001117 / 25000000 = 84.00446800%` (pure 256-bit Arb lower endpoint `84.0044701414%`, conservative Gevrey-2 `eps = 10^(-12)` taper `>= 84.0044701176%`, strictly breaking `84 / 100`, Track 12 `83.98508800%`, and Knausgaard Oct 6, 2026 `83.90045968%`).
* **Target 1 (Simple & On-Line Zeros, Scalar Two-Envelope, `q(t) = sin(pi t)`, `12` harmonics, lattice `24/384`):** `liminf N_on^(1)(T)/N(T) >= 33693909 / 50000000 = 67.38781800%` (pure 256-bit Arb lower endpoint `67.3878201275%`, conservative Gevrey-2 `eps = 10^(-12)` taper `>= 67.3878201197%`, strictly beating Track 12 `67.38382000%` and Knausgaard Oct 6, 2026 `67.35382002%`).
* **Lean v4.35.0 Track 13B Extension (20 New Audited Theorems, 71 Total):** `TwoEnvelopeAnsatz.lean` (5 theorems: scalar & `2 x 2` minorants requiring only entrywise `C_ab <= 0`, terminal tail PSD with `c_K = 0`, Finset diagonal extractions with `qhat(0) = 0`) and `WorldRecordBounds2Env.lean` (15 theorems: exact `3e-10` widened rational enclosures simultaneously covering untapered and conservative Gevrey-2 `eps = 10^(-12)` tapers, beating `84/100`, Track 12, and Knausgaard, plus typed window/record reductions). Strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 global axioms.
* **Track 12B-R Hostile Audit (PASS, 0 Fatal Defects):** Cross-checked `qhat(u) = +i * 4 u cos(pi u) / (pi (4 u^2 - 1))`, `Q_2 = q * q_tilde`, 25-point terminal tail PSD, 9 synthetic C traps (Trap 9 hardened in v2.0.0: `r_hi_int < 0` returns `-1`, `m_begin < 0` and `NULL` guards present, portable `#ifdef _WIN32` `AUDIT_EXPORT`), orthogonal 1st-order Weyl-MVT on tightest 100 boxes, 10,000 random `{1, 2}` ensembles, and 50 finite `L = 300` mixed sequences.

---

## Preserved v1.0.0 Track 12 / 12R / 13 Ledger

Every substantive claim in this release is assigned to exactly one primary evidentiary tier below.

## Tier 1: [MACHINE-VERIFIED IN LEAN v4.35.0 KERNEL]

Claims in this tier were compiled and type-checked by the deterministic Lean v4.35.0 kernel (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Mathlib pinned at commit 56a005855ea17e0b0958f73ec801ae140b0a1679) across all 5 modules in `lean4/src/` (`1,680` Lake build jobs, exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 global `axiom` declarations, 0 `native_decide`). All 51 audited theorems in `lean4/VerifyAxioms.lean` depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]` (`cluster_pair_density_nat` depends only on `[propext, Quot.sound]`), archived verbatim in `lean4/verify_axioms_output.txt`.

1. **Huber-Clipped Function and Two-Sector Operator Inequality (`lean4/src/Track13/HuberInequality.lean`, 9 audited theorems):**
   * Exact properties of `psi_tau`: `psi_tau_zero`, `psi_tau_nonneg`, `psi_tau_ge_linear`, `psi_tau_convex_ineq`, and Mathlib `ConvexOn ℝ Set.univ (psi_tau tau)` (`psi_tau_convexOn`).
   * Scalar, finite-sum, and real matrix-trace Huber two-sector inequalities: `huber_two_sector_pos`, `huber_two_sector_nonpos`, `huber_two_sector_finset_sum` (tracking exact positive index `r_2 = #{i in s : b_i > 0}`), and `huber_two_sector_matrix_trace` proving `tr(psi_tau(A_1)) + 2 * tau * tr(A_2) - r_2 * tau^2 <= tr((A_1 + A_2)^2)`.
2. **All-R Scalar and 2x2 Matrix Product-Ansatz Algebra and C-Kernel Reduction Lemmas (`lean4/src/Track13/ProductAnsatz.lean`, 13 audited theorems):**
   * Entrywise minorant lemmas for all signs of `B`: `scalar_minorant` and `matrix2x2_minorant` (`p2 * B_mat B11 B12 B22 m1 m2 <= m1 * m2 * p2` for `m1, m2 in {1, 2}`).
   * Sylvester 2x2 PSD/PD and complex Hermitian forms: `sylvester_2x2_psd`, `sylvester_2x2_pd`, `sylvester_2x2_complex_psd`, and `sylvester_2x2_det_over_trace` (machine-verifying the `det / tr_hi` minimum eigenvalue lower bound inside `src/fourier_audit.c`).
   * Gershgorin 2x2 operator-norm bound (`gershgorin_2x2_bound`) and exact 2-endpoint affine Taylor plus Gershgorin `E_2` interval PD reduction (`affine_gershgorin_2x2_lower_bound`, `affine_gershgorin_2x2_shifted`), machine-verifying `fourier_audit_Delta2x2_int128_chunk`.
   * Analytic terminal tail positivity (`terminal_tail_2x2_psd`), disjoint diagonal extraction for scalar (`scalar_product_ansatz_step`) and 2x2 matrix (`matrix2x2_product_ansatz_step`, proving zero `G_12(0)` diagonal contribution) expansions, and universal optimal density vector `rho = (2 * d - 1, 1 - d)` (`optimal_rho_target2`).
3. **Complete Side-Condition Elimination (`lean4/src/Track13/SideConditions.lean`, 15 audited theorems):**
   * Maximal `delta`-connected close-cluster matching density `s <= 3 * floor(s / 2)` (`cluster_pair_density_nat`, `cluster_pair_density_real`) and total cluster surplus (`close_cluster_total_surplus`).
   * Exact Huber pair-surplus inequalities for `(1, 1)`, `(1, 2)`, and `(2, 2)` pairs across both unclipped and clipped regimes for all `tau >= 3, |r| <= 1` (`close_pair_11_surplus`, `close_pair_12_surplus`, `close_pair_12_surplus_ge`, `close_pair_22_surplus_unclipped`, `close_pair_22_surplus_clipped_exact`, `close_pair_22_clipped_tau33`, `close_pair_22_surplus_ge`).
   * Exact unclipped `m = 3` surplus `psi_(33/10)(3) - 7 = 2 > 191/100` (`m3_unclipped_surplus`), unified higher-multiplicity bound for all `m >= 3` (`higher_multiplicity_surplus_exact`, `higher_multiplicity_elimination`), and off-line zero elimination at `tau = 33/10` (`offline_zero_surplus_exact`, `offline_zero_elimination`).
4. **Exact Rational Certificate Arithmetic and Master Proportion Reductions (`lean4/src/Track13/WorldRecordBounds.lean`, 14 audited theorems):**
   * Strict rational inequalities beating both Knausgaard Oct 6, 2026 (`arXiv:2610.08965`) and Track 11: `target1_beats_knausgaard` (`3369191/5000000 > 1669159/2478195`), `target1_beats_track11` (`3369191/5000000 > 67374093/100000000`), `target2_beats_knausgaard` (`1312267/1562500 > 1645064/1960733`), and `target2_beats_track11` (`1312267/1562500 > 20977539/25000000`).
   * Exact rational Beurling-Selberg Large Sieve bounds (`t1_large_sieve_check`, `t2_large_sieve_check`), side-condition checks (`t1_side_conditions_check`, `t2_side_conditions_check`), and rational proportion bounds (`t1_rational_certificate_bound`, `t2_rational_certificate_bound`).
   * Master window-level and asymptotic proportion reductions (`target1_simple_online_window_bound`, `target1_simple_online_record`, `target2_distinct_zeros_window_bound`, `target2_distinct_zeros_record`) conditional on explicit typed structures `Target1WindowHypotheses` and `Target2WindowHypotheses`.

## Tier 2: [INTERVAL-CERTIFIED PURE 256-BIT ARB + ZERO-FLOAT __int128 C — ALL-R CONTINUOUS DOMAIN]

Claims in this tier were certified continuously across all of `R` from exact rational coefficients in `certificates/track12_certificate.json` using pure 256-bit FLINT/Arb (`flint.ctx.prec = 256`, zero `float()` casts in certification inequalities) plus freestanding zero-float `__int128` C11 (`src/fourier_audit.c`, SHA-256 `a6822b817b1c382380bc4dc15223ee3ab7fa36f154f1296e3ee97496b2108a13`), verified independently by `src/verify_certificate_t12.py` (`31.10 s` / `37 s`, exit code 0) and independently re-verified with zero shared helper code by `audit/hostile_audit_t12.py` (`123.68 s`, exit code 0, archived in `audit/hostile_audit_t12_results.json`).

1. **Target 1 Continuous Certificate (Simple and On-Line Zeros on Single `zeta(s)`, Zero RH):**
   * 10-harmonic exact rational kernel `p_S(t)` satisfies `min_(t in [0, 1/2]) p_S(t) >= 0.76891466 > 0`, `p_max <= 1.09454135`, universal `C_p <= 2.701949`, and `J_1[p_S] = 1.32787992509563719071 +/- 5.41e-75` (cross-checked against 64-point Arb Gauss-Legendre quadrature to `<= 7.68e-73`).
   * All-R Beurling-Selberg majorant (`M_bs = 28, delta = 19/25, tau = 2`): `min T(u) >= +1.171e-3 > 0`, `min (M_BS - p_S) >= +1.054e-3 > 0`, exact rational `C_LS = 10018729 / 6250000 = 1.60299664 <= 2`.
   * Scalar All-R Product-Ansatz certificate (`omega = 1/24, K = 384, A_max = 17`): `sup_(theta in [0, pi]) B(theta) <= 0.999971636 < 1` across `262,144` boxes (`0` fails), `inf_(alpha in [0, 16.958333]) Delta(alpha) >= +6.51274e-7 > 0` across `208,384` boxes (`0` fails), analytic terminal tail `b_int[384] = 284,807 > 0`, and top-100 tightest boxes re-certified directly in pure 256-bit Arb with zero C tables.
   * Close-cluster elimination: `r_min(19/25) >= 0.33815425`, `(2/3) r_min^2 >= 0.07623220 >= c_1 = 0.01096886` (`6.95x` margin).
   * Certified unconditional bound: `liminf N_on^(1)(T) / N(T) >= 3369191 / 5000000 = 67.38382000%` (pure 256-bit Arb `67.3838202544%`; Gevrey-2 `C^infty` interior-support taper `eps = 10^(-12)` lower bound `>= 67.3838202470%`; `+0.030000 pp` strictly above Knausgaard Oct 6, 2026).
2. **Target 2 Continuous Certificate (Distinct Zeros on Single `zeta(s)`, Zero RH, 2x2 Matrix Product Ansatz):**
   * 8-harmonic exact rational kernel `p_D(t)` satisfies `min_(t in [0, 1/2]) p_D(t) >= 0.68514858 > 0`, `p_max <= 1.16244922`, universal `C_p <= 2.742418`, and `J_1[p_D] = 1.33152010031498838789 +/- 3.40e-75` (cross-checked against 64-point Arb Gauss-Legendre quadrature to `<= 4.47e-75`).
   * All-R Beurling-Selberg majorant (`M_bs = 28, delta = 19/25, tau = 33/10`): `min T(u) >= +8.846e-4 > 0`, `min (M_BS - p_D) >= +1.054e-3 > 0`, exact rational `2 C_LS = 77486941 / 25000000 = 3.09947764 <= 3.30`.
   * 2x2 Matrix All-R Product-Ansatz certificate (`omega = 1/20, K = 240, A_max = 13`): `sup B_11 <= 0.999970153 < 1`, `sup B_12 <= 1.999914834 < 2`, `sup B_22 <= 3.999808310 < 4` (`262,144` boxes x 3, `0` fails); 2-endpoint affine Taylor plus Gershgorin `E_2` Sylvester PD audit across all `132,608` boxes covering `[0, 12.95]` proves `inf Delta_11 >= +3.085549e-6 > 0`, `inf Delta_22 >= +2.965700e-6 > 0`, `inf lambda_min(D(alpha)) >= +1.454994e-6 > 0` (`0` fails); analytic terminal PD tail `B_240 = diag(179998, 179998) / 10^9 > 0` (`b12_240 = 0`); top-120 tightest boxes orthogonally re-certified via direct exact closed-form eigenvalue plus 1st-order Weyl-MVT in pure 256-bit Arb (`lambda_min >= +1.201644e-6 > 0`, depth 0, zero C tables).
   * All side conditions verified: close clusters `(2/3) r_min(19/25)^2 >= 0.08925068 >= c_2 = 0.07689439` (`1.16x` margin), higher multiplicity `m = 3` unclipped `2.00 > 1.91 >= c_1 + 2 beta = 0.094272` (`20.26x` margin) and slope `3.60 >= beta = 0.017377`, off-line `0.155 >= c_1 = 0.059517` (`2.60x` margin).
   * Weyl Gevrey-2 `C^infty` taper (`eps = 10^(-12)`): Frobenius perturbation `<= 1.752363e-10` (`8,303x` below `inf lambda_min(D)`), smooth lower bound `>= 83.9850884034% > 1312267 / 1562500`.
   * Certified unconditional bound: `liminf N_dist(T) / N(T) >= 1312267 / 1562500 = 83.98508800%` (`+0.08462832 pp`, or `+0.084628 pp`, exact rational gain over Knausgaard Oct 6, 2026; pure 256-bit Arb lower endpoint `83.9850884296%`, `+0.08462875 pp`, or `+0.084629 pp`, over Knausgaard Oct 6, 2026).

## Tier 3: [ANALYTIC PROOF]

Claims in this tier are complete human-readable mathematical proofs presented in Sections 2 through 4 of `PREPRINT_UNCONDITIONAL_SINGLE_ZETA_FOURIER_PRODUCT_BOUNDS.md` and `PREPRINT_UNCONDITIONAL_SINGLE_ZETA_FOURIER_PRODUCT_BOUNDS.tex`, audited line by line in `audit/TRACK12R_HOSTILE_MATRIX_AUDIT_REPORT.md` (not formalized from scratch as Lean 4 analytic number theory theorems).

1. **Unconditional Montgomery Pair-Correlation Input and Dyadic Flat-Top Unfolding:** Compression of the Weil operator on `[T, 2T]` with collar width `Delta = T / log T`, exterior Hilbert-Schmidt split `||A_ext||_HS = O(T^(-500))`, and Gevrey-2 interior-support smoothing `chi_eps = psi_eps^2` (so `w_eps = sqrt(C_eps p) psi_eps` is Gevrey-2 at the support boundary), together with the 1-line evenness bound `|s - t| + |s + t| <= 1` and `l_1 < 1/2` guard.
2. **Davis-Bhatia / Block-Pinching Superadditivity and Beurling-Selberg Spectral Operator Bound:** `tr(psi_tau(sum_r X_r)) >= sum_r tr(psi_tau(X_r))` and `||A_S||_op <= m_max C_LS` on any `delta`-separated set `S` with multiplicities `<= m_max`.
3. **Continuous Fubini-Parseval Expansion and Universal `O(log N)` Boundary Error:** Analytic derivation of Theorem 2.2 (Scalar) and Theorem 2.3 (`2x2` Matrix-Valued All-R Fourier Product Ansatz), including the universal decay constant `C_p = 2 + (2 |p(1/2)| + ||p'||_1) / pi` and `C^2` cusp-free smoothness of every shifted `P_2` branch on every subinterval interior `(m / M_p2, (m + 1) / M_p2)`.

## Tier 4: [EMPIRICAL ADVERSARIAL AUDIT]

Claims in this tier are finite-sample adversarial sanity tests executed in `audit/hostile_audit_t12.py` and `src/track12_optimizer_and_certifier.py` to rule out sign, normalization, factor-of-2, or boundary-logic errors.

1. **Seven Adversarial Synthetic C Kernel Traps:** Confirmed `fourier_audit.c` rejects the `(1/2) r_a^2` vs `(1/8) r_a^2` Taylor-constant trap, Gershgorin off-diagonal `e_12` coupling trap, signed negative floor rounding trap, singular `det = 0` trap, `__int128` overflow guard trap, empty-chunk traps, and zero-divisor traps (7/7 PASS).
2. **Direct Bochner-Parseval and Large-Ensemble Sanity Checks:** 25 random `{1, 2}` Bochner-Parseval spectral-vs-spatial checks (relative error `<= 3.18e-5`), `100,000`-point dense `u in [0, 50]` minorant verification, `10,000` random adversarial `{1, 2}` zero ensembles (0 violations of Theorem 2.3 with `E_bdry(N)`), 50 finite `L = 300` mixed sequences (strictly positive raw per-zero slack without `E_bdry`), and 28 finite `L = 600` adversarial sequences in Track 12.

## Tier 5: [EXPLICIT NON-CLAIMS AND BOUNDARY CONDITIONS]

1. **No Proof of the Riemann Hypothesis:** Neither the Riemann Hypothesis nor any zero-density conjecture is assumed or proved in this release. All bounds are strictly unconditional proportion lower bounds for the single Riemann zeta function.
2. **Clear Lean 4 Formalization Boundary:** The Lean v4.35.0 development in `lean4/` kernel-checks all algebraic, matrix-trace, convex, Sylvester/Gershgorin/affine-Taylor, side-condition, and rational certificate reductions (51 theorems, 0 global axioms), while receiving the analytic Montgomery pair-correlation trace identity, operator superadditivity, and 256-bit Arb continuous interval tables as explicit typed hypotheses inside `Target1WindowHypotheses` and `Target2WindowHypotheses`.
3. **No Substitution for External Human Peer Review:** Automated hostile audits (Track 11R and Track 12R) and Lean v4.35.0 kernel checking eliminate mechanical errors within their respective scopes but do not substitute for external human mathematical refereeing.
4. **No Bundled Binaries or Build Caches:** Compiled `.dll`/`.so` binaries and `.lake` build caches are deliberately excluded from this source release; instructions for reproducing every artifact from pure source are provided in `README.md`.
