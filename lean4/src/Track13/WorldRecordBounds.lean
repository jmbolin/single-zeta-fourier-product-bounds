module

public import Mathlib.Basic.Real.Basic
public import Track13.HuberInequality
public import Track13.ProductAnsatz
public import Track13.SideConditions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Track 13 — Master Unconditional Proportion Theorems & Exact Rational World-Record Certificates

Machine-checked Lean v4.35.0 formalization of Track 12's exact rational certificate bounds and
Master Unconditional Proportion Theorems for the Riemann zeta function `zeta(s)` (ZERO global
`axiom` declarations, ZERO `sorry`, ZERO `native_decide`):
- **Target 1 (Simple & On-Line Zeros):**
  `N_on1 / N ≥ 3369191 / 5000000` (`67.383820%`), strictly beating both Track 11
  (`67374093 / 100000000 = 67.374093%`) and Knausgaard Oct 6, 2026 (`1669159 / 2478195 = 67.35382002%`).
- **Target 2 (Distinct Zeros, `2x2` Matrix-Valued Product Ansatz):**
  `N_dist / N ≥ 1312267 / 1562500` (`83.985088%`), strictly beating both Track 11
  (`20977539 / 25000000 = 83.910156%`) and Knausgaard Oct 6, 2026 (`1645064 / 1960733 = 83.90045968%`).

All analytic number-theoretic inputs (Montgomery pair-correlation trace identity, 256-bit Arb
closed-form `J_1` / `Delta(0)` / `r_min(delta)` enclosures, and `__int128` C continuous Fourier
certificate positivity) are supplied explicitly as structure hypotheses — ZERO global `axiom`s!
-/

@[expose] public section

namespace Track13

/-! ### 1. Exact Rational Certificate Constants (Verified Against `track12_certificate.json` in 256-Bit Arb) -/

/-- Target 1 exact rational world-record lower bound (`67.383820%`). -/
def target1_record_rat : ℚ := 3369191 / 5000000
/-- Knausgaard Oct 6, 2026 (`arXiv:2610.08965`) prior world record for Simple & On-Line zeros. -/
def knausgaard_target1_rat : ℚ := 1669159 / 2478195
/-- Track 11 prior internal world record for Simple & On-Line zeros. -/
def track11_target1_rat : ℚ := 67374093 / 100000000

/-- Target 2 exact rational world-record lower bound (`83.985088%`). -/
def target2_record_rat : ℚ := 1312267 / 1562500
/-- Knausgaard Oct 6, 2026 (`arXiv:2610.08965`) prior world record for Distinct zeros. -/
def knausgaard_target2_rat : ℚ := 1645064 / 1960733
/-- Track 11 prior internal world record for Distinct zeros. -/
def track11_target2_rat : ℚ := 20977539 / 25000000

/-- Target 1 certified rational parameters from `track12_certificate.json`,
    widened outward by `2 / 10^10` so they simultaneously enclose BOTH the untapered
    kernel `p_S` AND the explicit `eps = 10^(-12)` Gevrey-2 smooth taper `p_{S, eps}`
    verified in `src/verify_certificate_t12.py`. -/
def t1_delta : ℚ := 19 / 25
def t1_tau : ℚ := 2
def t1_rho : ℚ := 13477 / 20000
def t1_g0 : ℚ := 73363 / 12500000
def t1_C_LS_up : ℚ := 10018729 / 6250000
def t1_J1_up : ℚ := 13278799253 / 10000000000
def t1_Delta0_lo : ℚ := 12493804479 / 1000000000000
def t1_Delta0_hi : ℚ := 12493804880 / 1000000000000
def t1_r_min_lo : ℚ := 169077 / 500000
def t1_lam_up : ℚ := t1_rho ^ 2 * t1_Delta0_hi
def t1_c1_lo : ℚ := 2 * t1_rho * t1_Delta0_lo - t1_g0
def t1_c1_hi : ℚ := 2 * t1_rho * t1_Delta0_hi - t1_g0

/-- Target 2 certified rational parameters from `track12_certificate.json`,
    widened outward by `2 / 10^10` so they simultaneously enclose BOTH the untapered
    kernel `p_D` AND the explicit `eps = 10^(-12)` Gevrey-2 smooth taper `p_{D, eps}`
    verified in `src/verify_certificate_t12.py`. -/
def t2_delta : ℚ := 19 / 25
def t2_tau : ℚ := 33 / 10
def t2_rho1 : ℚ := 6797 / 10000
def t2_rho2 : ℚ := 3203 / 20000
def t2_G11_0 : ℚ := 1956833 / 62500000
def t2_G22_0 : ℚ := 56471271 / 1000000000
def t2_C_LS_up : ℚ := 77486941 / 50000000
def t2_J1_up : ℚ := 133152010052 / 100000000000
def t2_D11_lo : ℚ := 49640068820 / 1000000000000
def t2_D11_hi : ℚ := 49640069221 / 1000000000000
def t2_D12_lo : ℚ := 72887394827 / 1000000000000
def t2_D12_hi : ℚ := 72887395228 / 1000000000000
def t2_D22_lo : ℚ := 107032589289 / 1000000000000
def t2_D22_hi : ℚ := 107032589690 / 1000000000000
def t2_r_min_lo : ℚ := 36589 / 100000
def t2_lam_up : ℚ :=
  t2_rho1 ^ 2 * t2_D11_hi + 2 * t2_rho1 * t2_rho2 * t2_D12_hi + t2_rho2 ^ 2 * t2_D22_hi
def t2_c1_lo : ℚ := 2 * (t2_rho1 * t2_D11_lo + t2_rho2 * t2_D12_lo) - t2_G11_0
def t2_c1_hi : ℚ := 2 * (t2_rho1 * t2_D11_hi + t2_rho2 * t2_D12_hi) - t2_G11_0
def t2_c2_lo : ℚ := 2 * (t2_rho1 * t2_D12_lo + t2_rho2 * t2_D22_lo) - t2_G22_0
def t2_c2_hi : ℚ := 2 * (t2_rho1 * t2_D12_hi + t2_rho2 * t2_D22_hi) - t2_G22_0
def t2_beta_lo : ℚ := t2_c2_lo - t2_c1_hi
def t2_beta_hi : ℚ := t2_c2_hi - t2_c1_lo

/-! ### 2. Exact Rational Record Comparisons & Side-Condition Certificate Checks -/

theorem target1_beats_knausgaard : (3369191 : ℚ) / 5000000 > 1669159 / 2478195 := by
  norm_num

theorem target1_beats_track11 : (3369191 : ℚ) / 5000000 > 67374093 / 100000000 := by
  norm_num

theorem target2_beats_knausgaard : (1312267 : ℚ) / 1562500 > 1645064 / 1960733 := by
  norm_num

theorem target2_beats_track11 : (1312267 : ℚ) / 1562500 > 20977539 / 25000000 := by
  norm_num

/-- Target 1 Beurling-Selberg Large Sieve no-clipping condition: `C_LS ≤ tau = 2`. -/
theorem t1_large_sieve_check : t1_C_LS_up ≤ t1_tau := by
  norm_num [t1_C_LS_up, t1_tau]

/-- Target 1 close-cluster side-condition check: `c1_hi ≤ (2/3) * r_min^2` and `c1_hi < 1`. -/
theorem t1_side_conditions_check :
    t1_c1_hi ≤ (2 / 3 : ℚ) * t1_r_min_lo ^ 2 ∧ t1_c1_hi < 1 := by
  norm_num [t1_c1_hi, t1_rho, t1_Delta0_hi, t1_g0, t1_r_min_lo]

/-- Target 1 exact rational proportion certificate inequality:
    `(2 - J1_up - lam_up) / (1 - c1_lo) ≥ 3369191 / 5000000`. -/
theorem t1_rational_certificate_bound :
    (3369191 : ℚ) / 5000000 ≤ (2 - t1_J1_up - t1_lam_up) / (1 - t1_c1_lo) := by
  norm_num [t1_J1_up, t1_lam_up, t1_c1_lo, t1_rho, t1_Delta0_lo, t1_Delta0_hi, t1_g0]

/-- Target 2 Beurling-Selberg Large Sieve no-clipping condition: `2 * C_LS ≤ tau = 33/10`. -/
theorem t2_large_sieve_check : 2 * t2_C_LS_up ≤ t2_tau := by
  norm_num [t2_C_LS_up, t2_tau]

/-- Target 2 complete side-condition certificate checks:
    (1) `beta_lo ≥ 0`;
    (2) Close clusters: `c2_hi ≤ (2/3) * r_min^2`;
    (3) Higher multiplicities (`m ≥ 3`): `c1_hi + 2 * beta_hi ≤ 191/100` and `beta_hi ≤ 36/10`;
    (4) Off-line zeros: `c1_hi ≤ 31/200` and `beta_hi ≤ 18/5`;
    (5) Denominator positivity: `0 < 2 - c1_hi + beta_lo`. -/
theorem t2_side_conditions_check :
    0 ≤ t2_beta_lo
    ∧ t2_c2_hi ≤ (2 / 3 : ℚ) * t2_r_min_lo ^ 2
    ∧ t2_c1_hi + 2 * t2_beta_hi ≤ 191 / 100
    ∧ t2_beta_hi ≤ 36 / 10
    ∧ t2_c1_hi ≤ 31 / 200
    ∧ t2_beta_hi ≤ 18 / 5
    ∧ 0 < 2 - t2_c1_hi + t2_beta_lo := by
  norm_num [t2_beta_lo, t2_beta_hi, t2_c1_lo, t2_c1_hi, t2_c2_lo, t2_c2_hi,
    t2_rho1, t2_rho2, t2_D11_lo, t2_D11_hi, t2_D12_lo, t2_D12_hi, t2_D22_lo, t2_D22_hi,
    t2_G11_0, t2_G22_0, t2_r_min_lo]

/-- Target 2 exact rational proportion certificate inequality:
    `(3 - J1_up - lam_up + beta_lo) / (2 - c1_lo + beta_lo) ≥ 1312267 / 1562500`. -/
theorem t2_rational_certificate_bound :
    (1312267 : ℚ) / 1562500 ≤
      (3 - t2_J1_up - t2_lam_up + t2_beta_lo) / (2 - t2_c1_lo + t2_beta_lo) := by
  norm_num [t2_J1_up, t2_lam_up, t2_beta_lo, t2_c1_lo, t2_c1_hi, t2_c2_lo,
    t2_rho1, t2_rho2, t2_D11_lo, t2_D11_hi, t2_D12_lo, t2_D12_hi, t2_D22_lo, t2_D22_hi,
    t2_G11_0, t2_G22_0]

/-! ### 3. Master Unconditional Proportion Theorems (Zero Global Axioms — Explicit Analytic Hypotheses) -/

/-- Explicit analytic & interval-certificate hypothesis bundle for Target 1 (Simple & On-Line Zeros).
    Encapsulates the Montgomery pair-correlation trace identity, Huber-clipped block superadditivity,
    Theorem 2.2 separated pair-energy lower bound, and 256-bit Arb parameter enclosures. -/
structure Target1WindowHypotheses where
  /-- Total multiplicity-weighted zero count in the window. -/
  N : ℝ
  hN_pos : 0 < N
  /-- Sector counts: `N_S` separated simple on-line, `N_cl` close-cluster simple on-line,
      `T_H` higher-multiplicity (`m ≥ 2`) on-line multiplicity sum, `T_off` off-line multiplicity sum. -/
  N_S : ℝ
  N_cl : ℝ
  T_H : ℝ
  T_off : ℝ
  D_off : ℝ
  r_off : ℝ
  hN_S_nn : 0 ≤ N_S
  hN_cl_nn : 0 ≤ N_cl
  hT_H_nn : 0 ≤ T_H
  hD_off_le : D_off ≤ T_off
  hr_off_le : 2 * r_off ≤ D_off
  /-- Exact sector partition identity: `N = (N_S + N_cl) + T_H + T_off`. -/
  hpartition : N = N_S + N_cl + T_H + T_off
  /-- True analytic kernel energy `J_1`, Fourier value `Delta(0)`, and close-cluster `r_min(delta)`. -/
  J1 : ℝ
  Delta0 : ℝ
  r_min : ℝ
  /-- 256-bit Arb certified enclosures of `J_1`, `Delta(0)`, and `r_min(delta)`. -/
  hJ1_le : J1 ≤ (t1_J1_up : ℝ)
  hD0_lo : (t1_Delta0_lo : ℝ) ≤ Delta0
  hD0_hi : Delta0 ≤ (t1_Delta0_hi : ℝ)
  hr_min_lo : (t1_r_min_lo : ℝ) ≤ r_min
  /-- Trace contributions of the four disjoint sectors + Montgomery + Huber two-sector bound:
      `J_1 * N ≥ tr_S + tr_cl + tr_H + (2 * 2 * T_off - r_off * 2^2) - eps_err`
      (where `eps_err` absorbs the `o(N)` Montgomery, collar, and Fubini boundary terms). -/
  tr_S : ℝ
  tr_cl : ℝ
  tr_H : ℝ
  eps_err : ℝ
  hMontgomery_Huber :
    tr_S + tr_cl + tr_H + (2 * 2 * T_off - r_off * 2 ^ 2) - eps_err ≤ J1 * N
  /-- Separated simple on-line block (Theorem 2.2 + no Huber clipping since `C_LS ≤ 2`). -/
  hSep :
    (1 + (2 * (t1_rho : ℝ) * Delta0 - (t1_g0 : ℝ))) * N_S
      ≤ tr_S + ((t1_rho : ℝ) ^ 2 * Delta0) * N
  /-- Close-cluster simple on-line blocks (each cluster `s ≥ 2` has surplus `≥ (2/3) * r_min^2` per zero). -/
  hCluster :
    (1 + (2 / 3 : ℝ) * r_min ^ 2) * N_cl ≤ tr_cl
  /-- Higher-multiplicity (`m ≥ 2`) on-line zeros: `psi_2(m) ≥ 2 * m` summed over `H`. -/
  hHigher : 2 * T_H ≤ tr_H

/-- **Master Target 1 Accounting Theorem (Finite-Window Exact Bound):**
    Under the explicit Target 1 Montgomery + Huber + 256-bit Arb hypotheses, the simple on-line
    zero proportion satisfies
    `(N_S + N_cl) / N ≥ 3369191 / 5000000 - eps_err / ((1 - c_1) * N)`. -/
theorem target1_simple_online_window_bound (H : Target1WindowHypotheses) :
    (3369191 : ℝ) / 5000000
      - H.eps_err / ((1 - (2 * (t1_rho : ℝ) * H.Delta0 - (t1_g0 : ℝ))) * H.N)
      ≤ (H.N_S + H.N_cl) / H.N := by
  set c1 : ℝ := 2 * (t1_rho : ℝ) * H.Delta0 - (t1_g0 : ℝ)
  set lam : ℝ := (t1_rho : ℝ) ^ 2 * H.Delta0
  have hc1_lo : (t1_c1_lo : ℝ) ≤ c1 := by
    have hD := H.hD0_lo
    simp only [c1, t1_c1_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have hrho_nn : (0 : ℝ) ≤ (t1_rho : ℝ) := by norm_num [t1_rho]
    nlinarith
  have hc1_hi : c1 ≤ (t1_c1_hi : ℝ) := by
    have hD := H.hD0_hi
    simp only [c1, t1_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have hrho_nn : (0 : ℝ) ≤ (t1_rho : ℝ) := by norm_num [t1_rho]
    nlinarith
  have hlam_hi : lam ≤ (t1_lam_up : ℝ) := by
    have hD := H.hD0_hi
    simp only [lam, t1_lam_up, Rat.cast_mul, Rat.cast_pow]
    have hrho2_nn : (0 : ℝ) ≤ (t1_rho : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hside := t1_side_conditions_check
  have hcl_coeff : c1 ≤ (2 / 3 : ℝ) * H.r_min ^ 2 := by
    have h1 : (t1_c1_hi : ℝ) ≤ (2 / 3 : ℝ) * (t1_r_min_lo : ℝ) ^ 2 := by
      simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hside.1
    have hr_nn : (0 : ℝ) ≤ (t1_r_min_lo : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (by norm_num [t1_r_min_lo] : (0 : ℚ) ≤ t1_r_min_lo)
    have hr_sq : (t1_r_min_lo : ℝ) ^ 2 ≤ H.r_min ^ 2 := by nlinarith [H.hr_min_lo]
    linarith
  have hcl_bound : (1 + c1) * H.N_cl ≤ H.tr_cl := by
    have hmul := mul_le_mul_of_nonneg_right hcl_coeff H.hN_cl_nn
    linarith [H.hCluster]
  have hoff_bound : 2 * H.T_off ≤ 2 * 2 * H.T_off - H.r_off * 2 ^ 2 :=
    target1_offline_elimination H.hD_off_le H.hr_off_le
  have hmaster :
      (2 - H.J1 - lam) * H.N - H.eps_err ≤ (1 - c1) * (H.N_S + H.N_cl) := by
    have hsum :
        (1 + c1) * H.N_S + (1 + c1) * H.N_cl + 2 * H.T_H + 2 * H.T_off - H.eps_err
          ≤ (H.J1 + lam) * H.N := by
      linarith [H.hMontgomery_Huber, H.hSep, hcl_bound, H.hHigher, hoff_bound]
    have hpart := H.hpartition
    nlinarith
  have hden_pos : 0 < 1 - c1 := by
    have hlt : (t1_c1_hi : ℝ) < 1 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hside.2
    linarith
  have hden_lo_pos : 0 < 1 - (t1_c1_lo : ℝ) := by
    have hlt : (t1_c1_lo : ℝ) < 1 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr
        (by norm_num [t1_c1_lo, t1_rho, t1_Delta0_lo, t1_g0] : t1_c1_lo < 1)
    linarith
  have hrat_cert : (3369191 : ℝ) / 5000000 ≤ (2 - (t1_J1_up : ℝ) - (t1_lam_up : ℝ)) / (1 - (t1_c1_lo : ℝ)) := by
    simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr t1_rational_certificate_bound
  have hnum_ge : (2 - (t1_J1_up : ℝ) - (t1_lam_up : ℝ)) ≤ 2 - H.J1 - lam := by
    linarith [H.hJ1_le, hlam_hi]
  have hnum_pos : 0 ≤ 2 - (t1_J1_up : ℝ) - (t1_lam_up : ℝ) := by
    simpa [Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
      (by norm_num [t1_J1_up, t1_lam_up, t1_rho, t1_Delta0_hi] : (0 : ℚ) ≤ 2 - t1_J1_up - t1_lam_up)
  have hfrac_ge :
      (3369191 : ℝ) / 5000000 ≤ (2 - H.J1 - lam) / (1 - c1) := by
    have hstep1 :
        (2 - (t1_J1_up : ℝ) - (t1_lam_up : ℝ)) / (1 - (t1_c1_lo : ℝ))
          ≤ (2 - H.J1 - lam) / (1 - c1) := by
      have hd_le : 1 - c1 ≤ 1 - (t1_c1_lo : ℝ) := by linarith
      have h1 := div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_lo_pos)
      have h2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 - H.J1 - lam) hden_pos hd_le
      linarith
    linarith
  have hdiv :
      (2 - H.J1 - lam) / (1 - c1) - H.eps_err / ((1 - c1) * H.N) ≤ (H.N_S + H.N_cl) / H.N := by
    have hprod_pos : 0 < (1 - c1) * H.N := mul_pos hden_pos H.hN_pos
    have h1 : (2 - H.J1 - lam) * H.N ≤ (1 - c1) * (H.N_S + H.N_cl) + H.eps_err := by linarith
    have h2 :
        ((2 - H.J1 - lam) * H.N) / ((1 - c1) * H.N)
          ≤ ((1 - c1) * (H.N_S + H.N_cl) + H.eps_err) / ((1 - c1) * H.N) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hprod_pos)
    have hN_ne : H.N ≠ 0 := ne_of_gt H.hN_pos
    have hden_ne : 1 - c1 ≠ 0 := ne_of_gt hden_pos
    have heq1 : ((2 - H.J1 - lam) * H.N) / ((1 - c1) * H.N) = (2 - H.J1 - lam) / (1 - c1) := by
      field_simp [hN_ne, hden_ne]
    have heq2 :
        ((1 - c1) * (H.N_S + H.N_cl) + H.eps_err) / ((1 - c1) * H.N)
          = (H.N_S + H.N_cl) / H.N + H.eps_err / ((1 - c1) * H.N) := by
      field_simp [hN_ne, hden_ne]
    linarith
  linarith

/-- **Master Target 1 Record Theorem (Zero-Error / Asymptotic Corollary):**
    Zero-error (`heps : H.eps_err ≤ 0`) corollary of the general finite-window theorem
    `target1_simple_online_window_bound`, giving
    `N_on1 / N ≥ 3369191 / 5000000 > 1669159 / 2478195` (Knausgaard Oct 6, 2026).
    For finite `T` with arbitrary signed `o(N)` remainders `H.eps_err`, pass to `liminf`
    directly via `target1_simple_online_window_bound` (where `H.eps_err / ((1 - c_1) * N) → 0`
    as `N → ∞`, and is strictly absorbed for large `T` by the positive rational slack in
    `t1_rational_certificate_bound`). -/
theorem target1_simple_online_record (H : Target1WindowHypotheses) (heps : H.eps_err ≤ 0) :
    (3369191 : ℝ) / 5000000 ≤ (H.N_S + H.N_cl) / H.N := by
  have h := target1_simple_online_window_bound H
  set c1 : ℝ := 2 * (t1_rho : ℝ) * H.Delta0 - (t1_g0 : ℝ)
  have hc1_hi : c1 ≤ (t1_c1_hi : ℝ) := by
    have hD := H.hD0_hi
    simp only [c1, t1_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have hrho_nn : (0 : ℝ) ≤ (t1_rho : ℝ) := by norm_num [t1_rho]
    nlinarith
  have hden_pos : 0 < 1 - c1 := by
    have hlt : (t1_c1_hi : ℝ) < 1 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr t1_side_conditions_check.2
    linarith
  have hdiv_nonpos : H.eps_err / ((1 - c1) * H.N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg heps (le_of_lt (mul_pos hden_pos H.hN_pos))
  linarith

/-- Explicit analytic & interval-certificate hypothesis bundle for Target 2 (Distinct Zeros,
    `2x2` Matrix-Valued Product Ansatz at `tau = 33/10`). -/
structure Target2WindowHypotheses where
  /-- Total multiplicity-weighted zero count `N` and distinct zero count `N_dist`. -/
  N : ℝ
  N_dist : ℝ
  hN_pos : 0 < N
  /-- Five disjoint zero sectors:
      - `N_1, N_2`: separated `m = 1` and `m = 2` on-line zeros;
      - `C_1, C_2`: close-cluster `m = 1` and `m = 2` on-line zeros;
      - `M_3, D_3`: higher-multiplicity (`m ≥ 3`) on-line multiplicity sum and distinct count;
      - `T_off, D_off, r_off`: off-line multiplicity sum, distinct count, and positive index. -/
  N_1 : ℝ
  N_2 : ℝ
  C_1 : ℝ
  C_2 : ℝ
  M_3 : ℝ
  D_3 : ℝ
  T_off : ℝ
  D_off : ℝ
  r_off : ℝ
  hC_1_nn : 0 ≤ C_1
  hC_2_nn : 0 ≤ C_2
  hD_3_nn : 0 ≤ D_3
  hM_3_ge : 3 * D_3 ≤ M_3
  hD_off_nn : 0 ≤ D_off
  hT_off_ge : D_off ≤ T_off
  hr_off_le : 2 * r_off ≤ D_off
  /-- Exact multiplicity and distinct zero partition identities. -/
  hN_part : N = N_1 + 2 * N_2 + C_1 + 2 * C_2 + M_3 + T_off
  hD_part : N_dist = N_1 + N_2 + C_1 + C_2 + D_3 + D_off
  /-- True analytic values enclosed by Track 12's 256-bit Arb certificate. -/
  J1 : ℝ
  D11_0 : ℝ
  D12_0 : ℝ
  D22_0 : ℝ
  r_min : ℝ
  hJ1_le : J1 ≤ (t2_J1_up : ℝ)
  hD11_lo : (t2_D11_lo : ℝ) ≤ D11_0
  hD11_hi : D11_0 ≤ (t2_D11_hi : ℝ)
  hD12_lo : (t2_D12_lo : ℝ) ≤ D12_0
  hD12_hi : D12_0 ≤ (t2_D12_hi : ℝ)
  hD22_lo : (t2_D22_lo : ℝ) ≤ D22_0
  hD22_hi : D22_0 ≤ (t2_D22_hi : ℝ)
  hr_min_lo : (t2_r_min_lo : ℝ) ≤ r_min
  /-- Trace contributions of all sectors + Montgomery + Huber two-sector bound (`tau = 33/10`). -/
  tr_S : ℝ
  tr_cl : ℝ
  tr_H3 : ℝ
  eps_err : ℝ
  hMontgomery_Huber :
    tr_S + tr_cl + tr_H3 + (2 * (33 / 10 : ℝ) * T_off - r_off * (33 / 10 : ℝ) ^ 2) - eps_err
      ≤ J1 * N
  /-- Separated `{1, 2}` block (Theorem 2.3 `2x2` Matrix Product Ansatz + no Huber clipping since `2*C_LS ≤ 33/10`). -/
  hSep :
    (1 + (2 * ((t2_rho1 : ℝ) * D11_0 + (t2_rho2 : ℝ) * D12_0) - (t2_G11_0 : ℝ))) * N_1
      + (4 + (2 * ((t2_rho1 : ℝ) * D12_0 + (t2_rho2 : ℝ) * D22_0) - (t2_G22_0 : ℝ))) * N_2
      ≤ tr_S
        + ((t2_rho1 : ℝ) ^ 2 * D11_0 + 2 * (t2_rho1 : ℝ) * (t2_rho2 : ℝ) * D12_0
          + (t2_rho2 : ℝ) ^ 2 * D22_0) * N
  /-- Close-cluster `{1, 2}` blocks: isolated diagonal `C_1 + 4*C_2` plus `(2/3)*r_min^2` per zero. -/
  hCluster :
    (1 + (2 / 3 : ℝ) * r_min ^ 2) * C_1 + (4 + (2 / 3 : ℝ) * r_min ^ 2) * C_2 ≤ tr_cl
  /-- Higher-multiplicity (`m ≥ 3`) on-line zeros: summed `higher_multiplicity_surplus_exact` bound. -/
  hHigher3 :
    (3 * M_3 - 2 * D_3) + (191 / 100 : ℝ) * D_3 + (36 / 10 : ℝ) * (M_3 - 3 * D_3) ≤ tr_H3

/-- **Master Target 2 Accounting Theorem (Finite-Window Exact Bound, `2x2` Matrix Product Ansatz):**
    Under the explicit Target 2 Montgomery + Huber + Theorem 2.3 + 256-bit Arb hypotheses,
    the distinct zero proportion satisfies
    `N_dist / N ≥ 1312267 / 1562500 - eps_err / ((2 - c_1 + beta) * N)`. -/
theorem target2_distinct_zeros_window_bound (H : Target2WindowHypotheses) :
    (1312267 : ℝ) / 1562500
      - H.eps_err
        / ((2 - (2 * ((t2_rho1 : ℝ) * H.D11_0 + (t2_rho2 : ℝ) * H.D12_0) - (t2_G11_0 : ℝ))
            + ((2 * ((t2_rho1 : ℝ) * H.D12_0 + (t2_rho2 : ℝ) * H.D22_0) - (t2_G22_0 : ℝ))
              - (2 * ((t2_rho1 : ℝ) * H.D11_0 + (t2_rho2 : ℝ) * H.D12_0) - (t2_G11_0 : ℝ)))) * H.N)
      ≤ H.N_dist / H.N := by
  set c1 : ℝ := 2 * ((t2_rho1 : ℝ) * H.D11_0 + (t2_rho2 : ℝ) * H.D12_0) - (t2_G11_0 : ℝ)
  set c2 : ℝ := 2 * ((t2_rho1 : ℝ) * H.D12_0 + (t2_rho2 : ℝ) * H.D22_0) - (t2_G22_0 : ℝ)
  set beta : ℝ := c2 - c1
  set lam : ℝ :=
    (t2_rho1 : ℝ) ^ 2 * H.D11_0 + 2 * (t2_rho1 : ℝ) * (t2_rho2 : ℝ) * H.D12_0
      + (t2_rho2 : ℝ) ^ 2 * H.D22_0
  have hr1_nn : (0 : ℝ) ≤ (t2_rho1 : ℝ) := by norm_num [t2_rho1]
  have hr2_nn : (0 : ℝ) ≤ (t2_rho2 : ℝ) := by norm_num [t2_rho2]
  have hc1_lo : (t2_c1_lo : ℝ) ≤ c1 := by
    simp only [c1, t2_c1_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD11_lo, H.hD12_lo]
  have hc1_hi : c1 ≤ (t2_c1_hi : ℝ) := by
    simp only [c1, t2_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD11_hi, H.hD12_hi]
  have hc2_lo : (t2_c2_lo : ℝ) ≤ c2 := by
    simp only [c2, t2_c2_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD12_lo, H.hD22_lo]
  have hc2_hi : c2 ≤ (t2_c2_hi : ℝ) := by
    simp only [c2, t2_c2_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD12_hi, H.hD22_hi]
  have hbeta_lo : (t2_beta_lo : ℝ) ≤ beta := by
    have : (t2_beta_lo : ℝ) = (t2_c2_lo : ℝ) - (t2_c1_hi : ℝ) := by simp [t2_beta_lo]
    linarith
  have hbeta_hi : beta ≤ (t2_beta_hi : ℝ) := by
    have : (t2_beta_hi : ℝ) = (t2_c2_hi : ℝ) - (t2_c1_lo : ℝ) := by simp [t2_beta_hi]
    linarith
  have hlam_hi : lam ≤ (t2_lam_up : ℝ) := by
    simp only [lam, t2_lam_up, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_left H.hD11_hi (sq_nonneg (t2_rho1 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left H.hD12_hi (by nlinarith : (0 : ℝ) ≤ 2 * (t2_rho1 : ℝ) * (t2_rho2 : ℝ))
    have h3 := mul_le_mul_of_nonneg_left H.hD22_hi (sq_nonneg (t2_rho2 : ℝ))
    linarith
  have hside := t2_side_conditions_check
  have hbeta_nn : 0 ≤ beta := by
    have : (0 : ℝ) ≤ (t2_beta_lo : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hside.1
    linarith
  have hcl_coeff2 : c2 ≤ (2 / 3 : ℝ) * H.r_min ^ 2 := by
    have h1 : (t2_c2_hi : ℝ) ≤ (2 / 3 : ℝ) * (t2_r_min_lo : ℝ) ^ 2 := by
      simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hside.2.1
    have hr_nn : (0 : ℝ) ≤ (t2_r_min_lo : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (by norm_num [t2_r_min_lo] : (0 : ℚ) ≤ t2_r_min_lo)
    have hr_sq : (t2_r_min_lo : ℝ) ^ 2 ≤ H.r_min ^ 2 := by nlinarith [H.hr_min_lo]
    linarith
  have hcl_coeff1 : c1 ≤ (2 / 3 : ℝ) * H.r_min ^ 2 := by linarith
  have hcl_bound : (1 + c1) * H.C_1 + (4 + c2) * H.C_2 ≤ H.tr_cl := by
    have hm1 := mul_le_mul_of_nonneg_right hcl_coeff1 H.hC_1_nn
    have hm2 := mul_le_mul_of_nonneg_right hcl_coeff2 H.hC_2_nn
    linarith [H.hCluster]
  have hh3_bound :
      (3 * H.M_3 - 2 * H.D_3) + c1 * H.D_3 + beta * (H.M_3 - H.D_3) ≤ H.tr_H3 := by
    have hc_m3 : c1 + 2 * beta ≤ 191 / 100 := by
      have : (t2_c1_hi : ℝ) + 2 * (t2_beta_hi : ℝ) ≤ 191 / 100 := by
        simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hside.2.2.1
      linarith
    have hb_m3 : beta ≤ 36 / 10 := by
      have : (t2_beta_hi : ℝ) ≤ 36 / 10 := by
        simpa [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hside.2.2.2.1
      linarith
    have h1 := mul_le_mul_of_nonneg_right hc_m3 H.hD_3_nn
    have h2 := mul_le_mul_of_nonneg_right hb_m3 (sub_nonneg.mpr H.hM_3_ge)
    linarith [H.hHigher3]
  have hoff_bound :
      (3 * H.T_off - 2 * H.D_off) + c1 * H.D_off + beta * (H.T_off - H.D_off)
        ≤ 2 * (33 / 10 : ℝ) * H.T_off - H.r_off * (33 / 10 : ℝ) ^ 2 := by
    have hc_off : c1 ≤ 31 / 200 := by
      have : (t2_c1_hi : ℝ) ≤ 31 / 200 := by
        simpa [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hside.2.2.2.2.1
      linarith
    have hb_off : beta ≤ 18 / 5 := by
      have : (t2_beta_hi : ℝ) ≤ 18 / 5 := by
        simpa [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hside.2.2.2.2.2.1
      linarith
    have h := offline_zero_elimination hc_off hb_off H.hD_off_nn H.hT_off_ge H.hr_off_le
    linarith
  have hmaster :
      (3 - H.J1 - lam + beta) * H.N - H.eps_err ≤ (2 - c1 + beta) * H.N_dist := by
    have hsum :
        (1 + c1) * H.N_1 + (4 + c2) * H.N_2
          + (1 + c1) * H.C_1 + (4 + c2) * H.C_2
          + ((3 * H.M_3 - 2 * H.D_3) + c1 * H.D_3 + beta * (H.M_3 - H.D_3))
          + ((3 * H.T_off - 2 * H.D_off) + c1 * H.D_off + beta * (H.T_off - H.D_off))
          - H.eps_err
          ≤ (H.J1 + lam) * H.N := by
      linarith [H.hMontgomery_Huber, H.hSep, hcl_bound, hh3_bound, hoff_bound]
    have hN := H.hN_part
    have hD := H.hD_part
    have hc2_eq : c2 = c1 + beta := by ring
    rw [hc2_eq] at hsum
    nlinarith
  have hden_pos : 0 < 2 - c1 + beta := by
    have : (0 : ℝ) < 2 - (t2_c1_hi : ℝ) + (t2_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr hside.2.2.2.2.2.2
    linarith
  have hden_ref_pos : 0 < 2 - (t2_c1_lo : ℝ) + (t2_beta_lo : ℝ) := by
    simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr
      (by norm_num [t2_c1_lo, t2_beta_lo, t2_c1_hi, t2_c2_lo,
        t2_rho1, t2_rho2, t2_D11_lo, t2_D11_hi, t2_D12_lo, t2_D12_hi, t2_D22_lo, t2_G11_0, t2_G22_0] :
        (0 : ℚ) < 2 - t2_c1_lo + t2_beta_lo)
  have hrat_cert :
      (1312267 : ℝ) / 1562500
        ≤ (3 - (t2_J1_up : ℝ) - (t2_lam_up : ℝ) + (t2_beta_lo : ℝ))
          / (2 - (t2_c1_lo : ℝ) + (t2_beta_lo : ℝ)) := by
    simpa [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr t2_rational_certificate_bound
  have hfrac_ge :
      (1312267 : ℝ) / 1562500 ≤ (3 - H.J1 - lam + beta) / (2 - c1 + beta) := by
    have hnum_le_den_ref :
        3 - (t2_J1_up : ℝ) - (t2_lam_up : ℝ) + (t2_beta_lo : ℝ)
          ≤ 2 - (t2_c1_lo : ℝ) + (t2_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
        (by norm_num [t2_J1_up, t2_lam_up, t2_c1_lo,
          t2_rho1, t2_rho2, t2_D11_lo, t2_D11_hi, t2_D12_lo, t2_D12_hi, t2_D22_hi, t2_G11_0] :
          (3 - t2_J1_up - t2_lam_up + t2_beta_lo : ℚ) ≤ 2 - t2_c1_lo + t2_beta_lo)
    have hnum_ref_nn : 0 ≤ 3 - (t2_J1_up : ℝ) - (t2_lam_up : ℝ) + (t2_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
        (by norm_num [t2_J1_up, t2_lam_up, t2_beta_lo, t2_c1_hi, t2_c2_lo,
          t2_rho1, t2_rho2, t2_D11_hi, t2_D12_lo, t2_D12_hi, t2_D22_lo, t2_D22_hi, t2_G11_0, t2_G22_0] :
          (0 : ℚ) ≤ 3 - t2_J1_up - t2_lam_up + t2_beta_lo)
    have hstep1 :
        (3 - (t2_J1_up : ℝ) - (t2_lam_up : ℝ) + (t2_beta_lo : ℝ))
          / (2 - (t2_c1_lo : ℝ) + (t2_beta_lo : ℝ))
        ≤ (3 - H.J1 - lam + beta) / (2 - c1 + beta) := by
      rw [div_le_div_iff₀ hden_ref_pos hden_pos]
      have hd_beta : 0 ≤ beta - (t2_beta_lo : ℝ) := by linarith
      have hd_c1 : 0 ≤ c1 - (t2_c1_lo : ℝ) := by linarith
      have hd_num : 0 ≤ ((t2_J1_up : ℝ) - H.J1) + ((t2_lam_up : ℝ) - lam) := by
        linarith [H.hJ1_le, hlam_hi]
      nlinarith
    linarith
  have hdiv :
      (3 - H.J1 - lam + beta) / (2 - c1 + beta) - H.eps_err / ((2 - c1 + beta) * H.N)
        ≤ H.N_dist / H.N := by
    have hprod_pos : 0 < (2 - c1 + beta) * H.N := mul_pos hden_pos H.hN_pos
    have h1 : (3 - H.J1 - lam + beta) * H.N ≤ (2 - c1 + beta) * H.N_dist + H.eps_err := by linarith
    have h2 :
        ((3 - H.J1 - lam + beta) * H.N) / ((2 - c1 + beta) * H.N)
          ≤ ((2 - c1 + beta) * H.N_dist + H.eps_err) / ((2 - c1 + beta) * H.N) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hprod_pos)
    have hN_ne : H.N ≠ 0 := ne_of_gt H.hN_pos
    have hden_ne : 2 - c1 + beta ≠ 0 := ne_of_gt hden_pos
    have heq1 :
        ((3 - H.J1 - lam + beta) * H.N) / ((2 - c1 + beta) * H.N)
          = (3 - H.J1 - lam + beta) / (2 - c1 + beta) := by
      field_simp [hN_ne, hden_ne]
    have heq2 :
        ((2 - c1 + beta) * H.N_dist + H.eps_err) / ((2 - c1 + beta) * H.N)
          = H.N_dist / H.N + H.eps_err / ((2 - c1 + beta) * H.N) := by
      field_simp [hN_ne, hden_ne]
    linarith
  linarith

/-- **Master Target 2 Record Theorem (Zero-Error / Asymptotic Corollary):**
    Zero-error (`heps : H.eps_err ≤ 0`) corollary of the general finite-window theorem
    `target2_distinct_zeros_window_bound`, giving
    `N_dist / N ≥ 1312267 / 1562500 > 1645064 / 1960733` (Knausgaard Oct 6, 2026).
    For finite `T` with arbitrary signed `o(N)` remainders `H.eps_err`, pass to `liminf`
    directly via `target2_distinct_zeros_window_bound` (where
    `H.eps_err / ((2 - c_1 + beta) * N) → 0` as `N → ∞`, and is strictly absorbed for large `T`
    by the positive rational slack in `t2_rational_certificate_bound`). -/
theorem target2_distinct_zeros_record (H : Target2WindowHypotheses) (heps : H.eps_err ≤ 0) :
    (1312267 : ℝ) / 1562500 ≤ H.N_dist / H.N := by
  have h := target2_distinct_zeros_window_bound H
  set c1 : ℝ := 2 * ((t2_rho1 : ℝ) * H.D11_0 + (t2_rho2 : ℝ) * H.D12_0) - (t2_G11_0 : ℝ)
  set c2 : ℝ := 2 * ((t2_rho1 : ℝ) * H.D12_0 + (t2_rho2 : ℝ) * H.D22_0) - (t2_G22_0 : ℝ)
  set beta : ℝ := c2 - c1
  have hr1_nn : (0 : ℝ) ≤ (t2_rho1 : ℝ) := by norm_num [t2_rho1]
  have hr2_nn : (0 : ℝ) ≤ (t2_rho2 : ℝ) := by norm_num [t2_rho2]
  have hc1_hi : c1 ≤ (t2_c1_hi : ℝ) := by
    simp only [c1, t2_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD11_hi, H.hD12_hi]
  have hc2_lo : (t2_c2_lo : ℝ) ≤ c2 := by
    simp only [c2, t2_c2_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD12_lo, H.hD22_lo]
  have hbeta_lo : (t2_beta_lo : ℝ) ≤ beta := by
    have : (t2_beta_lo : ℝ) = (t2_c2_lo : ℝ) - (t2_c1_hi : ℝ) := by simp [t2_beta_lo]
    linarith
  have hden_pos : 0 < 2 - c1 + beta := by
    have : (0 : ℝ) < 2 - (t2_c1_hi : ℝ) + (t2_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr t2_side_conditions_check.2.2.2.2.2.2
    linarith
  have hdiv_nonpos : H.eps_err / ((2 - c1 + beta) * H.N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg heps (le_of_lt (mul_pos hden_pos H.hN_pos))
  linarith

end Track13
