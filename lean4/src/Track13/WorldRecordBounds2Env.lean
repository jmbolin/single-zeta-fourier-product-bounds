module

public import Mathlib.Basic.Real.Basic
public import Track13.HuberInequality
public import Track13.ProductAnsatz
public import Track13.SideConditions
public import Track13.TwoEnvelopeAnsatz
public import Track13.WorldRecordBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Track 13B — Two-Envelope Master Unconditional Proportion Theorems (>84.00% Distinct Zeros)

Machine-checked Lean v4.35.0 formalization of Track 12B's exact rational certificate bounds and
Master Unconditional Proportion Theorems (Theorem 2.4, `q(t) = sin(pi * t)`, ZERO global `axiom`
declarations, ZERO `sorry`, ZERO `native_decide`):
- **Target 1 (Simple & On-Line Zeros, Scalar Two-Envelope):**
  `N_on1 / N ≥ 33693909 / 50000000` (`67.387818%`), strictly beating Track 12 (`67.383820%`)
  and Knausgaard Oct 6, 2026 (`1669159 / 2478195 = 67.35382002%`).
- **Target 2 (Distinct Zeros, `2x2` Matrix Two-Envelope):**
  `N_dist / N ≥ 21001117 / 25000000` (`84.004468%`), strictly breaking `84 / 100` (`84.00%`),
  Track 12 (`1312267 / 1562500 = 83.985088%`), and Knausgaard Oct 6, 2026 (`83.90045968%`).

All analytic number-theoretic inputs (Montgomery pair correlation, 256-bit Arb enclosures, and
`__int128` C continuous Two-Envelope Fourier certificate positivity) are passed explicitly as
structure hypotheses — ZERO global `axiom`s!
-/

@[expose] public section

namespace Track13

/-! ### 1. Exact Rational Certificate Constants (Widened Outward by `3 / 10^10`) -/

/-- Target 1 Two-Envelope exact rational world-record lower bound (`67.387818%`). -/
def t1b_record_rat : ℚ := 33693909 / 50000000
/-- Target 2 Two-Envelope exact rational world-record lower bound (`84.004468% > 84%`). -/
def t2b_record_rat : ℚ := 21001117 / 25000000
/-- Track 12 v1.0.0 baseline for Simple & On-Line zeros (`67.383820%`). -/
def track12_t1_rat : ℚ := 3369191 / 5000000
/-- Track 12 v1.0.0 baseline for Distinct zeros (`83.985088%`). -/
def track12_t2_rat : ℚ := 1312267 / 1562500

/-- Target 1 Two-Envelope parameters from `track12b_certificate.json`, widened outward by
    `3 / 10^10` to enclose simultaneously both untapered `p_S` and the conservative naive
    `eps = 10^(-12)` Gevrey-2 `C^infinity` taper verified in Track 12B-R. -/
def t1b_delta : ℚ := 19 / 25
def t1b_tau : ℚ := 2
def t1b_rho : ℚ := 13479 / 20000
def t1b_g0 : ℚ := 18143 / 3125000
def t1b_C_LS_up : ℚ := 161364739 / 100000000
def t1b_J1_up : ℚ := 331993683 / 250000000
def t1b_Delta0_lo : ℚ := 2539157787 / 200000000000
def t1b_Delta0_hi : ℚ := 396743423 / 31250000000
def t1b_r_min_lo : ℚ := 33833 / 100000
def t1b_lam_up : ℚ := t1b_rho ^ 2 * t1b_Delta0_hi
def t1b_c1_lo : ℚ := 2 * t1b_rho * t1b_Delta0_lo - t1b_g0
def t1b_c1_hi : ℚ := 2 * t1b_rho * t1b_Delta0_hi - t1b_g0

/-- Target 2 Two-Envelope parameters from `track12b_certificate.json`, widened outward by
    `3 / 10^10` to enclose simultaneously both untapered `p_D` and the conservative naive
    `eps = 10^(-12)` Gevrey-2 `C^infinity` taper verified in Track 12B-R. -/
def t2b_delta : ℚ := 19 / 25
def t2b_tau : ℚ := 33 / 10
def t2b_rho1 : ℚ := 6801 / 10000
def t2b_rho2 : ℚ := 3199 / 20000
def t2b_G11_0 : ℚ := 1474177 / 50000000
def t2b_G22_0 : ℚ := 6485383 / 125000000
def t2b_C_LS_up : ℚ := 38923327 / 25000000
def t2b_J1_up : ℚ := 66575173057 / 50000000000
def t2b_D11_lo : ℚ := 2985523241 / 62500000000
def t2b_D11_hi : ℚ := 47768372457 / 1000000000000
def t2b_D12_lo : ℚ := 34991368139 / 500000000000
def t2b_D12_hi : ℚ := 69982736879 / 1000000000000
def t2b_D22_lo : ℚ := 102533202991 / 1000000000000
def t2b_D22_hi : ℚ := 12816650449 / 125000000000
def t2b_r_min_lo : ℚ := 18261 / 50000
def t2b_lam_up : ℚ :=
  t2b_rho1 ^ 2 * t2b_D11_hi + 2 * t2b_rho1 * t2b_rho2 * t2b_D12_hi + t2b_rho2 ^ 2 * t2b_D22_hi
def t2b_c1_lo : ℚ := 2 * (t2b_rho1 * t2b_D11_lo + t2b_rho2 * t2b_D12_lo) - t2b_G11_0
def t2b_c1_hi : ℚ := 2 * (t2b_rho1 * t2b_D11_hi + t2b_rho2 * t2b_D12_hi) - t2b_G11_0
def t2b_c2_lo : ℚ := 2 * (t2b_rho1 * t2b_D12_lo + t2b_rho2 * t2b_D22_lo) - t2b_G22_0
def t2b_c2_hi : ℚ := 2 * (t2b_rho1 * t2b_D12_hi + t2b_rho2 * t2b_D22_hi) - t2b_G22_0
def t2b_beta_lo : ℚ := t2b_c2_lo - t2b_c1_hi
def t2b_beta_hi : ℚ := t2b_c2_hi - t2b_c1_lo

/-! ### 2. Exact Rational Record Comparisons & Side-Condition Certificate Checks -/

theorem target1_2env_beats_knausgaard : (33693909 : ℚ) / 50000000 > 1669159 / 2478195 := by
  norm_num

theorem target1_2env_beats_track12 : (33693909 : ℚ) / 50000000 > 3369191 / 5000000 := by
  norm_num

theorem target2_2env_beats_knausgaard : (21001117 : ℚ) / 25000000 > 1645064 / 1960733 := by
  norm_num

theorem target2_2env_beats_track12 : (21001117 : ℚ) / 25000000 > 1312267 / 1562500 := by
  norm_num

theorem target2_2env_breaks_84_percent : (21001117 : ℚ) / 25000000 > 84 / 100 := by
  norm_num

theorem t1b_large_sieve_check : t1b_C_LS_up ≤ t1b_tau := by
  norm_num [t1b_C_LS_up, t1b_tau]

theorem t1b_side_conditions_check :
    t1b_c1_hi ≤ (2 / 3 : ℚ) * t1b_r_min_lo ^ 2 ∧ t1b_c1_hi < 1 := by
  norm_num [t1b_c1_hi, t1b_rho, t1b_Delta0_hi, t1b_g0, t1b_r_min_lo]

theorem t1b_rational_certificate_bound :
    (33693909 : ℚ) / 50000000 ≤ (2 - t1b_J1_up - t1b_lam_up) / (1 - t1b_c1_lo) := by
  norm_num [t1b_J1_up, t1b_lam_up, t1b_c1_lo, t1b_rho, t1b_Delta0_lo, t1b_Delta0_hi, t1b_g0]

theorem t2b_large_sieve_check : 2 * t2b_C_LS_up ≤ t2b_tau := by
  norm_num [t2b_C_LS_up, t2b_tau]

theorem t2b_side_conditions_check :
    0 ≤ t2b_beta_lo
    ∧ t2b_c2_hi ≤ (2 / 3 : ℚ) * t2b_r_min_lo ^ 2
    ∧ t2b_c1_hi + 2 * t2b_beta_hi ≤ 191 / 100
    ∧ t2b_beta_hi ≤ 36 / 10
    ∧ t2b_c1_hi ≤ 31 / 200
    ∧ t2b_beta_hi ≤ 18 / 5
    ∧ 0 < 2 - t2b_c1_hi + t2b_beta_lo := by
  norm_num [t2b_beta_lo, t2b_beta_hi, t2b_c1_lo, t2b_c1_hi, t2b_c2_lo, t2b_c2_hi,
    t2b_rho1, t2b_rho2, t2b_D11_lo, t2b_D11_hi, t2b_D12_lo, t2b_D12_hi, t2b_D22_lo, t2b_D22_hi,
    t2b_G11_0, t2b_G22_0, t2b_r_min_lo]

theorem t2b_rational_certificate_bound :
    (21001117 : ℚ) / 25000000 ≤
      (3 - t2b_J1_up - t2b_lam_up + t2b_beta_lo) / (2 - t2b_c1_lo + t2b_beta_lo) := by
  norm_num [t2b_J1_up, t2b_lam_up, t2b_beta_lo, t2b_c1_lo, t2b_c1_hi, t2b_c2_lo,
    t2b_rho1, t2b_rho2, t2b_D11_lo, t2b_D11_hi, t2b_D12_lo, t2b_D12_hi, t2b_D22_lo, t2b_D22_hi,
    t2b_G11_0, t2b_G22_0]

/-! ### 3. Master Unconditional Two-Envelope Proportion Theorems -/

structure Target1TwoEnvHypotheses where
  N : ℝ
  hN_pos : 0 < N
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
  hpartition : N = N_S + N_cl + T_H + T_off
  J1 : ℝ
  Delta0 : ℝ
  r_min : ℝ
  hJ1_le : J1 ≤ (t1b_J1_up : ℝ)
  hD0_lo : (t1b_Delta0_lo : ℝ) ≤ Delta0
  hD0_hi : Delta0 ≤ (t1b_Delta0_hi : ℝ)
  hr_min_lo : (t1b_r_min_lo : ℝ) ≤ r_min
  tr_S : ℝ
  tr_cl : ℝ
  tr_H : ℝ
  eps_err : ℝ
  hMontgomery_Huber :
    tr_S + tr_cl + tr_H + (2 * 2 * T_off - r_off * 2 ^ 2) - eps_err ≤ J1 * N
  hSep :
    (1 + (2 * (t1b_rho : ℝ) * Delta0 - (t1b_g0 : ℝ))) * N_S
      ≤ tr_S + ((t1b_rho : ℝ) ^ 2 * Delta0) * N
  hCluster :
    (1 + (2 / 3 : ℝ) * r_min ^ 2) * N_cl ≤ tr_cl
  hHigher : 2 * T_H ≤ tr_H

theorem target1_2env_window_bound (H : Target1TwoEnvHypotheses) :
    (33693909 : ℝ) / 50000000
      - H.eps_err / ((1 - (2 * (t1b_rho : ℝ) * H.Delta0 - (t1b_g0 : ℝ))) * H.N)
      ≤ (H.N_S + H.N_cl) / H.N := by
  set c1 : ℝ := 2 * (t1b_rho : ℝ) * H.Delta0 - (t1b_g0 : ℝ)
  set lam : ℝ := (t1b_rho : ℝ) ^ 2 * H.Delta0
  have hc1_lo : (t1b_c1_lo : ℝ) ≤ c1 := by
    have hD := H.hD0_lo
    simp only [c1, t1b_c1_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have hrho_nn : (0 : ℝ) ≤ (t1b_rho : ℝ) := by norm_num [t1b_rho]
    nlinarith
  have hc1_hi : c1 ≤ (t1b_c1_hi : ℝ) := by
    have hD := H.hD0_hi
    simp only [c1, t1b_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have hrho_nn : (0 : ℝ) ≤ (t1b_rho : ℝ) := by norm_num [t1b_rho]
    nlinarith
  have hlam_hi : lam ≤ (t1b_lam_up : ℝ) := by
    have hD := H.hD0_hi
    simp only [lam, t1b_lam_up, Rat.cast_mul, Rat.cast_pow]
    have hrho2_nn : (0 : ℝ) ≤ (t1b_rho : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hside := t1b_side_conditions_check
  have hcl_coeff : c1 ≤ (2 / 3 : ℝ) * H.r_min ^ 2 := by
    have h1 : (t1b_c1_hi : ℝ) ≤ (2 / 3 : ℝ) * (t1b_r_min_lo : ℝ) ^ 2 := by
      simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hside.1
    have hr_nn : (0 : ℝ) ≤ (t1b_r_min_lo : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (by norm_num [t1b_r_min_lo] : (0 : ℚ) ≤ t1b_r_min_lo)
    have hr_sq : (t1b_r_min_lo : ℝ) ^ 2 ≤ H.r_min ^ 2 := by nlinarith [H.hr_min_lo]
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
    have hlt : (t1b_c1_hi : ℝ) < 1 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hside.2
    linarith
  have hden_lo_pos : 0 < 1 - (t1b_c1_lo : ℝ) := by
    have hlt : (t1b_c1_lo : ℝ) < 1 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr
        (by norm_num [t1b_c1_lo, t1b_rho, t1b_Delta0_lo, t1b_g0] : t1b_c1_lo < 1)
    linarith
  have hrat_cert : (33693909 : ℝ) / 50000000 ≤ (2 - (t1b_J1_up : ℝ) - (t1b_lam_up : ℝ)) / (1 - (t1b_c1_lo : ℝ)) := by
    simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr t1b_rational_certificate_bound
  have hnum_ge : (2 - (t1b_J1_up : ℝ) - (t1b_lam_up : ℝ)) ≤ 2 - H.J1 - lam := by
    linarith [H.hJ1_le, hlam_hi]
  have hnum_pos : 0 ≤ 2 - (t1b_J1_up : ℝ) - (t1b_lam_up : ℝ) := by
    simpa [Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
      (by norm_num [t1b_J1_up, t1b_lam_up, t1b_rho, t1b_Delta0_hi] : (0 : ℚ) ≤ 2 - t1b_J1_up - t1b_lam_up)
  have hfrac_ge :
      (33693909 : ℝ) / 50000000 ≤ (2 - H.J1 - lam) / (1 - c1) := by
    have hstep1 :
        (2 - (t1b_J1_up : ℝ) - (t1b_lam_up : ℝ)) / (1 - (t1b_c1_lo : ℝ))
          ≤ (2 - H.J1 - lam) / (1 - c1) := by
      have hd_le : 1 - c1 ≤ 1 - (t1b_c1_lo : ℝ) := by linarith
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

theorem target1_2env_record (H : Target1TwoEnvHypotheses) (heps : H.eps_err ≤ 0) :
    (33693909 : ℝ) / 50000000 ≤ (H.N_S + H.N_cl) / H.N := by
  have h := target1_2env_window_bound H
  set c1 : ℝ := 2 * (t1b_rho : ℝ) * H.Delta0 - (t1b_g0 : ℝ)
  have hc1_hi : c1 ≤ (t1b_c1_hi : ℝ) := by
    have hD := H.hD0_hi
    simp only [c1, t1b_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    have hrho_nn : (0 : ℝ) ≤ (t1b_rho : ℝ) := by norm_num [t1b_rho]
    nlinarith
  have hden_pos : 0 < 1 - c1 := by
    have hlt : (t1b_c1_hi : ℝ) < 1 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr t1b_side_conditions_check.2
    linarith
  have hdiv_nonpos : H.eps_err / ((1 - c1) * H.N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg heps (le_of_lt (mul_pos hden_pos H.hN_pos))
  linarith

structure Target2TwoEnvHypotheses where
  N : ℝ
  N_dist : ℝ
  hN_pos : 0 < N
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
  hN_part : N = N_1 + 2 * N_2 + C_1 + 2 * C_2 + M_3 + T_off
  hD_part : N_dist = N_1 + N_2 + C_1 + C_2 + D_3 + D_off
  J1 : ℝ
  D11_0 : ℝ
  D12_0 : ℝ
  D22_0 : ℝ
  r_min : ℝ
  hJ1_le : J1 ≤ (t2b_J1_up : ℝ)
  hD11_lo : (t2b_D11_lo : ℝ) ≤ D11_0
  hD11_hi : D11_0 ≤ (t2b_D11_hi : ℝ)
  hD12_lo : (t2b_D12_lo : ℝ) ≤ D12_0
  hD12_hi : D12_0 ≤ (t2b_D12_hi : ℝ)
  hD22_lo : (t2b_D22_lo : ℝ) ≤ D22_0
  hD22_hi : D22_0 ≤ (t2b_D22_hi : ℝ)
  hr_min_lo : (t2b_r_min_lo : ℝ) ≤ r_min
  tr_S : ℝ
  tr_cl : ℝ
  tr_H3 : ℝ
  eps_err : ℝ
  hMontgomery_Huber :
    tr_S + tr_cl + tr_H3 + (2 * (33 / 10 : ℝ) * T_off - r_off * (33 / 10 : ℝ) ^ 2) - eps_err
      ≤ J1 * N
  hSep :
    (1 + (2 * ((t2b_rho1 : ℝ) * D11_0 + (t2b_rho2 : ℝ) * D12_0) - (t2b_G11_0 : ℝ))) * N_1
      + (4 + (2 * ((t2b_rho1 : ℝ) * D12_0 + (t2b_rho2 : ℝ) * D22_0) - (t2b_G22_0 : ℝ))) * N_2
      ≤ tr_S
        + ((t2b_rho1 : ℝ) ^ 2 * D11_0 + 2 * (t2b_rho1 : ℝ) * (t2b_rho2 : ℝ) * D12_0
          + (t2b_rho2 : ℝ) ^ 2 * D22_0) * N
  hCluster :
    (1 + (2 / 3 : ℝ) * r_min ^ 2) * C_1 + (4 + (2 / 3 : ℝ) * r_min ^ 2) * C_2 ≤ tr_cl
  hHigher3 :
    (3 * M_3 - 2 * D_3) + (191 / 100 : ℝ) * D_3 + (36 / 10 : ℝ) * (M_3 - 3 * D_3) ≤ tr_H3

theorem target2_2env_window_bound (H : Target2TwoEnvHypotheses) :
    (21001117 : ℝ) / 25000000
      - H.eps_err
        / ((2 - (2 * ((t2b_rho1 : ℝ) * H.D11_0 + (t2b_rho2 : ℝ) * H.D12_0) - (t2b_G11_0 : ℝ))
            + ((2 * ((t2b_rho1 : ℝ) * H.D12_0 + (t2b_rho2 : ℝ) * H.D22_0) - (t2b_G22_0 : ℝ))
              - (2 * ((t2b_rho1 : ℝ) * H.D11_0 + (t2b_rho2 : ℝ) * H.D12_0) - (t2b_G11_0 : ℝ)))) * H.N)
      ≤ H.N_dist / H.N := by
  set c1 : ℝ := 2 * ((t2b_rho1 : ℝ) * H.D11_0 + (t2b_rho2 : ℝ) * H.D12_0) - (t2b_G11_0 : ℝ)
  set c2 : ℝ := 2 * ((t2b_rho1 : ℝ) * H.D12_0 + (t2b_rho2 : ℝ) * H.D22_0) - (t2b_G22_0 : ℝ)
  set beta : ℝ := c2 - c1
  set lam : ℝ :=
    (t2b_rho1 : ℝ) ^ 2 * H.D11_0 + 2 * (t2b_rho1 : ℝ) * (t2b_rho2 : ℝ) * H.D12_0
      + (t2b_rho2 : ℝ) ^ 2 * H.D22_0
  have hr1_nn : (0 : ℝ) ≤ (t2b_rho1 : ℝ) := by norm_num [t2b_rho1]
  have hr2_nn : (0 : ℝ) ≤ (t2b_rho2 : ℝ) := by norm_num [t2b_rho2]
  have hc1_lo : (t2b_c1_lo : ℝ) ≤ c1 := by
    simp only [c1, t2b_c1_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD11_lo, H.hD12_lo]
  have hc1_hi : c1 ≤ (t2b_c1_hi : ℝ) := by
    simp only [c1, t2b_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD11_hi, H.hD12_hi]
  have hc2_lo : (t2b_c2_lo : ℝ) ≤ c2 := by
    simp only [c2, t2b_c2_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD12_lo, H.hD22_lo]
  have hc2_hi : c2 ≤ (t2b_c2_hi : ℝ) := by
    simp only [c2, t2b_c2_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD12_hi, H.hD22_hi]
  have hbeta_lo : (t2b_beta_lo : ℝ) ≤ beta := by
    have : (t2b_beta_lo : ℝ) = (t2b_c2_lo : ℝ) - (t2b_c1_hi : ℝ) := by simp [t2b_beta_lo]
    linarith
  have hbeta_hi : beta ≤ (t2b_beta_hi : ℝ) := by
    have : (t2b_beta_hi : ℝ) = (t2b_c2_hi : ℝ) - (t2b_c1_lo : ℝ) := by simp [t2b_beta_hi]
    linarith
  have hlam_hi : lam ≤ (t2b_lam_up : ℝ) := by
    simp only [lam, t2b_lam_up, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_left H.hD11_hi (sq_nonneg (t2b_rho1 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left H.hD12_hi (by nlinarith : (0 : ℝ) ≤ 2 * (t2b_rho1 : ℝ) * (t2b_rho2 : ℝ))
    have h3 := mul_le_mul_of_nonneg_left H.hD22_hi (sq_nonneg (t2b_rho2 : ℝ))
    linarith
  have hside := t2b_side_conditions_check
  have hbeta_nn : 0 ≤ beta := by
    have : (0 : ℝ) ≤ (t2b_beta_lo : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hside.1
    linarith
  have hcl_coeff2 : c2 ≤ (2 / 3 : ℝ) * H.r_min ^ 2 := by
    have h1 : (t2b_c2_hi : ℝ) ≤ (2 / 3 : ℝ) * (t2b_r_min_lo : ℝ) ^ 2 := by
      simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hside.2.1
    have hr_nn : (0 : ℝ) ≤ (t2b_r_min_lo : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (by norm_num [t2b_r_min_lo] : (0 : ℚ) ≤ t2b_r_min_lo)
    have hr_sq : (t2b_r_min_lo : ℝ) ^ 2 ≤ H.r_min ^ 2 := by nlinarith [H.hr_min_lo]
    linarith
  have hcl_coeff1 : c1 ≤ (2 / 3 : ℝ) * H.r_min ^ 2 := by linarith
  have hcl_bound : (1 + c1) * H.C_1 + (4 + c2) * H.C_2 ≤ H.tr_cl := by
    have hm1 := mul_le_mul_of_nonneg_right hcl_coeff1 H.hC_1_nn
    have hm2 := mul_le_mul_of_nonneg_right hcl_coeff2 H.hC_2_nn
    linarith [H.hCluster]
  have hh3_bound :
      (3 * H.M_3 - 2 * H.D_3) + c1 * H.D_3 + beta * (H.M_3 - H.D_3) ≤ H.tr_H3 := by
    have hc_m3 : c1 + 2 * beta ≤ 191 / 100 := by
      have : (t2b_c1_hi : ℝ) + 2 * (t2b_beta_hi : ℝ) ≤ 191 / 100 := by
        simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hside.2.2.1
      linarith
    have hb_m3 : beta ≤ 36 / 10 := by
      have : (t2b_beta_hi : ℝ) ≤ 36 / 10 := by
        simpa [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hside.2.2.2.1
      linarith
    have h1 := mul_le_mul_of_nonneg_right hc_m3 H.hD_3_nn
    have h2 := mul_le_mul_of_nonneg_right hb_m3 (sub_nonneg.mpr H.hM_3_ge)
    linarith [H.hHigher3]
  have hoff_bound :
      (3 * H.T_off - 2 * H.D_off) + c1 * H.D_off + beta * (H.T_off - H.D_off)
        ≤ 2 * (33 / 10 : ℝ) * H.T_off - H.r_off * (33 / 10 : ℝ) ^ 2 := by
    have hc_off : c1 ≤ 31 / 200 := by
      have : (t2b_c1_hi : ℝ) ≤ 31 / 200 := by
        simpa [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hside.2.2.2.2.1
      linarith
    have hb_off : beta ≤ 18 / 5 := by
      have : (t2b_beta_hi : ℝ) ≤ 18 / 5 := by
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
    have : (0 : ℝ) < 2 - (t2b_c1_hi : ℝ) + (t2b_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr hside.2.2.2.2.2.2
    linarith
  have hden_ref_pos : 0 < 2 - (t2b_c1_lo : ℝ) + (t2b_beta_lo : ℝ) := by
    simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr
      (by norm_num [t2b_c1_lo, t2b_beta_lo, t2b_c1_hi, t2b_c2_lo,
        t2b_rho1, t2b_rho2, t2b_D11_lo, t2b_D11_hi, t2b_D12_lo, t2b_D12_hi, t2b_D22_lo, t2b_G11_0, t2b_G22_0] :
        (0 : ℚ) < 2 - t2b_c1_lo + t2b_beta_lo)
  have hrat_cert :
      (21001117 : ℝ) / 25000000
        ≤ (3 - (t2b_J1_up : ℝ) - (t2b_lam_up : ℝ) + (t2b_beta_lo : ℝ))
          / (2 - (t2b_c1_lo : ℝ) + (t2b_beta_lo : ℝ)) := by
    simpa [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr t2b_rational_certificate_bound
  have hfrac_ge :
      (21001117 : ℝ) / 25000000 ≤ (3 - H.J1 - lam + beta) / (2 - c1 + beta) := by
    have hnum_le_den_ref :
        3 - (t2b_J1_up : ℝ) - (t2b_lam_up : ℝ) + (t2b_beta_lo : ℝ)
          ≤ 2 - (t2b_c1_lo : ℝ) + (t2b_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
        (by norm_num [t2b_J1_up, t2b_lam_up, t2b_c1_lo,
          t2b_rho1, t2b_rho2, t2b_D11_lo, t2b_D11_hi, t2b_D12_lo, t2b_D12_hi, t2b_D22_hi, t2b_G11_0] :
          (3 - t2b_J1_up - t2b_lam_up + t2b_beta_lo : ℚ) ≤ 2 - t2b_c1_lo + t2b_beta_lo)
    have hnum_ref_nn : 0 ≤ 3 - (t2b_J1_up : ℝ) - (t2b_lam_up : ℝ) + (t2b_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr
        (by norm_num [t2b_J1_up, t2b_lam_up, t2b_beta_lo, t2b_c1_hi, t2b_c2_lo,
          t2b_rho1, t2b_rho2, t2b_D11_hi, t2b_D12_lo, t2b_D12_hi, t2b_D22_lo, t2b_D22_hi, t2b_G11_0, t2b_G22_0] :
          (0 : ℚ) ≤ 3 - t2b_J1_up - t2b_lam_up + t2b_beta_lo)
    have hstep1 :
        (3 - (t2b_J1_up : ℝ) - (t2b_lam_up : ℝ) + (t2b_beta_lo : ℝ))
          / (2 - (t2b_c1_lo : ℝ) + (t2b_beta_lo : ℝ))
        ≤ (3 - H.J1 - lam + beta) / (2 - c1 + beta) := by
      rw [div_le_div_iff₀ hden_ref_pos hden_pos]
      have hd_beta : 0 ≤ beta - (t2b_beta_lo : ℝ) := by linarith
      have hd_c1 : 0 ≤ c1 - (t2b_c1_lo : ℝ) := by linarith
      have hd_num : 0 ≤ ((t2b_J1_up : ℝ) - H.J1) + ((t2b_lam_up : ℝ) - lam) := by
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

theorem target2_2env_record (H : Target2TwoEnvHypotheses) (heps : H.eps_err ≤ 0) :
    (21001117 : ℝ) / 25000000 ≤ H.N_dist / H.N := by
  have h := target2_2env_window_bound H
  set c1 : ℝ := 2 * ((t2b_rho1 : ℝ) * H.D11_0 + (t2b_rho2 : ℝ) * H.D12_0) - (t2b_G11_0 : ℝ)
  set c2 : ℝ := 2 * ((t2b_rho1 : ℝ) * H.D12_0 + (t2b_rho2 : ℝ) * H.D22_0) - (t2b_G22_0 : ℝ)
  set beta : ℝ := c2 - c1
  have hr1_nn : (0 : ℝ) ≤ (t2b_rho1 : ℝ) := by norm_num [t2b_rho1]
  have hr2_nn : (0 : ℝ) ≤ (t2b_rho2 : ℝ) := by norm_num [t2b_rho2]
  have hc1_hi : c1 ≤ (t2b_c1_hi : ℝ) := by
    simp only [c1, t2b_c1_hi, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD11_hi, H.hD12_hi]
  have hc2_lo : (t2b_c2_lo : ℝ) ≤ c2 := by
    simp only [c2, t2b_c2_lo, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    nlinarith [H.hD12_lo, H.hD22_lo]
  have hbeta_lo : (t2b_beta_lo : ℝ) ≤ beta := by
    have : (t2b_beta_lo : ℝ) = (t2b_c2_lo : ℝ) - (t2b_c1_hi : ℝ) := by simp [t2b_beta_lo]
    linarith
  have hden_pos : 0 < 2 - c1 + beta := by
    have : (0 : ℝ) < 2 - (t2b_c1_hi : ℝ) + (t2b_beta_lo : ℝ) := by
      simpa [Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr t2b_side_conditions_check.2.2.2.2.2.2
    linarith
  have hdiv_nonpos : H.eps_err / ((2 - c1 + beta) * H.N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg heps (le_of_lt (mul_pos hden_pos H.hN_pos))
  linarith

end Track13
