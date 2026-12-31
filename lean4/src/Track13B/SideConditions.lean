module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Track13B.HuberInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Track 13B — Beurling-Selberg Large Sieve & Complete Side-Condition Elimination

Machine-checked Lean v4.35.0 formalization of all Track 12B side-condition eliminations:
1. **Beurling-Selberg Large Sieve Bounds (`M_bs = 28`, `delta = 19/25`):**
   - Target 1: `C_LS = 161364729 / 100000000 ≤ 2 = tau` (zero Huber clipping on separated `m = 1` block).
   - Target 2: `2 * C_LS = 2 * (77846649 / 50000000) ≤ 33 / 10 = tau` (zero Huber clipping on separated `{1, 2}` block).
   - Operator-norm no-clipping lemmas proving `psi_tau tau x = x ^ 2` for every eigenvalue `x ≤ m_max * C_LS ≤ tau`.
2. **Close-Cluster Separation Surpluses (`s ≥ 2`):**
   - Exact pair-matching density `s ≤ 3 * (s / 2)` (`floor(s/2)/s ≥ 1/3`) and Huber pair-surplus
     theorems across ALL multiplicity pairs `(1, 1)`, `(1, 2)`, and `(2, 2)` (both unclipped and clipped).
3. **Higher-Multiplicity (`m ≥ 3` and `m ≥ 2`) Unclipped / Unified Dominance:**
   - Exact unclipped `m = 3` surplus `psi_(33/10)(3) - 7 = 2 ≥ 191 / 100`, unified all-`m ≥ 3`
     lower bound `191/100 + (36/10) * (m - 3)`, and full side-condition dominance `≥ c1 + beta * (m - 1)`.
4. **Off-Line Zero Elimination (`tau = 2` and `tau = 33 / 10`):**
   - Exact off-line surplus `(31/200) * D_off + (18/5) * (T_off - D_off)` and full dominance.
-/

@[expose] public section

namespace Track13B

/-! ### 1. Exact Beurling-Selberg Large Sieve Constants & No-Clipping Lemmas (`M_bs = 28`, `delta = 19/25`) -/

/-- Beurling-Selberg Large Sieve separation threshold `delta = 19 / 25 = 0.76`. -/
def bs_delta : ℚ := 19 / 25

/-- Beurling-Selberg Large Sieve trigonometric polynomial degree `M_bs = 28`. -/
def bs_M : ℕ := 28

/-- Track 12B Target 1 exact rational Beurling-Selberg Large Sieve constant `v_0 = C_LS`. -/
def bs_t1_C_LS : ℚ := 161364729 / 100000000

/-- Track 12B Target 2 exact rational Beurling-Selberg Large Sieve constant `v_0 = C_LS`. -/
def bs_t2_C_LS : ℚ := 77846649 / 50000000

/-- Track 12B Target 1 Large Sieve bound: `C_LS = 161364729 / 100000000 ≤ 2` (with exact surplus `38635271 / 100000000`). -/
theorem bs_t1_large_sieve_le_two : bs_t1_C_LS ≤ 2 := by
  norm_num [bs_t1_C_LS]

/-- Track 12B Target 2 Large Sieve bound: `2 * C_LS = 77846649 / 25000000 ≤ 33 / 10` (with exact surplus `4653351 / 25000000`). -/
theorem bs_t2_two_large_sieve_le_tau : 2 * bs_t2_C_LS ≤ 33 / 10 := by
  norm_num [bs_t2_C_LS]

/-- Large Sieve No-Clipping Lemma (Scalar / Target 1):
    When every separated-block eigenvalue `x` satisfies `x ≤ C_LS` and `C_LS ≤ tau`,
    Huber clipping is identically inactive: `psi_tau tau x = x ^ 2`. -/
theorem large_sieve_no_clipping_scalar {tau C_LS x : ℝ}
    (hLS : C_LS ≤ tau) (hx : x ≤ C_LS) : psi_tau tau x = x ^ 2 :=
  psi_tau_eq_sq (le_trans hx hLS)

/-- Large Sieve No-Clipping Lemma (`2x2` Matrix / Target 2):
    When every separated `{1, 2}`-block eigenvalue `x` satisfies `x ≤ 2 * C_LS` and `2 * C_LS ≤ tau`,
    Huber clipping is identically inactive: `psi_tau tau x = x ^ 2`. -/
theorem large_sieve_no_clipping_matrix2x2 {tau C_LS x : ℝ}
    (hLS : 2 * C_LS ≤ tau) (hx : x ≤ 2 * C_LS) : psi_tau tau x = x ^ 2 :=
  psi_tau_eq_sq (le_trans hx hLS)

/-! ### 2. Close-Cluster Pair Density (`s ≥ 2`) and Exact Huber Pair-Surplus Lemmas -/

/-- Exact natural-number close-cluster matching density: for every cluster size `s ≥ 2`,
    `s ≤ 3 * (s / 2)` (so disjoint adjacent pairs cover at least `1/3` of the cluster size). -/
theorem cluster_pair_density_nat (s : ℕ) (hs : 2 ≤ s) : s ≤ 3 * (s / 2) := by
  omega

/-- Real-valued close-cluster matching density: `(1 : ℝ) / 3 ≤ (s / 2 : ℕ) / s` for `s ≥ 2`. -/
theorem cluster_pair_density_real (s : ℕ) (hs : 2 ≤ s) :
    (1 : ℝ) / 3 ≤ ((s / 2 : ℕ) : ℝ) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hnat : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast cluster_pair_density_nat s hs
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hs_pos]
  linarith

/-- `(1, 1)` close-pair Huber surplus (`tau ≥ 2`, `|r| ≤ 1`):
    eigenvalues `1 + |r| ≤ 2 ≤ tau` and `1 - |r| ≥ 0` are both unclipped, yielding exact surplus `2 * r^2`. -/
theorem close_pair_11_surplus {tau r : ℝ} (hτ : 2 ≤ tau) (hr : |r| ≤ 1) :
    psi_tau tau (1 + |r|) + psi_tau tau (1 - |r|) - (1 ^ 2 + 1 ^ 2) = 2 * r ^ 2 := by
  have h1 : 1 + |r| ≤ tau := by linarith
  have h2 : 1 - |r| ≤ tau := by linarith [abs_nonneg r]
  rw [psi_tau_eq_sq h1, psi_tau_eq_sq h2]
  nlinarith [sq_abs r]

/-- `(1, 2)` close-pair upper eigenvalue bound: `(3 + sqrt(1 + 8*r^2)) / 2 ≤ 3` for `|r| ≤ 1`. -/
theorem close_pair_12_upper_eig_le_three {r : ℝ} (hr : |r| ≤ 1) :
    (3 + Real.sqrt (1 + 8 * r ^ 2)) / 2 ≤ 3 := by
  have hr2 : r ^ 2 ≤ 1 := by
    have := mul_le_mul hr hr (abs_nonneg r) (by norm_num)
    nlinarith [sq_abs r]
  have hsq : Real.sqrt (1 + 8 * r ^ 2) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  linarith

/-- `(1, 2)` close-pair Huber surplus (`tau ≥ 3`, e.g. `tau = 33/10`, and `|r| ≤ 1`):
    both eigenvalues `(3 ± sqrt(1 + 8*r^2)) / 2` are unclipped (`≤ 3 ≤ tau`), yielding exact
    surplus `4 * r^2 ≥ 2 * r^2`. -/
theorem close_pair_12_surplus {tau r : ℝ} (hτ : 3 ≤ tau) (hr : |r| ≤ 1) :
    psi_tau tau ((3 + Real.sqrt (1 + 8 * r ^ 2)) / 2)
      + psi_tau tau ((3 - Real.sqrt (1 + 8 * r ^ 2)) / 2)
      - (1 ^ 2 + 2 ^ 2) = 4 * r ^ 2 := by
  have hrad : 0 ≤ 1 + 8 * r ^ 2 := by positivity
  have hup : (3 + Real.sqrt (1 + 8 * r ^ 2)) / 2 ≤ tau :=
    le_trans (close_pair_12_upper_eig_le_three hr) hτ
  have hlo : (3 - Real.sqrt (1 + 8 * r ^ 2)) / 2 ≤ tau := by
    have hsqrt_nn : 0 ≤ Real.sqrt (1 + 8 * r ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [psi_tau_eq_sq hup, psi_tau_eq_sq hlo]
  have hsq : (Real.sqrt (1 + 8 * r ^ 2)) ^ 2 = 1 + 8 * r ^ 2 := Real.sq_sqrt hrad
  nlinarith

theorem close_pair_12_surplus_ge {tau r : ℝ} (hτ : 3 ≤ tau) (hr : |r| ≤ 1) :
    2 * r ^ 2 ≤
      psi_tau tau ((3 + Real.sqrt (1 + 8 * r ^ 2)) / 2)
        + psi_tau tau ((3 - Real.sqrt (1 + 8 * r ^ 2)) / 2)
        - (1 ^ 2 + 2 ^ 2) := by
  rw [close_pair_12_surplus hτ hr]
  nlinarith [sq_nonneg r]

/-- `(2, 2)` close-pair Huber surplus (UNCLIPPED regime `2 + 2*|r| ≤ tau`):
    exact surplus equals `8 * r^2 ≥ 2 * r^2`. -/
theorem close_pair_22_surplus_unclipped {tau r : ℝ}
    (hτ : 2 ≤ tau) (hunclip : 2 + 2 * |r| ≤ tau) :
    psi_tau tau (2 + 2 * |r|) + psi_tau tau (2 - 2 * |r|) - (2 ^ 2 + 2 ^ 2) = 8 * r ^ 2 := by
  have hlo : 2 - 2 * |r| ≤ tau := by linarith [abs_nonneg r]
  rw [psi_tau_eq_sq hunclip, psi_tau_eq_sq hlo]
  nlinarith [sq_abs r]

/-- `(2, 2)` close-pair Huber surplus (CLIPPED regime `tau < 2 + 2*|r|`, `tau ≥ 2`):
    exact clipped surplus satisfies `≥ 2 * (tau - 2)^2`.
    At `tau = 33/10`, `2 * (13/10)^2 = 169/50 = 3.38 > 2 ≥ 2 * r^2`. -/
theorem close_pair_22_surplus_clipped_exact {tau r : ℝ}
    (hτ : 2 ≤ tau) (hclip : tau < 2 + 2 * |r|) :
    2 * (tau - 2) ^ 2 ≤
      psi_tau tau (2 + 2 * |r|) + psi_tau tau (2 - 2 * |r|) - (2 ^ 2 + 2 ^ 2) := by
  have hlo : 2 - 2 * |r| ≤ tau := by linarith [abs_nonneg r]
  rw [psi_tau_eq_linear (le_of_lt hclip), psi_tau_eq_sq hlo]
  have hgap : tau - 2 < 2 * |r| := by linarith
  have htau2 : 0 ≤ tau - 2 := by linarith
  nlinarith [sq_nonneg (2 * |r| - (tau - 2)), mul_nonneg htau2 (le_of_lt (sub_pos.mpr hgap))]

/-- Explicit `tau = 33/10` clipped `(2, 2)` surplus constant `169 / 50 > 2 ≥ 2 * r^2`. -/
theorem close_pair_22_clipped_tau33 {r : ℝ} (hclip : (33 : ℝ) / 10 < 2 + 2 * |r|) :
    (169 : ℝ) / 50 ≤
      psi_tau (33 / 10) (2 + 2 * |r|) + psi_tau (33 / 10) (2 - 2 * |r|) - (2 ^ 2 + 2 ^ 2) := by
  have h := close_pair_22_surplus_clipped_exact (by norm_num : (2 : ℝ) ≤ 33 / 10) hclip
  have hc : 2 * ((33 : ℝ) / 10 - 2) ^ 2 = 169 / 50 := by norm_num
  linarith

/-- Unified `(2, 2)` close-pair Huber surplus (BOTH unclipped AND clipped regimes, for all
    `tau ≥ 3` and `|r| ≤ 1`): surplus is ALWAYS `≥ 2 * r^2`. -/
theorem close_pair_22_surplus_ge {tau r : ℝ} (hτ : 3 ≤ tau) (hr : |r| ≤ 1) :
    2 * r ^ 2 ≤
      psi_tau tau (2 + 2 * |r|) + psi_tau tau (2 - 2 * |r|) - (2 ^ 2 + 2 ^ 2) := by
  by_cases hclip : 2 + 2 * |r| ≤ tau
  · rw [close_pair_22_surplus_unclipped (by linarith) hclip]
    nlinarith [sq_nonneg r]
  · push Not at hclip
    have h1 := close_pair_22_surplus_clipped_exact (by linarith) hclip
    have h2 : (2 : ℝ) ≤ 2 * (tau - 2) ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ 1 := by
      have := mul_le_mul hr hr (abs_nonneg r) (by norm_num)
      nlinarith [sq_abs r]
    linarith

/-- Total close-cluster surplus across `floor(s / 2)` disjoint pairs (each contributing `≥ 2 * r_min^2`)
    covers at least `(2 / 3) * r_min^2 * s` for every cluster of size `s ≥ 2`. -/
theorem close_cluster_total_surplus {s : ℕ} (hs : 2 ≤ s) {r_min : ℝ} :
    ((2 : ℝ) / 3) * r_min ^ 2 * (s : ℝ) ≤ ((s / 2 : ℕ) : ℝ) * (2 * r_min ^ 2) := by
  have hnat : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast cluster_pair_density_nat s hs
  nlinarith [sq_nonneg r_min]

/-! ### 3. Higher-Multiplicity (`m ≥ 3` and `m ≥ 2`) Unclipped / Unified Dominance -/

/-- Exact unclipped `m = 3` surplus at `tau = 33/10`:
    `psi_(33/10)(3) - (3 * 3 - 2) = 9 - 7 = 2 ≥ 191 / 100` (strictly conservative by `+9/100`). -/
theorem m3_unclipped_surplus :
    psi_tau (33 / 10) 3 - (3 * 3 - 2) = 2 := by
  rw [psi_tau_eq_sq (by norm_num : (3 : ℝ) ≤ 33 / 10)]
  norm_num

theorem m3_unclipped_ge_unified :
    (191 : ℝ) / 100 ≤ psi_tau (33 / 10) 3 - (3 * 3 - 2) := by
  rw [m3_unclipped_surplus]
  norm_num

/-- Unified all-`m ≥ 3` Huber surplus lower bound at `tau = 33/10`:
    For EVERY natural number `m`,
    `psi_(33/10)(m) - (3*m - 2) ≥ 191/100 + (36/10) * (m - 3)`. -/
theorem higher_multiplicity_surplus_exact (m : ℕ) :
    (191 : ℝ) / 100 + (36 / 10) * ((m : ℝ) - 3)
      ≤ psi_tau (33 / 10) (m : ℝ) - (3 * (m : ℝ) - 2) := by
  have hlin := psi_tau_ge_linear (33 / 10) (m : ℝ)
  linarith

/-- Higher-multiplicity (`m ≥ 3`) side-condition elimination:
    Whenever `c1 + 2 * beta ≤ 191 / 100` and `beta ≤ 36 / 10`, EVERY `m ≥ 3` satisfies
    `psi_(33/10)(m) - (3*m - 2) ≥ c1 + beta * (m - 1)`. -/
theorem higher_multiplicity_elimination {c1 beta : ℝ}
    (hc : c1 + 2 * beta ≤ 191 / 100) (hb : beta ≤ 36 / 10)
    (m : ℕ) (hm : 3 ≤ m) :
    c1 + beta * ((m : ℝ) - 1) ≤ psi_tau (33 / 10) (m : ℝ) - (3 * (m : ℝ) - 2) := by
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase := higher_multiplicity_surplus_exact m
  have hm3 : 0 ≤ (m : ℝ) - 3 := by linarith
  have hslope : beta * ((m : ℝ) - 3) ≤ (36 / 10) * ((m : ℝ) - 3) :=
    mul_le_mul_of_nonneg_right hb hm3
  linarith

/-- Target 1 (`tau = 2`) higher-multiplicity (`m ≥ 2`) elimination:
    For EVERY `m ≥ 2`, `psi_2(m) ≥ 2 * m`. -/
theorem target1_higher_mult_elimination (m : ℕ) (hm : 2 ≤ m) :
    2 * (m : ℝ) ≤ psi_tau 2 (m : ℝ) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlin := psi_tau_ge_linear 2 (m : ℝ)
  linarith

/-! ### 4. Off-Line Zero Elimination (`tau = 2` and `tau = 33 / 10`) -/

/-- Target 1 (`tau = 2`) off-line zero elimination:
    Whenever `D_off ≤ T_off` and `2 * r_off ≤ D_off`,
    `2 * 2 * T_off - r_off * 2^2 ≥ 2 * T_off`. -/
theorem target1_offline_elimination {T_off D_off r_off : ℝ}
    (hTD : D_off ≤ T_off) (hr : 2 * r_off ≤ D_off) :
    2 * T_off ≤ 2 * 2 * T_off - r_off * 2 ^ 2 := by
  linarith

/-- Target 2 (`tau = 33 / 10`) off-line zero elimination:
    Whenever `2 * r_off ≤ D_off`,
    `2 * (33/10) * T_off - r_off * (33/10)^2 - (3*T_off - 2*D_off)
      ≥ (31/200) * D_off + (18/5) * (T_off - D_off)` (`0.155 * D_off + 3.60 * (T_off - D_off)`). -/
theorem offline_zero_surplus_exact {T_off D_off r_off : ℝ}
    (hr : 2 * r_off ≤ D_off) :
    (31 : ℝ) / 200 * D_off + (18 / 5) * (T_off - D_off)
      ≤ 2 * (33 / 10) * T_off - r_off * (33 / 10) ^ 2 - (3 * T_off - 2 * D_off) := by
  linarith

/-- Target 2 (`tau = 33 / 10`) off-line zero side-condition elimination:
    Whenever `c1 ≤ 31 / 200` and `beta ≤ 18 / 5`, `0 ≤ D_off ≤ T_off`, and `2 * r_off ≤ D_off`:
    `c1 * D_off + beta * (T_off - D_off) ≤ 2 * (33/10) * T_off - r_off * (33/10)^2 - (3*T_off - 2*D_off)`. -/
theorem offline_zero_elimination {c1 beta T_off D_off r_off : ℝ}
    (hc1 : c1 ≤ 31 / 200) (hb : beta ≤ 18 / 5)
    (hD : 0 ≤ D_off) (hTD : D_off ≤ T_off) (hr : 2 * r_off ≤ D_off) :
    c1 * D_off + beta * (T_off - D_off)
      ≤ 2 * (33 / 10) * T_off - r_off * (33 / 10) ^ 2 - (3 * T_off - 2 * D_off) := by
  have hex := offline_zero_surplus_exact (T_off := T_off) (D_off := D_off) hr
  have h1 : c1 * D_off ≤ (31 / 200) * D_off := mul_le_mul_of_nonneg_right hc1 hD
  have h2 : beta * (T_off - D_off) ≤ (18 / 5) * (T_off - D_off) :=
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hTD)
  linarith

end Track13B
