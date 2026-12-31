module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Track 13B — Huber-Clipped Scalar, Eigenvalue, and Matrix Two-Sector Inequalities

Machine-checked formalization of the Huber clipping function `psi_tau` used throughout
Track 12B (`tau = 2` for Target 1 Simple & On-Line Zeros; `tau = 33/10` for Target 2
Distinct Zeros), including:
1. Basic properties (`psi_tau_zero`, `psi_tau_nonneg`, `psi_tau_ge_linear`, `psi_tau_le_sq`, `psi_tau_mono`).
2. Full global convexity (`psi_tau_convex_ineq` and `psi_tau_convexOn`).
3. Exact scalar/eigenvalue two-sector Huber inequalities for both `b ≥ 0` and `b ≤ 0`.
4. Finite-sum (`Finset`) two-sector eigenvalue theorem tracking the positive index `r_2`.
5. Matrix-trace two-sector operator identity proving
   `tr(psi_tau(A_1)) + 2 * tau * tr(A_2) - r_2 * tau^2 ≤ tr((A_1 + A_2)^2)`.
-/

@[expose] public section

namespace Track13B

open scoped BigOperators

/-- The Huber-clipped quadratic function `psi_tau(x) = x^2` for `x ≤ tau` and
    `2 * tau * x - tau^2` for `x > tau`. -/
noncomputable def psi_tau (tau x : ℝ) : ℝ :=
  if x ≤ tau then x ^ 2 else 2 * tau * x - tau ^ 2

theorem psi_tau_eq_sq {tau x : ℝ} (hx : x ≤ tau) : psi_tau tau x = x ^ 2 := by
  simp [psi_tau, hx]

theorem psi_tau_eq_linear {tau x : ℝ} (hx : tau ≤ x) :
    psi_tau tau x = 2 * tau * x - tau ^ 2 := by
  unfold psi_tau
  split_ifs with h
  · have hEq : x = tau := le_antisymm h hx
    subst hEq
    ring
  · rfl

theorem psi_tau_zero {tau : ℝ} (hτ : 0 ≤ tau) : psi_tau tau 0 = 0 := by
  simp [psi_tau, hτ]

theorem psi_tau_nonneg {tau : ℝ} (hτ : 0 ≤ tau) (x : ℝ) : 0 ≤ psi_tau tau x := by
  unfold psi_tau
  split_ifs with h
  · exact sq_nonneg x
  · nlinarith [sq_nonneg tau]

theorem psi_tau_ge_linear (tau x : ℝ) : 2 * tau * x - tau ^ 2 ≤ psi_tau tau x := by
  unfold psi_tau
  split_ifs
  · nlinarith [sq_nonneg (x - tau)]
  · exact le_rfl

theorem psi_tau_le_sq (tau x : ℝ) : psi_tau tau x ≤ x ^ 2 := by
  unfold psi_tau
  split_ifs
  · exact le_rfl
  · nlinarith [sq_nonneg (x - tau)]

theorem psi_tau_mono {tau x y : ℝ} (hτ : 0 ≤ tau) (hx : 0 ≤ x) (hxy : x ≤ y) :
    psi_tau tau x ≤ psi_tau tau y := by
  unfold psi_tau
  split_ifs with h1 h2
  · nlinarith
  · nlinarith [sq_nonneg (x - tau)]
  · linarith
  · nlinarith

/-- Explicit global convexity inequality for `psi_tau`: for all `x, y ∈ ℝ` and `t ∈ [0, 1]`,
    `psi_tau tau ((1 - t) * x + t * y) ≤ (1 - t) * psi_tau tau x + t * psi_tau tau y`. -/
theorem psi_tau_convex_ineq (tau x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    psi_tau tau ((1 - t) * x + t * y) ≤ (1 - t) * psi_tau tau x + t * psi_tau tau y := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  by_cases hz : (1 - t) * x + t * y ≤ tau
  · rw [psi_tau_eq_sq hz]
    by_cases hx : x ≤ tau <;> by_cases hy : y ≤ tau
    · rw [psi_tau_eq_sq hx, psi_tau_eq_sq hy]
      nlinarith [mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (x - y))]
    · push Not at hy
      rw [psi_tau_eq_sq hx, psi_tau_eq_linear (le_of_lt hy)]
      have h1 : y - tau ≤ (1 - t) * (y - x) := by linarith
      have h2 : y - tau ≤ y - x := by linarith
      have h3 : 0 ≤ y - tau := by linarith
      have h4 : (y - tau) ^ 2 ≤ (1 - t) * (y - x) ^ 2 := by
        have hmul := mul_le_mul h1 h2 h3 (by nlinarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 ht0]
    · push Not at hx
      rw [psi_tau_eq_linear (le_of_lt hx), psi_tau_eq_sq hy]
      have h1 : x - tau ≤ t * (x - y) := by linarith
      have h2 : x - tau ≤ x - y := by linarith
      have h3 : 0 ≤ x - tau := by linarith
      have h4 : (x - tau) ^ 2 ≤ t * (x - y) ^ 2 := by
        have hmul := mul_le_mul h1 h2 h3 (by nlinarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 h1t]
    · push Not at hx hy
      by_cases ht : t = 0
      · subst ht; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have h1 : (1 - t) * tau ≤ (1 - t) * x := mul_le_mul_of_nonneg_left (le_of_lt hx) h1t
        have h2 : t * tau < t * y := mul_lt_mul_of_pos_left hy ht_pos
        linarith
  · push Not at hz
    rw [psi_tau_eq_linear (le_of_lt hz)]
    have hx := psi_tau_ge_linear tau x
    have hy := psi_tau_ge_linear tau y
    nlinarith [mul_le_mul_of_nonneg_left hx h1t, mul_le_mul_of_nonneg_left hy ht0]

/-- Mathlib `ConvexOn` formulation: `psi_tau tau` is convex on all of `ℝ`. -/
theorem psi_tau_convexOn (tau : ℝ) : ConvexOn ℝ Set.univ (psi_tau tau) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have ha1 : a = 1 - b := by linarith
  subst ha1
  simpa [smul_eq_mul] using psi_tau_convex_ineq tau x y b hb (by linarith)

/-- Core Huber two-sector scalar/eigenvalue inequality (nonnegative `b` sector):
    for `a ≥ 0` and `b ≥ 0`, `psi_tau tau a + 2 * tau * b - tau^2 ≤ (a + b)^2`. -/
theorem huber_two_sector_nonneg (tau a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    psi_tau tau a + 2 * tau * b - tau ^ 2 ≤ (a + b) ^ 2 := by
  unfold psi_tau
  split_ifs
  · nlinarith [sq_nonneg (b - tau), mul_nonneg ha hb]
  · nlinarith [sq_nonneg (a + b - tau), sq_nonneg tau]

/-- Core Huber two-sector scalar/eigenvalue inequality (strictly positive `b` sector). -/
theorem huber_two_sector_pos (tau a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    psi_tau tau a + 2 * tau * b - tau ^ 2 ≤ (a + b) ^ 2 :=
  huber_two_sector_nonneg tau a b ha (le_of_lt hb)

/-- Core Huber two-sector scalar/eigenvalue inequality (nonpositive `b` sector):
    for ANY `a : ℝ` and `b ≤ 0`, `psi_tau tau a + 2 * tau * b ≤ (a + b)^2`. -/
theorem huber_two_sector_nonpos (tau a b : ℝ) (hb : b ≤ 0) :
    psi_tau tau a + 2 * tau * b ≤ (a + b) ^ 2 := by
  unfold psi_tau
  split_ifs with h
  · have hprod : 0 ≤ (a - tau) * b := mul_nonneg_of_nonpos_of_nonpos (by linarith) hb
    nlinarith [sq_nonneg b]
  · nlinarith [sq_nonneg (a + b - tau)]

/-- Finite-sum (`Finset`) Huber two-sector inequality tracking the exact positive index
    `r_2 = #{i ∈ s : b_i > 0}`:
    `∑ psi_tau(a_i) + 2 * tau * (∑ b_i) - r_2 * tau^2 ≤ ∑ (a_i + b_i)^2`. -/
theorem huber_two_sector_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (tau : ℝ) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, psi_tau tau (a i)) + 2 * tau * (∑ i ∈ s, b i)
      - ((s.filter (fun i => 0 < b i)).card : ℝ) * tau ^ 2
      ≤ ∑ i ∈ s, (a i + b i) ^ 2 := by
  classical
  have hcard :
      ((s.filter (fun i => 0 < b i)).card : ℝ) * tau ^ 2
        = ∑ i ∈ s, if 0 < b i then tau ^ 2 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  by_cases hb : 0 < b i
  · simp only [hb, ↓reduceIte]
    exact huber_two_sector_pos tau (a i) (b i) (ha i hi) hb
  · simp only [hb, ↓reduceIte, sub_zero]
    exact huber_two_sector_nonpos tau (a i) (b i) (le_of_not_gt hb)

/-- Operator/Matrix-level Huber Two-Sector Trace Inequality for finite-rank real matrices:
    Given the spectral splitting `A_1 = A_1_clip + P_pos` (`tr(psi_tau(A_1)) = tr(A_1^2) - tr(P_pos^2)`),
    `A_2 = A_2_pos - A_2_neg` (`tr(A_2_pos * A_2_neg) = 0`), and support projector `Q_2` of `A_2_pos`
    with `tr(Q_2^2) = r_2` and `tr(Q_2 * A_2_pos) = tr(A_2_pos)`, whenever
    `tr((P_pos - A_2_neg)^2) ≥ 0`, `tr((A_2_pos - tau • Q_2)^2) ≥ 0`, `tr(A_1 * A_2_pos) ≥ 0`,
    and `tr(A_1_clip * A_2_neg) ≤ tau * tr(A_2_neg)`, we have:
    `tr_psi + 2 * tau * tr(A_2) - r_2 * tau^2 ≤ tr((A_1 + A_2)^2)`. -/
theorem huber_two_sector_matrix_trace {n : ℕ}
    (tau r2 tr_psi : ℝ)
    (A1 A1_clip P_pos A2 A2_pos A2_neg Q2 : Matrix (Fin n) (Fin n) ℝ)
    (hA1 : A1 = A1_clip + P_pos)
    (hA2 : A2 = A2_pos - A2_neg)
    (hpsi : tr_psi + (P_pos * P_pos).trace = (A1 * A1).trace)
    (horth : (A2_pos * A2_neg).trace = 0)
    (hQ2_sq : (Q2 * Q2).trace = r2)
    (hQ2_supp : (Q2 * A2_pos).trace = A2_pos.trace)
    (hsq1 : 0 ≤ ((P_pos - A2_neg) * (P_pos - A2_neg)).trace)
    (hsq2 : 0 ≤ ((A2_pos - tau • Q2) * (A2_pos - tau • Q2)).trace)
    (hpos1 : 0 ≤ (A1 * A2_pos).trace)
    (hpos2 : (A1_clip * A2_neg).trace ≤ tau * A2_neg.trace) :
    tr_psi + 2 * tau * A2.trace - r2 * tau ^ 2 ≤ ((A1 + A2) * (A1 + A2)).trace := by
  have hexp_main :
      ((A1 + A2) * (A1 + A2)).trace
        = (A1 * A1).trace + 2 * (A1 * A2).trace + (A2 * A2).trace := by
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_comm A2 A1]
    ring
  have hexp_A1A2 :
      (A1 * A2).trace = (A1 * A2_pos).trace - (A1_clip * A2_neg).trace - (P_pos * A2_neg).trace := by
    rw [hA2, mul_sub, Matrix.trace_sub]
    have hsplit : (A1 * A2_neg).trace = (A1_clip * A2_neg).trace + (P_pos * A2_neg).trace := by
      rw [hA1, add_mul, Matrix.trace_add]
    linarith
  have hexp_A2sq :
      (A2 * A2).trace = (A2_pos * A2_pos).trace + (A2_neg * A2_neg).trace := by
    rw [hA2, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm A2_neg A2_pos, horth]
    ring
  have hexp_sq1 :
      ((P_pos - A2_neg) * (P_pos - A2_neg)).trace
        = (P_pos * P_pos).trace - 2 * (P_pos * A2_neg).trace + (A2_neg * A2_neg).trace := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm A2_neg P_pos]
    ring
  have hexp_sq2 :
      ((A2_pos - tau • Q2) * (A2_pos - tau • Q2)).trace
        = (A2_pos * A2_pos).trace - 2 * tau * A2_pos.trace + r2 * tau ^ 2 := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm A2_pos Q2, hQ2_supp, hQ2_sq]
    simp only [smul_eq_mul]
    ring
  have htr_mul : 2 * tau * A2.trace = 2 * tau * A2_pos.trace - 2 * tau * A2_neg.trace := by
    rw [hA2, Matrix.trace_sub]
    ring
  linarith

end Track13B
