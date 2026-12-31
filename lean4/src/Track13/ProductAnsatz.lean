module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Track 13 — All-`R` Scalar & `2x2` Matrix-Valued Product-Ansatz Reduction (Theorems 2.2 & 2.3)

Machine-checked formalization of Track 12's core Fourier Product-Ansatz theorems:
1. Scalar Minorant Lemma (`scalar_minorant`, Theorem 2.2 core) — valid for BOTH signs of `B`.
2. `2x2` Matrix Minorant Lemma (`matrix2x2_minorant`, Theorem 2.3 core) — valid for ALL signs of
   `B_11, B_12, B_22` and ALL multiplicities `m_i, m_j ∈ {1, 2}`.
3. Sylvester `2x2` Positive-Semidefiniteness, Positive-Definiteness, Complex `(x1, y1, x2, y2)`
   Hermitian Form, and Exact `det / tr` Minimum Eigenvalue Lower Bound (verifying `fourier_audit.c`).
4. Exact 2-Endpoint Affine Interpolation + Gershgorin `E_2` Continuous PD Theorem (verifying
   `fourier_audit_Delta2x2_int128_chunk` in Track 12's native C kernel).
5. Terminal Analytic Tail Lemma for `P_2 * diag(b11, b22)`.
6. Disjoint Diagonal Extraction and Exact Algebraic Product-Ansatz Reductions for both
   Theorem 2.2 (Scalar) and Theorem 2.3 (`2x2` Matrix), plus Universal Optimal `rho` Vector proof.
-/

@[expose] public section

namespace Track13

open scoped BigOperators

/-! ### 1. Scalar and `2x2` Matrix Minorant Lemmas -/

/-- Scalar Product-Ansatz Minorant Lemma (Theorem 2.2 Core):
    For `p2 ≥ 0` and `B ≤ 1`, `p2 * B ≤ p2`, unconditionally for BOTH signs of `B`. -/
theorem scalar_minorant {p2 B : ℝ} (hp : 0 ≤ p2) (hB : B ≤ 1) : p2 * B ≤ p2 := by
  nlinarith

/-- Symmetric `2x2` entry selector indexed by zero multiplicities `m1, m2 ∈ {1, 2}`:
    `(1, 1) ↦ B11`, `(2, 2) ↦ B22`, `(1, 2) and (2, 1) ↦ B12`. -/
def B_mat (B11 B12 B22 : ℝ) (m1 m2 : ℕ) : ℝ :=
  if m1 = 1 ∧ m2 = 1 then B11
  else if m1 = 2 ∧ m2 = 2 then B22
  else B12

theorem B_mat_symm (B11 B12 B22 : ℝ) {m1 m2 : ℕ}
    (hm1 : m1 = 1 ∨ m1 = 2) (hm2 : m2 = 1 ∨ m2 = 2) :
    B_mat B11 B12 B22 m1 m2 = B_mat B11 B12 B22 m2 m1 := by
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp [B_mat]

/-- `2x2` Matrix Minorant Lemma (Theorem 2.3 Core):
    For `p2 ≥ 0`, `B11 ≤ 1`, `B12 ≤ 2`, `B22 ≤ 4`, and ANY `m1, m2 ∈ {1, 2}`,
    `G(m1, m2) = p2 * B_mat B11 B12 B22 m1 m2 ≤ (m1 * m2 : ℝ) * p2` for ALL signs of `B11, B12, B22`. -/
theorem matrix2x2_minorant {p2 B11 B12 B22 : ℝ} {m1 m2 : ℕ}
    (hp : 0 ≤ p2) (h11 : B11 ≤ 1) (h12 : B12 ≤ 2) (h22 : B22 ≤ 4)
    (hm1 : m1 = 1 ∨ m1 = 2) (hm2 : m2 = 1 ∨ m2 = 2) :
    p2 * B_mat B11 B12 B22 m1 m2 ≤ (m1 * m2 : ℝ) * p2 := by
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
  · simp only [B_mat, and_self, ↓reduceIte, Nat.cast_one, one_mul]
    nlinarith
  · simp only [B_mat, Nat.cast_one, Nat.cast_ofNat, one_mul]
    norm_num
    nlinarith
  · simp only [B_mat, Nat.cast_one, Nat.cast_ofNat, mul_one]
    norm_num
    nlinarith
  · simp only [B_mat, Nat.cast_ofNat]
    norm_num
    nlinarith

/-! ### 2. Sylvester `2x2` Positive-Definiteness and C-Kernel `det / tr` Eigenvalue Bound -/

/-- Symmetric `2x2` real quadratic form `x^T [[a, b], [b, c]] x`. -/
def quad2 (a b c x1 x2 : ℝ) : ℝ :=
  a * x1 ^ 2 + 2 * b * x1 * x2 + c * x2 ^ 2

/-- Sylvester `2x2` Positive-Semidefiniteness Lemma (Real vectors):
    If `d11 ≥ 0`, `d22 ≥ 0`, and `d11 * d22 ≥ d12^2`, then `quad2 d11 d12 d22 x1 x2 ≥ 0`. -/
theorem sylvester_2x2_psd {d11 d12 d22 : ℝ}
    (h11 : 0 ≤ d11) (h22 : 0 ≤ d22) (hdet : d12 ^ 2 ≤ d11 * d22) (x1 x2 : ℝ) :
    0 ≤ quad2 d11 d12 d22 x1 x2 := by
  unfold quad2
  rcases eq_or_lt_of_le h11 with rfl | h11_pos
  · have h12 : d12 = 0 := by nlinarith [sq_nonneg d12]
    subst h12
    nlinarith [sq_nonneg x2]
  · have hmul :
        d11 * (d11 * x1 ^ 2 + 2 * d12 * x1 * x2 + d22 * x2 ^ 2)
          = (d11 * x1 + d12 * x2) ^ 2 + (d11 * d22 - d12 ^ 2) * x2 ^ 2 := by ring
    have hrhs : 0 ≤ (d11 * x1 + d12 * x2) ^ 2 + (d11 * d22 - d12 ^ 2) * x2 ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith

/-- Sylvester `2x2` Strict Positive-Definiteness Lemma:
    If `d11 > 0`, `d22 > 0`, `d11 * d22 > d12^2`, and `(x1, x2) ≠ (0, 0)`, then `quad2 > 0`. -/
theorem sylvester_2x2_pd {d11 d12 d22 : ℝ}
    (h11 : 0 < d11) (_h22 : 0 < d22) (hdet : d12 ^ 2 < d11 * d22)
    {x1 x2 : ℝ} (hne : x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < quad2 d11 d12 d22 x1 x2 := by
  unfold quad2
  have hmul :
      d11 * (d11 * x1 ^ 2 + 2 * d12 * x1 * x2 + d22 * x2 ^ 2)
        = (d11 * x1 + d12 * x2) ^ 2 + (d11 * d22 - d12 ^ 2) * x2 ^ 2 := by ring
  by_cases hx2 : x2 = 0
  · subst hx2
    have hx1 : x1 ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    have hx1sq : 0 < x1 ^ 2 := sq_pos_of_ne_zero hx1
    nlinarith
  · have hx2sq : 0 < x2 ^ 2 := sq_pos_of_ne_zero hx2
    have hpos : 0 < (d11 * x1 + d12 * x2) ^ 2 + (d11 * d22 - d12 ^ 2) * x2 ^ 2 := by
      nlinarith [sq_nonneg (d11 * x1 + d12 * x2)]
    nlinarith

/-- Sylvester `2x2` Positive-Semidefiniteness for Complex Vectors `(x1 + i y1, x2 + i y2) ∈ ℂ^2`:
    For real `d11 ≥ 0`, `d22 ≥ 0`, `d11 * d22 ≥ d12^2`, and ANY `(x1, y1, x2, y2) ∈ ℝ^4`,
    `d11 * (x1^2 + y1^2) + 2 * d12 * (x1*x2 + y1*y2) + d22 * (x2^2 + y2^2) ≥ 0`. -/
theorem sylvester_2x2_complex_psd {d11 d12 d22 : ℝ}
    (h11 : 0 ≤ d11) (h22 : 0 ≤ d22) (hdet : d12 ^ 2 ≤ d11 * d22)
    (x1 y1 x2 y2 : ℝ) :
    0 ≤ d11 * (x1 ^ 2 + y1 ^ 2) + 2 * d12 * (x1 * x2 + y1 * y2) + d22 * (x2 ^ 2 + y2 ^ 2) := by
  have hRe := sylvester_2x2_psd h11 h22 hdet x1 x2
  have hIm := sylvester_2x2_psd h11 h22 hdet y1 y2
  unfold quad2 at hRe hIm
  linarith

/-- Exact Minimum Eigenvalue Lower Bound `lambda_min(D) ≥ det(D) / tr(D)` (and `≥ det(D) / tr_hi`),
    machine-verifying the `ep_lam = det / tr_hi` formula in Track 12's `fourier_audit.c`. -/
theorem sylvester_2x2_det_over_trace {d11 d12 d22 tr_hi : ℝ}
    (h11 : 0 < d11) (h22 : 0 < d22) (hdet : 0 < d11 * d22 - d12 ^ 2)
    (htr : d11 + d22 ≤ tr_hi) (x1 x2 : ℝ) :
    ((d11 * d22 - d12 ^ 2) / tr_hi) * (x1 ^ 2 + x2 ^ 2) ≤ quad2 d11 d12 d22 x1 x2 := by
  have hsum_pos : 0 < d11 + d22 := by linarith
  have hsum_ne : d11 + d22 ≠ 0 := ne_of_gt hsum_pos
  have hstep1 :
      ((d11 * d22 - d12 ^ 2) / (d11 + d22)) * (x1 ^ 2 + x2 ^ 2) ≤ quad2 d11 d12 d22 x1 x2 := by
    have hdiag1 : 0 ≤ d11 - (d11 * d22 - d12 ^ 2) / (d11 + d22) := by
      have hid : d11 - (d11 * d22 - d12 ^ 2) / (d11 + d22) = (d11 ^ 2 + d12 ^ 2) / (d11 + d22) := by
        field_simp [hsum_ne]
        ring
      rw [hid]
      exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hsum_pos)
    have hdiag2 : 0 ≤ d22 - (d11 * d22 - d12 ^ 2) / (d11 + d22) := by
      have hid : d22 - (d11 * d22 - d12 ^ 2) / (d11 + d22) = (d22 ^ 2 + d12 ^ 2) / (d11 + d22) := by
        field_simp [hsum_ne]
        ring
      rw [hid]
      exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hsum_pos)
    have hdet' :
        d12 ^ 2 ≤ (d11 - (d11 * d22 - d12 ^ 2) / (d11 + d22))
          * (d22 - (d11 * d22 - d12 ^ 2) / (d11 + d22)) := by
      have hid :
          (d11 - (d11 * d22 - d12 ^ 2) / (d11 + d22))
            * (d22 - (d11 * d22 - d12 ^ 2) / (d11 + d22)) - d12 ^ 2
            = (d11 * d22 - d12 ^ 2) ^ 2 / (d11 + d22) ^ 2 := by
        field_simp [hsum_ne]
        ring
      have hnn : 0 ≤ (d11 * d22 - d12 ^ 2) ^ 2 / (d11 + d22) ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hq := sylvester_2x2_psd hdiag1 hdiag2 hdet' x1 x2
    unfold quad2 at hq ⊢
    linarith
  have hmono : (d11 * d22 - d12 ^ 2) / tr_hi ≤ (d11 * d22 - d12 ^ 2) / (d11 + d22) :=
    div_le_div_of_nonneg_left (le_of_lt hdet) hsum_pos htr
  have hnorm : 0 ≤ x1 ^ 2 + x2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hstep0 :
      ((d11 * d22 - d12 ^ 2) / tr_hi) * (x1 ^ 2 + x2 ^ 2)
        ≤ ((d11 * d22 - d12 ^ 2) / (d11 + d22)) * (x1 ^ 2 + x2 ^ 2) :=
    mul_le_mul_of_nonneg_right hmono hnorm
  linarith

/-! ### 3. 2-Endpoint Affine Interpolation & Gershgorin `E_2` Theorem (Track 12 C Kernel Verification) -/

/-- Gershgorin `2x2` Operator-Norm Bound:
    If `|e11| + |e12| ≤ err` and `|e22| + |e12| ≤ err`, then
    `-err * (x1^2 + x2^2) ≤ quad2 e11 e12 e22 x1 x2`. -/
theorem gershgorin_2x2_bound {e11 e12 e22 err : ℝ}
    (hg1 : |e11| + |e12| ≤ err) (hg2 : |e22| + |e12| ≤ err) (x1 x2 : ℝ) :
    -err * (x1 ^ 2 + x2 ^ 2) ≤ quad2 e11 e12 e22 x1 x2 := by
  unfold quad2
  have h1 : -|e11| * x1 ^ 2 ≤ e11 * x1 ^ 2 := by
    have := neg_abs_le e11
    nlinarith [sq_nonneg x1]
  have h2 : -|e22| * x2 ^ 2 ≤ e22 * x2 ^ 2 := by
    have := neg_abs_le e22
    nlinarith [sq_nonneg x2]
  have hcross : -|e12| * (x1 ^ 2 + x2 ^ 2) ≤ 2 * e12 * x1 * x2 := by
    have habs : -(2 * |e12| * |x1 * x2|) ≤ 2 * e12 * x1 * x2 := by
      have h := neg_abs_le (e12 * (x1 * x2))
      rw [abs_mul] at h
      linarith
    have hamgm : 2 * |x1 * x2| ≤ x1 ^ 2 + x2 ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x1| - |x2|), sq_abs x1, sq_abs x2]
    have hmul : 2 * |e12| * |x1 * x2| ≤ |e12| * (x1 ^ 2 + x2 ^ 2) := by
      have := mul_le_mul_of_nonneg_left hamgm (abs_nonneg e12)
      linarith
    linarith
  nlinarith [sq_nonneg x1, sq_nonneg x2]

/-- Exact 2-Endpoint Affine Interpolation + Gershgorin `E_2` Theorem (Verifying Track 12's
    `fourier_audit_Delta2x2_int128_chunk`):
    If symmetric `2x2` endpoint matrices `D_a, D_b ≥ lam_0 * I` and remainder matrix `E` satisfies
    `|e11| + |e12| ≤ err` and `|e22| + |e12| ≤ err`, then for EVERY `t ∈ [0, 1]` and EVERY `(x1, x2)`,
    `((1 - t) D_a + t D_b + E) ≥ (lam_0 - err) * I`. -/
theorem affine_gershgorin_2x2_lower_bound
    {a11 a12 a22 b11 b12 b22 e11 e12 e22 lam0 err t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hDa : ∀ x1 x2 : ℝ, lam0 * (x1 ^ 2 + x2 ^ 2) ≤ quad2 a11 a12 a22 x1 x2)
    (hDb : ∀ x1 x2 : ℝ, lam0 * (x1 ^ 2 + x2 ^ 2) ≤ quad2 b11 b12 b22 x1 x2)
    (hg1 : |e11| + |e12| ≤ err) (hg2 : |e22| + |e12| ≤ err)
    (x1 x2 : ℝ) :
    (lam0 - err) * (x1 ^ 2 + x2 ^ 2) ≤
      quad2 ((1 - t) * a11 + t * b11 + e11)
            ((1 - t) * a12 + t * b12 + e12)
            ((1 - t) * a22 + t * b22 + e22) x1 x2 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlin :
      quad2 ((1 - t) * a11 + t * b11 + e11)
            ((1 - t) * a12 + t * b12 + e12)
            ((1 - t) * a22 + t * b22 + e22) x1 x2
        = (1 - t) * quad2 a11 a12 a22 x1 x2
          + t * quad2 b11 b12 b22 x1 x2
          + quad2 e11 e12 e22 x1 x2 := by
    unfold quad2
    ring
  rw [hlin]
  have hA := mul_le_mul_of_nonneg_left (hDa x1 x2) h1t
  have hB := mul_le_mul_of_nonneg_left (hDb x1 x2) ht0
  have hE := gershgorin_2x2_bound hg1 hg2 x1 x2
  linarith

/-- Endpoint-Shifted Sylvester + Gershgorin Corollary (Matching the exact C kernel workflow):
    If `D_a - err * I ≥ lam_lo * I` and `D_b - err * I ≥ lam_lo * I` (certified via Sylvester on
    `L(± r_a) - E_2 * I`), then `(1 - t) D_a + t D_b + E ≥ lam_lo * I` for ALL `t ∈ [0, 1]`. -/
theorem affine_gershgorin_2x2_shifted
    {a11 a12 a22 b11 b12 b22 e11 e12 e22 lam_lo err t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hDa : ∀ x1 x2 : ℝ, lam_lo * (x1 ^ 2 + x2 ^ 2) ≤ quad2 (a11 - err) a12 (a22 - err) x1 x2)
    (hDb : ∀ x1 x2 : ℝ, lam_lo * (x1 ^ 2 + x2 ^ 2) ≤ quad2 (b11 - err) b12 (b22 - err) x1 x2)
    (hg1 : |e11| + |e12| ≤ err) (hg2 : |e22| + |e12| ≤ err)
    (x1 x2 : ℝ) :
    lam_lo * (x1 ^ 2 + x2 ^ 2) ≤
      quad2 ((1 - t) * a11 + t * b11 + e11)
            ((1 - t) * a12 + t * b12 + e12)
            ((1 - t) * a22 + t * b22 + e22) x1 x2 := by
  have hDa' : ∀ u v : ℝ, (lam_lo + err) * (u ^ 2 + v ^ 2) ≤ quad2 a11 a12 a22 u v := by
    intro u v
    have h := hDa u v
    unfold quad2 at h ⊢
    linarith
  have hDb' : ∀ u v : ℝ, (lam_lo + err) * (u ^ 2 + v ^ 2) ≤ quad2 b11 b12 b22 u v := by
    intro u v
    have h := hDb u v
    unfold quad2 at h ⊢
    linarith
  have hmain := affine_gershgorin_2x2_lower_bound ht0 ht1 hDa' hDb' hg1 hg2 x1 x2
  linarith

/-! ### 4. Terminal Analytic Tail Lemma (`[A_max - omega, A_max]`) -/

/-- Terminal Analytic Tail Lemma:
    For `P_2 ≥ 0` and diagonal `B_K = diag(b11, b22)` with `b11 > 0, b22 > 0`,
    `P_2 * B_K` is positive semidefinite on both `ℝ^2` and `ℂ^2`. -/
theorem terminal_tail_2x2_psd {P2 b11 b22 : ℝ}
    (hP2 : 0 ≤ P2) (hb11 : 0 < b11) (hb22 : 0 < b22) (x1 y1 x2 y2 : ℝ) :
    0 ≤ (P2 * b11) * (x1 ^ 2 + y1 ^ 2) + (P2 * b22) * (x2 ^ 2 + y2 ^ 2) := by
  have h1 : 0 ≤ P2 * b11 := mul_nonneg hP2 (le_of_lt hb11)
  have h2 : 0 ≤ P2 * b22 := mul_nonneg hP2 (le_of_lt hb22)
  exact add_nonneg
    (mul_nonneg h1 (add_nonneg (sq_nonneg x1) (sq_nonneg y1)))
    (mul_nonneg h2 (add_nonneg (sq_nonneg x2) (sq_nonneg y2)))

/-! ### 5. Exact Disjoint Diagonal Extraction & Product-Ansatz Reductions (Theorems 2.2 & 2.3) -/

/-- Scalar Product-Ansatz Finite Pair-Sum Step (Theorem 2.2 Algebraic Core):
    Given `S : Finset ι`, nonnegative `phat2 : ι → ι → ℝ`, `B : ι → ι → ℝ` with `B i j ≤ 1`
    for all `i ≠ j`, and the Fubini-Parseval lower bound
    `0 ≤ (∑ i ∈ S, ∑ j ∈ S, phat2 i j * B i j) - 2 * rho * D0 * |S| + rho^2 * D0 * N + E_bdry`
    with diagonal value `phat2 i i * B i i = g0`, we obtain:
    `∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j + (rho^2 * D0) * N ≥ (2 * rho * D0 - g0) * |S| - E_bdry`. -/
theorem scalar_product_ansatz_step {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (phat2 B : ι → ι → ℝ) (rho D0 g0 N E_bdry : ℝ)
    (hphat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ phat2 i j)
    (hB : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B i j ≤ 1)
    (hdiag : ∀ i ∈ S, phat2 i i * B i i = g0)
    (hfubini :
      0 ≤ (∑ i ∈ S, ∑ j ∈ S, phat2 i j * B i j)
        - 2 * rho * D0 * (S.card : ℝ) + rho ^ 2 * D0 * N + E_bdry) :
    (2 * rho * D0 - g0) * (S.card : ℝ) - E_bdry
      ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j) + (rho ^ 2 * D0) * N := by
  have hsplit :
      (∑ i ∈ S, ∑ j ∈ S, phat2 i j * B i j)
        = g0 * (S.card : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j * B i j := by
    have hinner :
        ∀ i ∈ S, (∑ j ∈ S, phat2 i j * B i j)
          = g0 + ∑ j ∈ S.erase i, phat2 i j * B i j := by
      intro i hi
      rw [← Finset.add_sum_erase S (fun j => phat2 i j * B i j) hi, hdiag i hi]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hoff :
      (∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j * B i j)
        ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j := by
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact scalar_minorant (hphat i hi j hjS) (hB i hi j hjS hne)
  linarith

/-- `2x2` Matrix-Valued Product-Ansatz Finite Pair-Sum Step (Theorem 2.3 Algebraic Core):
    Given `S : Finset ι` with multiplicities `m : ι → ℕ` taking values in `{1, 2}`,
    `N1 = (S.filter (m · = 1)).card`, `N2 = (S.filter (m · = 2)).card`,
    nonnegative `phat2 i j ≥ 0`, entry functions `B11 ≤ 1`, `B12 ≤ 2`, `B22 ≤ 4`,
    disjoint diagonal values `G11_0` (on `m i = 1`) and `G22_0` (on `m i = 2`) with ZERO `G12_0`
    diagonal contribution, and the vector-valued Fubini-Parseval lower bound
    `0 ≤ (∑ i ∈ S, ∑ j ∈ S, phat2 i j * B_mat (B11 i j) (B12 i j) (B22 i j) (m i) (m j))
         - 2*(rho1*D11 + rho2*D12)*N1 - 2*(rho1*D12 + rho2*D22)*N2 + lam*N + E_bdry`,
    we obtain unconditionally:
    `c1 * N1 + c2 * N2 - E_bdry ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, (m i * m j : ℝ) * phat2 i j) + lam * N`. -/
theorem matrix2x2_product_ansatz_step {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (m : ι → ℕ) (phat2 B11 B12 B22 : ι → ι → ℝ)
    (rho1 rho2 D11 D12 D22 G11_0 G22_0 N E_bdry : ℝ)
    (hm : ∀ i ∈ S, m i = 1 ∨ m i = 2)
    (hphat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ phat2 i j)
    (hB11 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B11 i j ≤ 1)
    (hB12 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B12 i j ≤ 2)
    (hB22 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B22 i j ≤ 4)
    (hdiag1 : ∀ i ∈ S, m i = 1 → phat2 i i * B11 i i = G11_0)
    (hdiag2 : ∀ i ∈ S, m i = 2 → phat2 i i * B22 i i = G22_0)
    (hfubini :
      0 ≤ (∑ i ∈ S, ∑ j ∈ S, phat2 i j * B_mat (B11 i j) (B12 i j) (B22 i j) (m i) (m j))
        - 2 * (rho1 * D11 + rho2 * D12) * ((S.filter (fun i => m i = 1)).card : ℝ)
        - 2 * (rho1 * D12 + rho2 * D22) * ((S.filter (fun i => m i = 2)).card : ℝ)
        + (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22) * N + E_bdry) :
    (2 * (rho1 * D11 + rho2 * D12) - G11_0) * ((S.filter (fun i => m i = 1)).card : ℝ)
      + (2 * (rho1 * D12 + rho2 * D22) - G22_0) * ((S.filter (fun i => m i = 2)).card : ℝ)
      - E_bdry
      ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, ((m i : ℝ) * (m j : ℝ)) * phat2 i j)
        + (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22) * N := by
  let G : ι → ι → ℝ := fun i j => phat2 i j * B_mat (B11 i j) (B12 i j) (B22 i j) (m i) (m j)
  have hdiag_val : ∀ i ∈ S, G i i = if m i = 1 then G11_0 else G22_0 := by
    intro i hi
    rcases hm i hi with h1 | h2
    · simp only [G, h1, ↓reduceIte, B_mat, and_self]
      exact hdiag1 i hi h1
    · simp only [G, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, B_mat, and_self]
      exact hdiag2 i hi h2
  have hdiag_sum :
      (∑ i ∈ S, G i i)
        = G11_0 * ((S.filter (fun i => m i = 1)).card : ℝ)
          + G22_0 * ((S.filter (fun i => m i = 2)).card : ℝ) := by
    rw [Finset.sum_congr rfl hdiag_val, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have hfilt2 : S.filter (fun i => ¬ m i = 1) = S.filter (fun i => m i = 2) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hne1⟩
        refine ⟨hi, ?_⟩
        rcases hm i hi with h1 | h2
        · exact absurd h1 hne1
        · exact h2
      · rintro ⟨hi, h2⟩
        exact ⟨hi, by omega⟩
    rw [hfilt2, mul_comm _ G11_0, mul_comm _ G22_0]
  have hsplit :
      (∑ i ∈ S, ∑ j ∈ S, G i j)
        = (∑ i ∈ S, G i i) + ∑ i ∈ S, ∑ j ∈ S.erase i, G i j := by
    have hinner : ∀ i ∈ S, (∑ j ∈ S, G i j) = G i i + ∑ j ∈ S.erase i, G i j := by
      intro i hi
      rw [← Finset.add_sum_erase S (fun j => G i j) hi]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hoff :
      (∑ i ∈ S, ∑ j ∈ S.erase i, G i j)
        ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, ((m i : ℝ) * (m j : ℝ)) * phat2 i j := by
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact matrix2x2_minorant (hphat i hi j hjS) (hB11 i hi j hjS hne)
      (hB12 i hi j hjS hne) (hB22 i hi j hjS hne) (hm i hi) (hm j hjS)
  dsimp only [G] at hsplit hdiag_sum hoff
  linarith

/-- Universal Optimal `rho = (2*d - 1, 1 - d)` Optimality Remark (Theorem 2.3 Remark 5):
    For any PSD `2x2` matrix `D(0)`, the objective `(2*d - 1)*c_1 + (1 - d)*c_2 - lam` is
    globally maximized at `rho1 = 2*d - 1`, `rho2 = 1 - d`, independent of `D(0)`. -/
theorem optimal_rho_target2 {D11 D12 D22 G11 G22 d rho1 rho2 : ℝ}
    (h11 : 0 ≤ D11) (h22 : 0 ≤ D22) (hdet : D12 ^ 2 ≤ D11 * D22) :
    (2 * d - 1) * (2 * (rho1 * D11 + rho2 * D12) - G11)
      + (1 - d) * (2 * (rho1 * D12 + rho2 * D22) - G22)
      - (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22)
    ≤ (2 * d - 1) * (2 * ((2 * d - 1) * D11 + (1 - d) * D12) - G11)
      + (1 - d) * (2 * ((2 * d - 1) * D12 + (1 - d) * D22) - G22)
      - ((2 * d - 1) ^ 2 * D11 + 2 * (2 * d - 1) * (1 - d) * D12 + (1 - d) ^ 2 * D22) := by
  have hpsd := sylvester_2x2_psd h11 h22 hdet (rho1 - (2 * d - 1)) (rho2 - (1 - d))
  unfold quad2 at hpsd
  linarith

end Track13
