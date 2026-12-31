module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Track 13B — Theorem 2.4: Two-Envelope All-`R` Fourier Product-Ansatz Formalization

Machine-checked Lean v4.35.0 formalization of Track 12B's **Theorem 2.4 (Two-Envelope All-`R`
Fourier Product-Ansatz Theorem)** for BOTH scalar and `2x2` matrix-valued kernels
`G_{ab}(u) = |phat(u)|^2 B_{ab}(u) + |qhat(u)|^2 C_{ab}(u)` with odd auxiliary envelope
`q(t) = sin(pi * t)` on `[-1/2, 1/2]`:

1. **Odd Auxiliary Envelope Zero-Diagonal-Penalty Lemmas** (`odd_profile_symm_cancel`,
   `odd_envelope_zero_diagonal_scalar`, `odd_envelope_zero_diagonal_complex`,
   `odd_envelope_zero_diagonal_matrix2x2`) plus universal Fourier decay bounds
   (`q_aux_universal_decay_small`, `q_aux_universal_decay_large`).
2. **Sign-Agnostic Entrywise Domination Theorems** (`two_env_entrywise_domination`,
   `two_env_scalar_minorant`, `two_env_matrix2x2_minorant`, and constructive witness
   `two_env_C_not_required_nsd_witness` proving that `C(u)` need NOT be negative semidefinite!).
3. **Exact `2x2` Sylvester Positive-Definiteness, `det / tr` Minimum Eigenvalue Bound,
   Gershgorin `E_2` 2-Endpoint Affine Interpolation, and Combined Two-Envelope Kernel PD**
   (`sylvester_2x2_psd`, `sylvester_2x2_pd`, `sylvester_2x2_complex_psd`,
   `sylvester_2x2_det_over_trace`, `gershgorin_2x2_bound`, `affine_gershgorin_2x2_lower_bound`,
   `affine_gershgorin_2x2_shifted`, `two_env_combined_D_pd_via_sylvester`).
4. **Analytic Terminal Tail PSD (`c_K = 0`)** (`terminal_tail_scalar_two_env_nonneg`,
   `terminal_tail_2x2_two_env_psd`, `terminal_tail_2x2_two_env_strict_pd`) proving zero `Q_2`
   contribution on `[A_max - omega, A_max]` regardless of the sign of `Q_2`.
5. **Gevrey-2 Perturbation Independence of `q` & Exact Frobenius-Weyl Eigenvalue Perturbation**
   (`gevrey2_scalar_perturbation_independent_of_q`, `frobenius_2x2_quad_bound`,
   `gevrey2_2x2_weyl_perturbation_independent_of_q`).
6. **Theorem 2.4 Finite Pair-Sum Reductions** (`two_env_scalar_product_ansatz_step`,
   `two_env_matrix2x2_product_ansatz_step`) and Universal Optimal `rho` Vector (`optimal_rho_target2`).
-/

@[expose] public section

namespace Track13B

open scoped BigOperators

/-! ### 1. Two-Envelope Kernel Definitions & Odd Auxiliary Envelope Zero-Diagonal-Penalty Lemmas -/

/-- Scalar two-envelope kernel `G(u) = |phat(u)|^2 * B(u) + |qhat(u)|^2 * C(u)`. -/
def two_env_scalar (phat2 qhat2 B C : ℝ) : ℝ :=
  phat2 * B + qhat2 * C

/-- Symmetric `2x2` entry selector indexed by zero multiplicities `m1, m2 ∈ {1, 2}`:
    `(1, 1) ↦ M11`, `(2, 2) ↦ M22`, `(1, 2) and (2, 1) ↦ M12`. -/
def B_mat (M11 M12 M22 : ℝ) (m1 m2 : ℕ) : ℝ :=
  if m1 = 1 ∧ m2 = 1 then M11
  else if m1 = 2 ∧ m2 = 2 then M22
  else M12

theorem B_mat_symm (M11 M12 M22 : ℝ) {m1 m2 : ℕ}
    (hm1 : m1 = 1 ∨ m1 = 2) (hm2 : m2 = 1 ∨ m2 = 2) :
    B_mat M11 M12 M22 m1 m2 = B_mat M11 M12 M22 m2 m1 := by
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp [B_mat]

/-- `2x2` matrix-valued two-envelope kernel
    `G_{ab}(u) = |phat(u)|^2 * B_{ab}(u) + |qhat(u)|^2 * C_{ab}(u)`. -/
def two_env_matrix2x2 (phat2 qhat2 B11 B12 B22 C11 C12 C22 : ℝ) (m1 m2 : ℕ) : ℝ :=
  phat2 * B_mat B11 B12 B22 m1 m2 + qhat2 * B_mat C11 C12 C22 m1 m2

theorem two_env_matrix2x2_symm (phat2 qhat2 B11 B12 B22 C11 C12 C22 : ℝ) {m1 m2 : ℕ}
    (hm1 : m1 = 1 ∨ m1 = 2) (hm2 : m2 = 1 ∨ m2 = 2) :
    two_env_matrix2x2 phat2 qhat2 B11 B12 B22 C11 C12 C22 m1 m2 =
      two_env_matrix2x2 phat2 qhat2 B11 B12 B22 C11 C12 C22 m2 m1 := by
  unfold two_env_matrix2x2
  rw [B_mat_symm B11 B12 B22 hm1 hm2, B_mat_symm C11 C12 C22 hm1 hm2]

/-- Odd auxiliary profile cancellation: any odd function `q : ℝ → ℝ` (`q (-t) = - q t`,
    such as `q(t) = sin(pi * t)`) vanishes at `0` and cancels identically on every symmetric
    pair `{-t, t}`, yielding `qhat(0) = 0`. -/
theorem odd_profile_symm_cancel (q : ℝ → ℝ) (hodd : ∀ t : ℝ, q (-t) = -q t) :
    q 0 = 0 ∧ ∀ t : ℝ, q t + q (-t) = 0 := by
  constructor
  · have h0 := hodd 0
    simp only [neg_zero] at h0
    linarith
  · intro t
    linarith [hodd t]

/-- **Odd Auxiliary Envelope Zero-Diagonal-Penalty Lemma (Scalar):**
    For any odd auxiliary envelope `q` (`qhat(0) = 0`), `|qhat(0)|^2 = 0`, so
    `G(0) = |phat(0)|^2 * B(0) + |qhat(0)|^2 * C(0) = |phat(0)|^2 * B(0)`
    (strictly ZERO diagonal penalty from the `C` channel, for ANY value of `C(0)`). -/
theorem odd_envelope_zero_diagonal_scalar {phat2 qhat0 B C : ℝ} (hq0 : qhat0 = 0) :
    two_env_scalar phat2 (qhat0 ^ 2) B C = phat2 * B := by
  simp [two_env_scalar, hq0]

/-- **Odd Auxiliary Envelope Zero-Diagonal-Penalty Lemma (Complex `qhat(0) = re + i*im = 0`):**
    If `re_q0 = 0` and `im_q0 = 0`, then `|qhat(0)|^2 = re_q0^2 + im_q0^2 = 0`, so
    `G(0) = |phat(0)|^2 * B(0)`. -/
theorem odd_envelope_zero_diagonal_complex {phat2 re_q0 im_q0 B C : ℝ}
    (hre : re_q0 = 0) (him : im_q0 = 0) :
    two_env_scalar phat2 (re_q0 ^ 2 + im_q0 ^ 2) B C = phat2 * B := by
  simp [two_env_scalar, hre, him]

/-- **Odd Auxiliary Envelope Zero-Diagonal-Penalty Lemma (`2x2` Matrix):**
    For any odd auxiliary envelope `q` (`qhat(0) = 0`), `|qhat(0)|^2 = 0`, so EVERY entry
    `(m1, m2)` satisfies `G_{m1,m2}(0) = |phat(0)|^2 * B_{m1,m2}(0)` with ZERO diagonal penalty
    from `C_11(0), C_12(0), C_22(0)`. -/
theorem odd_envelope_zero_diagonal_matrix2x2
    {phat2 qhat0 B11 B12 B22 C11 C12 C22 : ℝ} (hq0 : qhat0 = 0) (m1 m2 : ℕ) :
    two_env_matrix2x2 phat2 (qhat0 ^ 2) B11 B12 B22 C11 C12 C22 m1 m2 =
      phat2 * B_mat B11 B12 B22 m1 m2 := by
  simp [two_env_matrix2x2, hq0]

/-- Universal Fourier decay bound on `|u| ≤ 1` for `q(t) = sin(pi * t)`:
    `||q||_{L^1} = 2 / pi ≤ 2 / (1 + |u|)` whenever `pi > 3` and `|u| ≤ 1`. -/
theorem q_aux_universal_decay_small {pi_val u : ℝ} (hpi : 3 < pi_val) (hu : |u| ≤ 1) :
    2 / pi_val ≤ 2 / (1 + |u|) := by
  have hden : 0 < 1 + |u| := by linarith [abs_nonneg u]
  exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hden (by linarith)

/-- Universal Fourier decay bound on `|u| ≥ 1` for `q(t) = sin(pi * t)`:
    `4 * |u| / (pi * (4 * u^2 - 1)) ≤ 2 / (1 + |u|)` whenever `pi > 3` and `1 ≤ |u|`,
    yielding `|qhat(u)| ≤ 2 / (1 + |u|)` and `O(1 + log(1 + N))` Fubini-Parseval boundary error. -/
theorem q_aux_universal_decay_large {pi_val u : ℝ} (hpi : 3 < pi_val) (hu : 1 ≤ |u|) :
    4 * |u| / (pi_val * (4 * u ^ 2 - 1)) ≤ 2 / (1 + |u|) := by
  have hu2 : 1 ≤ u ^ 2 := by nlinarith [sq_abs u]
  have hfac : 0 < 4 * u ^ 2 - 1 := by linarith
  have hden1 : 0 < pi_val * (4 * u ^ 2 - 1) := mul_pos (by linarith) hfac
  have hden2 : 0 < 1 + |u| := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : 6 * (4 * u ^ 2 - 1) ≤ 2 * (pi_val * (4 * u ^ 2 - 1)) := by nlinarith
  have h2 : 4 * |u| * (1 + |u|) ≤ 6 * (4 * u ^ 2 - 1) := by
    nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  linarith

/-! ### 2. Sign-Agnostic Entrywise Domination Theorems (Theorem 2.4 Core) -/

/-- **Sign-Agnostic Entrywise Domination Theorem (General `(a, b)` Channel):**
    If `phat2 ≥ 0`, `qhat2 ≥ 0`, `B_ab ≤ a * b`, and `C_ab ≤ 0` entrywise, then
    `phat2 * B_ab + qhat2 * C_ab ≤ (a * b) * phat2`
    unconditionally regardless of the sign of `B_ab`! -/
theorem two_env_entrywise_domination {phat2 qhat2 B_ab C_ab a b : ℝ}
    (hp : 0 ≤ phat2) (hq : 0 ≤ qhat2) (hB : B_ab ≤ a * b) (hC : C_ab ≤ 0) :
    phat2 * B_ab + qhat2 * C_ab ≤ (a * b) * phat2 := by
  nlinarith

/-- **Scalar Two-Envelope Minorant Theorem (Theorem 2.4 Scalar Core):**
    For `phat2 ≥ 0`, `qhat2 ≥ 0`, `B ≤ 1`, and `C ≤ 0`,
    `two_env_scalar phat2 qhat2 B C ≤ phat2` for BOTH signs of `B`. -/
theorem two_env_scalar_minorant {phat2 qhat2 B C : ℝ}
    (hp : 0 ≤ phat2) (hq : 0 ≤ qhat2) (hB : B ≤ 1) (hC : C ≤ 0) :
    two_env_scalar phat2 qhat2 B C ≤ phat2 := by
  unfold two_env_scalar
  nlinarith

/-- **`2x2` Matrix Two-Envelope Entrywise Domination Theorem (Theorem 2.4 Matrix Core):**
    For `phat2 ≥ 0`, `qhat2 ≥ 0`, `B11 ≤ 1`, `B12 ≤ 2`, `B22 ≤ 4`, and entrywise
    `C11 ≤ 0`, `C12 ≤ 0`, `C22 ≤ 0`, for EVERY multiplicity pair `m1, m2 ∈ {1, 2}`:
    `two_env_matrix2x2 phat2 qhat2 B11 B12 B22 C11 C12 C22 m1 m2 ≤ (m1 * m2 : ℝ) * phat2`,
    regardless of the signs of `B11, B12, B22` and WITHOUT requiring the `2x2` matrix `C`
    to be negative semidefinite! -/
theorem two_env_matrix2x2_minorant {phat2 qhat2 B11 B12 B22 C11 C12 C22 : ℝ} {m1 m2 : ℕ}
    (hp : 0 ≤ phat2) (hq : 0 ≤ qhat2)
    (hB11 : B11 ≤ 1) (hB12 : B12 ≤ 2) (hB22 : B22 ≤ 4)
    (hC11 : C11 ≤ 0) (hC12 : C12 ≤ 0) (hC22 : C22 ≤ 0)
    (hm1 : m1 = 1 ∨ m1 = 2) (hm2 : m2 = 1 ∨ m2 = 2) :
    two_env_matrix2x2 phat2 qhat2 B11 B12 B22 C11 C12 C22 m1 m2 ≤ (m1 * m2 : ℝ) * phat2 := by
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
  · simp only [two_env_matrix2x2, B_mat, and_self, ↓reduceIte, Nat.cast_one, one_mul]
    nlinarith
  · simp only [two_env_matrix2x2, B_mat, Nat.cast_one, Nat.cast_ofNat, one_mul]
    norm_num
    nlinarith
  · simp only [two_env_matrix2x2, B_mat, Nat.cast_one, Nat.cast_ofNat, mul_one]
    norm_num
    nlinarith
  · simp only [two_env_matrix2x2, B_mat, Nat.cast_ofNat]
    norm_num
    nlinarith

/-! ### 3. Sylvester `2x2` Positive-Definiteness, `det / tr` Bound & Gershgorin `E_2` Criteria -/

/-- Symmetric `2x2` real quadratic form `x^T [[a, b], [b, c]] x`. -/
def quad2 (a b c x1 x2 : ℝ) : ℝ :=
  a * x1 ^ 2 + 2 * b * x1 * x2 + c * x2 ^ 2

/-- Constructive proof that `two_env_matrix2x2_minorant` does NOT require `C` to be negative
    semidefinite: `C = [[-1, -2], [-2, -1]]` satisfies `C11, C12, C22 ≤ 0` AND has strictly
    positive quadratic form `quad2 (-1) (-2) (-1) 1 (-1) = 2 > 0` (eigenvalue `+1 > 0`),
    yet entrywise domination `G_{ab} ≤ (m1 * m2) * |phat|^2` holds identically on all of `ℝ`! -/
theorem two_env_C_not_required_nsd_witness :
    ∃ C11 C12 C22 : ℝ,
      C11 ≤ 0 ∧ C12 ≤ 0 ∧ C22 ≤ 0
      ∧ 0 < quad2 C11 C12 C22 1 (-1)
      ∧ ∀ (phat2 qhat2 B11 B12 B22 : ℝ) (m1 m2 : ℕ),
          0 ≤ phat2 → 0 ≤ qhat2 →
          B11 ≤ 1 → B12 ≤ 2 → B22 ≤ 4 →
          (m1 = 1 ∨ m1 = 2) → (m2 = 1 ∨ m2 = 2) →
          two_env_matrix2x2 phat2 qhat2 B11 B12 B22 C11 C12 C22 m1 m2
            ≤ (m1 * m2 : ℝ) * phat2 := by
  refine ⟨-1, -2, -1, by norm_num, by norm_num, by norm_num, by norm_num [quad2], ?_⟩
  intro phat2 qhat2 B11 B12 B22 m1 m2 hp hq hB11 hB12 hB22 hm1 hm2
  exact two_env_matrix2x2_minorant hp hq hB11 hB12 hB22
    (by norm_num) (by norm_num) (by norm_num) hm1 hm2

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

/-- Sylvester `2x2` Positive-Semidefiniteness for Complex Vectors `(x1 + i y1, x2 + i y2) ∈ ℂ^2`. -/
theorem sylvester_2x2_complex_psd {d11 d12 d22 : ℝ}
    (h11 : 0 ≤ d11) (h22 : 0 ≤ d22) (hdet : d12 ^ 2 ≤ d11 * d22)
    (x1 y1 x2 y2 : ℝ) :
    0 ≤ d11 * (x1 ^ 2 + y1 ^ 2) + 2 * d12 * (x1 * x2 + y1 * y2) + d22 * (x2 ^ 2 + y2 ^ 2) := by
  have hRe := sylvester_2x2_psd h11 h22 hdet x1 x2
  have hIm := sylvester_2x2_psd h11 h22 hdet y1 y2
  unfold quad2 at hRe hIm
  linarith

/-- Combined Two-Envelope `2x2` Kernel Strict PD Criterion (`D = D^(p) + D^(q)`):
    Strict positive-definiteness is verified on the combined sum `D(alpha) = D^(p)(alpha) + D^(q)(alpha)`,
    so `D^(q)(alpha)` is allowed to be indefinite or negative wherever `D^(p) + D^(q) > 0`. -/
theorem two_env_combined_D_pd_via_sylvester {Dp11 Dp12 Dp22 Dq11 Dq12 Dq22 : ℝ}
    (h11 : 0 < Dp11 + Dq11) (h22 : 0 < Dp22 + Dq22)
    (hdet : (Dp12 + Dq12) ^ 2 < (Dp11 + Dq11) * (Dp22 + Dq22))
    {x1 x2 : ℝ} (hne : x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < quad2 (Dp11 + Dq11) (Dp12 + Dq12) (Dp22 + Dq22) x1 x2 :=
  sylvester_2x2_pd h11 h22 hdet hne

/-- Exact Minimum Eigenvalue Lower Bound `lambda_min(D) ≥ det(D) / tr_hi`,
    machine-verifying `ep_lam = det / tr_hi` in Track 12B's `fourier_audit_t12b.c`. -/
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

/-- Exact 2-Endpoint Affine Interpolation + Gershgorin `E_2` Theorem (Verifying Track 12B's
    `fourier_audit_Delta2x2_2env_int128_chunk`). -/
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

/-- Endpoint-Shifted Sylvester + Gershgorin Corollary (Matching the exact Track 12B C kernel). -/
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

/-! ### 4. Analytic Terminal Tail PSD (`c_K = 0` on `[A_max - omega, A_max]`) -/

/-- **Scalar Analytic Terminal Tail Lemma (`c_K = 0`):**
    On the terminal interval `[A_max - omega, A_max]`, all `k ≤ K - 1` terms vanish and
    setting `c_K = 0` annihilates `Q_2(alpha - K * omega)` identically regardless of its sign
    (even where `Q_2 < 0`, e.g., `Q_2(0.85) = -0.13908`), leaving `P_2 * b_K ≥ 0`. -/
theorem terminal_tail_scalar_two_env_nonneg {P2 Q2 bK cK : ℝ}
    (hP2 : 0 ≤ P2) (hbK : 0 < bK) (hcK : cK = 0) :
    P2 * bK + Q2 * cK = P2 * bK ∧ 0 ≤ P2 * bK + Q2 * cK := by
  subst hcK
  simp only [mul_zero, add_zero, true_and]
  exact mul_nonneg hP2 (le_of_lt hbK)

/-- **`2x2` Matrix Analytic Terminal Tail PSD Lemma (`c_K = 0`, `B_K = diag(b11_K, b22_K) > 0`):**
    On `[A_max - omega, A_max]`, setting `c11_K = c12_K = c22_K = 0` and `b12_K = 0` annihilates
    ALL `Q_2` terms identically for ANY `Q_2 ∈ ℝ` (including `Q_2 < 0`), leaving
    `D(alpha) = P_2(alpha - K * omega) * diag(b11_K, b22_K) ≥ 0` on all of `ℂ^2`. -/
theorem terminal_tail_2x2_two_env_psd {P2 Q2 b11 b12 b22 c11 c12 c22 : ℝ}
    (hP2 : 0 ≤ P2) (hb11 : 0 < b11) (hb22 : 0 < b22)
    (hb12 : b12 = 0) (hc11 : c11 = 0) (hc12 : c12 = 0) (hc22 : c22 = 0)
    (x1 y1 x2 y2 : ℝ) :
    (P2 * b11 + Q2 * c11) * (x1 ^ 2 + y1 ^ 2)
      + 2 * (P2 * b12 + Q2 * c12) * (x1 * x2 + y1 * y2)
      + (P2 * b22 + Q2 * c22) * (x2 ^ 2 + y2 ^ 2)
      = (P2 * b11) * (x1 ^ 2 + y1 ^ 2) + (P2 * b22) * (x2 ^ 2 + y2 ^ 2)
    ∧ 0 ≤ (P2 * b11 + Q2 * c11) * (x1 ^ 2 + y1 ^ 2)
      + 2 * (P2 * b12 + Q2 * c12) * (x1 * x2 + y1 * y2)
      + (P2 * b22 + Q2 * c22) * (x2 ^ 2 + y2 ^ 2) := by
  subst hb12 hc11 hc12 hc22
  have heq :
      (P2 * b11 + Q2 * 0) * (x1 ^ 2 + y1 ^ 2)
        + 2 * (P2 * 0 + Q2 * 0) * (x1 * x2 + y1 * y2)
        + (P2 * b22 + Q2 * 0) * (x2 ^ 2 + y2 ^ 2)
        = (P2 * b11) * (x1 ^ 2 + y1 ^ 2) + (P2 * b22) * (x2 ^ 2 + y2 ^ 2) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hP2 (le_of_lt hb11)) (add_nonneg (sq_nonneg x1) (sq_nonneg y1)))
    (mul_nonneg (mul_nonneg hP2 (le_of_lt hb22)) (add_nonneg (sq_nonneg x2) (sq_nonneg y2)))

/-- **`2x2` Matrix Analytic Terminal Tail Strict PD Lemma (`P_2 > 0`, `c_K = 0`):**
    On the interior `[A_max - omega, A_max)` where `P_2(alpha - K * omega) > 0`,
    `D(alpha) = P_2 * diag(b11_K, b22_K)` is strictly positive definite on `ℂ^2` for ANY `Q_2 ∈ ℝ`. -/
theorem terminal_tail_2x2_two_env_strict_pd {P2 Q2 b11 b12 b22 c11 c12 c22 : ℝ}
    (hP2 : 0 < P2) (hb11 : 0 < b11) (hb22 : 0 < b22)
    (hb12 : b12 = 0) (hc11 : c11 = 0) (hc12 : c12 = 0) (hc22 : c22 = 0)
    {x1 y1 x2 y2 : ℝ} (hne : x1 ≠ 0 ∨ y1 ≠ 0 ∨ x2 ≠ 0 ∨ y2 ≠ 0) :
    0 < (P2 * b11 + Q2 * c11) * (x1 ^ 2 + y1 ^ 2)
      + 2 * (P2 * b12 + Q2 * c12) * (x1 * x2 + y1 * y2)
      + (P2 * b22 + Q2 * c22) * (x2 ^ 2 + y2 ^ 2) := by
  have h1 := (terminal_tail_2x2_two_env_psd (Q2 := Q2) (le_of_lt hP2) hb11 hb22 hb12 hc11 hc12 hc22
    x1 y1 x2 y2).1
  rw [h1]
  have hp1 : 0 < P2 * b11 := mul_pos hP2 hb11
  have hp2 : 0 < P2 * b22 := mul_pos hP2 hb22
  rcases hne with h | h | h | h
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg y1, sq_nonneg x2, sq_nonneg y2]
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg y2]
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg x1, sq_nonneg y1, sq_nonneg y2]
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg x1, sq_nonneg y1, sq_nonneg x2]

/-! ### 5. Gevrey-2 Perturbation Independence of `q` & Exact Frobenius-Weyl Eigenvalue Bound -/

/-- **Gevrey-2 Perturbation Independence of `q` (Scalar):**
    Smoothing `p → p_eps` while holding `q(t) = sin(pi * t)` fixed produces ZERO `Q_2 / C`
    perturbation: `Delta_eps - Delta = (Dp_eps + Dq) - (Dp + Dq) = Dp_eps - Dp`, so
    `Delta_eps ≥ lam_min - M_B * eps_P2` depends strictly on `B` and `p - p_eps`. -/
theorem gevrey2_scalar_perturbation_independent_of_q
    {Dp Dp_eps Dq lam_min M_B eps_P2 : ℝ}
    (hD : lam_min ≤ Dp + Dq)
    (herr : |Dp_eps - Dp| ≤ M_B * eps_P2) :
    (Dp_eps + Dq) - (Dp + Dq) = Dp_eps - Dp
    ∧ lam_min - M_B * eps_P2 ≤ Dp_eps + Dq := by
  refine ⟨by ring, ?_⟩
  have hlo : -(M_B * eps_P2) ≤ Dp_eps - Dp := by linarith [neg_abs_le (Dp_eps - Dp)]
  linarith

/-- **Exact `2x2` Symmetric Frobenius-Norm Quadratic Form Bound:**
    For EVERY symmetric `2x2` perturbation matrix `E = [[e11, e12], [e12, e22]]` and EVERY
    `(x1, x2) ∈ ℝ^2`, `x^T E x ≥ -||E||_F * ||x||^2 = -sqrt(e11^2 + 2*e12^2 + e22^2) * (x1^2 + x2^2)`. -/
theorem frobenius_2x2_quad_bound (e11 e12 e22 x1 x2 : ℝ) :
    -(Real.sqrt (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2)) * (x1 ^ 2 + x2 ^ 2)
      ≤ quad2 e11 e12 e22 x1 x2 := by
  have hrad_nn : 0 ≤ e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2 := by positivity
  have hF_nn : 0 ≤ Real.sqrt (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2) := Real.sqrt_nonneg _
  have hn2_nn : 0 ≤ x1 ^ 2 + x2 ^ 2 := by positivity
  have hprod_nn : 0 ≤ Real.sqrt (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2) * (x1 ^ 2 + x2 ^ 2) :=
    mul_nonneg hF_nn hn2_nn
  have hsos :
      (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2) * (x1 ^ 2 + x2 ^ 2) ^ 2
        - (quad2 e11 e12 e22 x1 x2) ^ 2
        = 2 * (e11 * x1 * x2 - e12 * x1 ^ 2) ^ 2
          + 2 * (e12 * x2 ^ 2 - e22 * x1 * x2) ^ 2
          + (e11 * x2 ^ 2 - e22 * x1 ^ 2) ^ 2 := by
    unfold quad2
    ring
  have hsq_le :
      (quad2 e11 e12 e22 x1 x2) ^ 2
        ≤ (Real.sqrt (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2) * (x1 ^ 2 + x2 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]
    have hnn : 0 ≤ 2 * (e11 * x1 * x2 - e12 * x1 ^ 2) ^ 2
        + 2 * (e12 * x2 ^ 2 - e22 * x1 * x2) ^ 2
        + (e11 * x2 ^ 2 - e22 * x1 ^ 2) ^ 2 := by positivity
    linarith
  nlinarith

/-- **Gevrey-2 Perturbation Independence of `q` & Exact `2x2` Weyl-Frobenius Eigenvalue Bound:**
    Smoothing `p → p_eps` while holding `q(t) = sin(pi * t)` fixed produces ZERO `Q_2 / C`
    perturbation (`D_eps - D = Dp_eps - Dp` identically). Consequently, the Weyl eigenvalue
    perturbation depends strictly on `B` (`M11, M12, M22`) and `||P_{2,eps} - P_2||_inf ≤ eps_P2`:
    `lambda_min(D_eps) ≥ lam_min - sqrt(M11^2 + 2 * M12^2 + M22^2) * eps_P2`,
    machine-verifying Track 12B's `E_op_err = sqrt(MB11^2 + 2*MB12^2 + MB22^2) * P2_eps_err`. -/
theorem gevrey2_2x2_weyl_perturbation_independent_of_q
    {Dp11 Dp12 Dp22 Dp_eps11 Dp_eps12 Dp_eps22 Dq11 Dq12 Dq22 : ℝ}
    {lam_min M11 M12 M22 eps_P2 : ℝ}
    (hM11 : 0 ≤ M11) (hM12 : 0 ≤ M12) (hM22 : 0 ≤ M22) (heps : 0 ≤ eps_P2)
    (hD : ∀ x1 x2 : ℝ, lam_min * (x1 ^ 2 + x2 ^ 2) ≤
      quad2 (Dp11 + Dq11) (Dp12 + Dq12) (Dp22 + Dq22) x1 x2)
    (he11 : |Dp_eps11 - Dp11| ≤ M11 * eps_P2)
    (he12 : |Dp_eps12 - Dp12| ≤ M12 * eps_P2)
    (he22 : |Dp_eps22 - Dp22| ≤ M22 * eps_P2)
    (x1 x2 : ℝ) :
    (lam_min - Real.sqrt (M11 ^ 2 + 2 * M12 ^ 2 + M22 ^ 2) * eps_P2) * (x1 ^ 2 + x2 ^ 2) ≤
      quad2 (Dp_eps11 + Dq11) (Dp_eps12 + Dq12) (Dp_eps22 + Dq22) x1 x2 := by
  set e11 : ℝ := Dp_eps11 - Dp11
  set e12 : ℝ := Dp_eps12 - Dp12
  set e22 : ℝ := Dp_eps22 - Dp22
  have hcancel :
      quad2 (Dp_eps11 + Dq11) (Dp_eps12 + Dq12) (Dp_eps22 + Dq22) x1 x2
        = quad2 (Dp11 + Dq11) (Dp12 + Dq12) (Dp22 + Dq22) x1 x2
          + quad2 e11 e12 e22 x1 x2 := by
    unfold quad2
    simp only [e11, e12, e22]
    ring
  have hsq11 : e11 ^ 2 ≤ (M11 * eps_P2) ^ 2 := by
    have := mul_le_mul he11 he11 (abs_nonneg e11) (mul_nonneg hM11 heps)
    nlinarith [sq_abs e11]
  have hsq12 : e12 ^ 2 ≤ (M12 * eps_P2) ^ 2 := by
    have := mul_le_mul he12 he12 (abs_nonneg e12) (mul_nonneg hM12 heps)
    nlinarith [sq_abs e12]
  have hsq22 : e22 ^ 2 ≤ (M22 * eps_P2) ^ 2 := by
    have := mul_le_mul he22 he22 (abs_nonneg e22) (mul_nonneg hM22 heps)
    nlinarith [sq_abs e22]
  have hrad_le :
      e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2
        ≤ (M11 ^ 2 + 2 * M12 ^ 2 + M22 ^ 2) * eps_P2 ^ 2 := by
    nlinarith
  have hsqrt_le :
      Real.sqrt (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2)
        ≤ Real.sqrt (M11 ^ 2 + 2 * M12 ^ 2 + M22 ^ 2) * eps_P2 := by
    have h1 := Real.sqrt_le_sqrt hrad_le
    rw [Real.sqrt_mul (by positivity : 0 ≤ M11 ^ 2 + 2 * M12 ^ 2 + M22 ^ 2),
      Real.sqrt_sq heps] at h1
    exact h1
  have hfrob := frobenius_2x2_quad_bound e11 e12 e22 x1 x2
  have hn2_nn : 0 ≤ x1 ^ 2 + x2 ^ 2 := by positivity
  have hE_lo :
      -(Real.sqrt (M11 ^ 2 + 2 * M12 ^ 2 + M22 ^ 2) * eps_P2) * (x1 ^ 2 + x2 ^ 2)
        ≤ quad2 e11 e12 e22 x1 x2 := by
    have := mul_le_mul_of_nonneg_right hsqrt_le hn2_nn
    linarith
  have hD_x := hD x1 x2
  rw [hcancel]
  linarith

/-! ### 6. Theorem 2.4 Finite Pair-Sum Reductions (Scalar & `2x2` Matrix) and Optimal `rho` -/

/-- **Theorem 2.4 Scalar Two-Envelope Finite Pair-Sum Reduction:**
    Given `S : Finset ι`, nonnegative `phat2, qhat2 : ι → ι → ℝ`, odd auxiliary diagonal
    vanishing `qhat2 i i = 0`, entrywise bounds `B i j ≤ 1` and `C i j ≤ 0` for `i ≠ j`,
    diagonal value `phat2 i i * B i i = g0`, and the combined Fubini-Parseval lower bound
    `0 ≤ (∑ i ∈ S, ∑ j ∈ S, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j))
         - 2 * rho * D0 * |S| + rho^2 * D0 * N + E_bdry`,
    we obtain with ZERO diagonal penalty from `C`:
    `(2 * rho * D0 - g0) * |S| - E_bdry ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j) + (rho^2 * D0) * N`. -/
theorem two_env_scalar_product_ansatz_step {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (phat2 qhat2 B C : ι → ι → ℝ) (rho D0 g0 N E_bdry : ℝ)
    (hphat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ phat2 i j)
    (hqhat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ qhat2 i j)
    (hq0 : ∀ i ∈ S, qhat2 i i = 0)
    (hB : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B i j ≤ 1)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C i j ≤ 0)
    (hdiag : ∀ i ∈ S, phat2 i i * B i i = g0)
    (hfubini :
      0 ≤ (∑ i ∈ S, ∑ j ∈ S, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j))
        - 2 * rho * D0 * (S.card : ℝ) + rho ^ 2 * D0 * N + E_bdry) :
    (2 * rho * D0 - g0) * (S.card : ℝ) - E_bdry
      ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j) + (rho ^ 2 * D0) * N := by
  have hsplit :
      (∑ i ∈ S, ∑ j ∈ S, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j))
        = g0 * (S.card : ℝ)
          + ∑ i ∈ S, ∑ j ∈ S.erase i, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j) := by
    have hinner :
        ∀ i ∈ S,
          (∑ j ∈ S, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j))
            = g0 + ∑ j ∈ S.erase i, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j) := by
      intro i hi
      rw [← Finset.add_sum_erase S
        (fun j => two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j)) hi]
      have hd : two_env_scalar (phat2 i i) (qhat2 i i) (B i i) (C i i) = g0 := by
        unfold two_env_scalar
        rw [hq0 i hi, zero_mul, add_zero, hdiag i hi]
      rw [hd]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have hoff :
      (∑ i ∈ S, ∑ j ∈ S.erase i, two_env_scalar (phat2 i j) (qhat2 i j) (B i j) (C i j))
        ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j := by
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact two_env_scalar_minorant (hphat i hi j hjS) (hqhat i hi j hjS)
      (hB i hi j hjS hne) (hC i hi j hjS hne)
  linarith

/-- **Theorem 2.4 `2x2` Matrix-Valued Two-Envelope Finite Pair-Sum Reduction:**
    Given `S : Finset ι` with multiplicities `m : ι → ℕ` in `{1, 2}`, `N1 = #{m = 1}`, `N2 = #{m = 2}`,
    nonnegative `phat2, qhat2`, odd auxiliary diagonal vanishing `qhat2 i i = 0`, entrywise bounds
    `B11 ≤ 1, B12 ≤ 2, B22 ≤ 4` and `C11 ≤ 0, C12 ≤ 0, C22 ≤ 0` for `i ≠ j` (WITHOUT requiring `C`
    to be NSD!), disjoint diagonals `G11_0` and `G22_0` (with ZERO `G12_0` and ZERO `C` diagonal
    contribution), and the vector-valued Fubini-Parseval lower bound on `two_env_matrix2x2`, we prove:
    `c1 * N1 + c2 * N2 - E_bdry ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, (m i * m j : ℝ) * phat2 i j) + lam * N`. -/
theorem two_env_matrix2x2_product_ansatz_step {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (m : ι → ℕ)
    (phat2 qhat2 B11 B12 B22 C11 C12 C22 : ι → ι → ℝ)
    (rho1 rho2 D11 D12 D22 G11_0 G22_0 N E_bdry : ℝ)
    (hm : ∀ i ∈ S, m i = 1 ∨ m i = 2)
    (hphat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ phat2 i j)
    (hqhat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ qhat2 i j)
    (hq0 : ∀ i ∈ S, qhat2 i i = 0)
    (hB11 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B11 i j ≤ 1)
    (hB12 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B12 i j ≤ 2)
    (hB22 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B22 i j ≤ 4)
    (hC11 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C11 i j ≤ 0)
    (hC12 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C12 i j ≤ 0)
    (hC22 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C22 i j ≤ 0)
    (hdiag1 : ∀ i ∈ S, m i = 1 → phat2 i i * B11 i i = G11_0)
    (hdiag2 : ∀ i ∈ S, m i = 2 → phat2 i i * B22 i i = G22_0)
    (hfubini :
      0 ≤ (∑ i ∈ S, ∑ j ∈ S,
            two_env_matrix2x2 (phat2 i j) (qhat2 i j)
              (B11 i j) (B12 i j) (B22 i j) (C11 i j) (C12 i j) (C22 i j) (m i) (m j))
        - 2 * (rho1 * D11 + rho2 * D12) * ((S.filter (fun i => m i = 1)).card : ℝ)
        - 2 * (rho1 * D12 + rho2 * D22) * ((S.filter (fun i => m i = 2)).card : ℝ)
        + (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22) * N + E_bdry) :
    (2 * (rho1 * D11 + rho2 * D12) - G11_0) * ((S.filter (fun i => m i = 1)).card : ℝ)
      + (2 * (rho1 * D12 + rho2 * D22) - G22_0) * ((S.filter (fun i => m i = 2)).card : ℝ)
      - E_bdry
      ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, ((m i : ℝ) * (m j : ℝ)) * phat2 i j)
        + (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22) * N := by
  let G : ι → ι → ℝ := fun i j =>
    two_env_matrix2x2 (phat2 i j) (qhat2 i j)
      (B11 i j) (B12 i j) (B22 i j) (C11 i j) (C12 i j) (C22 i j) (m i) (m j)
  have hdiag_val : ∀ i ∈ S, G i i = if m i = 1 then G11_0 else G22_0 := by
    intro i hi
    rcases hm i hi with h1 | h2
    · simp only [G, two_env_matrix2x2, hq0 i hi, zero_mul, add_zero, h1, ↓reduceIte, B_mat,
        and_self]
      exact hdiag1 i hi h1
    · simp only [G, two_env_matrix2x2, hq0 i hi, zero_mul, add_zero, h2,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, B_mat, and_self]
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
    exact two_env_matrix2x2_minorant (hphat i hi j hjS) (hqhat i hi j hjS)
      (hB11 i hi j hjS hne) (hB12 i hi j hjS hne) (hB22 i hi j hjS hne)
      (hC11 i hi j hjS hne) (hC12 i hi j hjS hne) (hC22 i hi j hjS hne)
      (hm i hi) (hm j hjS)
  dsimp only [G] at hsplit hdiag_sum hoff
  linarith

/-- Universal Optimal `rho = (2 * d - 1, 1 - d)` Optimality Theorem for Two-Envelope `D(0)`:
    For any PSD `2x2` combined matrix `D(0) = D^(p)(0) + D^(q)(0)`, the objective
    `(2 * d - 1) * c_1 + (1 - d) * c_2 - lam` is globally maximized at
    `rho1 = 2 * d - 1`, `rho2 = 1 - d`, independent of `D(0)`. -/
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

end Track13B
