module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Track13.ProductAnsatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Track 13B — Two-Envelope All-`R` Scalar & `2x2` Matrix Product-Ansatz Reduction (Theorem 2.4)

Machine-checked Lean v4.35.0 formalization of Track 12B's Two-Envelope Fourier Product-Ansatz
theorem using the odd interlaced auxiliary profile `q(t) = sin(pi * t)` (with `qhat(0) = 0`):
1. `two_envelope_scalar_minorant`: `p2 * B + q2 * C ≤ p2` for `p2, q2 ≥ 0`, `B ≤ 1`, `C ≤ 0`
   (valid for both signs of `B`).
2. `two_envelope_matrix2x2_minorant`: `p2 * B_mat B11 B12 B22 m1 m2 + q2 * B_mat C11 C12 C22 m1 m2
   ≤ (m1 * m2 : ℝ) * p2` for `p2, q2 ≥ 0`, entrywise `B_ab ≤ a * b`, entrywise `C_ab ≤ 0`, and
   `m1, m2 ∈ {1, 2}` — explicitly requiring ONLY entrywise `C_ab ≤ 0`, NO matrix-NSD condition on `C`.
3. `two_envelope_terminal_tail_2x2_psd`: for `P2 ≥ 0`, `b11 > 0`, `b22 > 0`, ANY `Q2 : ℝ`, and
   `c_K = 0` (`c11 = c12 = c22 = 0`), the terminal tail form is PSD on `ℂ^2` (eliminating the
   `Q_2 < 0` hazard).
4. `two_envelope_scalar_step`: Finset diagonal extraction with `qhat2 i i = 0` (zero `C` diagonal
   penalty).
5. `two_envelope_matrix2x2_step`: Finset diagonal extraction with `qhat2 i i = 0` (zero `C` and
   `G12_0` diagonal penalty).
-/

@[expose] public section

namespace Track13

open scoped BigOperators

/-! ### 1. Two-Envelope Scalar and `2x2` Matrix Minorant Lemmas (Theorem 2.4 Core) -/

/-- Two-Envelope Scalar Minorant Lemma:
    For `p2 ≥ 0`, `q2 ≥ 0`, `B ≤ 1`, and `C ≤ 0`, we have `p2 * B + q2 * C ≤ p2`,
    unconditionally for BOTH signs of `B`. -/
theorem two_envelope_scalar_minorant {p2 q2 B C : ℝ}
    (hp : 0 ≤ p2) (hq : 0 ≤ q2) (hB : B ≤ 1) (hC : C ≤ 0) :
    p2 * B + q2 * C ≤ p2 := by
  have h1 : p2 * B ≤ p2 := scalar_minorant hp hB
  have h2 : q2 * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hC
  linarith

/-- Two-Envelope `2x2` Matrix Minorant Lemma (Theorem 2.4 Core):
    For `p2 ≥ 0`, `q2 ≥ 0`, entrywise `B11 ≤ 1, B12 ≤ 2, B22 ≤ 4`, entrywise
    `C11 ≤ 0, C12 ≤ 0, C22 ≤ 0`, and ANY `m1, m2 ∈ {1, 2}`,
    `p2 * B_mat B11 B12 B22 m1 m2 + q2 * B_mat C11 C12 C22 m1 m2 ≤ (m1 * m2 : ℝ) * p2`.
    Explicitly requires ONLY entrywise `C_ab ≤ 0` — NO matrix negative-semidefiniteness on `C`. -/
theorem two_envelope_matrix2x2_minorant
    {p2 q2 B11 B12 B22 C11 C12 C22 : ℝ} {m1 m2 : ℕ}
    (hp : 0 ≤ p2) (hq : 0 ≤ q2)
    (hB11 : B11 ≤ 1) (hB12 : B12 ≤ 2) (hB22 : B22 ≤ 4)
    (hC11 : C11 ≤ 0) (hC12 : C12 ≤ 0) (hC22 : C22 ≤ 0)
    (hm1 : m1 = 1 ∨ m1 = 2) (hm2 : m2 = 1 ∨ m2 = 2) :
    p2 * B_mat B11 B12 B22 m1 m2 + q2 * B_mat C11 C12 C22 m1 m2
      ≤ (m1 * m2 : ℝ) * p2 := by
  have hB := matrix2x2_minorant hp hB11 hB12 hB22 hm1 hm2
  have hC_entry : B_mat C11 C12 C22 m1 m2 ≤ 0 := by
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp [B_mat, hC11, hC12, hC22]
  have hC : q2 * B_mat C11 C12 C22 m1 m2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hC_entry
  linarith

/-! ### 2. Two-Envelope Terminal Analytic Tail Lemma (`c_K = 0` Eliminates `Q_2 < 0` Hazard) -/

/-- Two-Envelope Terminal Tail PSD Lemma:
    For `P2 ≥ 0`, `b11 > 0`, `b22 > 0`, and ANY real `Q2` (in particular negative `Q_2(alpha)`
    for `alpha` near `1`), setting `c_K = 0` (`c11 = c12 = c22 = 0`) guarantees the terminal
    diagonal tail form is nonnegative on all of `ℂ^2`. -/
theorem two_envelope_terminal_tail_2x2_psd {P2 Q2 b11 b22 : ℝ}
    (hP2 : 0 ≤ P2) (hb11 : 0 < b11) (hb22 : 0 < b22) (x1 y1 x2 y2 : ℝ) :
    0 ≤ (P2 * b11 + Q2 * 0) * (x1 ^ 2 + y1 ^ 2) + (P2 * b22 + Q2 * 0) * (x2 ^ 2 + y2 ^ 2) := by
  have h := terminal_tail_2x2_psd hP2 hb11 hb22 x1 y1 x2 y2
  linarith

/-! ### 3. Two-Envelope Disjoint Diagonal Extraction & Pair-Sum Reductions -/

/-- Two-Envelope Scalar Finite Pair-Sum Step (Theorem 2.4 Target 1 Algebraic Core):
    Because `q(t) = sin(pi * t)` is odd, `qhat2 i i = |qhat(0)|^2 = 0` identically, so the
    auxiliary envelope contributes ZERO diagonal penalty `g0`. -/
theorem two_envelope_scalar_step {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (phat2 qhat2 B C : ι → ι → ℝ) (rho D0 g0 N E_bdry : ℝ)
    (hphat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ phat2 i j)
    (hqhat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ qhat2 i j)
    (hqdiag : ∀ i ∈ S, qhat2 i i = 0)
    (hB : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B i j ≤ 1)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C i j ≤ 0)
    (hdiag : ∀ i ∈ S, phat2 i i * B i i = g0)
    (hfubini :
      0 ≤ (∑ i ∈ S, ∑ j ∈ S, (phat2 i j * B i j + qhat2 i j * C i j))
        - 2 * rho * D0 * (S.card : ℝ) + rho ^ 2 * D0 * N + E_bdry) :
    (2 * rho * D0 - g0) * (S.card : ℝ) - E_bdry
      ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j) + (rho ^ 2 * D0) * N := by
  let G : ι → ι → ℝ := fun i j => phat2 i j * B i j + qhat2 i j * C i j
  have hsplit :
      (∑ i ∈ S, ∑ j ∈ S, G i j)
        = g0 * (S.card : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i, G i j := by
    have hinner :
        ∀ i ∈ S, (∑ j ∈ S, G i j) = g0 + ∑ j ∈ S.erase i, G i j := by
      intro i hi
      rw [← Finset.add_sum_erase S (fun j => G i j) hi]
      simp only [G, hdiag i hi, hqdiag i hi, zero_mul, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hoff :
      (∑ i ∈ S, ∑ j ∈ S.erase i, G i j)
        ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, phat2 i j := by
    refine Finset.sum_le_sum ?_
    intro i hi
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact two_envelope_scalar_minorant (hphat i hi j hjS) (hqhat i hi j hjS)
      (hB i hi j hjS hne) (hC i hi j hjS hne)
  dsimp only [G] at hsplit hoff
  linarith

/-- Two-Envelope `2x2` Matrix Finite Pair-Sum Step (Theorem 2.4 Target 2 Algebraic Core):
    With `qhat2 i i = 0` (zero `C` diagonal penalty) and disjoint multiplicities `m ∈ {1, 2}`
    (zero `G12_0` diagonal penalty), entrywise `B_ab ≤ a * b` and `C_ab ≤ 0` yield the full
    unconditional pair-sum lower bound without any matrix-NSD condition on `C`. -/
theorem two_envelope_matrix2x2_step {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (m : ι → ℕ) (phat2 qhat2 B11 B12 B22 C11 C12 C22 : ι → ι → ℝ)
    (rho1 rho2 D11 D12 D22 G11_0 G22_0 N E_bdry : ℝ)
    (hm : ∀ i ∈ S, m i = 1 ∨ m i = 2)
    (hphat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ phat2 i j)
    (hqhat : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ qhat2 i j)
    (hqdiag : ∀ i ∈ S, qhat2 i i = 0)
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
            (phat2 i j * B_mat (B11 i j) (B12 i j) (B22 i j) (m i) (m j)
              + qhat2 i j * B_mat (C11 i j) (C12 i j) (C22 i j) (m i) (m j)))
        - 2 * (rho1 * D11 + rho2 * D12) * ((S.filter (fun i => m i = 1)).card : ℝ)
        - 2 * (rho1 * D12 + rho2 * D22) * ((S.filter (fun i => m i = 2)).card : ℝ)
        + (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22) * N + E_bdry) :
    (2 * (rho1 * D11 + rho2 * D12) - G11_0) * ((S.filter (fun i => m i = 1)).card : ℝ)
      + (2 * (rho1 * D12 + rho2 * D22) - G22_0) * ((S.filter (fun i => m i = 2)).card : ℝ)
      - E_bdry
      ≤ (∑ i ∈ S, ∑ j ∈ S.erase i, ((m i : ℝ) * (m j : ℝ)) * phat2 i j)
        + (rho1 ^ 2 * D11 + 2 * rho1 * rho2 * D12 + rho2 ^ 2 * D22) * N := by
  let G : ι → ι → ℝ := fun i j =>
    phat2 i j * B_mat (B11 i j) (B12 i j) (B22 i j) (m i) (m j)
      + qhat2 i j * B_mat (C11 i j) (C12 i j) (C22 i j) (m i) (m j)
  have hdiag_val : ∀ i ∈ S, G i i = if m i = 1 then G11_0 else G22_0 := by
    intro i hi
    rcases hm i hi with h1 | h2
    · simp only [G, h1, ↓reduceIte, B_mat, and_self, hqdiag i hi, zero_mul, add_zero]
      exact hdiag1 i hi h1
    · simp only [G, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, B_mat, and_self, hqdiag i hi,
        zero_mul, add_zero]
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
    exact two_envelope_matrix2x2_minorant (hphat i hi j hjS) (hqhat i hi j hjS)
      (hB11 i hi j hjS hne) (hB12 i hi j hjS hne) (hB22 i hi j hjS hne)
      (hC11 i hi j hjS hne) (hC12 i hi j hjS hne) (hC22 i hi j hjS hne)
      (hm i hi) (hm j hjS)
  dsimp only [G] at hsplit hdiag_sum hoff
  linarith

end Track13
