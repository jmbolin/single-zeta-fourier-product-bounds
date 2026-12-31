# Lean v4.35.0 Formalization Receipt — Track 13B (Two-Envelope >84.00% Records, v2.0.0)

* **Toolchain:** Lean v4.35.0 (`leanprover/lean4:v4.35.0`), Mathlib4 pinned at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`
* **Build Result:** `lake build` completed cleanly (1,682 Lake jobs, exit code `0`, `0` errors, `0` warnings)
  * `Track13.TwoEnvelopeAnsatz` (11s)
  * `Track13.WorldRecordBounds` (47s)
  * `Track13.WorldRecordBounds2Env` (71s)
  * `Track13` (38s)
* **Axiom Verification:** `VerifyAxioms.lean` exit code `0` — **71 / 71** audited theorems verified strictly on a subset of `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0` global axioms, `0 native_decide`.
  * Preserved v1.0.0 Track 13 theorems: 51 theorems (`HuberInequality`, `ProductAnsatz`, `SideConditions`, `WorldRecordBounds`)
  * New v2.0.0 Track 13B theorems: 20 theorems (`TwoEnvelopeAnsatz`: 5 theorems; `WorldRecordBounds2Env`: 15 theorems)
* **Key Machine-Checked Two-Envelope Claims (Theorem 2.4, `q(t) = sin(pi * t)`):**
  * `two_envelope_scalar_minorant` & `two_envelope_matrix2x2_minorant`: entrywise `B_ab <= a * b` and `C_ab <= 0` suffice with NO matrix-NSD condition on `C`.
  * `two_envelope_terminal_tail_2x2_psd`: `c_K = 0` eliminates negative `Q_2` tail hazards on all of `ℂ^2`.
  * `two_envelope_scalar_step` & `two_envelope_matrix2x2_step`: Finset diagonal extraction with `qhat(0) = 0` yields zero `C` diagonal penalty and zero `G12_0` diagonal penalty.
  * `target2_2env_breaks_84_percent`: `21001117 / 25000000 > 84 / 100` (`84.004468%` distinct zeros, strictly exceeding Track 12 `83.985088%` and Knausgaard Oct 6, 2026 `83.90045968%`).
  * `target1_2env_beats_track12` & `target1_2env_beats_knausgaard`: `33693909 / 50000000` (`67.387818%` simple on-line zeros, strictly exceeding Track 12 `67.383820%` and Knausgaard Oct 6, 2026 `67.35382002%`).
  * Exact rational constants widened outward by `3 / 10^10` to enclose simultaneously both untapered kernels and the conservative naive `eps = 10^(-12)` Gevrey-2 `C^infinity` smooth tapers audited in Track 12B-R.
* **Explicit Epistemic Boundary:** Montgomery's unconditional pair-correlation trace identity and continuous 256-bit Arb / `__int128` C interval tables enter as explicit typed fields of `Target1TwoEnvHypotheses` and `Target2TwoEnvHypotheses` (zero global axioms).
