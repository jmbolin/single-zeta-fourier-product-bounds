module

import Track13

/-!
# Track 13 — Complete Axiom & Type Verification Script (`VerifyAxioms.lean`)

Checks every main theorem across all four Track 13 modules and prints its exact axiom
dependencies via `#print axioms`. Every single theorem MUST depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO custom axioms, ZERO `Lean.ofReduceBool`!
-/

-- 1. HuberInequality.lean
#check @Track13.psi_tau_zero
#check @Track13.psi_tau_nonneg
#check @Track13.psi_tau_ge_linear
#check @Track13.psi_tau_convex_ineq
#check @Track13.psi_tau_convexOn
#check @Track13.huber_two_sector_pos
#check @Track13.huber_two_sector_nonpos
#check @Track13.huber_two_sector_finset_sum
#check @Track13.huber_two_sector_matrix_trace

#print axioms Track13.psi_tau_zero
#print axioms Track13.psi_tau_nonneg
#print axioms Track13.psi_tau_ge_linear
#print axioms Track13.psi_tau_convex_ineq
#print axioms Track13.psi_tau_convexOn
#print axioms Track13.huber_two_sector_pos
#print axioms Track13.huber_two_sector_nonpos
#print axioms Track13.huber_two_sector_finset_sum
#print axioms Track13.huber_two_sector_matrix_trace

-- 2. ProductAnsatz.lean
#check @Track13.scalar_minorant
#check @Track13.matrix2x2_minorant
#check @Track13.sylvester_2x2_psd
#check @Track13.sylvester_2x2_pd
#check @Track13.sylvester_2x2_complex_psd
#check @Track13.sylvester_2x2_det_over_trace
#check @Track13.gershgorin_2x2_bound
#check @Track13.affine_gershgorin_2x2_lower_bound
#check @Track13.affine_gershgorin_2x2_shifted
#check @Track13.terminal_tail_2x2_psd
#check @Track13.scalar_product_ansatz_step
#check @Track13.matrix2x2_product_ansatz_step
#check @Track13.optimal_rho_target2

#print axioms Track13.scalar_minorant
#print axioms Track13.matrix2x2_minorant
#print axioms Track13.sylvester_2x2_psd
#print axioms Track13.sylvester_2x2_pd
#print axioms Track13.sylvester_2x2_complex_psd
#print axioms Track13.sylvester_2x2_det_over_trace
#print axioms Track13.gershgorin_2x2_bound
#print axioms Track13.affine_gershgorin_2x2_lower_bound
#print axioms Track13.affine_gershgorin_2x2_shifted
#print axioms Track13.terminal_tail_2x2_psd
#print axioms Track13.scalar_product_ansatz_step
#print axioms Track13.matrix2x2_product_ansatz_step
#print axioms Track13.optimal_rho_target2

-- 3. SideConditions.lean
#check @Track13.cluster_pair_density_nat
#check @Track13.cluster_pair_density_real
#check @Track13.close_pair_11_surplus
#check @Track13.close_pair_12_surplus
#check @Track13.close_pair_12_surplus_ge
#check @Track13.close_pair_22_surplus_unclipped
#check @Track13.close_pair_22_surplus_clipped_exact
#check @Track13.close_pair_22_clipped_tau33
#check @Track13.close_pair_22_surplus_ge
#check @Track13.close_cluster_total_surplus
#check @Track13.m3_unclipped_surplus
#check @Track13.higher_multiplicity_surplus_exact
#check @Track13.higher_multiplicity_elimination
#check @Track13.offline_zero_surplus_exact
#check @Track13.offline_zero_elimination

#print axioms Track13.cluster_pair_density_nat
#print axioms Track13.cluster_pair_density_real
#print axioms Track13.close_pair_11_surplus
#print axioms Track13.close_pair_12_surplus
#print axioms Track13.close_pair_12_surplus_ge
#print axioms Track13.close_pair_22_surplus_unclipped
#print axioms Track13.close_pair_22_surplus_clipped_exact
#print axioms Track13.close_pair_22_clipped_tau33
#print axioms Track13.close_pair_22_surplus_ge
#print axioms Track13.close_cluster_total_surplus
#print axioms Track13.m3_unclipped_surplus
#print axioms Track13.higher_multiplicity_surplus_exact
#print axioms Track13.higher_multiplicity_elimination
#print axioms Track13.offline_zero_surplus_exact
#print axioms Track13.offline_zero_elimination

-- 4. WorldRecordBounds.lean
#check @Track13.target1_beats_knausgaard
#check @Track13.target1_beats_track11
#check @Track13.target2_beats_knausgaard
#check @Track13.target2_beats_track11
#check @Track13.t1_large_sieve_check
#check @Track13.t1_side_conditions_check
#check @Track13.t1_rational_certificate_bound
#check @Track13.t2_large_sieve_check
#check @Track13.t2_side_conditions_check
#check @Track13.t2_rational_certificate_bound
#check @Track13.target1_simple_online_window_bound
#check @Track13.target1_simple_online_record
#check @Track13.target2_distinct_zeros_window_bound
#check @Track13.target2_distinct_zeros_record

#print axioms Track13.target1_beats_knausgaard
#print axioms Track13.target1_beats_track11
#print axioms Track13.target2_beats_knausgaard
#print axioms Track13.target2_beats_track11
#print axioms Track13.t1_large_sieve_check
#print axioms Track13.t1_side_conditions_check
#print axioms Track13.t1_rational_certificate_bound
#print axioms Track13.t2_large_sieve_check
#print axioms Track13.t2_side_conditions_check
#print axioms Track13.t2_rational_certificate_bound
#print axioms Track13.target1_simple_online_window_bound
#print axioms Track13.target1_simple_online_record
#print axioms Track13.target2_distinct_zeros_window_bound
#print axioms Track13.target2_distinct_zeros_record

-- 5. TwoEnvelopeAnsatz.lean (Track 13B, Theorem 2.4)
#check @Track13.two_envelope_scalar_minorant
#check @Track13.two_envelope_matrix2x2_minorant
#check @Track13.two_envelope_terminal_tail_2x2_psd
#check @Track13.two_envelope_scalar_step
#check @Track13.two_envelope_matrix2x2_step

#print axioms Track13.two_envelope_scalar_minorant
#print axioms Track13.two_envelope_matrix2x2_minorant
#print axioms Track13.two_envelope_terminal_tail_2x2_psd
#print axioms Track13.two_envelope_scalar_step
#print axioms Track13.two_envelope_matrix2x2_step

-- 6. WorldRecordBounds2Env.lean (Track 13B, >84.00% Two-Envelope Records)
#check @Track13.target1_2env_beats_knausgaard
#check @Track13.target1_2env_beats_track12
#check @Track13.target2_2env_beats_knausgaard
#check @Track13.target2_2env_beats_track12
#check @Track13.target2_2env_breaks_84_percent
#check @Track13.t1b_large_sieve_check
#check @Track13.t1b_side_conditions_check
#check @Track13.t1b_rational_certificate_bound
#check @Track13.t2b_large_sieve_check
#check @Track13.t2b_side_conditions_check
#check @Track13.t2b_rational_certificate_bound
#check @Track13.target1_2env_window_bound
#check @Track13.target1_2env_record
#check @Track13.target2_2env_window_bound
#check @Track13.target2_2env_record

#print axioms Track13.target1_2env_beats_knausgaard
#print axioms Track13.target1_2env_beats_track12
#print axioms Track13.target2_2env_beats_knausgaard
#print axioms Track13.target2_2env_beats_track12
#print axioms Track13.target2_2env_breaks_84_percent
#print axioms Track13.t1b_large_sieve_check
#print axioms Track13.t1b_side_conditions_check
#print axioms Track13.t1b_rational_certificate_bound
#print axioms Track13.t2b_large_sieve_check
#print axioms Track13.t2b_side_conditions_check
#print axioms Track13.t2b_rational_certificate_bound
#print axioms Track13.target1_2env_window_bound
#print axioms Track13.target1_2env_record
#print axioms Track13.target2_2env_window_bound
#print axioms Track13.target2_2env_record
