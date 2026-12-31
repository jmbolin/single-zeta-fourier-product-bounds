module

import Track13B

/-!
# Track 13B — Complete Axiom & Type Verification Script (`VerifyAxioms.lean`)

Checks EVERY single theorem across all four Track 13B modules (85 theorems total) and prints
its exact axiom dependencies via `#print axioms`. Every single theorem MUST depend strictly on
a subset of `[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`, ZERO custom axioms,
ZERO `Lean.ofReduceBool`!
-/

-- 1. HuberInequality.lean (14 theorems)
#check @Track13B.psi_tau_eq_sq
#check @Track13B.psi_tau_eq_linear
#check @Track13B.psi_tau_zero
#check @Track13B.psi_tau_nonneg
#check @Track13B.psi_tau_ge_linear
#check @Track13B.psi_tau_le_sq
#check @Track13B.psi_tau_mono
#check @Track13B.psi_tau_convex_ineq
#check @Track13B.psi_tau_convexOn
#check @Track13B.huber_two_sector_nonneg
#check @Track13B.huber_two_sector_pos
#check @Track13B.huber_two_sector_nonpos
#check @Track13B.huber_two_sector_finset_sum
#check @Track13B.huber_two_sector_matrix_trace

#print axioms Track13B.psi_tau_eq_sq
#print axioms Track13B.psi_tau_eq_linear
#print axioms Track13B.psi_tau_zero
#print axioms Track13B.psi_tau_nonneg
#print axioms Track13B.psi_tau_ge_linear
#print axioms Track13B.psi_tau_le_sq
#print axioms Track13B.psi_tau_mono
#print axioms Track13B.psi_tau_convex_ineq
#print axioms Track13B.psi_tau_convexOn
#print axioms Track13B.huber_two_sector_nonneg
#print axioms Track13B.huber_two_sector_pos
#print axioms Track13B.huber_two_sector_nonpos
#print axioms Track13B.huber_two_sector_finset_sum
#print axioms Track13B.huber_two_sector_matrix_trace

-- 2. TwoEnvelopeAnsatz.lean (29 theorems)
#check @Track13B.B_mat_symm
#check @Track13B.two_env_matrix2x2_symm
#check @Track13B.odd_profile_symm_cancel
#check @Track13B.odd_envelope_zero_diagonal_scalar
#check @Track13B.odd_envelope_zero_diagonal_complex
#check @Track13B.odd_envelope_zero_diagonal_matrix2x2
#check @Track13B.q_aux_universal_decay_small
#check @Track13B.q_aux_universal_decay_large
#check @Track13B.two_env_entrywise_domination
#check @Track13B.two_env_scalar_minorant
#check @Track13B.two_env_matrix2x2_minorant
#check @Track13B.two_env_C_not_required_nsd_witness
#check @Track13B.sylvester_2x2_psd
#check @Track13B.sylvester_2x2_pd
#check @Track13B.sylvester_2x2_complex_psd
#check @Track13B.two_env_combined_D_pd_via_sylvester
#check @Track13B.sylvester_2x2_det_over_trace
#check @Track13B.gershgorin_2x2_bound
#check @Track13B.affine_gershgorin_2x2_lower_bound
#check @Track13B.affine_gershgorin_2x2_shifted
#check @Track13B.terminal_tail_scalar_two_env_nonneg
#check @Track13B.terminal_tail_2x2_two_env_psd
#check @Track13B.terminal_tail_2x2_two_env_strict_pd
#check @Track13B.gevrey2_scalar_perturbation_independent_of_q
#check @Track13B.frobenius_2x2_quad_bound
#check @Track13B.gevrey2_2x2_weyl_perturbation_independent_of_q
#check @Track13B.two_env_scalar_product_ansatz_step
#check @Track13B.two_env_matrix2x2_product_ansatz_step
#check @Track13B.optimal_rho_target2

#print axioms Track13B.B_mat_symm
#print axioms Track13B.two_env_matrix2x2_symm
#print axioms Track13B.odd_profile_symm_cancel
#print axioms Track13B.odd_envelope_zero_diagonal_scalar
#print axioms Track13B.odd_envelope_zero_diagonal_complex
#print axioms Track13B.odd_envelope_zero_diagonal_matrix2x2
#print axioms Track13B.q_aux_universal_decay_small
#print axioms Track13B.q_aux_universal_decay_large
#print axioms Track13B.two_env_entrywise_domination
#print axioms Track13B.two_env_scalar_minorant
#print axioms Track13B.two_env_matrix2x2_minorant
#print axioms Track13B.two_env_C_not_required_nsd_witness
#print axioms Track13B.sylvester_2x2_psd
#print axioms Track13B.sylvester_2x2_pd
#print axioms Track13B.sylvester_2x2_complex_psd
#print axioms Track13B.two_env_combined_D_pd_via_sylvester
#print axioms Track13B.sylvester_2x2_det_over_trace
#print axioms Track13B.gershgorin_2x2_bound
#print axioms Track13B.affine_gershgorin_2x2_lower_bound
#print axioms Track13B.affine_gershgorin_2x2_shifted
#print axioms Track13B.terminal_tail_scalar_two_env_nonneg
#print axioms Track13B.terminal_tail_2x2_two_env_psd
#print axioms Track13B.terminal_tail_2x2_two_env_strict_pd
#print axioms Track13B.gevrey2_scalar_perturbation_independent_of_q
#print axioms Track13B.frobenius_2x2_quad_bound
#print axioms Track13B.gevrey2_2x2_weyl_perturbation_independent_of_q
#print axioms Track13B.two_env_scalar_product_ansatz_step
#print axioms Track13B.two_env_matrix2x2_product_ansatz_step
#print axioms Track13B.optimal_rho_target2

-- 3. SideConditions.lean (23 theorems)
#check @Track13B.bs_t1_large_sieve_le_two
#check @Track13B.bs_t2_two_large_sieve_le_tau
#check @Track13B.large_sieve_no_clipping_scalar
#check @Track13B.large_sieve_no_clipping_matrix2x2
#check @Track13B.cluster_pair_density_nat
#check @Track13B.cluster_pair_density_real
#check @Track13B.close_pair_11_surplus
#check @Track13B.close_pair_12_upper_eig_le_three
#check @Track13B.close_pair_12_surplus
#check @Track13B.close_pair_12_surplus_ge
#check @Track13B.close_pair_22_surplus_unclipped
#check @Track13B.close_pair_22_surplus_clipped_exact
#check @Track13B.close_pair_22_clipped_tau33
#check @Track13B.close_pair_22_surplus_ge
#check @Track13B.close_cluster_total_surplus
#check @Track13B.m3_unclipped_surplus
#check @Track13B.m3_unclipped_ge_unified
#check @Track13B.higher_multiplicity_surplus_exact
#check @Track13B.higher_multiplicity_elimination
#check @Track13B.target1_higher_mult_elimination
#check @Track13B.target1_offline_elimination
#check @Track13B.offline_zero_surplus_exact
#check @Track13B.offline_zero_elimination

#print axioms Track13B.bs_t1_large_sieve_le_two
#print axioms Track13B.bs_t2_two_large_sieve_le_tau
#print axioms Track13B.large_sieve_no_clipping_scalar
#print axioms Track13B.large_sieve_no_clipping_matrix2x2
#print axioms Track13B.cluster_pair_density_nat
#print axioms Track13B.cluster_pair_density_real
#print axioms Track13B.close_pair_11_surplus
#print axioms Track13B.close_pair_12_upper_eig_le_three
#print axioms Track13B.close_pair_12_surplus
#print axioms Track13B.close_pair_12_surplus_ge
#print axioms Track13B.close_pair_22_surplus_unclipped
#print axioms Track13B.close_pair_22_surplus_clipped_exact
#print axioms Track13B.close_pair_22_clipped_tau33
#print axioms Track13B.close_pair_22_surplus_ge
#print axioms Track13B.close_cluster_total_surplus
#print axioms Track13B.m3_unclipped_surplus
#print axioms Track13B.m3_unclipped_ge_unified
#print axioms Track13B.higher_multiplicity_surplus_exact
#print axioms Track13B.higher_multiplicity_elimination
#print axioms Track13B.target1_higher_mult_elimination
#print axioms Track13B.target1_offline_elimination
#print axioms Track13B.offline_zero_surplus_exact
#print axioms Track13B.offline_zero_elimination

-- 4. WorldRecordBounds.lean (19 theorems)
#check @Track13B.target1_beats_track12
#check @Track13B.target1_beats_knausgaard
#check @Track13B.target1_beats_track11
#check @Track13B.target2_breaks_84_barrier
#check @Track13B.target2_beats_track12
#check @Track13B.target2_beats_knausgaard
#check @Track13B.target2_beats_track11
#check @Track13B.t1_large_sieve_check
#check @Track13B.t1_side_conditions_check
#check @Track13B.t1_rational_certificate_bound
#check @Track13B.t2_large_sieve_check
#check @Track13B.t2_side_conditions_check
#check @Track13B.t2_rational_certificate_bound
#check @Track13B.track12b_target1_simple_online_window_bound
#check @Track13B.track12b_target1_simple_online_ge_67_387818
#check @Track13B.track12b_target1_strictly_beats_track12_and_knausgaard
#check @Track13B.track12b_target2_distinct_window_bound
#check @Track13B.track12b_target2_distinct_ge_84_004468
#check @Track13B.track12b_target2_strictly_beats_84_track12_and_knausgaard

#print axioms Track13B.target1_beats_track12
#print axioms Track13B.target1_beats_knausgaard
#print axioms Track13B.target1_beats_track11
#print axioms Track13B.target2_breaks_84_barrier
#print axioms Track13B.target2_beats_track12
#print axioms Track13B.target2_beats_knausgaard
#print axioms Track13B.target2_beats_track11
#print axioms Track13B.t1_large_sieve_check
#print axioms Track13B.t1_side_conditions_check
#print axioms Track13B.t1_rational_certificate_bound
#print axioms Track13B.t2_large_sieve_check
#print axioms Track13B.t2_side_conditions_check
#print axioms Track13B.t2_rational_certificate_bound
#print axioms Track13B.track12b_target1_simple_online_window_bound
#print axioms Track13B.track12b_target1_simple_online_ge_67_387818
#print axioms Track13B.track12b_target1_strictly_beats_track12_and_knausgaard
#print axioms Track13B.track12b_target2_distinct_window_bound
#print axioms Track13B.track12b_target2_distinct_ge_84_004468
#print axioms Track13B.track12b_target2_strictly_beats_84_track12_and_knausgaard
