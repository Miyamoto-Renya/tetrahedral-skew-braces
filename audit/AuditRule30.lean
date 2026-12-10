import TetrahedralSkewBraces.Rule30

/-!
# Kernel Axiom Audit — Pillar 4: Rule30

Every audited theorem must depend ONLY on standard Lean 4 axioms
(`propext`, `Quot.sound`) — zero `sorryAx`, zero custom `axiom`,
zero `Classical.choice`, zero `Lean.ofReduceBool` (`native_decide`).
-/

open TetrahedralSkewBraces

-- Module 16a: Rule30/Core.lean (Shared Constructive Utilities)
#print axioms Rule30Core.findTrueUpto_none
#print axioms Rule30Core.findTrueUpto_some_min
#print axioms Rule30Core.findTrueUpto_some
#print axioms Rule30Core.list_all_bool_spec
#print axioms Rule30Core.isOddNat_succ
#print axioms Rule30Core.nextPh8_val_mod
#print axioms Rule30Core.ph8OfNat_succ_eq
#print axioms Rule30Core.ph8OfNat_add8
#print axioms Rule30Core.ph8OfNat_eq_mod

-- Module 16: Rule30Boundary.lean (Rule 30 Reducibility vs. All-k NOF / Gowers-Uk Boundary)
#print axioms Rule30Boundary.r30_zero_right
#print axioms Rule30Boundary.r30_zero_left
#print axioms Rule30Boundary.rightDiag_zero_step
#print axioms Rule30Boundary.rightDiag_one_step
#print axioms Rule30Boundary.rightDiag_succ2_step
#print axioms Rule30Boundary.xor_recurrence_period_double
#print axioms Rule30Boundary.rule30_rightDiag_period_pow2
#print axioms Rule30Boundary.rule30_rightDiag0_const
#print axioms Rule30Boundary.rule30_rightDiag1_closed
#print axioms Rule30Boundary.rule30_rightDiag2_eq_rightDiag1
#print axioms Rule30Boundary.rule30_rightDiag3_closed
#print axioms Rule30Boundary.rule30_rightDiag_period_half_pow2
#print axioms Rule30Boundary.rule30Local_left_inv
#print axioms Rule30Boundary.rule30_left_spacetime_reconstruction
#print axioms Rule30Boundary.rule30_surjective_no_garden_of_eden
#print axioms Rule30Boundary.rule30_non_injective
#print axioms Rule30Boundary.rule30_cone_linear_leftmost
#print axioms Rule30Boundary.rule30_full_cone_collapse
#print axioms Rule30Boundary.rule30_step1_nof3_collapse
#print axioms Rule30Boundary.evalCone_patRow_allZero
#print axioms Rule30Boundary.rule30_pat_rightmost_collision_universal
#print axioms Rule30Boundary.rule30_pat_DK_true_all_t
#print axioms Rule30Boundary.rule30_all_k_not_nofk
#print axioms Rule30Boundary.rule30_all_k_exp_nof_lower_bound
#print axioms Rule30Boundary.rule30_step2_nof3_exp_lower_bound
#print axioms Rule30Boundary.rule30_step3_nof4_exp_lower_bound
#print axioms Rule30Boundary.rule90_cone_xor_additive
#print axioms Rule30Boundary.dk_zero_of_xor_additive
#print axioms Rule30Boundary.rule90_vs_rule30_all_k_phase_transition

-- Module 17: Rule30Aperiodicity.lean (Zero-Wall Crystallization, Exponential Single-Column Aperiodicity, Period-8 Event Horizon & Period-2 Decoupling)
#print axioms Rule30Aperiodicity.singleOneCfg_isNonzeroLeftBounded
#print axioms Rule30Aperiodicity.leftBounded_zero_left
#print axioms Rule30Aperiodicity.leftBounded_diag_true
#print axioms Rule30Aperiodicity.reconstructLeft_congr_window
#print axioms Rule30Aperiodicity.rule30_adjacent_window_contradiction
#print axioms Rule30Aperiodicity.rule30_no_two_adjacent_periodic_columns
#print axioms Rule30Aperiodicity.rule30_no_two_adjacent_periodic_columns_diff_periods
#print axioms Rule30Aperiodicity.rule30_right_ratchet_zero
#print axioms Rule30Aperiodicity.rule30_right_ratchet_one
#print axioms Rule30Aperiodicity.rule30_left_screening
#print axioms Rule30Aperiodicity.rule30_right_ratchet_zero_iter
#print axioms Rule30Aperiodicity.rule30_no_eventually_const_true_column
#print axioms Rule30Aperiodicity.rule30_no_eventually_const_false_column
#print axioms Rule30Aperiodicity.rule30_no_eventually_constant_column
#print axioms Rule30Aperiodicity.rule30_zero_wall_crystallization_9step
#print axioms Rule30Aperiodicity.rule30_crystal_triple_stable
#print axioms Rule30Aperiodicity.rule30_crystal_triple_stable_iter
#print axioms Rule30Aperiodicity.rule30_zero_wall_crystal_growth_universal
#print axioms Rule30Aperiodicity.rule30_011_anti_vacuum
#print axioms Rule30Aperiodicity.rule30_left_moving_one_wave_5
#print axioms Rule30Aperiodicity.rule30_right_cone_determinism
#print axioms Rule30Aperiodicity.rule30_exponential_family_aperiodic_universal
#print axioms Rule30Aperiodicity.rule30_period8_00000011_aperiodic
#print axioms Rule30Aperiodicity.rule30_no11_autonomous_zero_wall_decoupling
#print axioms Rule30Aperiodicity.rule30_period2_golden_mean_and_runs
#print axioms Rule30Aperiodicity.rule30_period2_six_column_linear_collapse
#print axioms Rule30Aperiodicity.rule30_0k11_universal_phase_locking
#print axioms Rule30Aperiodicity.rule30_no_nonabelian_w2_conservation_law
#print axioms Rule30Aperiodicity.singleOne_rule30_no_two_adjacent_periodic_columns
#print axioms Rule30Aperiodicity.singleOne_rule30_no_eventually_constant_column
#print axioms Rule30Aperiodicity.singleOne_rule30_exponential_family_aperiodic
#print axioms Rule30Aperiodicity.singleOne_rule30_period8_00000011_aperiodic

-- Module 18: Rule30Arctic.lean (Arctic/Max-Plus Contraction, 9-Step One-Wall Crystallization, Positive-Entropy Regular Languages, 0^10 1 Anti-Vacuum, P=8 01111111, 3x3 Arctic Witness & Universal Left Diagonals)
#print axioms Rule30Arctic.arcticAdd_idem
#print axioms Rule30Arctic.arcticAdd_comm
#print axioms Rule30Arctic.arcticAdd_assoc
#print axioms Rule30Arctic.arcticMul_assoc
#print axioms Rule30Arctic.arcticMul_add_left
#print axioms Rule30Arctic.arctic_subharmonic_reaches_sink
#print axioms Rule30Arctic.rule30_one_wall_crystallization_9step
#print axioms Rule30Arctic.rule30_one_wall_pair_stable
#print axioms Rule30Arctic.rule30_one_wall_pair_stable_iter
#print axioms Rule30Arctic.rule30_one_wall_crystal_growth_universal
#print axioms Rule30Arctic.rule30_one_run_exponential_aperiodic_universal
#print axioms Rule30Arctic.rule30_all_one_runs_ge9_aperiodic
#print axioms Rule30Arctic.rule30_010_1_anti_vacuum
#print axioms Rule30Arctic.rule30_left_moving_one_wave_any
#print axioms Rule30Arctic.rule30_all_zero_runs_ge16_aperiodic
#print axioms Rule30Arctic.rule30_no11_zero_runs_ge16_aperiodic
#print axioms Rule30Arctic.rule30_period8_01111111_aperiodic
#print axioms Rule30Arctic.rule30_scalar_arctic_rewriting_nogo
#print axioms Rule30Arctic.rule30_3x3_arctic_witness_verified
#print axioms Rule30Arctic.rule30_leftDiag_zero
#print axioms Rule30Arctic.rule30_leftDiag_one
#print axioms Rule30Arctic.rule30_leftDiag_triangular_recurrence
#print axioms Rule30Arctic.rule30_leftDiag_universal_L0_L4
#print axioms Rule30Arctic.rule30_leftDiag_eventually_periodic_all_d
#print axioms Rule30Arctic.singleOne_center_eq_leftDiag_main
#print axioms Rule30Arctic.singleOne_rule30_one_run_exponential_aperiodic
#print axioms Rule30Arctic.singleOne_rule30_all_one_runs_ge9_aperiodic
#print axioms Rule30Arctic.singleOne_rule30_all_zero_runs_ge16_aperiodic
#print axioms Rule30Arctic.singleOne_rule30_no11_zero_runs_ge16_aperiodic
#print axioms Rule30Arctic.singleOne_rule30_period8_01111111_aperiodic
