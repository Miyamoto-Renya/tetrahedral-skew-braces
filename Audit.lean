import TetrahedralSkewBraces

/-!
# Kernel Axiom Audit — Full Repository (All 4 Pillars)

Every audited theorem must depend ONLY on standard Lean 4 axioms
(`propext`, `Quot.sound`) — zero `sorryAx`, zero custom `axiom`,
zero `Classical.choice`, zero `Lean.ofReduceBool` (`native_decide`).
-/

open TetrahedralSkewBraces

-- ============================================================
-- PILLAR 1: Braces (3D Tetrahedron Equation & Skew Braces)
-- ============================================================
-- Module 1: Basic.lean
#print axioms lam_mu_eq_conj
#print axioms bicommuting_iff_star_central
#print axioms star_add_right
#print axioms star_add_left
#print axioms star_assoc
#print axioms star_comm_right
#print axioms star_comm_left
#print axioms lam_apply_conj
#print axioms mu_apply_conj
#print axioms instOppTetrahedral

-- Module 2: UpperTriangularTower.lean
#print axioms BimoduleTriple.bimodule_assoc_iff_bicommuting
#print axioms BimoduleTriple.bimodule_assoc_iff_star_central
#print axioms BimoduleTriple.instTetrahedralSkewBrace
#print axioms BimoduleTriple.lax3_exact_factorization
#print axioms UpperTri.uCirc_assoc
#print axioms UpperTri.uCirc_inv
#print axioms UpperTri.uInv_circ
#print axioms UpperTri.instTetrahedralSkewBrace
#print axioms UpperTri.mapHom
#print axioms UpperTri.mapHom_id
#print axioms UpperTri.mapHom_comp
#print axioms UpperTri.nonabelian_of_nonabelian

-- Module 3: TetrahedronMap.lean
#print axioms Phi_bijective
#print axioms Psi_bijective
#print axioms Phi_nondegenerate
#print axioms Psi_nondegenerate
#print axioms rGV_satisfies_YBE_of_TE
#print axioms Phi_TE_imp_bicommuting
#print axioms Psi_TE_imp_bicommuting
#print axioms PiFwd_injective
#print axioms Phi_satisfies_TE
#print axioms Psi_satisfies_TE
#print axioms rGV_satisfies_YBE
#print axioms five_way_equivalence
#print axioms UpperTri_Phi_satisfies_TE

-- Module 4: TwoStepFamily.lean
#print axioms Phi_twoStep
#print axioms Psi_twoStep
#print axioms Phi_Psi_comm
#print axioms Theta_comp
#print axioms Theta_eq_iter
#print axioms Theta_bijective
#print axioms Theta_nondegenerate
#print axioms Theta_satisfies_TE

-- Module 5: Models.lean
#print axioms SemiRadicalBrace.instTetrahedralSkewBrace
#print axioms SemiRadicalBrace.nonabelian_of_group
#print axioms SemiRadicalBrace.mkTwoStep
#print axioms S3Opp_not_star_central
#print axioms S3Opp_Phi_not_TE
#print axioms S3Opp_Psi_not_TE
#print axioms S3Opp_not_bimodule_assoc
#print axioms ModelH3U4_properties
#print axioms ModelH3U3_Z2_threeWayMixing_and_faithful
#print axioms ModelS3Poly_properties


-- ============================================================
-- PILLAR 2: Topology4D (4D Knotted Surface State-Sum Invariants)
-- ============================================================
-- Module 6: SurfaceInvariants.lean
#print axioms tetraBiquandle_iff_bicommuting
#print axioms six_way_equivalence
#print axioms deadInvariant_isTetrahedronCocycle
#print axioms tripleStar_isTetrahedronCocycle_Phi
#print axioms evalMovie_zamolodchikov
#print axioms evalMovie_local_invariant
#print axioms surfaceStateSum_conj
#print axioms surfaceStateSum_invariant
#print axioms nonInvertible_of_stateSum_ne
#print axioms surfaceStateSum_noTriplePoints_zero
#print axioms triplePoint_obstruction_of_nonzero_weight

-- Module 7: SurfaceWitnesses.lean
#print axioms H3F3.nonabelian_and_noncommStar
#print axioms H3F3.omegaMix_isTetrahedronCocycle
#print axioms AbF3.omegaMix_isTetrahedronCocycle
#print axioms cinquefoilTorus_stateSum
#print axioms cinquefoilTorus_nonInvertible
#print axioms cinquefoilTorus_triplePoint_obstruction
#print axioms torusLinkM6_nonInvertible
#print axioms torusLinkM6_ne_triv
#print axioms torusLinkM6_triplePoint_obstruction
#print axioms nonAbelian_threeWayMixing_separation


-- ============================================================
-- PILLAR 3: SpinorNOF (4D Spinor Superalgebra, Higher NOF & Non-CS)
-- ============================================================
-- Module 8: SpinorSuperAlgebra.lean
#print axioms SpinorSuperAlgebra.spinor_satisfies_TE
#print axioms SpinorSuperAlgebra.spinor_isTetrahedronCocycle
#print axioms SpinorSuperAlgebra.openMovie_boundary_anomaly
#print axioms SpinorSuperAlgebra.closedLoop_weight_conj_invariant
#print axioms SpinorSuperAlgebra.Utw_one
#print axioms SpinorSuperAlgebra.Utw_mul
#print axioms SpinorSuperAlgebra.transferOp_intertwines_Utw
#print axioms SpinorSuperAlgebra.hadamard_bos_bos
#print axioms SpinorSuperAlgebra.hadamard_bos_spin
#print axioms SpinorSuperAlgebra.hadamard_spin_bos
#print axioms SpinorSuperAlgebra.hadamard_spin_spin
#print axioms SpinorSuperAlgebra.mixed_hadamard_spinor_linear
#print axioms SpinorSuperAlgebra.spinorial_vanishes_at_obstructed
#print axioms SpinorSuperAlgebra.bosonic_and_spinorial_zero_at_obstructed
#print axioms SpinorSuperAlgebra.dag_soundness_grading
#print axioms SpinorSuperAlgebra.dag_bosonic_only_never_spinorial
#print axioms SpinorSuperAlgebra.dag_odd_spin_backbone
#print axioms SpinorSuperAlgebra.dag_spinor_vanishes_on_obstructed
#print axioms SpinorSuperAlgebra.nof_factorizable_iff_D3_zero
#print axioms SpinorSuperAlgebra.abelian_braid_nof_factorizable
#print axioms SpinorSuperAlgebra.cauchy_schwarz_fin
#print axioms SpinorSuperAlgebra.D3_nonzero_implies_cubeNormSum_lt
#print axioms SpinorSuperAlgebra.nof_cylinder_cauchy_schwarz_gowers
#print axioms SpinorSuperAlgebra.cubeNormSum_tensor
#print axioms SpinorSuperAlgebra.cubeNormSum_tensorPow3
#print axioms SpinorSuperAlgebra.nof_decomp_exp_lower_bound

-- Module 9: A5SpinorWitnesses.lean
#print axioms A5SpinorWitnesses.Mat2F5.trace_zero_iff_sq_neg_one
#print axioms A5SpinorWitnesses.A5.a5_isTetrahedronCocycle
#print axioms A5SpinorWitnesses.A5.a5_openMovie_boundary_anomaly
#print axioms A5SpinorWitnesses.allA5_nodup
#print axioms A5SpinorWitnesses.allA5_complete
#print axioms A5SpinorWitnesses.listC12a_all_conj_gen
#print axioms A5SpinorWitnesses.listC20_all_trace_1_or_4
#print axioms A5SpinorWitnesses.a5_C15_all_obstructed
#print axioms A5SpinorWitnesses.a5_C15_dag_spinor_vanishes
#print axioms A5SpinorWitnesses.a5_V4_tuple_obstructed_of_mixed_parity
#print axioms A5SpinorWitnesses.a5_V4_obstructed_dag_vanishes
#print axioms A5SpinorWitnesses.a5_V4_obstructed_count_universal
#print axioms A5SpinorWitnesses.a5_three_movies_4d_orthogonal
#print axioms A5SpinorWitnesses.a5_three_movies_full_classical_support
#print axioms A5SpinorWitnesses.a5_no_boolean_interpolant_yet_4d_orthogonal
#print axioms A5SpinorWitnesses.a5_borromean_spinor_unsat
#print axioms A5SpinorWitnesses.q4Om_isQuandleCocycle
#print axioms A5SpinorWitnesses.q4Om_not_coboundary
#print axioms A5SpinorWitnesses.q4Braid_nof_factorizable
#print axioms A5SpinorWitnesses.q4Braid_D3_zero
#print axioms A5SpinorWitnesses.a5Braid_D3_witness
#print axioms A5SpinorWitnesses.a5Braid_not_nof_factorizable
#print axioms A5SpinorWitnesses.a5Braid_cubeNormSum_lt
#print axioms A5SpinorWitnesses.a5Braid_exp_nof_lower_bound
#print axioms A5SpinorWitnesses.solvable_Q4_vs_nonsolvable_A5_phase_transition

-- Module 10: HigherSpinorNOF.lean
#print axioms HigherSpinorNOF.nofk_factorizable_iff_DK_zero
#print axioms HigherSpinorNOF.DK_eq_false_of_two_coords
#print axioms HigherSpinorNOF.cubeNormSumK_bool_eq_DK
#print axioms HigherSpinorNOF.DK_nonzero_implies_cubeNormSumK_lt
#print axioms HigherSpinorNOF.pow2_sumFin_le
#print axioms HigherSpinorNOF.nofk_cylinder_cauchy_schwarz_gowers
#print axioms HigherSpinorNOF.cubeNormSumK_tensor
#print axioms HigherSpinorNOF.cubeNormSumK_tensorPow
#print axioms HigherSpinorNOF.nofk_decomp_exp_lower_bound
#print axioms HigherSpinorNOF.braid_swap_quadruple_DK_universal
#print axioms HigherSpinorNOF.braid_swap_quadruple_not_nofk
#print axioms HigherSpinorNOF.sweepFrom_eq_om_grpProd
#print axioms HigherSpinorNOF.sweep_braid_relation_DK_universal
#print axioms HigherSpinorNOF.abelian_sweep_DK_zero

-- Module 11: HigherA5Witnesses.lean
#print axioms HigherA5Witnesses.q4Conj_bit0
#print axioms HigherA5Witnesses.q4Conj_bit1
#print axioms HigherA5Witnesses.q4Om_eq_deg2
#print axioms HigherA5Witnesses.q4BraidK_all_k_DK_zero
#print axioms HigherA5Witnesses.q4BraidK_all_k_collapse
#print axioms HigherA5Witnesses.q4Braid4_nof4_factorizable
#print axioms HigherA5Witnesses.a5BraidK_all_k_DK_witness
#print axioms HigherA5Witnesses.a5BraidK_all_k_not_nofk
#print axioms HigherA5Witnesses.a5BraidK_all_k_cubeNormSum_lt
#print axioms HigherA5Witnesses.a5BraidK_all_k_exp_nof_lower_bound
#print axioms HigherA5Witnesses.a5Braid4_exp_nof4_lower_bound
#print axioms HigherA5Witnesses.a5SweepK_all_k_DK_witness
#print axioms HigherA5Witnesses.a5SweepK_all_k_not_nofk
#print axioms HigherA5Witnesses.a5SweepK_all_k_exp_nof_lower_bound
#print axioms HigherA5Witnesses.solvable_Q4_vs_nonsolvable_A5_all_k_phase_transition

-- Module 12: SpinorGaugeNOF.lean (Non-Cauchy-Schwarz 4D Spinor-Gauge Obstruction & Parity-Locking)
#print axioms SpinorGaugeNOF.sumFin_bij
#print axioms SpinorGaugeNOF.puncturedObstructedAt_conj
#print axioms SpinorGaugeNOF.allPuncturedObstructed_conj
#print axioms SpinorGaugeNOF.globallyAnomalyActive_conj
#print axioms SpinorGaugeNOF.abelian_trivial_conj_no_unobstructed_globally_active
#print axioms SpinorGaugeNOF.gaugeNOFk_charge_conservation
#print axioms SpinorGaugeNOF.gaugeNOFk_odd_k_total_charge_false
#print axioms SpinorGaugeNOF.gaugeNOFk_odd_k_parity_lock
#print axioms SpinorGaugeNOF.gaugeNOFk_even_k_pure_spinor_iff
#print axioms SpinorGaugeNOF.gaugeNOFk_all_bosonic_isBosonic
#print axioms SpinorGaugeNOF.gaugeNOFk_even_all_spinor_isSpinorial
#print axioms SpinorGaugeNOF.gaugeNOFk_spinor_player_vanishes
#print axioms SpinorGaugeNOF.gaugeNOFk_has_spinor_vanishes_on_orbit
#print axioms SpinorGaugeNOF.gaugeNOFk_sum_invariant_at_punctured_obstructed
#print axioms SpinorGaugeNOF.gaugeNOFk_sum_spinor_vanishes_universal
#print axioms SpinorGaugeNOF.gaugeNOFk_sum_impossible_universal
#print axioms SpinorGaugeNOF.gaugeNOFk_pure_spinor_sum_vanishes_universal
#print axioms SpinorGaugeNOF.gaugeNOFk_pure_spinor_sum_impossible_universal
#print axioms SpinorGaugeNOF.algDag_gaugeNOFk_vanishes
#print axioms SpinorGaugeNOF.algDag_gaugeNOFk_impossibility
#print axioms SpinorGaugeNOF.spinorOrbitState_isSpinorial
#print axioms SpinorGaugeNOF.spinorOrbitState_self_eq_centralizer
#print axioms SpinorGaugeNOF.spinorOrbitState_self_pos
#print axioms SpinorGaugeNOF.nonCS_punctured_spinor_defect_exp_k
#print axioms SpinorGaugeNOF.nonCS_scaled_spinor_defect_exp_k
#print axioms SpinorGaugeNOF.nonCS_mixed_bosonic_spinorial_tradeoff
#print axioms SpinorGaugeNOF.nonCS_mixed_single_spinor_player_tradeoff

-- Module 13: A5NonCSWitnesses.lean (Explicit A5 All-k Non-Cauchy-Schwarz Landmarks)
#print axioms A5NonCSWitnesses.a5Enum_a5Idx
#print axioms A5NonCSWitnesses.a5Idx_a5Enum
#print axioms A5NonCSWitnesses.a5_v4_orbit_state_eval_four
#print axioms A5NonCSWitnesses.a5_v4_unobstructed_allPuncturedObstructed
#print axioms A5NonCSWitnesses.a5_v4_odd_globallyAnomalyActive
#print axioms A5NonCSWitnesses.k2NonCommPair_unobstructed
#print axioms A5NonCSWitnesses.k2NonCommPair_allPuncturedObstructed
#print axioms A5NonCSWitnesses.k2NonCommPair_globallyAnomalyActive
#print axioms A5NonCSWitnesses.k2NonCommPair_orbit_state_eval_one
#print axioms A5NonCSWitnesses.a5_all_odd_k_gaugeNOFk_impossible_universal
#print axioms A5NonCSWitnesses.a5_odd_k_explicit_gaugeNOFk_impossible
#print axioms A5NonCSWitnesses.a5_k2_gaugeNOFk_impossible
#print axioms A5NonCSWitnesses.a5_all_even_k_pure_spinor_gaugeNOFk_impossible_universal
#print axioms A5NonCSWitnesses.a5_all_odd_k_nonlinear_dag_gaugeNOFk_impossible_universal
#print axioms A5NonCSWitnesses.a5_nonCS_exp_k_amplification_all_k
#print axioms A5NonCSWitnesses.a5_nonCS_exp_2powk_half_defect_all_k
#print axioms A5NonCSWitnesses.a5_nonCS_mixed_tradeoff_all_odd_k
#print axioms A5NonCSWitnesses.abelian_vs_A5_nonCS_structural_separation

-- Module 14: SpinorAverageNOF.lean (Average-Case, Sparsity & Symmetry-Free Reynolds-Fourier Non-CS Theory)
#print axioms SpinorAverageNOF.amgm_nat_two
#print axioms SpinorAverageNOF.amgm_nat_power_all
#print axioms SpinorAverageNOF.amgm_nat_prod_le_sum_pow
#print axioms SpinorAverageNOF.nonEquiv_player_reynolds_spinor_vanishes
#print axioms SpinorAverageNOF.playerBosProj_ignores
#print axioms SpinorAverageNOF.playerBosProj_isBosonic
#print axioms SpinorAverageNOF.nonEquiv_player_canonical_decomp
#print axioms SpinorAverageNOF.nonEquiv_bosShadow_anomalyDiff_vanishes
#print axioms SpinorAverageNOF.spinorial_anomalyDiff_eq_two_mul
#print axioms SpinorAverageNOF.cyl_amgm_lk_bound_at
#print axioms SpinorAverageNOF.nonCS_avg_lk_defect_exp_k
#print axioms SpinorAverageNOF.nonCS_avg_lk_mean_scaled_exp_k
#print axioms SpinorAverageNOF.nonCS_avg_mixed_bosonic_spinorial_tradeoff
#print axioms SpinorAverageNOF.nonCS_unbounded_sparsity_rank_lower_bound
#print axioms SpinorAverageNOF.multiOrbitSpinorState_isSpinorial
#print axioms SpinorAverageNOF.multiOrbitSpinorState_eval_at_base

-- Module 15: A5AverageNonCSWitnesses.lean (Explicit A5 Global Multi-Orbit All-k Landmarks)
#print axioms A5AverageNonCSWitnesses.v4ParityLists_lengths
#print axioms A5AverageNonCSWitnesses.v4ParityLists_sound
#print axioms A5AverageNonCSWitnesses.v4ParityLists_nodup
#print axioms A5AverageNonCSWitnesses.cardU0_closed_form
#print axioms A5AverageNonCSWitnesses.cardU0_pos
#print axioms A5AverageNonCSWitnesses.listU0_nodup
#print axioms A5AverageNonCSWitnesses.u0Tuple_inj
#print axioms A5AverageNonCSWitnesses.a5_u0Vec_orbits_disjoint
#print axioms A5AverageNonCSWitnesses.a5MultiOrbitState_isSpinorial
#print axioms A5AverageNonCSWitnesses.a5MultiOrbitState_eval_four
#print axioms A5AverageNonCSWitnesses.a5MultiOrbitState_total_mass
#print axioms A5AverageNonCSWitnesses.a5_nonEquiv_reynolds_and_bosShadow_all_k
#print axioms A5AverageNonCSWitnesses.a5_global_multi_orbit_avg_lk_exp_k_all_k
#print axioms A5AverageNonCSWitnesses.a5_global_multi_orbit_avg_2powk_all_k
#print axioms A5AverageNonCSWitnesses.a5_global_multi_orbit_unbounded_sparsity_exp_rank
#print axioms A5AverageNonCSWitnesses.a5_global_multi_orbit_avg_mixed_tradeoff_all_odd_k
#print axioms A5AverageNonCSWitnesses.a5_global_multi_orbit_dag_vanishes_all_orbits


-- ============================================================
-- PILLAR 4: Rule30 (Boundary, Aperiodicity & Arctic Matrix Theory)
-- ============================================================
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

-- Module 19: Rule30/Period2Frontier.lean (Right-Half-Plane Σ_right Collapse Laws, Dimitrov-Howe Arbitrary-Width Sparse & Bounded-Variation Period-2 Elimination)
#print axioms Rule30Period2Frontier.evalCA_rightTwoStep
#print axioms Rule30Period2Frontier.rule30_period2_01001_exact_lock
#print axioms Rule30Period2Frontier.rule30_period2_forbid_0100101
#print axioms Rule30Period2Frontier.rule30_period2_forbid_010010001
#print axioms Rule30Period2Frontier.rule30_period2_forbid_101001
#print axioms Rule30Period2Frontier.rule30_period2_sigma_right_laws
#print axioms Rule30Period2Frontier.zwBit_eq_evalZeroWall
#print axioms Rule30Period2Frontier.zwBit_congr_cone
#print axioms Rule30Period2Frontier.zwBit_boundary_congr
#print axioms Rule30Period2Frontier.period2_implies_IsPeriod2Survivor
#print axioms Rule30Period2Frontier.violatesBy_mono
#print axioms Rule30Period2Frontier.violatesBy_not_survivor
#print axioms Rule30Period2Frontier.violatesBy_congr
#print axioms Rule30Period2Frontier.pushDiagAux_ofFn
#print axioms Rule30Period2Frontier.hasAtMostOnes_congr
#print axioms Rule30Period2Frontier.hasAtMostOnes_mono_le
#print axioms Rule30Period2Frontier.hasAtMostOnes_peel_true
#print axioms Rule30Period2Frontier.hasAtMostOnes_split
#print axioms Rule30Period2Frontier.weight_step_sound
#print axioms Rule30Period2Frontier.weight0_dies_by_1
#print axioms Rule30Period2Frontier.weight1_dies_by_7
#print axioms Rule30Period2Frontier.weight2_dies_by_16
#print axioms Rule30Period2Frontier.weight3_dies_by_21
#print axioms Rule30Period2Frontier.weight4_dies_by_28
#print axioms Rule30Period2Frontier.weight5_dies_by_35
#print axioms Rule30Period2Frontier.weight6_dies_by_43
#print axioms Rule30Period2Frontier.weight7_dies_by_49
#print axioms Rule30Period2Frontier.weight8_dies_by_56
#print axioms Rule30Period2Frontier.rule30_period2_no_sparse_weight_le_8
#print axioms Rule30Period2Frontier.flips_step_sound
#print axioms Rule30Period2Frontier.flips0_dies_by_1
#print axioms Rule30Period2Frontier.flips1_dies_by_7
#print axioms Rule30Period2Frontier.flips2_dies_by_8
#print axioms Rule30Period2Frontier.flips3_dies_by_16
#print axioms Rule30Period2Frontier.flips4_dies_by_19
#print axioms Rule30Period2Frontier.flips5_dies_by_21
#print axioms Rule30Period2Frontier.flips6_dies_by_25
#print axioms Rule30Period2Frontier.flips7_dies_by_36
#print axioms Rule30Period2Frontier.flips8_dies_by_42
#print axioms Rule30Period2Frontier.flips9_dies_by_43
#print axioms Rule30Period2Frontier.flips10_dies_by_47
#print axioms Rule30Period2Frontier.rule30_period2_no_bounded_variation_le_10
#print axioms Rule30Period2Frontier.singleOne_rule30_period2_sigma_right_laws
#print axioms Rule30Period2Frontier.singleOne_rule30_period2_no_sparse_weight_le_8
#print axioms Rule30Period2Frontier.singleOne_rule30_period2_no_bounded_variation_le_10
