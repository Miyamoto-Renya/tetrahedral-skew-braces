import TetrahedralSkewBraces.Braces

/-!
# Kernel Axiom Audit — Pillar 1: Braces

Every audited theorem must depend ONLY on standard Lean 4 axioms
(`propext`, `Quot.sound`) — zero `sorryAx`, zero custom `axiom`,
zero `Classical.choice`, zero `Lean.ofReduceBool` (`native_decide`).
-/

open TetrahedralSkewBraces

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

