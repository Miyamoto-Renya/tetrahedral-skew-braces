import TetrahedralSkewBraces.Topology4D

/-!
# Kernel Axiom Audit — Pillar 2: Topology4D

Every audited theorem must depend ONLY on standard Lean 4 axioms
(`propext`, `Quot.sound`) — zero `sorryAx`, zero custom `axiom`,
zero `Classical.choice`, zero `Lean.ofReduceBool` (`native_decide`).
-/

open TetrahedralSkewBraces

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

