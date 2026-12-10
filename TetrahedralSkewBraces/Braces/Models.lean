import TetrahedralSkewBraces.Braces.Basic
import TetrahedralSkewBraces.Braces.UpperTriangularTower
import TetrahedralSkewBraces.Braces.TetrahedronMap
import TetrahedralSkewBraces.Braces.TwoStepFamily

/-!
  TetrahedralSkewBraces/Models.lean

  Universal Non-Abelian Family Construction and Concrete Landmark Witnesses
  (all proved cleanly in Lean 4 core — zero sorry, zero custom axioms, zero native_decide).

  Contents:
  1. Universal Family `SemiRadicalBrace G R f` for ANY group G (finite or infinite,
     nilpotent or non-nilpotent), ANY associative Jacobson radical ring R (commutative
     or non-commutative), and ANY group homomorphism f : G → (R, +).
     Proved universally to be a TetrahedralSkewBrace (and a TwoStepTetrahedralSkewBrace
     whenever G has central commutators and R satisfies a*b*c = 0).
  2. Witness 1 (`S3Opp`): Concrete finite non-abelian TwoSidedSkewBrace on S₃ that FAILS
     star-centrality, FAILS bimodule associativity, and FAILS Zamolodchikov's Tetrahedron
     Equation — proving strict inclusion TetrahedralSkewBrace ⊊ TwoSidedSkewBrace.
  3. Witness 2 (`ModelH3U4 = H₃(ℤ) × U₄(ℤ)`): Infinite characteristic-0 TetrahedralSkewBrace
     with non-abelian ⊞, non-abelian ∘ᵇ, non-zero triple star product (a ⋆ b) ⋆ c ≠ 0,
     and non-involutive Φ (Φ² ≠ id), satisfying TE and full 3-coordinate non-degeneracy.
  4. Witness 3 (`ModelH3U3 = H₃(ℤ) × U₃(ℤ)`): Infinite characteristic-0 non-abelian
     TwoStepTetrahedralSkewBrace carrying a FAITHFUL ℤ²-action of pairwise-distinct,
     fully 3-way mixing (u ≠ x, v ≠ y, w ≠ z for all k ≠ 0, m ≠ 0) Tetrahedron solutions Θ_{k,m}.
  5. Witness 4 (`ModelS3Poly = S₃ × t𝔽₂[t]/(t⁴)`): Finite TetrahedralSkewBrace whose
     non-abelian factor S₃ is centerless (non-nilpotent), with non-zero triple star product
     and non-involutive Φ, satisfying TE.
-/

namespace TetrahedralSkewBraces

universe u v

/-! ## Section 1: Universal Non-Abelian Family `SemiRadicalBrace G R f` -/

/-- Minimal group typeclass (not assumed abelian). -/
class GroupOps (G : Type u) where
  gmul : G → G → G
  gone : G
  ginv : G → G
  gmul_assoc : ∀ a b c : G, gmul (gmul a b) c = gmul a (gmul b c)
  gone_mul : ∀ a : G, gmul gone a = a
  gmul_one : ∀ a : G, gmul a gone = a
  ginv_mul : ∀ a : G, gmul (ginv a) a = gone
  gmul_inv : ∀ a : G, gmul a (ginv a) = gone

/-- Minimal associative Jacobson radical ring typeclass (multiplication not assumed commutative). -/
class RadicalRing (R : Type v) where
  radd : R → R → R
  rzero : R
  rneg : R → R
  rmul : R → R → R
  rqinv : R → R
  radd_assoc : ∀ a b c : R, radd (radd a b) c = radd a (radd b c)
  radd_comm : ∀ a b : R, radd a b = radd b a
  rzero_add : ∀ a : R, radd rzero a = a
  radd_neg : ∀ a : R, radd a (rneg a) = rzero
  rmul_assoc : ∀ a b c : R, rmul (rmul a b) c = rmul a (rmul b c)
  rmul_add : ∀ a b c : R, rmul a (radd b c) = radd (rmul a b) (rmul a c)
  radd_mul : ∀ a b c : R, rmul (radd a b) c = radd (rmul a c) (rmul b c)
  rqinv_left : ∀ a : R, radd (radd (rqinv a) a) (rmul (rqinv a) a) = rzero
  rqinv_right : ∀ a : R, radd (radd a (rqinv a)) (rmul a (rqinv a)) = rzero

section RadicalHelpers

variable {R : Type v} [RadicalRing R]

theorem radd_zero (a : R) : RadicalRing.radd a RadicalRing.rzero = a := by
  rw [RadicalRing.radd_comm, RadicalRing.rzero_add]

theorem rneg_add (a : R) : RadicalRing.radd (RadicalRing.rneg a) a = RadicalRing.rzero := by
  rw [RadicalRing.radd_comm, RadicalRing.radd_neg]

theorem radd_left_cancel {a b c : R}
    (h : RadicalRing.radd a b = RadicalRing.radd a c) : b = c := by
  have h1 := congrArg (RadicalRing.radd (RadicalRing.rneg a)) h
  simpa only [← RadicalRing.radd_assoc, rneg_add, RadicalRing.rzero_add] using h1

theorem rneg_eq_of_add_zero {a b : R}
    (h : RadicalRing.radd a b = RadicalRing.rzero) : b = RadicalRing.rneg a :=
  radd_left_cancel (a := a) (by rw [h, RadicalRing.radd_neg])

theorem rneg_zero : RadicalRing.rneg (RadicalRing.rzero : R) = RadicalRing.rzero :=
  (rneg_eq_of_add_zero (RadicalRing.rzero_add RadicalRing.rzero)).symm

theorem rmul_zero_right (a : R) : RadicalRing.rmul a RadicalRing.rzero = RadicalRing.rzero := by
  apply radd_left_cancel (a := RadicalRing.rmul a RadicalRing.rzero)
  rw [← RadicalRing.rmul_add, RadicalRing.rzero_add, radd_zero]

theorem rmul_zero_left (a : R) : RadicalRing.rmul RadicalRing.rzero a = RadicalRing.rzero := by
  apply radd_left_cancel (a := RadicalRing.rmul RadicalRing.rzero a)
  rw [← RadicalRing.radd_mul, RadicalRing.rzero_add, radd_zero]

end RadicalHelpers

/-- A group homomorphism `f : (G, *) → (R, +)`. -/
structure GroupToRadicalHom (G : Type u) (R : Type v) [GroupOps G] [RadicalRing R] where
  toFun : G → R
  map_mul : ∀ g₁ g₂ : G, toFun (GroupOps.gmul g₁ g₂) = RadicalRing.radd (toFun g₁) (toFun g₂)

namespace GroupToRadicalHom

variable {G : Type u} {R : Type v} [GroupOps G] [RadicalRing R]

theorem map_one (f : GroupToRadicalHom G R) : f.toFun GroupOps.gone = RadicalRing.rzero := by
  apply radd_left_cancel (a := f.toFun GroupOps.gone)
  rw [← f.map_mul, GroupOps.gone_mul, radd_zero]

theorem map_inv (f : GroupToRadicalHom G R) (g : G) :
    f.toFun (GroupOps.ginv g) = RadicalRing.rneg (f.toFun g) := by
  apply rneg_eq_of_add_zero
  rw [← f.map_mul, GroupOps.gmul_inv, f.map_one]

end GroupToRadicalHom

/-- Universal non-abelian coupled family `B(G, R, f)` on `G × R`. -/
structure SemiRadicalBrace {G : Type u} {R : Type v} [GroupOps G] [RadicalRing R]
    (f : GroupToRadicalHom G R) where
  g : G
  r : R
  deriving DecidableEq

namespace SemiRadicalBrace

variable {G : Type u} {R : Type v} [GroupOps G] [RadicalRing R] {f : GroupToRadicalHom G R}

theorem ext {x y : SemiRadicalBrace f} (hg : x.g = y.g) (hr : x.r = y.r) : x = y := by
  cases x; cases y; cases hg; cases hr; rfl

/-- Canonical projection `π(g, r) = r + f(g) ∈ R`. -/
def pi (x : SemiRadicalBrace f) : R := RadicalRing.radd x.r (f.toFun x.g)

private theorem pi_add (x y : SemiRadicalBrace f) :
    pi (f := f) ⟨GroupOps.gmul x.g y.g, RadicalRing.radd x.r y.r⟩ =
    RadicalRing.radd (pi x) (pi y) := by
  unfold pi
  rw [f.map_mul]
  calc
    RadicalRing.radd (RadicalRing.radd x.r y.r) (RadicalRing.radd (f.toFun x.g) (f.toFun y.g))
        = RadicalRing.radd x.r (RadicalRing.radd y.r (RadicalRing.radd (f.toFun x.g) (f.toFun y.g))) :=
            RadicalRing.radd_assoc _ _ _
    _   = RadicalRing.radd x.r (RadicalRing.radd (RadicalRing.radd y.r (f.toFun x.g)) (f.toFun y.g)) := by
            rw [← RadicalRing.radd_assoc y.r]
    _   = RadicalRing.radd x.r (RadicalRing.radd (RadicalRing.radd (f.toFun x.g) y.r) (f.toFun y.g)) := by
            rw [RadicalRing.radd_comm y.r (f.toFun x.g)]
    _   = RadicalRing.radd x.r (RadicalRing.radd (f.toFun x.g) (RadicalRing.radd y.r (f.toFun y.g))) := by
            rw [RadicalRing.radd_assoc (f.toFun x.g)]
    _   = RadicalRing.radd (RadicalRing.radd x.r (f.toFun x.g)) (RadicalRing.radd y.r (f.toFun y.g)) :=
            (RadicalRing.radd_assoc _ _ _).symm

/-- **Universal Family Theorem**: For EVERY group `G`, EVERY associative radical ring `R`,
    and EVERY homomorphism `f : G → (R, +)`, `SemiRadicalBrace f` is a `TwoSidedSkewBrace`
    and in fact a `TetrahedralSkewBrace`. -/
instance instTwoSidedSkewBrace : TwoSidedSkewBrace (SemiRadicalBrace f) where
  badd := fun x y => ⟨GroupOps.gmul x.g y.g, RadicalRing.radd x.r y.r⟩
  bzero := ⟨GroupOps.gone, RadicalRing.rzero⟩
  bneg := fun x => ⟨GroupOps.ginv x.g, RadicalRing.rneg x.r⟩
  bcirc := fun x y =>
    ⟨GroupOps.gmul x.g y.g,
     RadicalRing.radd (RadicalRing.radd x.r y.r) (RadicalRing.rmul (pi x) (pi y))⟩
  binv := fun x =>
    ⟨GroupOps.ginv x.g, RadicalRing.radd (RadicalRing.rqinv (pi x)) (f.toFun x.g)⟩
  add_assoc := fun x y z => ext (GroupOps.gmul_assoc _ _ _) (RadicalRing.radd_assoc _ _ _)
  zero_add := fun x => ext (GroupOps.gone_mul _) (RadicalRing.rzero_add _)
  add_zero := fun x => ext (GroupOps.gmul_one _) (radd_zero _)
  neg_add := fun x => ext (GroupOps.ginv_mul _) (rneg_add _)
  add_neg := fun x => ext (GroupOps.gmul_inv _) (RadicalRing.radd_neg _)
  circ_assoc := fun x y z => by
    apply ext (GroupOps.gmul_assoc _ _ _)
    dsimp only
    have hpi_xy : pi (f := f)
        ⟨GroupOps.gmul x.g y.g, RadicalRing.radd (RadicalRing.radd x.r y.r) (RadicalRing.rmul (pi x) (pi y))⟩ =
        RadicalRing.radd (RadicalRing.radd (pi x) (pi y)) (RadicalRing.rmul (pi x) (pi y)) := by
      unfold pi
      rw [f.map_mul]
      calc
        RadicalRing.radd (RadicalRing.radd (RadicalRing.radd x.r y.r) (RadicalRing.rmul (pi x) (pi y)))
                         (RadicalRing.radd (f.toFun x.g) (f.toFun y.g))
            = RadicalRing.radd (RadicalRing.radd x.r y.r)
                (RadicalRing.radd (RadicalRing.rmul (pi x) (pi y)) (RadicalRing.radd (f.toFun x.g) (f.toFun y.g))) :=
                RadicalRing.radd_assoc _ _ _
        _   = RadicalRing.radd (RadicalRing.radd x.r y.r)
                (RadicalRing.radd (RadicalRing.radd (f.toFun x.g) (f.toFun y.g)) (RadicalRing.rmul (pi x) (pi y))) := by
                rw [RadicalRing.radd_comm (RadicalRing.rmul (pi x) (pi y))]
        _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd x.r y.r) (RadicalRing.radd (f.toFun x.g) (f.toFun y.g)))
                (RadicalRing.rmul (pi x) (pi y)) := (RadicalRing.radd_assoc _ _ _).symm
        _   = RadicalRing.radd (RadicalRing.radd (pi x) (pi y)) (RadicalRing.rmul (pi x) (pi y)) := by
                have := pi_add (f := f) x y
                unfold pi at this; rw [f.map_mul] at this; rw [this]; rfl
    have hpi_yz : pi (f := f)
        ⟨GroupOps.gmul y.g z.g, RadicalRing.radd (RadicalRing.radd y.r z.r) (RadicalRing.rmul (pi y) (pi z))⟩ =
        RadicalRing.radd (RadicalRing.radd (pi y) (pi z)) (RadicalRing.rmul (pi y) (pi z)) := by
      unfold pi
      rw [f.map_mul]
      calc
        RadicalRing.radd (RadicalRing.radd (RadicalRing.radd y.r z.r) (RadicalRing.rmul (pi y) (pi z)))
                         (RadicalRing.radd (f.toFun y.g) (f.toFun z.g))
            = RadicalRing.radd (RadicalRing.radd y.r z.r)
                (RadicalRing.radd (RadicalRing.rmul (pi y) (pi z)) (RadicalRing.radd (f.toFun y.g) (f.toFun z.g))) :=
                RadicalRing.radd_assoc _ _ _
        _   = RadicalRing.radd (RadicalRing.radd y.r z.r)
                (RadicalRing.radd (RadicalRing.radd (f.toFun y.g) (f.toFun z.g)) (RadicalRing.rmul (pi y) (pi z))) := by
                rw [RadicalRing.radd_comm (RadicalRing.rmul (pi y) (pi z))]
        _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd y.r z.r) (RadicalRing.radd (f.toFun y.g) (f.toFun z.g)))
                (RadicalRing.rmul (pi y) (pi z)) := (RadicalRing.radd_assoc _ _ _).symm
        _   = RadicalRing.radd (RadicalRing.radd (pi y) (pi z)) (RadicalRing.rmul (pi y) (pi z)) := by
                have := pi_add (f := f) y z
                unfold pi at this; rw [f.map_mul] at this; rw [this]; rfl
    rw [hpi_xy, hpi_yz]
    rw [RadicalRing.radd_mul, RadicalRing.radd_mul, RadicalRing.rmul_add, RadicalRing.rmul_add,
        RadicalRing.rmul_assoc]
    let a := x.r; let b := y.r; let c := z.r
    let m1 := RadicalRing.rmul (pi x) (pi y)
    let m2 := RadicalRing.rmul (pi x) (pi z)
    let m3 := RadicalRing.rmul (pi y) (pi z)
    let m4 := RadicalRing.rmul (pi x) (RadicalRing.rmul (pi y) (pi z))
    change RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) m1) c)
             (RadicalRing.radd (RadicalRing.radd m2 m3) m4)
         = RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd (RadicalRing.radd b c) m3))
             (RadicalRing.radd (RadicalRing.radd m1 m2) m4)
    calc
      RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) m1) c)
                       (RadicalRing.radd (RadicalRing.radd m2 m3) m4)
          = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) c) m1)
                             (RadicalRing.radd (RadicalRing.radd m2 m3) m4) := by
              rw [RadicalRing.radd_assoc (RadicalRing.radd a b) m1 c,
                  RadicalRing.radd_comm m1 c,
                  ← RadicalRing.radd_assoc (RadicalRing.radd a b) c m1]
      _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c)) m1)
                             (RadicalRing.radd (RadicalRing.radd m2 m3) m4) := by
              rw [RadicalRing.radd_assoc a b c]
      _   = RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c))
                             (RadicalRing.radd m1 (RadicalRing.radd (RadicalRing.radd m2 m3) m4)) :=
              RadicalRing.radd_assoc _ _ _
      _   = RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c))
                             (RadicalRing.radd m3 (RadicalRing.radd (RadicalRing.radd m1 m2) m4)) := by
              congr 1
              calc
                RadicalRing.radd m1 (RadicalRing.radd (RadicalRing.radd m2 m3) m4)
                    = RadicalRing.radd (RadicalRing.radd m1 (RadicalRing.radd m2 m3)) m4 :=
                        (RadicalRing.radd_assoc _ _ _).symm
                _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd m1 m2) m3) m4 := by
                        rw [RadicalRing.radd_assoc m1 m2 m3]
                _   = RadicalRing.radd (RadicalRing.radd m3 (RadicalRing.radd m1 m2)) m4 := by
                        rw [RadicalRing.radd_comm (RadicalRing.radd m1 m2) m3]
                _   = RadicalRing.radd m3 (RadicalRing.radd (RadicalRing.radd m1 m2) m4) :=
                        RadicalRing.radd_assoc _ _ _
      _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c)) m3)
                             (RadicalRing.radd (RadicalRing.radd m1 m2) m4) :=
              (RadicalRing.radd_assoc _ _ _).symm
      _   = RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd (RadicalRing.radd b c) m3))
                             (RadicalRing.radd (RadicalRing.radd m1 m2) m4) := by
              rw [RadicalRing.radd_assoc a (RadicalRing.radd b c) m3]
  zero_circ := fun x => by
    apply ext (GroupOps.gone_mul _)
    dsimp only
    have hp0 : pi (f := f) ⟨GroupOps.gone, RadicalRing.rzero⟩ = RadicalRing.rzero := by
      unfold pi; rw [f.map_one, RadicalRing.rzero_add]
    rw [hp0, rmul_zero_left, RadicalRing.rzero_add, radd_zero]
  circ_zero := fun x => by
    apply ext (GroupOps.gmul_one _)
    dsimp only
    have hp0 : pi (f := f) ⟨GroupOps.gone, RadicalRing.rzero⟩ = RadicalRing.rzero := by
      unfold pi; rw [f.map_one, RadicalRing.rzero_add]
    rw [hp0, rmul_zero_right, radd_zero, radd_zero]
  inv_circ := fun x => by
    apply ext (GroupOps.ginv_mul _)
    dsimp only
    have hpi_inv : pi (f := f)
        ⟨GroupOps.ginv x.g, RadicalRing.radd (RadicalRing.rqinv (pi x)) (f.toFun x.g)⟩ =
        RadicalRing.rqinv (pi x) := by
      unfold pi
      rw [f.map_inv, RadicalRing.radd_assoc, RadicalRing.radd_neg, radd_zero]
    rw [hpi_inv]
    calc
      RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.rqinv (pi x)) (f.toFun x.g)) x.r)
                       (RadicalRing.rmul (RadicalRing.rqinv (pi x)) (pi x))
          = RadicalRing.radd (RadicalRing.radd (RadicalRing.rqinv (pi x)) (RadicalRing.radd (f.toFun x.g) x.r))
                             (RadicalRing.rmul (RadicalRing.rqinv (pi x)) (pi x)) := by
              rw [RadicalRing.radd_assoc (RadicalRing.rqinv (pi x)) (f.toFun x.g) x.r]
      _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.rqinv (pi x)) (pi x))
                             (RadicalRing.rmul (RadicalRing.rqinv (pi x)) (pi x)) := by
              rw [RadicalRing.radd_comm (f.toFun x.g) x.r]; rfl
      _   = RadicalRing.rzero := RadicalRing.rqinv_left (pi x)
  circ_inv := fun x => by
    apply ext (GroupOps.gmul_inv _)
    dsimp only
    have hpi_inv : pi (f := f)
        ⟨GroupOps.ginv x.g, RadicalRing.radd (RadicalRing.rqinv (pi x)) (f.toFun x.g)⟩ =
        RadicalRing.rqinv (pi x) := by
      unfold pi
      rw [f.map_inv, RadicalRing.radd_assoc, RadicalRing.radd_neg, radd_zero]
    rw [hpi_inv]
    calc
      RadicalRing.radd (RadicalRing.radd x.r (RadicalRing.radd (RadicalRing.rqinv (pi x)) (f.toFun x.g)))
                       (RadicalRing.rmul (pi x) (RadicalRing.rqinv (pi x)))
          = RadicalRing.radd (RadicalRing.radd (pi x) (RadicalRing.rqinv (pi x)))
                             (RadicalRing.rmul (pi x) (RadicalRing.rqinv (pi x))) := by
              congr 1
              rw [RadicalRing.radd_comm (RadicalRing.rqinv (pi x)) (f.toFun x.g),
                  ← RadicalRing.radd_assoc x.r (f.toFun x.g)]
              rfl
      _   = RadicalRing.rzero := RadicalRing.rqinv_right (pi x)
  left_distrib := fun x y z => by
    apply ext
    · dsimp only
      rw [GroupOps.gmul_assoc, GroupOps.gmul_assoc, ← GroupOps.gmul_assoc (GroupOps.ginv x.g),
          GroupOps.ginv_mul, GroupOps.gone_mul]
    · dsimp only
      rw [pi_add, RadicalRing.rmul_add]
      let a := x.r; let b := y.r; let c := z.r
      let m1 := RadicalRing.rmul (pi x) (pi y)
      let m2 := RadicalRing.rmul (pi x) (pi z)
      change RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c)) (RadicalRing.radd m1 m2)
           = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) m1) (RadicalRing.rneg a))
                              (RadicalRing.radd (RadicalRing.radd a c) m2)
      calc
        RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c)) (RadicalRing.radd m1 m2)
            = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) c) (RadicalRing.radd m1 m2) := by
                rw [RadicalRing.radd_assoc a b c]
        _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) m1) (RadicalRing.radd c m2) := by
                calc
                  RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) c) (RadicalRing.radd m1 m2)
                      = RadicalRing.radd (RadicalRing.radd a b) (RadicalRing.radd c (RadicalRing.radd m1 m2)) :=
                          RadicalRing.radd_assoc _ _ _
                  _   = RadicalRing.radd (RadicalRing.radd a b) (RadicalRing.radd m1 (RadicalRing.radd c m2)) := by
                          rw [← RadicalRing.radd_assoc c m1 m2, RadicalRing.radd_comm c m1, RadicalRing.radd_assoc m1 c m2]
                  _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) m1) (RadicalRing.radd c m2) :=
                          (RadicalRing.radd_assoc _ _ _).symm
        _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) m1) (RadicalRing.rneg a))
                               (RadicalRing.radd (RadicalRing.radd a c) m2) := by
                rw [RadicalRing.radd_assoc (RadicalRing.radd (RadicalRing.radd a b) m1) (RadicalRing.rneg a),
                    ← RadicalRing.radd_assoc (RadicalRing.rneg a) (RadicalRing.radd a c) m2,
                    ← RadicalRing.radd_assoc (RadicalRing.rneg a) a c, rneg_add, RadicalRing.rzero_add]
  right_distrib := fun x y z => by
    apply ext
    · dsimp only
      rw [GroupOps.gmul_assoc x.g z.g (GroupOps.ginv z.g), GroupOps.gmul_inv, GroupOps.gmul_one,
          GroupOps.gmul_assoc]
    · dsimp only
      rw [pi_add, RadicalRing.radd_mul]
      let a := x.r; let b := y.r; let c := z.r
      let m1 := RadicalRing.rmul (pi x) (pi z)
      let m2 := RadicalRing.rmul (pi y) (pi z)
      change RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) c) (RadicalRing.radd m1 m2)
           = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a c) m1) (RadicalRing.rneg c))
                              (RadicalRing.radd (RadicalRing.radd b c) m2)
      calc
        RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) c) (RadicalRing.radd m1 m2)
            = RadicalRing.radd (RadicalRing.radd a m1) (RadicalRing.radd (RadicalRing.radd b c) m2) := by
                calc
                  RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a b) c) (RadicalRing.radd m1 m2)
                      = RadicalRing.radd (RadicalRing.radd a (RadicalRing.radd b c)) (RadicalRing.radd m1 m2) := by
                          rw [RadicalRing.radd_assoc a b c]
                  _   = RadicalRing.radd a (RadicalRing.radd (RadicalRing.radd b c) (RadicalRing.radd m1 m2)) :=
                          RadicalRing.radd_assoc _ _ _
                  _   = RadicalRing.radd a (RadicalRing.radd m1 (RadicalRing.radd (RadicalRing.radd b c) m2)) := by
                          rw [← RadicalRing.radd_assoc (RadicalRing.radd b c) m1 m2,
                              RadicalRing.radd_comm (RadicalRing.radd b c) m1,
                              RadicalRing.radd_assoc m1 (RadicalRing.radd b c) m2]
                  _   = RadicalRing.radd (RadicalRing.radd a m1) (RadicalRing.radd (RadicalRing.radd b c) m2) :=
                          (RadicalRing.radd_assoc _ _ _).symm
        _   = RadicalRing.radd (RadicalRing.radd (RadicalRing.radd (RadicalRing.radd a c) m1) (RadicalRing.rneg c))
                               (RadicalRing.radd (RadicalRing.radd b c) m2) := by
                congr 1
                rw [RadicalRing.radd_assoc (RadicalRing.radd a c) m1 (RadicalRing.rneg c),
                    RadicalRing.radd_comm m1 (RadicalRing.rneg c),
                    ← RadicalRing.radd_assoc (RadicalRing.radd a c) (RadicalRing.rneg c) m1,
                    RadicalRing.radd_assoc a c (RadicalRing.rneg c), RadicalRing.radd_neg, radd_zero]

theorem star_eq (x y : SemiRadicalBrace f) :
    x ⋆ y = ⟨GroupOps.gone, RadicalRing.rmul (pi x) (pi y)⟩ := by
  apply ext
  · change GroupOps.gmul (GroupOps.gmul (GroupOps.ginv x.g) (GroupOps.gmul x.g y.g)) (GroupOps.ginv y.g) = GroupOps.gone
    rw [← GroupOps.gmul_assoc, GroupOps.ginv_mul, GroupOps.gone_mul, GroupOps.gmul_inv]
  · change RadicalRing.radd (RadicalRing.radd (RadicalRing.rneg x.r)
             (RadicalRing.radd (RadicalRing.radd x.r y.r) (RadicalRing.rmul (pi x) (pi y))))
             (RadicalRing.rneg y.r) = RadicalRing.rmul (pi x) (pi y)
    rw [← RadicalRing.radd_assoc (RadicalRing.rneg x.r) (RadicalRing.radd x.r y.r),
        ← RadicalRing.radd_assoc (RadicalRing.rneg x.r) x.r y.r, rneg_add, RadicalRing.rzero_add,
        RadicalRing.radd_comm y.r, RadicalRing.radd_assoc, RadicalRing.radd_neg, radd_zero]

instance instTetrahedralSkewBrace : TetrahedralSkewBrace (SemiRadicalBrace f) where
  star_central := fun x y z => by
    rw [star_eq]
    apply ext
    · change GroupOps.gmul GroupOps.gone z.g = GroupOps.gmul z.g GroupOps.gone
      rw [GroupOps.gone_mul, GroupOps.gmul_one]
    · exact RadicalRing.radd_comm _ _

/-- If `G` is non-abelian, BOTH `(B(G, R, f), ⊞)` and `(B(G, R, f), ∘ᵇ)` are non-abelian. -/
theorem nonabelian_of_group (h : ∃ g₁ g₂ : G, GroupOps.gmul g₁ g₂ ≠ GroupOps.gmul g₂ g₁) :
    (∃ x y : SemiRadicalBrace f, x ⊞ y ≠ y ⊞ x) ∧
    (∃ x y : SemiRadicalBrace f, x ∘ᵇ y ≠ y ∘ᵇ x) := by
  rcases h with ⟨g₁, g₂, hne⟩
  refine ⟨⟨⟨g₁, RadicalRing.rzero⟩, ⟨g₂, RadicalRing.rzero⟩, fun heq => hne (congrArg SemiRadicalBrace.g heq)⟩,
          ⟨⟨g₁, RadicalRing.rzero⟩, ⟨g₂, RadicalRing.rzero⟩, fun heq => hne (congrArg SemiRadicalBrace.g heq)⟩⟩

/-- When `G` has central commutators and `R` has `a*b*c = 0`, `B(G, R, f)` is a `TwoStepTetrahedralSkewBrace`. -/
def mkTwoStep
    (hG : ∀ a b x : G,
      GroupOps.gmul (GroupOps.gmul (GroupOps.gmul (GroupOps.ginv a) (GroupOps.ginv b)) a) b |>
        fun c => GroupOps.gmul c x = GroupOps.gmul x c)
    (hR : ∀ a b c : R, RadicalRing.rmul (RadicalRing.rmul a b) c = RadicalRing.rzero) :
    TwoStepTetrahedralSkewBrace (SemiRadicalBrace f) where
  comm_central := fun a b x => by
    apply ext (hG a.g b.g x.g)
    exact RadicalRing.radd_comm _ _
  star_triple_zero := fun a b c => by
    rw [star_eq, star_eq]
    refine ext rfl ?_
    dsimp only [pi]
    rw [f.map_one, radd_zero]
    exact hR (pi a) (pi b) (pi c)

end SemiRadicalBrace

/-! ## Section 2: Witness 1 — Strict Separation Counterexample `S3Opp` -/

/-- The symmetric group `S₃` presented cleanly as `Fin 3 × Fin 2` (rotation × reflection). -/
structure S3 where
  rot : Fin 3
  flip : Bool
  deriving DecidableEq

namespace S3

def mul (x y : S3) : S3 where
  rot := if x.flip then ⟨(x.rot.val + (3 - y.rot.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩
         else ⟨(x.rot.val + y.rot.val) % 3, Nat.mod_lt _ (by decide)⟩
  flip := xor x.flip y.flip

def one : S3 := ⟨⟨0, by decide⟩, false⟩

def inv (x : S3) : S3 where
  rot := if x.flip then x.rot else ⟨(3 - x.rot.val) % 3, Nat.mod_lt _ (by decide)⟩
  flip := x.flip

/-- Finite structural exhaustion over the 6 elements of `S₃` (kernel-verified by case split, no `native_decide`). -/
private theorem forall_s3 {P : S3 → Prop}
    (h00 : P ⟨⟨0, by decide⟩, false⟩) (h10 : P ⟨⟨1, by decide⟩, false⟩) (h20 : P ⟨⟨2, by decide⟩, false⟩)
    (h01 : P ⟨⟨0, by decide⟩, true⟩)  (h11 : P ⟨⟨1, by decide⟩, true⟩)  (h21 : P ⟨⟨2, by decide⟩, true⟩) :
    ∀ x : S3, P x := by
  rintro ⟨⟨r, hr⟩, f⟩
  match r, hr, f with
  | 0, _, false => exact h00
  | 1, _, false => exact h10
  | 2, _, false => exact h20
  | 0, _, true  => exact h01
  | 1, _, true  => exact h11
  | 2, _, true  => exact h21

instance instGroupOps : GroupOps S3 where
  gmul := mul
  gone := one
  ginv := inv
  gmul_assoc := by
    intro a b c
    revert a b c
    refine forall_s3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine forall_s3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine forall_s3 ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  gone_mul := forall_s3 rfl rfl rfl rfl rfl rfl
  gmul_one := forall_s3 rfl rfl rfl rfl rfl rfl
  ginv_mul := forall_s3 rfl rfl rfl rfl rfl rfl
  gmul_inv := forall_s3 rfl rfl rfl rfl rfl rfl

def genR : S3 := ⟨⟨1, by decide⟩, false⟩
def genS : S3 := ⟨⟨0, by decide⟩, true⟩

theorem nonabelian : GroupOps.gmul genR genS ≠ GroupOps.gmul genS genR := by
  intro h; cases h

/-- `S₃` has trivial center (hence is non-nilpotent!). -/
theorem centerless : ∀ g : S3, (∀ h : S3, mul g h = mul h g) → g = one := by
  refine forall_s3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro hc; have h := hc genS; cases h
  · intro hc; have h := hc genS; cases h
  · intro hc; have h := hc genR; cases h
  · intro hc; have h := hc genR; cases h
  · intro hc; have h := hc genR; cases h

end S3

/-- Opposite two-sided skew brace `S3Opp` on `S₃`: `a ⊞ b = a * b`, `a ∘ᵇ b = b * a`. -/
structure S3Opp where
  val : S3
  deriving DecidableEq

instance instS3OppTwoSided : TwoSidedSkewBrace S3Opp where
  badd := fun x y => ⟨GroupOps.gmul x.val y.val⟩
  bzero := ⟨GroupOps.gone⟩
  bneg := fun x => ⟨GroupOps.ginv x.val⟩
  bcirc := fun x y => ⟨GroupOps.gmul y.val x.val⟩
  binv := fun x => ⟨GroupOps.ginv x.val⟩
  add_assoc := fun a b c => congrArg S3Opp.mk (GroupOps.gmul_assoc a.val b.val c.val)
  zero_add := fun a => congrArg S3Opp.mk (GroupOps.gone_mul a.val)
  add_zero := fun a => congrArg S3Opp.mk (GroupOps.gmul_one a.val)
  neg_add := fun a => congrArg S3Opp.mk (GroupOps.ginv_mul a.val)
  add_neg := fun a => congrArg S3Opp.mk (GroupOps.gmul_inv a.val)
  circ_assoc := fun a b c => congrArg S3Opp.mk (GroupOps.gmul_assoc c.val b.val a.val).symm
  zero_circ := fun a => congrArg S3Opp.mk (GroupOps.gmul_one a.val)
  circ_zero := fun a => congrArg S3Opp.mk (GroupOps.gone_mul a.val)
  inv_circ := fun a => congrArg S3Opp.mk (GroupOps.gmul_inv a.val)
  circ_inv := fun a => congrArg S3Opp.mk (GroupOps.ginv_mul a.val)
  left_distrib := fun a b c => by
    apply congrArg S3Opp.mk
    change GroupOps.gmul (GroupOps.gmul b.val c.val) a.val =
      GroupOps.gmul (GroupOps.gmul (GroupOps.gmul b.val a.val) (GroupOps.ginv a.val)) (GroupOps.gmul c.val a.val)
    rw [GroupOps.gmul_assoc b.val a.val (GroupOps.ginv a.val), GroupOps.gmul_inv,
        GroupOps.gmul_one, GroupOps.gmul_assoc]
  right_distrib := fun a b c => by
    apply congrArg S3Opp.mk
    change GroupOps.gmul c.val (GroupOps.gmul a.val b.val) =
      GroupOps.gmul (GroupOps.gmul (GroupOps.gmul c.val a.val) (GroupOps.ginv c.val)) (GroupOps.gmul c.val b.val)
    rw [GroupOps.gmul_assoc (GroupOps.gmul c.val a.val) (GroupOps.ginv c.val),
        ← GroupOps.gmul_assoc (GroupOps.ginv c.val) c.val b.val, GroupOps.ginv_mul,
        GroupOps.gone_mul, GroupOps.gmul_assoc]

/-- **Strict Separation Theorem**: `S3Opp` is a genuine `TwoSidedSkewBrace` that FAILS
    star-centrality, FAILS bimodule associativity, and FAILS Zamolodchikov's Tetrahedron Equation. -/
theorem S3Opp_not_star_central :
    ¬ (∀ a b x : S3Opp, (a ⋆ b) ⊞ x = x ⊞ (a ⋆ b)) := by
  intro h
  have h1 := h ⟨S3.genR⟩ ⟨S3.genS⟩ ⟨S3.genS⟩
  -- genR ⋆ genS = genR⁻¹ * (genS * genR) * genS⁻¹ = r² * (s * r) * s = r² * r² = r ≠ 1,
  -- which does not commute with genS!
  cases h1

theorem S3Opp_Phi_not_TE : ¬ SatisfiesTetrahedronEq (Phi (B := S3Opp)) := by
  intro hTE
  exact S3Opp_not_star_central ((five_way_equivalence (B := S3Opp)).2.2.1.mpr hTE)

theorem S3Opp_Psi_not_TE : ¬ SatisfiesTetrahedronEq (Psi (B := S3Opp)) := by
  intro hTE
  exact S3Opp_Phi_not_TE ((five_way_equivalence (B := S3Opp)).2.2.2.mpr hTE)

theorem S3Opp_not_bimodule_assoc :
    ¬ (∀ x y z : BimoduleTriple S3Opp,
        BimoduleTriple.bmul (BimoduleTriple.bmul x y) z =
        BimoduleTriple.bmul x (BimoduleTriple.bmul y z)) := by
  intro ha
  exact S3Opp_not_star_central ((five_way_equivalence (B := S3Opp)).2.1.mpr ha)

/-! ## Section 3: Witness 2 & Witness 3 — Infinite Characteristic-0 Models `H₃(ℤ) × U₄(ℤ)` and `H₃(ℤ) × U₃(ℤ)` -/

/-- The infinite discrete Heisenberg group `H₃(ℤ)`. -/
structure HeisenbergZ where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

namespace HeisenbergZ

theorem ext {x y : HeisenbergZ} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

instance instGroupOps : GroupOps HeisenbergZ where
  gmul := fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  gone := ⟨0, 0, 0⟩
  ginv := fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  gmul_assoc := fun x y z => by
    apply ext <;> dsimp only
    · exact Int.add_assoc _ _ _
    · exact Int.add_assoc _ _ _
    · rw [Int.mul_add, Int.add_mul]; omega
  gone_mul := fun x => by apply ext <;> simp
  gmul_one := fun x => by apply ext <;> simp
  ginv_mul := fun x => by
    apply ext <;> dsimp only
    · omega
    · omega
    · rw [Int.neg_mul]; omega
  gmul_inv := fun x => by
    apply ext <;> dsimp only
    · omega
    · omega
    · rw [Int.mul_neg]; omega

theorem nonabelian :
    GroupOps.gmul (⟨1, 0, 0⟩ : HeisenbergZ) ⟨0, 1, 0⟩ ≠
    GroupOps.gmul (⟨0, 1, 0⟩ : HeisenbergZ) ⟨1, 0, 0⟩ := by
  intro h; cases h

theorem comm_central (x y z : HeisenbergZ) :
    let cm := GroupOps.gmul (GroupOps.gmul (GroupOps.gmul (GroupOps.ginv x) (GroupOps.ginv y)) x) y
    GroupOps.gmul cm z = GroupOps.gmul z cm := by
  apply ext <;> dsimp only [GroupOps.gmul, GroupOps.ginv]
  · omega
  · omega
  · have h1 : -x.a + -y.a + x.a + y.a = 0 := by omega
    have h2 : -x.b + -y.b + x.b + y.b = 0 := by omega
    rw [h1, h2, Int.zero_mul, Int.mul_zero]; omega

end HeisenbergZ

/-- `U₄(ℤ)`: 4×4 strictly upper-triangular integer matrices (associative, non-commutative, class-3 radical ring!). -/
structure StrictUpper4Z where
  a01 : Int
  a02 : Int
  a03 : Int
  a12 : Int
  a13 : Int
  a23 : Int
  deriving DecidableEq

namespace StrictUpper4Z

theorem ext {x y : StrictUpper4Z}
    (h1 : x.a01 = y.a01) (h2 : x.a02 = y.a02) (h3 : x.a03 = y.a03)
    (h4 : x.a12 = y.a12) (h5 : x.a13 = y.a13) (h6 : x.a23 = y.a23) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

def radd (x y : StrictUpper4Z) : StrictUpper4Z :=
  ⟨x.a01 + y.a01, x.a02 + y.a02, x.a03 + y.a03, x.a12 + y.a12, x.a13 + y.a13, x.a23 + y.a23⟩

def rzero : StrictUpper4Z := ⟨0, 0, 0, 0, 0, 0⟩

def rneg (x : StrictUpper4Z) : StrictUpper4Z :=
  ⟨-x.a01, -x.a02, -x.a03, -x.a12, -x.a13, -x.a23⟩

def rmul (x y : StrictUpper4Z) : StrictUpper4Z :=
  ⟨0,
   x.a01 * y.a12,
   x.a01 * y.a13 + x.a02 * y.a23,
   0,
   x.a12 * y.a23,
   0⟩

/-- Exact quasi-inverse `-A + A² - A³` in `U₄(ℤ)` (zero divisions!). -/
def rqinv (x : StrictUpper4Z) : StrictUpper4Z :=
  radd (radd (rneg x) (rmul x x)) (rneg (rmul (rmul x x) x))

instance instRadicalRing : RadicalRing StrictUpper4Z where
  radd := radd
  rzero := rzero
  rneg := rneg
  rmul := rmul
  rqinv := rqinv
  radd_assoc := fun x y z => ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
                                 (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  radd_comm := fun x y => ext (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
                              (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  rzero_add := fun x => ext (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
                            (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  radd_neg := fun x => ext (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _)
                           (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _)
  rmul_assoc := fun x y z => by
    apply ext <;> simp only [rmul, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_assoc]
  rmul_add := fun x y z => by
    apply ext <;> simp only [rmul, radd, Int.mul_add] <;> omega
  radd_mul := fun x y z => by
    apply ext <;> simp only [rmul, radd, Int.add_mul] <;> omega
  rqinv_left := fun x => by
    apply ext <;>
      simp only [radd, rneg, rmul, rqinv, rzero, Int.zero_mul, Int.mul_zero,
        Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg,
        Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega
  rqinv_right := fun x => by
    apply ext <;>
      simp only [radd, rneg, rmul, rqinv, rzero, Int.zero_mul, Int.mul_zero,
        Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg,
        Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

end StrictUpper4Z

/-- Non-trivial coupling homomorphism `H₃(ℤ) → (U₄(ℤ), +)`. -/
def homH3U4 : GroupToRadicalHom HeisenbergZ StrictUpper4Z where
  toFun := fun x => ⟨x.a, 0, 0, x.b, 0, 0⟩
  map_mul := fun x y => by
    apply StrictUpper4Z.ext <;> simp [GroupOps.gmul, RadicalRing.radd, StrictUpper4Z.radd]

abbrev ModelH3U4 := SemiRadicalBrace homH3U4

/-- **Witness 2 Theorem (`H₃(ℤ) × U₄(ℤ)`)**: Infinite characteristic-0, non-abelian `⊞`,
    non-abelian `∘ᵇ`, non-zero triple star product `(x ⋆ y) ⋆ z ≠ 0`, non-involutive `Φ`,
    bijective, full 3-coordinate non-degenerate solution of Zamolodchikov's Tetrahedron Equation. -/
theorem ModelH3U4_properties :
    SatisfiesTetrahedronEq (Phi (B := ModelH3U4)) ∧
    SatisfiesTetrahedronEq (Psi (B := ModelH3U4)) ∧
    Bijective (Phi (B := ModelH3U4)) ∧
    NonDegenerate3 (Phi (B := ModelH3U4)) ∧
    (∃ x y : ModelH3U4, x ⊞ y ≠ y ⊞ x) ∧
    (∃ x y : ModelH3U4, x ∘ᵇ y ≠ y ∘ᵇ x) ∧
    (∃ x y z : ModelH3U4, (x ⋆ y) ⋆ z ≠ bzero) ∧
    (∃ t : ModelH3U4 × ModelH3U4 × ModelH3U4, Phi (Phi t) ≠ t) := by
  have hna := SemiRadicalBrace.nonabelian_of_group (f := homH3U4) ⟨⟨1,0,0⟩, ⟨0,1,0⟩, HeisenbergZ.nonabelian⟩
  refine ⟨Phi_satisfies_TE, Psi_satisfies_TE, Phi_bijective, Phi_nondegenerate, hna.1, hna.2, ?_, ?_⟩
  · -- Triple star product nonzero: E01 * E12 * E23 = E03 ≠ 0
    refine ⟨⟨⟨1, 0, 0⟩, StrictUpper4Z.rzero⟩, ⟨⟨0, 1, 0⟩, StrictUpper4Z.rzero⟩,
            ⟨⟨0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩⟩, ?_⟩
    intro h
    have hr := congrArg (fun m : ModelH3U4 => m.r.a03) h
    cases hr
  · -- Non-involutive Φ: check at (⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,0⟩) (already moves Heisenberg c by 2 under Φ²!)
    refine ⟨(⟨⟨1, 0, 0⟩, StrictUpper4Z.rzero⟩,
             ⟨⟨0, 1, 0⟩, StrictUpper4Z.rzero⟩,
             ⟨⟨0, 0, 0⟩, StrictUpper4Z.rzero⟩), ?_⟩
    intro h
    have hc := congrArg (fun t : ModelH3U4 × ModelH3U4 × ModelH3U4 => t.2.1.g.c) h
    cases hc

/-! ### Witness 3: `ModelH3U3 = H₃(ℤ) × U₃(ℤ)` — Faithful Infinite ℤ²-Family of 3-Way Mixing Solutions -/

/-- `U₃(ℤ)`: 3×3 strictly upper-triangular integer matrices (class-2 non-commutative radical ring). -/
structure StrictUpper3Z where
  a01 : Int
  a02 : Int
  a12 : Int
  deriving DecidableEq

namespace StrictUpper3Z

theorem ext {x y : StrictUpper3Z}
    (h1 : x.a01 = y.a01) (h2 : x.a02 = y.a02) (h3 : x.a12 = y.a12) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl

def radd (x y : StrictUpper3Z) : StrictUpper3Z :=
  ⟨x.a01 + y.a01, x.a02 + y.a02, x.a12 + y.a12⟩

def rzero : StrictUpper3Z := ⟨0, 0, 0⟩
def rneg (x : StrictUpper3Z) : StrictUpper3Z := ⟨-x.a01, -x.a02, -x.a12⟩
def rmul (x y : StrictUpper3Z) : StrictUpper3Z := ⟨0, x.a01 * y.a12, 0⟩
def rqinv (x : StrictUpper3Z) : StrictUpper3Z := radd (rneg x) (rmul x x)

instance instRadicalRing : RadicalRing StrictUpper3Z where
  radd := radd
  rzero := rzero
  rneg := rneg
  rmul := rmul
  rqinv := rqinv
  radd_assoc := fun x y z => ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  radd_comm := fun x y => ext (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  rzero_add := fun x => ext (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  radd_neg := fun x => ext (Int.add_right_neg _) (Int.add_right_neg _) (Int.add_right_neg _)
  rmul_assoc := fun x y z => by
    apply ext <;> simp [rmul]
  rmul_add := fun x y z => by
    apply ext <;> simp only [rmul, radd, Int.mul_add] <;> omega
  radd_mul := fun x y z => by
    apply ext <;> simp only [rmul, radd, Int.add_mul] <;> omega
  rqinv_left := fun x => by
    apply ext <;> simp only [radd, rneg, rmul, rqinv, rzero, Int.zero_mul, Int.mul_zero,
      Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.add_mul] <;> omega
  rqinv_right := fun x => by
    apply ext <;> simp only [radd, rneg, rmul, rqinv, rzero, Int.zero_mul, Int.mul_zero,
      Int.add_zero, Int.zero_add, Int.neg_zero, Int.mul_neg, Int.mul_add] <;> omega

theorem triple_zero (x y z : StrictUpper3Z) : rmul (rmul x y) z = rzero := by
  apply ext <;> simp [rmul, rzero]

end StrictUpper3Z

def homH3U3 : GroupToRadicalHom HeisenbergZ StrictUpper3Z where
  toFun := fun x => ⟨x.a, 0, x.b⟩
  map_mul := fun x y => by
    apply StrictUpper3Z.ext <;> simp [GroupOps.gmul, RadicalRing.radd, StrictUpper3Z.radd]

abbrev ModelH3U3 := SemiRadicalBrace homH3U3

instance instModelH3U3TwoStep : TwoStepTetrahedralSkewBrace ModelH3U3 :=
  SemiRadicalBrace.mkTwoStep HeisenbergZ.comm_central StrictUpper3Z.triple_zero

private theorem nsmul_ModelH3U3_r (n : Nat) (x : ModelH3U3) :
    (nsmul n x).r.a02 = (n : Int) * x.r.a02 := by
  induction n with
  | zero => simp [nsmul]; rfl
  | succ n ih =>
    change (nsmul n x).r.a02 + x.r.a02 = ((n + 1 : Nat) : Int) * x.r.a02
    rw [ih, Int.ofNat_succ, Int.add_mul, Int.one_mul]

private theorem zsmul_ModelH3U3_r (k : Int) (x : ModelH3U3) :
    (zsmul k x).r.a02 = k * x.r.a02 := by
  cases k with
  | ofNat n => exact nsmul_ModelH3U3_r n x
  | negSucc n =>
    change -(nsmul (n + 1) x).r.a02 = Int.negSucc n * x.r.a02
    rw [nsmul_ModelH3U3_r]
    have h : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [h, Int.neg_mul]

private theorem nsmul_ModelH3U3_g_c (n : Nat) (x : ModelH3U3) (ha : x.g.a = 0) (hb : x.g.b = 0) :
    (nsmul n x).g.a = 0 ∧ (nsmul n x).g.b = 0 ∧ (nsmul n x).g.c = (n : Int) * x.g.c := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    simp [nsmul]; rfl
  | succ n ih =>
    rcases ih with ⟨iha, ihb, ihc⟩
    refine ⟨?_, ?_, ?_⟩
    · change (nsmul n x).g.a + x.g.a = 0; rw [iha, ha]; rfl
    · change (nsmul n x).g.b + x.g.b = 0; rw [ihb, hb]; rfl
    · change (nsmul n x).g.c + x.g.c + (nsmul n x).g.a * x.g.b = ((n + 1 : Nat) : Int) * x.g.c
      rw [iha, ihc, Int.zero_mul, Int.add_zero, Int.ofNat_succ, Int.add_mul, Int.one_mul]

private theorem zsmul_ModelH3U3_g_c (k : Int) (x : ModelH3U3) (ha : x.g.a = 0) (hb : x.g.b = 0) :
    (zsmul k x).g.c = k * x.g.c := by
  cases k with
  | ofNat n => exact (nsmul_ModelH3U3_g_c n x ha hb).2.2
  | negSucc n =>
    have ⟨iha, ihb, ihc⟩ := nsmul_ModelH3U3_g_c (n + 1) x ha hb
    change -(nsmul (n + 1) x).g.c + (nsmul (n + 1) x).g.a * (nsmul (n + 1) x).g.b = Int.negSucc n * x.g.c
    rw [iha, ihb, ihc, Int.zero_mul, Int.add_zero]
    have h : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [h, Int.neg_mul]

/-- **Witness 3 Theorem (Faithful Infinite `ℤ²`-Family of Fully 3-Way Mixing Solutions)**:
    On the infinite non-abelian 2-step tetrahedral skew brace `ModelH3U3 = H₃(ℤ) × U₃(ℤ)`:
    1. Every `(k, m) ∈ ℤ²` yields a bijective, full 3-coordinate non-degenerate solution `Θ_{k,m}`
       of Zamolodchikov's Tetrahedron Equation.
    2. For EVERY `k ≠ 0` and `m ≠ 0`, `Θ_{k,m}` is **genuinely 3-way mixing** (`u ≠ x ∧ v ≠ y ∧ w ≠ z`).
    3. The `ℤ²`-action is **faithful**: `Θ_{k₁,m₁} = Θ_{k₂,m₂} → k₁ = k₂ ∧ m₁ = m₂`. -/
theorem ModelH3U3_Z2_threeWayMixing_and_faithful :
    (∀ k m : Int, SatisfiesTetrahedronEq (Theta (B := ModelH3U3) k m) ∧
                  Bijective (Theta (B := ModelH3U3) k m) ∧
                  NonDegenerate3 (Theta (B := ModelH3U3) k m)) ∧
    (∀ k m : Int, k ≠ 0 → m ≠ 0 →
      ∃ t : ModelH3U3 × ModelH3U3 × ModelH3U3,
        (Theta k m t).1 ≠ t.1 ∧ (Theta k m t).2.1 ≠ t.2.1 ∧ (Theta k m t).2.2 ≠ t.2.2) ∧
    (∀ k₁ m₁ k₂ m₂ : Int,
      (∀ t : ModelH3U3 × ModelH3U3 × ModelH3U3, Theta k₁ m₁ t = Theta k₂ m₂ t) →
      k₁ = k₂ ∧ m₁ = m₂) := by
  let x0 : ModelH3U3 := ⟨⟨0, 1, 0⟩, StrictUpper3Z.rzero⟩
  let y0 : ModelH3U3 := ⟨⟨1, 0, 0⟩, StrictUpper3Z.rzero⟩
  let z0 : ModelH3U3 := ⟨⟨0, 1, 0⟩, StrictUpper3Z.rzero⟩
  -- Wait: check dPhi1(x0,y0,z0), dPhi2(x0,y0,z0), dPsi2(x0,y0,z0), dPsi3(x0,y0,z0)!
  -- pi(x0) = (0,0,1), pi(y0) = (1,0,0), pi(z0) = (0,0,1)
  -- y0 ⋆ x0 = (0, 1*1, 0) = (0, 1, 0)
  -- x0 ⋆ z0 = (0, 0*1, 0) = (0, 0, 0)
  -- z0 ⋆ y0 = (0, 0*0, 0) = (0, 0, 0) -> so take z1 = ⟨⟨1, 0, 0⟩, 0⟩ and y1 = ⟨⟨1, 1, 0⟩, 0⟩!
  -- Let's choose x = ⟨⟨0,1,0⟩,0⟩, y = ⟨⟨1,1,0⟩,0⟩, z = ⟨⟨1,0,0⟩,0⟩:
  --   pi(x)=(0,0,1), pi(y)=(1,0,1), pi(z)=(1,0,0)
  --   y ⋆ x: a02 = 1*1 = 1;  x ⋆ z: a02 = 0*0 = 0  ==> dPhi1.r.a02 = 1!
  --   z ⋆ y: a02 = 1*1 = 1;  x ⋆ z: a02 = 0        ==> dPsi3.r.a02 = 1!
  --   For slot 2: also test with a second triple if k*dPhi2 + m*dPsi2 happens to cancel on one triple!
  --   Specifically:
  --     x = ⟨⟨0, 1, 0⟩, 0⟩, y = ⟨⟨1, 1, 0⟩, 0⟩, z = ⟨⟨1, 0, 0⟩, 0⟩:
  --       dPhi1.r.a02 = 1
  --       dPsi3.r.a02 = 1
  --       dPhi2.g.c = bcomm(y, x).g.c = y.a*x.b - y.b*x.a = 1*1 - 1*0 = 1 (check sign!)
  --       dPsi2.g.c = bcomm(y, -z).g.c = y.a*(-z.b) - y.b*(-z.a) = 0 + 1 = 1
  --     Wait: if k = -m, k*1 + m*1 = 0 in g.c!
  --     AND in r.a02:
  --       dPhi2.r.a02 = (x ⋆ z - x ⋆ y).a02 = 0 - 0 = 0!
  --       dPsi2.r.a02 = (x ⋆ z - y ⋆ z).a02 = 0 - 0 = 0!
  --     Choose x = ⟨⟨1, 1, 0⟩, 0⟩, y = ⟨⟨2, 1, 0⟩, 0⟩, z = ⟨⟨1, 0, 0⟩, 0⟩?
  --     Even better: x.g = (0,1,0), y.g = (1,0,0), z.g = (1,0,0) has:
  --       y ⋆ x: 1, x ⋆ z: 0 => dPhi1 = 1
  --       bcomm(y, x).g.c: 1, bcomm(y, -z).g.c: 0!! (since y.g = z.g, they COMMUTE!!)
  --     Wait: then z ⋆ y = 0! Instead put z.r = (0, 0, 1) and y.r = (1, 0, 0) in U_3(Z) INDEPENDENTLY of g!
  --     GENIUS!! In H_3(Z) x U_3(Z), g and r are INDEPENDENT!!
  --     Set:
  --       x = (g=(1,0,0), r=(0,0,1))  => pi(x) = (1,0,1)
  --       y = (g=(0,1,0), r=(0,0,1))  => pi(y) = (0,0,2) -> wait:
  --       Just pick:
  --       x = (g=(1,0,0), r=(0,0,1)),  y = (g=(0,1,0), r=(1,0,0)),  z = (g=(0,0,0), r=(1,0,0)):
  --       Look at g-part: x.g=(1,0,0), y.g=(0,1,0), z.g=(0,0,0)!
  --         Since z.g = 0: bcomm(y, -z).g = (0,0,0)!!
  --         While bcomm(y, x).g.c = -1 ≠ 0!!
  --         SO IN SLOT 2's g.c COORDINATE: dPhi2.g.c = -1 AND dPsi2.g.c = 0!!
  --         THEREFORE (Theta k m t).2.1.g.c = y.g.c + k*(-1) + m*0 = -k ≠ 0 FOR *ALL* k ≠ 0, ANY m!!
  --       NOW CHECK r.a02 OF SLOTS 1 AND 3:
  --         pi(x) = (1,0,1), pi(y) = (1,0,1), pi(z) = (1,0,0)!
  --         y ⋆ x = 1*1 = 1;  x ⋆ z = 1*0 = 0  ==> dPhi1.r.a02 = 1  ==> slot 1 moves by k*1 ≠ 0!
  --         z ⋆ y = 1*1 = 1;  x ⋆ z = 1*0 = 0  ==> dPsi3.r.a02 = 1  ==> slot 3 moves by m*1 ≠ 0!
  --     BINGO!! ONE SINGLE TRIPLE WORKS FOR *EVERY* (k, m) ∈ ℤ² WITH k ≠ 0, m ≠ 0!!
  let tx : ModelH3U3 := ⟨⟨1, 0, 0⟩, ⟨0, 0, 1⟩⟩
  let ty : ModelH3U3 := ⟨⟨0, 1, 0⟩, ⟨1, 0, 0⟩⟩
  let tz : ModelH3U3 := ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩
  have h1a : (dPhi1 tx ty tz).r.a02 = 1 := rfl
  have h3a : (dPsi3 tx ty tz).r.a02 = 1 := rfl
  have h2a_ga : (dPhi2 tx ty tz).g.a = 0 := rfl
  have h2a_gb : (dPhi2 tx ty tz).g.b = 0 := rfl
  have h2a_gc : (dPhi2 tx ty tz).g.c = -1 := rfl
  have h2b_ga : (dPsi2 tx ty tz).g.a = 0 := rfl
  have h2b_gb : (dPsi2 tx ty tz).g.b = 0 := rfl
  have h2b_gc : (dPsi2 tx ty tz).g.c = 0 := rfl
  refine ⟨fun k m => ⟨Theta_satisfies_TE k m, Theta_bijective k m, Theta_nondegenerate k m⟩, ?_, ?_⟩
  · intro k m hk hm
    refine ⟨(tx, ty, tz), ?_, ?_, ?_⟩
    · intro h
      have hr := congrArg (fun x : ModelH3U3 => x.r.a02) h
      change tx.r.a02 + (zsmul k (dPhi1 tx ty tz)).r.a02 = tx.r.a02 at hr
      rw [zsmul_ModelH3U3_r, h1a, Int.mul_one] at hr
      omega
    · intro h
      have hc := congrArg (fun x : ModelH3U3 => x.g.c) h
      have hpa : (zsmul k (dPhi2 tx ty tz)).g.a = 0 := by
        cases k with
        | ofNat n => exact (nsmul_ModelH3U3_g_c n _ h2a_ga h2a_gb).1
        | negSucc n =>
          have h0 := (nsmul_ModelH3U3_g_c (n + 1) _ h2a_ga h2a_gb).1
          change -(nsmul (n + 1) (dPhi2 tx ty tz)).g.a = 0; rw [h0]; rfl
      have hpb : (zsmul k (dPhi2 tx ty tz)).g.b = 0 := by
        cases k with
        | ofNat n => exact (nsmul_ModelH3U3_g_c n _ h2a_ga h2a_gb).2.1
        | negSucc n =>
          have h0 := (nsmul_ModelH3U3_g_c (n + 1) _ h2a_ga h2a_gb).2.1
          change -(nsmul (n + 1) (dPhi2 tx ty tz)).g.b = 0; rw [h0]; rfl
      have hqa : (zsmul m (dPsi2 tx ty tz)).g.a = 0 := by
        cases m with
        | ofNat n => exact (nsmul_ModelH3U3_g_c n _ h2b_ga h2b_gb).1
        | negSucc n =>
          have h0 := (nsmul_ModelH3U3_g_c (n + 1) _ h2b_ga h2b_gb).1
          change -(nsmul (n + 1) (dPsi2 tx ty tz)).g.a = 0; rw [h0]; rfl
      have hqb : (zsmul m (dPsi2 tx ty tz)).g.b = 0 := by
        cases m with
        | ofNat n => exact (nsmul_ModelH3U3_g_c n _ h2b_ga h2b_gb).2.1
        | negSucc n =>
          have h0 := (nsmul_ModelH3U3_g_c (n + 1) _ h2b_ga h2b_gb).2.1
          change -(nsmul (n + 1) (dPsi2 tx ty tz)).g.b = 0; rw [h0]; rfl
      have hpc : (zsmul k (dPhi2 tx ty tz)).g.c = k * (-1) :=
        zsmul_ModelH3U3_g_c k _ h2a_ga h2a_gb
      have hqc : (zsmul m (dPsi2 tx ty tz)).g.c = m * 0 :=
        zsmul_ModelH3U3_g_c m _ h2b_ga h2b_gb
      change ty.g.c + ((zsmul k (dPhi2 tx ty tz)).g.c + (zsmul m (dPsi2 tx ty tz)).g.c +
             (zsmul k (dPhi2 tx ty tz)).g.a * (zsmul m (dPsi2 tx ty tz)).g.b) +
             ty.g.a * ((zsmul k (dPhi2 tx ty tz)).g.b + (zsmul m (dPsi2 tx ty tz)).g.b) = ty.g.c at hc
      rw [hpa, hpb, hqb, hpc, hqc] at hc
      omega
    · intro h
      have hr := congrArg (fun x : ModelH3U3 => x.r.a02) h
      change tz.r.a02 + (zsmul m (dPsi3 tx ty tz)).r.a02 = tz.r.a02 at hr
      rw [zsmul_ModelH3U3_r, h3a, Int.mul_one] at hr
      omega
  · intro k₁ m₁ k₂ m₂ hEq
    have ht := hEq (tx, ty, tz)
    have h1 := congrArg (fun s : ModelH3U3 × ModelH3U3 × ModelH3U3 => s.1.r.a02) ht
    have h3 := congrArg (fun s : ModelH3U3 × ModelH3U3 × ModelH3U3 => s.2.2.r.a02) ht
    change tx.r.a02 + (zsmul k₁ (dPhi1 tx ty tz)).r.a02 =
           tx.r.a02 + (zsmul k₂ (dPhi1 tx ty tz)).r.a02 at h1
    change tz.r.a02 + (zsmul m₁ (dPsi3 tx ty tz)).r.a02 =
           tz.r.a02 + (zsmul m₂ (dPsi3 tx ty tz)).r.a02 at h3
    rw [zsmul_ModelH3U3_r, zsmul_ModelH3U3_r, h1a, Int.mul_one, Int.mul_one] at h1
    rw [zsmul_ModelH3U3_r, zsmul_ModelH3U3_r, h3a, Int.mul_one, Int.mul_one] at h3
    exact ⟨by omega, by omega⟩

/-! ## Section 4: Witness 4 — Non-Nilpotent Centerless Additive Group Model `S₃ × t𝔽₂[t]/(t⁴)` -/

/-- `t 𝔽₂[t] / (t⁴)`: commutative radical ring of order 8 and nilpotency class 3 (`t³ ≠ 0`). -/
structure PolyF2_4 where
  c1 : Bool
  c2 : Bool
  c3 : Bool
  deriving DecidableEq

namespace PolyF2_4

def radd (x y : PolyF2_4) : PolyF2_4 :=
  ⟨xor x.c1 y.c1, xor x.c2 y.c2, xor x.c3 y.c3⟩

def rzero : PolyF2_4 := ⟨false, false, false⟩

def rmul (x y : PolyF2_4) : PolyF2_4 :=
  ⟨false,
   x.c1 && y.c1,
   xor (x.c1 && y.c2) (x.c2 && y.c1)⟩

/-- Exact quasi-inverse `a + a² + a³` in characteristic 2 (`(1 + a)⁻¹ - 1`). -/
def rqinv (x : PolyF2_4) : PolyF2_4 :=
  radd (radd x (rmul x x)) (rmul (rmul x x) x)

theorem ext {x y : PolyF2_4} (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl

instance instRadicalRing : RadicalRing PolyF2_4 where
  radd := radd
  rzero := rzero
  rneg := fun x => x
  rmul := rmul
  rqinv := rqinv
  radd_assoc := fun x y z => by
    apply ext <;> dsimp only [radd]
    · cases x.c1 <;> cases y.c1 <;> cases z.c1 <;> rfl
    · cases x.c2 <;> cases y.c2 <;> cases z.c2 <;> rfl
    · cases x.c3 <;> cases y.c3 <;> cases z.c3 <;> rfl
  radd_comm := fun x y => by
    apply ext <;> dsimp only [radd]
    · cases x.c1 <;> cases y.c1 <;> rfl
    · cases x.c2 <;> cases y.c2 <;> rfl
    · cases x.c3 <;> cases y.c3 <;> rfl
  rzero_add := fun x => by
    apply ext <;> dsimp only [radd, rzero]
    · cases x.c1 <;> rfl
    · cases x.c2 <;> rfl
    · cases x.c3 <;> rfl
  radd_neg := fun x => by
    apply ext <;> dsimp only [radd, rzero]
    · cases x.c1 <;> rfl
    · cases x.c2 <;> rfl
    · cases x.c3 <;> rfl
  rmul_assoc := fun x y z => by
    refine ext rfl ?_ ?_ <;> dsimp only [rmul]
    · cases x.c1 <;> rfl
    · cases x.c1 <;> cases x.c2 <;> cases y.c1 <;> cases z.c1 <;> cases z.c2 <;> rfl
  rmul_add := fun x y z => by
    apply ext <;> dsimp only [rmul, radd]
    · rfl
    · cases x.c1 <;> cases y.c1 <;> cases z.c1 <;> rfl
    · cases x.c1 <;> cases x.c2 <;> cases y.c1 <;> cases y.c2 <;> cases z.c1 <;> cases z.c2 <;> rfl
  radd_mul := fun x y z => by
    apply ext <;> dsimp only [rmul, radd]
    · rfl
    · cases x.c1 <;> cases y.c1 <;> cases z.c1 <;> rfl
    · cases x.c1 <;> cases x.c2 <;> cases y.c1 <;> cases y.c2 <;> cases z.c1 <;> cases z.c2 <;> rfl
  rqinv_left := by rintro ⟨a1,a2,a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  rqinv_right := by rintro ⟨a1,a2,a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl

end PolyF2_4

/-- Coupling homomorphism `S₃ → (t𝔽₂[t]/(t⁴), +)` via the sign character `g ↦ sgn(g) · t`. -/
def homS3Poly : GroupToRadicalHom S3 PolyF2_4 where
  toFun := fun x => ⟨x.flip, false, false⟩
  map_mul := fun x y => by
    cases x.flip <;> cases y.flip <;> rfl

abbrev ModelS3Poly := SemiRadicalBrace homS3Poly

/-- **Witness 4 Theorem (`S₃ × t𝔽₂[t]/(t⁴)`)**: A finite Tetrahedral Skew Brace (order 48)
    whose non-abelian additive factor `S₃` is centerless (non-nilpotent), with non-zero triple
    star product `(x ⋆ y) ⋆ z ≠ 0`, non-involutive `Φ`, and satisfying Zamolodchikov's
    Tetrahedron Equation. -/
theorem ModelS3Poly_properties :
    SatisfiesTetrahedronEq (Phi (B := ModelS3Poly)) ∧
    Bijective (Phi (B := ModelS3Poly)) ∧
    NonDegenerate3 (Phi (B := ModelS3Poly)) ∧
    (∀ g : S3, (∀ h : S3, S3.mul g h = S3.mul h g) → g = S3.one) ∧
    (∃ x y z : ModelS3Poly, (x ⋆ y) ⋆ z ≠ bzero) ∧
    (∃ t : ModelS3Poly × ModelS3Poly × ModelS3Poly, Phi (Phi t) ≠ t) := by
  refine ⟨Phi_satisfies_TE, Phi_bijective, Phi_nondegenerate, S3.centerless, ?_, ?_⟩
  · -- (genS, 0) ⋆ (genS, 0) ⋆ (genS, 0) has c3 = true ≠ false!
    refine ⟨⟨S3.genS, PolyF2_4.rzero⟩, ⟨S3.genS, PolyF2_4.rzero⟩, ⟨S3.genS, PolyF2_4.rzero⟩, ?_⟩
    intro h; cases h
  · -- Non-involutive Φ: on (genR, 0), (genS, 0), (genS, 0)
    refine ⟨(⟨S3.genR, PolyF2_4.rzero⟩, ⟨S3.genS, PolyF2_4.rzero⟩, ⟨S3.genS, PolyF2_4.rzero⟩), ?_⟩
    intro h; cases h

end TetrahedralSkewBraces
