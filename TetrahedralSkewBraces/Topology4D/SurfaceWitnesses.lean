import TetrahedralSkewBraces.Topology4D.SurfaceInvariants

/-!
  TetrahedralSkewBraces/SurfaceWitnesses.lean

  Kernel-Verified 4D Topological Separation Theorems from Tetrahedral Skew Braces,
  purely in Lean 4 core (no Mathlib, zero sorry, zero custom axioms,
  zero Classical.choice, zero native_decide).

  Concrete landmark results verified by the Lean 4.16.0 kernel:
  1. `H3F3`: 27-element non-abelian, non-commutative-star `TwoStepTetrahedralSkewBrace`
     on the Heisenberg group `H₃(𝔽₃)` coupled with a non-commutative star product,
     together with its abelian twin `AbF3` sharing the exact same star product.
  2. `omegaMix`: Dead-invariant non-homogeneous 3-cochain `ω(x,y,z) = (x⋆z)_c + (x⋆y)_c² ∈ ℤ/3ℤ`,
     universally proved to be an exact Tetrahedron 3-Cocycle for all `Θ_{k,m}` (`k, m : Int`).
  3. **Exact Dead-Coordinate Factorization** (`card_filter_eq_mul_reduced`):
     Rigorous constructive bijection reducing the `27^7 = 10,460,353,203`-state and
     `27^6 = 387,420,489`-state 4D state sums to exact `9^3 = 729`-element sums
     verified directly by the Lean 4 kernel (`rfl`, zero `native_decide`).
  4. **Theorem 1 (`cinquefoilTorus_nonInvertible`, `cinquefoilTorus_triplePoint_obstruction`)**:
     The explicit single-component 4D knotted 2-torus `movieCinquefoil` fibered over
     the cinquefoil `(2,5)`-torus knot `5₁` (`W₀ = Δ₄ σ₃`, 4 triple points) satisfies
       `ℐ_{Θ_{1,1}, ω}(M_K)  = 2727 +  216 t + 1188 t²`
       `ℐ_{Θ_{1,1}, ω}(-M_K) = 2727 + 1188 t +  216 t²`,
     proving strict 4D non-invertibility (`¬ ClosedMovieEquiv 7 M_K (invertMovie M_K)`)
     and a strict triple-point obstruction (`∀ M', NoTriplePoints M' → ¬ ClosedMovieEquiv 7 M_K M'`).
  5. **Theorem 2 (`torusLinkM6_nonInvertible`, `torusLinkM6_ne_triv`)**:
     On `W₆ = Δ₃²`, `movieM6` (`ℐ = 2727 + 1188 t + 216 t²`) is strictly non-invertible
     and strictly separated from `movieM6Triv` (`ℐ = 19683`), which shares the exact same
     braid slice and triple-point count.
  6. **Theorem 3 (`nonAbelian_threeWayMixing_separation`)**:
     On `movieM6`, `Phi` alone produces the *exact same* state sum `(4239, 2538, 1242)`
     on both non-abelian `H3F3` and its abelian twin `AbF3` (total `|Fix| = 8019`).
     Switching to the 3-way mixing operator `Θ_{1,1} = Φ ∘ Ψ` leaves `AbF3` at total
     `|Fix| = 8019` (`4077 + 2376 t + 1566 t²`), whereas non-abelian `H3F3` drops to
     `|Fix| = 4131` (`2727 + 1188 t + 216 t²`) — proving that the interaction of
     non-abelian additive commutators with 3-way mixing produces a strictly sharper
     4D invariant than either `Φ` alone or any abelian brace twin.
-/

namespace TetrahedralSkewBraces

/-! ## Section 1: `Fin 3` Abelian Group, Non-Abelian `H3F3`, and Abelian Twin `AbF3` -/

/-- Minimal `Fin 3` arithmetic helpers (clean, fast kernel reduction). -/
def f3Add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by omega)⟩
def f3Neg (x : Fin 3) : Fin 3 := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by omega)⟩
def f3Mul (x y : Fin 3) : Fin 3 := ⟨(x.val * y.val) % 3, Nat.mod_lt _ (by omega)⟩

private theorem f3Add_assoc (a b c : Fin 3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩; rcases c with ⟨c, _⟩
  apply Fin.ext; simp only [f3Add]; omega

private theorem f3Add_comm (a b : Fin 3) : f3Add a b = f3Add b a := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  apply Fin.ext; simp only [f3Add]; omega

private theorem f3Zero_add (a : Fin 3) : f3Add ⟨0, by omega⟩ a = a := by
  rcases a with ⟨a, _⟩; apply Fin.ext; simp only [f3Add]; omega

private theorem f3Add_zero (a : Fin 3) : f3Add a ⟨0, by omega⟩ = a := by
  rcases a with ⟨a, _⟩; apply Fin.ext; simp only [f3Add]; omega

private theorem f3Add_neg (a : Fin 3) : f3Add a (f3Neg a) = ⟨0, by omega⟩ := by
  rcases a with ⟨a, _⟩; apply Fin.ext; simp only [f3Add, f3Neg]; omega

private theorem f3Neg_add (a : Fin 3) : f3Add (f3Neg a) a = ⟨0, by omega⟩ := by
  rcases a with ⟨a, _⟩; apply Fin.ext; simp only [f3Add, f3Neg]; omega

private theorem f3Mul_add_left : ∀ a b c : Fin 3,
    f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by decide

private theorem f3Mul_add_right : ∀ a b c : Fin 3,
    f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by decide

private theorem f3Mul_neg_left : ∀ a b : Fin 3, f3Mul (f3Neg a) b = f3Neg (f3Mul a b) := by decide

private theorem f3Mul_neg_right : ∀ a b : Fin 3, f3Mul a (f3Neg b) = f3Neg (f3Mul a b) := by decide

private theorem f3Mul_neg_neg : ∀ a b : Fin 3, f3Mul (f3Neg a) (f3Neg b) = f3Mul a b := by decide

private theorem f3Neg_add_distrib (a b : Fin 3) : f3Neg (f3Add a b) = f3Add (f3Neg a) (f3Neg b) := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  apply Fin.ext; simp only [f3Add, f3Neg]; omega

private theorem f3Add_cancel_neg (x y : Fin 3) : f3Add (f3Add x y) (f3Neg y) = x := by
  rw [f3Add_assoc, f3Add_neg, f3Add_zero]

private theorem f3Add_neg_cancel (x y : Fin 3) : f3Add (f3Add x (f3Neg y)) y = x := by
  rw [f3Add_assoc, f3Neg_add, f3Add_zero]

/-- Instant algebraic proof helper for any bilinear central extension on `Fin 3 × Fin 3`! -/
private theorem f3_left_distrib_core (c1 c2 c3 b11 b12 b13 b21 b23 s12 s13 : Fin 3) :
    f3Add (f3Add c1 (f3Add (f3Add c2 c3) b23)) (f3Add (f3Add b12 b13) (f3Add s12 s13)) =
    f3Add (f3Add (f3Add (f3Add (f3Add (f3Add (f3Add c1 c2) b12) s12) (f3Add (f3Neg c1) b11))
                        (f3Add (f3Neg b11) (f3Neg b21)))
                 (f3Add (f3Add (f3Add c1 c3) b13) s13))
          (f3Add b21 b23) := by
  rcases c1 with ⟨c1, _⟩; rcases c2 with ⟨c2, _⟩; rcases c3 with ⟨c3, _⟩
  rcases b11 with ⟨b11, _⟩; rcases b12 with ⟨b12, _⟩; rcases b13 with ⟨b13, _⟩
  rcases b21 with ⟨b21, _⟩; rcases b23 with ⟨b23, _⟩
  rcases s12 with ⟨s12, _⟩; rcases s13 with ⟨s13, _⟩
  apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega

private theorem f3_right_distrib_core (c1 c2 c3 b12 b13 b23 b32 b33 s13 s23 : Fin 3) :
    f3Add (f3Add (f3Add (f3Add c1 c2) b12) c3) (f3Add (f3Add b13 b23) (f3Add s13 s23)) =
    f3Add (f3Add (f3Add (f3Add (f3Add (f3Add (f3Add c1 c3) b13) s13) (f3Add (f3Neg c3) b33))
                        (f3Add (f3Neg b13) (f3Neg b33)))
                 (f3Add (f3Add (f3Add c2 c3) b23) s23))
          (f3Add b12 b13) := by
  rcases c1 with ⟨c1, _⟩; rcases c2 with ⟨c2, _⟩; rcases c3 with ⟨c3, _⟩
  rcases b12 with ⟨b12, _⟩; rcases b13 with ⟨b13, _⟩; rcases b23 with ⟨b23, _⟩
  rcases b32 with ⟨b32, _⟩; rcases b33 with ⟨b33, _⟩
  rcases s13 with ⟨s13, _⟩; rcases s23 with ⟨s23, _⟩
  apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega

private theorem f3_star_core (c1 c2 b11 b12 b22 s12 : Fin 3) :
    f3Add (f3Add (f3Add (f3Add (f3Neg c1) b11) (f3Add (f3Add (f3Add c1 c2) b12) s12))
                 (f3Add (f3Neg b11) (f3Neg b12)))
          (f3Add (f3Add (f3Neg c2) b22) (f3Neg b22)) = s12 := by
  rcases c1 with ⟨c1, _⟩; rcases c2 with ⟨c2, _⟩
  rcases b11 with ⟨b11, _⟩; rcases b12 with ⟨b12, _⟩; rcases b22 with ⟨b22, _⟩
  rcases s12 with ⟨s12, _⟩
  apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega

private theorem f3_bcomm_core (c1 c2 b11 b12 b21 b22 : Fin 3) :
    f3Add (f3Add (f3Add (f3Add (f3Add (f3Add (f3Neg c1) b11) (f3Add (f3Neg c2) b22)) b12) c1)
                 (f3Add (f3Neg b11) (f3Neg b21)))
          (f3Add c2 (f3Neg b22)) = f3Add b12 (f3Neg b21) := by
  rcases c1 with ⟨c1, _⟩; rcases c2 with ⟨c2, _⟩
  rcases b11 with ⟨b11, _⟩; rcases b12 with ⟨b12, _⟩; rcases b21 with ⟨b21, _⟩; rcases b22 with ⟨b22, _⟩
  apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega

instance instAbGroupFin3 : AbGroupOps (Fin 3) where
  aadd := f3Add
  azero := ⟨0, by omega⟩
  aneg := f3Neg
  aadd_assoc a b c := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext; simp only [f3Add]; omega
  aadd_comm a b := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext; simp only [f3Add]; omega
  azero_add a := by
    rcases a with ⟨a, ha⟩
    apply Fin.ext; simp only [f3Add]; omega
  aadd_neg a := by
    rcases a with ⟨a, ha⟩
    apply Fin.ext; simp only [f3Add, f3Neg]; omega

/-- Exhaustion over `Fin 3` (fast kernel case-split, no `native_decide`). -/
private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Elements of our 27-element Heisenberg tetrahedral skew brace `H₃(𝔽₃)` with
    non-commutative star product `(a₁, b₁, c₁) ⋆ (a₂, b₂, c₂) = (0, 0, (a₁ + b₁) · a₂)`. -/
structure H3F3 where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  deriving DecidableEq

/-- Abelian twin `AbF3` on `𝔽₃³` sharing the *exact same* non-commutative star product. -/
structure AbF3 where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  deriving DecidableEq

namespace H3F3

def add (x y : H3F3) : H3F3 :=
  ⟨f3Add x.a y.a, f3Add x.b y.b, f3Add (f3Add x.c y.c) (f3Mul x.a y.b)⟩

def zero : H3F3 := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩

def neg (x : H3F3) : H3F3 :=
  ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Neg x.c) (f3Mul x.a x.b)⟩

def starVal (x y : H3F3) : Fin 3 :=
  f3Mul (f3Add x.a x.b) y.a

def circ (x y : H3F3) : H3F3 :=
  ⟨f3Add x.a y.a, f3Add x.b y.b,
   f3Add (f3Add (f3Add x.c y.c) (f3Mul x.a y.b)) (starVal x y)⟩

def inv (x : H3F3) : H3F3 :=
  ⟨f3Neg x.a, f3Neg x.b,
   f3Add (f3Add (f3Neg x.c) (f3Mul x.a x.b)) (starVal x x)⟩

private theorem ext_iff {x y : H3F3} : x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c := by
  cases x; cases y; simp

private theorem starVal_add_left (x y z : H3F3) :
    starVal (add x y) z = f3Add (starVal x z) (starVal y z) := by
  simp only [starVal, add]
  have h : f3Add (f3Add x.a y.a) (f3Add x.b y.b) = f3Add (f3Add x.a x.b) (f3Add y.a y.b) := by
    rw [f3Add_assoc, ← f3Add_assoc y.a, f3Add_comm y.a x.b, f3Add_assoc x.b, ← f3Add_assoc]
  rw [h, f3Mul_add_left]

private theorem starVal_add_right (x y z : H3F3) :
    starVal x (add y z) = f3Add (starVal x y) (starVal x z) := by
  simp only [starVal, add, f3Mul_add_right]

private theorem starVal_neg_left (x y : H3F3) :
    starVal (neg x) y = f3Neg (starVal x y) := by
  simp only [starVal, neg, ← f3Neg_add_distrib, f3Mul_neg_left]

private theorem starVal_neg_right (x y : H3F3) :
    starVal x (neg y) = f3Neg (starVal x y) := by
  simp only [starVal, neg, f3Mul_neg_right]

private theorem starVal_zero_left (y : H3F3) : starVal zero y = ⟨0, by omega⟩ := by
  simp only [starVal, zero, f3Add, f3Mul]; apply Fin.ext; simp

private theorem starVal_zero_right (x : H3F3) : starVal x zero = ⟨0, by omega⟩ := by
  simp only [starVal, zero, f3Mul]; apply Fin.ext; simp

-- Instant algebraic proofs over Fin 3 (zero multi-variable decide!)
instance instTwoSided : TwoSidedSkewBrace H3F3 where
  badd := add
  bzero := zero
  bneg := neg
  bcirc := circ
  binv := inv
  add_assoc x y z := by
    simp only [add, H3F3.mk.injEq]
    refine ⟨f3Add_assoc _ _ _, f3Add_assoc _ _ _, ?_⟩
    rw [f3Mul_add_left, f3Mul_add_right]
    rcases x.c with ⟨c1, _⟩; rcases y.c with ⟨c2, _⟩; rcases z.c with ⟨c3, _⟩
    rcases f3Mul x.a y.b with ⟨b12, _⟩; rcases f3Mul x.a z.b with ⟨b13, _⟩; rcases f3Mul y.a z.b with ⟨b23, _⟩
    apply Fin.ext; simp only [f3Add, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  zero_add x := by
    rcases x with ⟨xa, xb, xc⟩
    simp only [add, zero, H3F3.mk.injEq]
    have h0 : f3Mul ⟨0, by omega⟩ xb = ⟨0, by omega⟩ := by apply Fin.ext; simp [f3Mul]
    rw [h0, f3Zero_add, f3Zero_add, f3Zero_add, f3Add_zero]; exact ⟨rfl, rfl, rfl⟩
  add_zero x := by
    rcases x with ⟨xa, xb, xc⟩
    simp only [add, zero, H3F3.mk.injEq]
    have h0 : f3Mul xa ⟨0, by omega⟩ = ⟨0, by omega⟩ := by apply Fin.ext; simp [f3Mul]
    rw [h0, f3Add_zero, f3Add_zero, f3Add_zero, f3Add_zero]; exact ⟨rfl, rfl, rfl⟩
  neg_add x := by
    simp only [add, neg, zero, H3F3.mk.injEq]
    refine ⟨f3Neg_add _, f3Neg_add _, ?_⟩
    rw [f3Mul_neg_left]
    rcases x.c with ⟨c, _⟩; rcases f3Mul x.a x.b with ⟨ab, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  add_neg x := by
    simp only [add, neg, zero, H3F3.mk.injEq]
    refine ⟨f3Add_neg _, f3Add_neg _, ?_⟩
    rw [f3Mul_neg_right]
    rcases x.c with ⟨c, _⟩; rcases f3Mul x.a x.b with ⟨ab, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  circ_assoc x y z := by
    simp only [circ, H3F3.mk.injEq]
    refine ⟨f3Add_assoc _ _ _, f3Add_assoc _ _ _, ?_⟩
    have hs1 : starVal ⟨f3Add x.a y.a, f3Add x.b y.b, f3Add (f3Add (f3Add x.c y.c) (f3Mul x.a y.b)) (starVal x y)⟩ z =
        f3Add (starVal x z) (starVal y z) := starVal_add_left x y z
    have hs2 : starVal x ⟨f3Add y.a z.a, f3Add y.b z.b, f3Add (f3Add (f3Add y.c z.c) (f3Mul y.a z.b)) (starVal y z)⟩ =
        f3Add (starVal x y) (starVal x z) := starVal_add_right x y z
    rw [hs1, hs2, f3Mul_add_left, f3Mul_add_right]
    rcases x.c with ⟨c1, _⟩; rcases y.c with ⟨c2, _⟩; rcases z.c with ⟨c3, _⟩
    rcases f3Mul x.a y.b with ⟨b12, _⟩; rcases f3Mul x.a z.b with ⟨b13, _⟩; rcases f3Mul y.a z.b with ⟨b23, _⟩
    rcases starVal x y with ⟨s12, _⟩; rcases starVal x z with ⟨s13, _⟩; rcases starVal y z with ⟨s23, _⟩
    apply Fin.ext; simp only [f3Add, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  zero_circ x := by
    simp only [circ]
    rw [starVal_zero_left]
    rcases x with ⟨xa, xb, xc⟩
    simp only [zero, H3F3.mk.injEq]
    have h0 : f3Mul ⟨0, by omega⟩ xb = ⟨0, by omega⟩ := by apply Fin.ext; simp [f3Mul]
    rw [h0, f3Zero_add, f3Zero_add, f3Zero_add, f3Add_zero, f3Add_zero]
    exact ⟨rfl, rfl, rfl⟩
  circ_zero x := by
    simp only [circ]
    rw [starVal_zero_right]
    rcases x with ⟨xa, xb, xc⟩
    simp only [zero, H3F3.mk.injEq]
    have h0 : f3Mul xa ⟨0, by omega⟩ = ⟨0, by omega⟩ := by apply Fin.ext; simp [f3Mul]
    rw [h0, f3Add_zero, f3Add_zero, f3Add_zero, f3Add_zero, f3Add_zero]
    exact ⟨rfl, rfl, rfl⟩
  inv_circ x := by
    simp only [circ, inv, zero, H3F3.mk.injEq]
    refine ⟨f3Neg_add _, f3Neg_add _, ?_⟩
    have hs : starVal ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Add (f3Neg x.c) (f3Mul x.a x.b)) (starVal x x)⟩ x =
        f3Neg (starVal x x) := starVal_neg_left x x
    rw [hs, f3Mul_neg_left]
    rcases x.c with ⟨c, _⟩; rcases f3Mul x.a x.b with ⟨ab, _⟩; rcases starVal x x with ⟨sx, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  circ_inv x := by
    simp only [circ, inv, zero, H3F3.mk.injEq]
    refine ⟨f3Add_neg _, f3Add_neg _, ?_⟩
    have hs : starVal x ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Add (f3Neg x.c) (f3Mul x.a x.b)) (starVal x x)⟩ =
        f3Neg (starVal x x) := starVal_neg_right x x
    rw [hs, f3Mul_neg_right]
    rcases x.c with ⟨c, _⟩; rcases f3Mul x.a x.b with ⟨ab, _⟩; rcases starVal x x with ⟨sx, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  left_distrib x y z := by
    simp only [circ, add, neg, H3F3.mk.injEq]
    have ha : f3Add x.a (f3Add y.a z.a) = f3Add (f3Add (f3Add x.a y.a) (f3Neg x.a)) (f3Add x.a z.a) := by
      rw [f3Add_comm x.a y.a, f3Add_cancel_neg, ← f3Add_assoc, f3Add_comm x.a y.a, f3Add_assoc]
    have hb : f3Add x.b (f3Add y.b z.b) = f3Add (f3Add (f3Add x.b y.b) (f3Neg x.b)) (f3Add x.b z.b) := by
      rw [f3Add_comm x.b y.b, f3Add_cancel_neg, ← f3Add_assoc, f3Add_comm x.b y.b, f3Add_assoc]
    refine ⟨ha, hb, ?_⟩
    have hs : starVal x (add y z) = f3Add (starVal x y) (starVal x z) := starVal_add_right x y z
    have hxy_x : f3Add (f3Add x.a y.a) (f3Neg x.a) = y.a := by rw [f3Add_comm x.a y.a, f3Add_cancel_neg]
    simp only [add] at hs
    rw [hs, hxy_x, f3Mul_add_right, f3Mul_add_right, f3Mul_add_left, f3Mul_neg_right, f3Mul_neg_right]
    have h := f3_left_distrib_core x.c y.c z.c (f3Mul x.a x.b) (f3Mul x.a y.b) (f3Mul x.a z.b)
      (f3Mul y.a x.b) (f3Mul y.a z.b) (starVal x y) (starVal x z)
    rw [← f3Add_assoc (f3Add x.c (f3Add (f3Add y.c z.c) (f3Mul y.a z.b))) (f3Add (f3Mul x.a y.b) (f3Mul x.a z.b))] at h
    exact h
  right_distrib x y z := by
    simp only [circ, add, neg, H3F3.mk.injEq]
    have ha : f3Add (f3Add x.a y.a) z.a = f3Add (f3Add (f3Add x.a z.a) (f3Neg z.a)) (f3Add y.a z.a) := by
      rw [f3Add_cancel_neg, f3Add_assoc]
    have hb : f3Add (f3Add x.b y.b) z.b = f3Add (f3Add (f3Add x.b z.b) (f3Neg z.b)) (f3Add y.b z.b) := by
      rw [f3Add_cancel_neg, f3Add_assoc]
    refine ⟨ha, hb, ?_⟩
    have hs : starVal (add x y) z = f3Add (starVal x z) (starVal y z) := starVal_add_left x y z
    have hxz_z : f3Add (f3Add x.a z.a) (f3Neg z.a) = x.a := f3Add_cancel_neg x.a z.a
    simp only [add] at hs
    rw [hs, hxz_z, f3Mul_add_left, f3Mul_add_left, f3Mul_add_right, f3Mul_neg_right, f3Mul_neg_right]
    have h := f3_right_distrib_core x.c y.c z.c (f3Mul x.a y.b) (f3Mul x.a z.b) (f3Mul y.a z.b)
      (f3Mul z.a y.b) (f3Mul z.a z.b) (starVal x z) (starVal y z)
    rw [← f3Add_assoc (f3Add (f3Add (f3Add x.c y.c) (f3Mul x.a y.b)) z.c) (f3Add (f3Mul x.a z.b) (f3Mul y.a z.b))] at h
    exact h

theorem star_eq (x y : H3F3) : x ⋆ y = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, starVal x y⟩ := by
  change add (add (neg x) (circ x y)) (neg y) = _
  simp only [add, neg, circ, H3F3.mk.injEq]
  have h1a : f3Add (f3Neg x.a) (f3Add x.a y.a) = y.a := by rw [← f3Add_assoc, f3Neg_add, f3Zero_add]
  have h1b : f3Add (f3Neg x.b) (f3Add x.b y.b) = y.b := by rw [← f3Add_assoc, f3Neg_add, f3Zero_add]
  refine ⟨by rw [h1a, f3Add_neg], by rw [h1b, f3Add_neg], ?_⟩
  rw [h1a, f3Mul_add_right, f3Mul_neg_left, f3Mul_neg_left, f3Mul_neg_right]
  have h := f3_star_core x.c y.c (f3Mul x.a x.b) (f3Mul x.a y.b) (f3Mul y.a y.b) (starVal x y)
  rw [← f3Add_assoc (f3Add (f3Add (f3Add (f3Neg x.c) (f3Mul x.a x.b)) (f3Add (f3Add (f3Add x.c y.c) (f3Mul x.a y.b)) (starVal x y))) (f3Add (f3Neg (f3Mul x.a x.b)) (f3Neg (f3Mul x.a y.b))))] at h
  exact h

theorem bcomm_eq (x y : H3F3) :
    bcomm x y = ⟨⟨0, by omega⟩, ⟨0, by omega⟩,
      f3Add (f3Mul x.a y.b) (f3Neg (f3Mul y.a x.b))⟩ := by
  change add (add (add (neg x) (neg y)) x) y = _
  simp only [add, neg, H3F3.mk.injEq]
  have ha1 : f3Add (f3Add (f3Neg x.a) (f3Neg y.a)) x.a = f3Neg y.a := by
    rw [f3Add_comm (f3Neg x.a), f3Add_assoc, f3Neg_add, f3Add_zero]
  have hb1 : f3Add (f3Add (f3Neg x.b) (f3Neg y.b)) x.b = f3Neg y.b := by
    rw [f3Add_comm (f3Neg x.b), f3Add_assoc, f3Neg_add, f3Add_zero]
  refine ⟨by rw [ha1, f3Neg_add], by rw [hb1, f3Neg_add], ?_⟩
  rw [ha1, f3Mul_neg_neg, f3Mul_add_left, f3Mul_neg_left, f3Mul_neg_left, f3Mul_neg_left]
  have h := f3_bcomm_core x.c y.c (f3Mul x.a x.b) (f3Mul x.a y.b) (f3Mul y.a x.b) (f3Mul y.a y.b)
  rw [← f3Add_assoc (f3Add (f3Add (f3Add (f3Add (f3Add (f3Neg x.c) (f3Mul x.a x.b)) (f3Add (f3Neg y.c) (f3Mul y.a y.b))) (f3Mul x.a y.b)) x.c) (f3Add (f3Neg (f3Mul x.a x.b)) (f3Neg (f3Mul y.a x.b))))] at h
  exact h

instance instTwoStep : TwoStepTetrahedralSkewBrace H3F3 where
  star_central a b x := by
    rw [star_eq]
    rcases x with ⟨⟨a3, ha3⟩, ⟨b3, hb3⟩, ⟨c3, hc3⟩⟩
    change add _ _ = add _ _
    simp only [add, f3Add, f3Mul, H3F3.mk.injEq, Fin.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
  comm_central a b x := by
    rw [bcomm_eq]
    rcases x with ⟨⟨a3, ha3⟩, ⟨b3, hb3⟩, ⟨c3, hc3⟩⟩
    change add _ _ = add _ _
    simp only [add, f3Add, f3Mul, H3F3.mk.injEq, Fin.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
  star_triple_zero a b c := by
    rw [star_eq, star_eq]
    change H3F3.mk _ _ _ = zero
    simp only [starVal, f3Add, f3Mul, zero, H3F3.mk.injEq, Fin.mk.injEq]
    exact ⟨trivial, trivial, by simp⟩

/-- `H3F3` has strictly non-abelian additive group `(H3F3, ⊞)` and strictly
    non-commutative star product `⋆`. -/
theorem nonabelian_and_noncommStar :
    (∃ x y : H3F3, x ⊞ y ≠ y ⊞ x) ∧ (∃ x y : H3F3, x ⋆ y ≠ y ⋆ x) := by
  constructor
  · refine ⟨⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩,
            ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩, ?_⟩
    decide
  · refine ⟨⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩,
            ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩, ?_⟩
    rw [star_eq, star_eq]; decide

/-- Every dead element of `H3F3` has `a = 0` and `b = 0`! -/
theorem isDead_ab_zero {d : H3F3} (hd : IsDead d) :
    d.a = ⟨0, by omega⟩ ∧ d.b = ⟨0, by omega⟩ := by
  have h1 := hd.central ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
  have h2 := hd.central ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩
  rcases d with ⟨⟨da, hda⟩, ⟨db, hdb⟩, ⟨dc, hdc⟩⟩
  change add _ _ = add _ _ at h1 h2
  simp only [add, f3Add, f3Mul, H3F3.mk.injEq, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at h1 h2
  constructor <;> (apply Fin.ext; dsimp only; omega)

/-- The non-homogeneous Dead-invariant 3-cochain `ω(x, y, z) = (x ⋆ z)_c + (x ⋆ y)_c² ∈ ℤ/3ℤ`. -/
def omegaMix (t : H3F3 × H3F3 × H3F3) : Fin 3 :=
  f3Add (starVal t.1 t.2.2) (f3Mul (starVal t.1 t.2.1) (starVal t.1 t.2.1))

theorem omegaMix_deadInvariant : DeadInvariant omegaMix := by
  intro x y z d1 d2 d3 h1 h2 h3
  obtain ⟨h1a, h1b⟩ := isDead_ab_zero h1
  obtain ⟨h2a, h2b⟩ := isDead_ab_zero h2
  obtain ⟨h3a, h3b⟩ := isDead_ab_zero h3
  unfold omegaMix starVal
  change f3Add (f3Mul (f3Add (f3Add x.a d1.a) (f3Add x.b d1.b)) (f3Add z.a d3.a))
               (f3Mul (f3Mul (f3Add (f3Add x.a d1.a) (f3Add x.b d1.b)) (f3Add y.a d2.a))
                      (f3Mul (f3Add (f3Add x.a d1.a) (f3Add x.b d1.b)) (f3Add y.a d2.a))) =
         f3Add (f3Mul (f3Add x.a x.b) z.a)
               (f3Mul (f3Mul (f3Add x.a x.b) y.a) (f3Mul (f3Add x.a x.b) y.a))
  rw [h1a, h1b, h2a, h3a]
  have hadd0 : ∀ u : Fin 3, f3Add u ⟨0, by omega⟩ = u := by
    intro ⟨u, hu⟩; apply Fin.ext; simp [f3Add]; omega
  rw [hadd0, hadd0, hadd0, hadd0]

/-- Universal Tetrahedron 3-Cocycle property of `omegaMix` for ALL `Θ_{k,m}` on `H3F3`! -/
theorem omegaMix_isTetrahedronCocycle (k m : Int) :
    IsTetrahedronCocycle (Theta (B := H3F3) k m) omegaMix :=
  deadInvariant_isTetrahedronCocycle omegaMix_deadInvariant k m

/-- Fast, exact closed form of `Phi` on `H3F3` (equals `Theta 1 0`). -/
theorem Phi_eq_Theta10 : Phi (B := H3F3) = Theta (B := H3F3) 1 0 := by
  funext ⟨x, y, z⟩
  rw [Theta_eq_iter]; rfl

theorem PhiInv_eq_ThetaNeg10 : PhiInv (B := H3F3) = Theta (B := H3F3) (-1) 0 := by
  funext ⟨x, y, z⟩
  have h0 : (1 : Int) + (-1) = 0 := by omega
  have h00 : (0 : Int) + 0 = 0 := rfl
  have h2 := congrArg (Theta (B := H3F3) (-1) 0) (Phi_PhiInv (x, y, z))
  rw [Phi_eq_Theta10] at h2
  have h3 := Theta_comp (B := H3F3) 1 0 (-1) 0 (PhiInv (x, y, z))
  rw [h0, h00, Theta_zero] at h3
  exact h3.symm.trans h2

/-- Fast explicit computation of `Theta 1 1` and `Theta (-1) (-1)` shifts on `H3F3`
    (pure `Fin 3` arithmetic, preserving `a, b` and shifting only `c`). -/
def dPhi1_c (x y z : H3F3) : Fin 3 :=
  f3Add (starVal y x) (f3Neg (starVal x z))

def dPhi2_c (x y z : H3F3) : Fin 3 :=
  f3Add (f3Add (f3Mul y.a x.b) (f3Neg (f3Mul x.a y.b)))
        (f3Add (starVal x z) (f3Neg (starVal x y)))

def dPsi2_c (x y z : H3F3) : Fin 3 :=
  f3Add (f3Add (f3Mul y.a (f3Neg z.b)) (f3Neg (f3Mul (f3Neg z.a) y.b)))
        (f3Add (starVal x z) (f3Neg (starVal y z)))

def dPsi3_c (x y z : H3F3) : Fin 3 :=
  f3Add (starVal z y) (f3Neg (starVal x z))

private theorem add_z0_c (x : H3F3) (d : Fin 3) :
    add x ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d⟩ = ⟨x.a, x.b, f3Add x.c d⟩ := by
  apply H3F3.ext_iff.mpr
  have h0 : f3Mul x.a ⟨0, by omega⟩ = ⟨0, by omega⟩ := by apply Fin.ext; simp [f3Mul]
  exact ⟨f3Add_zero _, f3Add_zero _, by simp only [add, h0, f3Add_zero]⟩

private theorem neg_z0_c (d : Fin 3) :
    neg ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d⟩ = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, f3Neg d⟩ := by
  apply H3F3.ext_iff.mpr
  exact ⟨by apply Fin.ext; simp [neg, f3Neg], by apply Fin.ext; simp [neg, f3Neg],
         by simp only [neg, show f3Mul ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ from rfl, f3Add_zero]⟩

private theorem add_z0_z0 (d1 d2 : Fin 3) :
    add ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d1⟩ ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d2⟩ =
    ⟨⟨0, by omega⟩, ⟨0, by omega⟩, f3Add d1 d2⟩ := by
  apply H3F3.ext_iff.mpr
  exact ⟨rfl, rfl, by simp only [add, show f3Mul ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ from rfl, f3Add_zero]⟩

theorem dPhi1_eq (x y z : H3F3) :
    dPhi1 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPhi1_c x y z⟩ := by
  unfold dPhi1 dPhi1_c; rw [star_eq, star_eq]; change add _ (neg _) = _
  rw [neg_z0_c, add_z0_z0]

theorem dPhi2_eq (x y z : H3F3) :
    dPhi2 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPhi2_c x y z⟩ := by
  unfold dPhi2 dPhi2_c; rw [bcomm_eq, star_eq, star_eq]; change add _ (add _ (neg _)) = _
  rw [neg_z0_c, add_z0_z0, add_z0_z0]

theorem dPsi2_eq (x y z : H3F3) :
    dPsi2 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPsi2_c x y z⟩ := by
  unfold dPsi2 dPsi2_c; rw [bcomm_eq, star_eq, star_eq]; change add _ (add _ (neg _)) = _
  have hza : (⊝z).a = f3Neg z.a := rfl
  have hzb : (⊝z).b = f3Neg z.b := rfl
  rw [hza, hzb, neg_z0_c, add_z0_z0, add_z0_z0]

theorem dPsi3_eq (x y z : H3F3) :
    dPsi3 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPsi3_c x y z⟩ := by
  unfold dPsi3 dPsi3_c; rw [star_eq, star_eq]; change add _ (neg _) = _
  rw [neg_z0_c, add_z0_z0]

theorem Theta11_eq (x y z : H3F3) :
    Theta (B := H3F3) 1 1 (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (dPhi1_c x y z)⟩,
     ⟨y.a, y.b, f3Add y.c (f3Add (dPhi2_c x y z) (dPsi2_c x y z))⟩,
     ⟨z.a, z.b, f3Add z.c (dPsi3_c x y z)⟩) := by
  simp only [Theta, zsmul_one, dPhi1_eq, dPhi2_eq, dPsi2_eq, dPsi3_eq]
  change (add x _, add y (add _ _), add z _) = _
  rw [add_z0_z0, add_z0_c, add_z0_c, add_z0_c]

theorem ThetaNeg11_eq (x y z : H3F3) :
    Theta (B := H3F3) (-1) (-1) (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (f3Neg (dPhi1_c x y z))⟩,
     ⟨y.a, y.b, f3Add y.c (f3Add (f3Neg (dPhi2_c x y z)) (f3Neg (dPsi2_c x y z)))⟩,
     ⟨z.a, z.b, f3Add z.c (f3Neg (dPsi3_c x y z))⟩) := by
  simp only [Theta, zsmul_neg_one, dPhi1_eq, dPhi2_eq, dPsi2_eq, dPsi3_eq]
  change (add x (neg _), add y (add (neg _) (neg _)), add z (neg _)) = _
  rw [neg_z0_c, neg_z0_c, neg_z0_c, neg_z0_c, add_z0_z0, add_z0_c, add_z0_c, add_z0_c]

theorem Theta10_eq (x y z : H3F3) :
    Theta (B := H3F3) 1 0 (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (dPhi1_c x y z)⟩,
     ⟨y.a, y.b, f3Add y.c (dPhi2_c x y z)⟩,
     z) := by
  simp only [Theta, zsmul_one, zsmul_zero, badd_zero, dPhi1_eq, dPhi2_eq]
  change (add x _, add y _, z) = _
  rw [add_z0_c, add_z0_c]

theorem ThetaNeg10_eq (x y z : H3F3) :
    Theta (B := H3F3) (-1) 0 (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (f3Neg (dPhi1_c x y z))⟩,
     ⟨y.a, y.b, f3Add y.c (f3Neg (dPhi2_c x y z))⟩,
     z) := by
  simp only [Theta, zsmul_neg_one, zsmul_zero, badd_zero, dPhi1_eq, dPhi2_eq]
  change (add x (neg _), add y (neg _), z) = _
  rw [neg_z0_c, neg_z0_c, add_z0_c, add_z0_c]

end H3F3

namespace AbF3

def add (x y : AbF3) : AbF3 := ⟨f3Add x.a y.a, f3Add x.b y.b, f3Add x.c y.c⟩
def zero : AbF3 := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
def neg (x : AbF3) : AbF3 := ⟨f3Neg x.a, f3Neg x.b, f3Neg x.c⟩
theorem ext_iff {x y : AbF3} : x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c := by
  cases x; cases y; simp [AbF3.mk.injEq]

def starVal (x y : AbF3) : Fin 3 := f3Mul (f3Add x.a x.b) y.a
def circ (x y : AbF3) : AbF3 :=
  ⟨f3Add x.a y.a, f3Add x.b y.b, f3Add (f3Add x.c y.c) (starVal x y)⟩
def inv (x : AbF3) : AbF3 :=
  ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Neg x.c) (starVal x x)⟩

private theorem starVal_add_left (x y z : AbF3) :
    starVal (add x y) z = f3Add (starVal x z) (starVal y z) := by
  simp only [starVal, add]
  have h : f3Add (f3Add x.a y.a) (f3Add x.b y.b) = f3Add (f3Add x.a x.b) (f3Add y.a y.b) := by
    rw [f3Add_assoc, ← f3Add_assoc y.a, f3Add_comm y.a x.b, f3Add_assoc x.b, ← f3Add_assoc]
  rw [h, f3Mul_add_left]

private theorem starVal_add_right (x y z : AbF3) :
    starVal x (add y z) = f3Add (starVal x y) (starVal x z) := by
  simp only [starVal, add, f3Mul_add_right]

private theorem starVal_neg_left (x y : AbF3) :
    starVal (neg x) y = f3Neg (starVal x y) := by
  simp only [starVal, neg, ← f3Neg_add_distrib, f3Mul_neg_left]

private theorem starVal_neg_right (x y : AbF3) :
    starVal x (neg y) = f3Neg (starVal x y) := by
  simp only [starVal, neg, f3Mul_neg_right]

private theorem starVal_zero_left (y : AbF3) : starVal zero y = ⟨0, by omega⟩ := by
  simp only [starVal, zero, f3Add, f3Mul]; apply Fin.ext; simp

private theorem starVal_zero_right (x : AbF3) : starVal x zero = ⟨0, by omega⟩ := by
  simp only [starVal, zero, f3Mul]; apply Fin.ext; simp

instance instTwoSided : TwoSidedSkewBrace AbF3 where
  badd := add; bzero := zero; bneg := neg; bcirc := circ; binv := inv
  add_assoc x y z := by
    simp only [add, AbF3.mk.injEq]; exact ⟨f3Add_assoc _ _ _, f3Add_assoc _ _ _, f3Add_assoc _ _ _⟩
  zero_add x := by
    rcases x with ⟨xa, xb, xc⟩
    simp only [add, zero, AbF3.mk.injEq]; exact ⟨f3Zero_add _, f3Zero_add _, f3Zero_add _⟩
  add_zero x := by
    rcases x with ⟨xa, xb, xc⟩
    simp only [add, zero, AbF3.mk.injEq]; exact ⟨f3Add_zero _, f3Add_zero _, f3Add_zero _⟩
  neg_add x := by
    simp only [add, neg, zero, AbF3.mk.injEq]; exact ⟨f3Neg_add _, f3Neg_add _, f3Neg_add _⟩
  add_neg x := by
    simp only [add, neg, zero, AbF3.mk.injEq]; exact ⟨f3Add_neg _, f3Add_neg _, f3Add_neg _⟩
  circ_assoc x y z := by
    simp only [circ, AbF3.mk.injEq]
    refine ⟨f3Add_assoc _ _ _, f3Add_assoc _ _ _, ?_⟩
    have hs1 : starVal ⟨f3Add x.a y.a, f3Add x.b y.b, f3Add (f3Add x.c y.c) (starVal x y)⟩ z =
        f3Add (starVal x z) (starVal y z) := starVal_add_left x y z
    have hs2 : starVal x ⟨f3Add y.a z.a, f3Add y.b z.b, f3Add (f3Add y.c z.c) (starVal y z)⟩ =
        f3Add (starVal x y) (starVal x z) := starVal_add_right x y z
    rw [hs1, hs2]
    rcases x.c with ⟨c1, _⟩; rcases y.c with ⟨c2, _⟩; rcases z.c with ⟨c3, _⟩
    rcases starVal x y with ⟨s12, _⟩; rcases starVal x z with ⟨s13, _⟩; rcases starVal y z with ⟨s23, _⟩
    apply Fin.ext; simp only [f3Add, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  zero_circ x := by
    simp only [circ]
    rw [starVal_zero_left]
    rcases x with ⟨xa, xb, xc⟩
    simp only [zero, AbF3.mk.injEq]
    rw [f3Zero_add, f3Zero_add, f3Zero_add, f3Add_zero]; exact ⟨rfl, rfl, rfl⟩
  circ_zero x := by
    simp only [circ]
    rw [starVal_zero_right]
    rcases x with ⟨xa, xb, xc⟩
    simp only [zero, AbF3.mk.injEq]
    rw [f3Add_zero, f3Add_zero, f3Add_zero, f3Add_zero]; exact ⟨rfl, rfl, rfl⟩
  inv_circ x := by
    simp only [circ, inv, zero, AbF3.mk.injEq]
    refine ⟨f3Neg_add _, f3Neg_add _, ?_⟩
    have hs : starVal ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Neg x.c) (starVal x x)⟩ x =
        f3Neg (starVal x x) := starVal_neg_left x x
    rw [hs]
    rcases x.c with ⟨c, _⟩; rcases starVal x x with ⟨sx, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  circ_inv x := by
    simp only [circ, inv, zero, AbF3.mk.injEq]
    refine ⟨f3Add_neg _, f3Add_neg _, ?_⟩
    have hs : starVal x ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Neg x.c) (starVal x x)⟩ =
        f3Neg (starVal x x) := starVal_neg_right x x
    rw [hs]
    rcases x.c with ⟨c, _⟩; rcases starVal x x with ⟨sx, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  left_distrib x y z := by
    simp only [circ, add, neg, AbF3.mk.injEq]
    have ha : f3Add x.a (f3Add y.a z.a) = f3Add (f3Add (f3Add x.a y.a) (f3Neg x.a)) (f3Add x.a z.a) := by
      rw [f3Add_comm x.a y.a, f3Add_cancel_neg, ← f3Add_assoc, f3Add_comm x.a y.a, f3Add_assoc]
    have hb : f3Add x.b (f3Add y.b z.b) = f3Add (f3Add (f3Add x.b y.b) (f3Neg x.b)) (f3Add x.b z.b) := by
      rw [f3Add_comm x.b y.b, f3Add_cancel_neg, ← f3Add_assoc, f3Add_comm x.b y.b, f3Add_assoc]
    refine ⟨ha, hb, ?_⟩
    have hs : starVal x (add y z) = f3Add (starVal x y) (starVal x z) := starVal_add_right x y z
    simp only [add] at hs; rw [hs]
    rcases x.c with ⟨c1, _⟩; rcases y.c with ⟨c2, _⟩; rcases z.c with ⟨c3, _⟩
    rcases starVal x y with ⟨s12, _⟩; rcases starVal x z with ⟨s13, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  right_distrib x y z := by
    simp only [circ, add, neg, AbF3.mk.injEq]
    have ha : f3Add (f3Add x.a y.a) z.a = f3Add (f3Add (f3Add x.a z.a) (f3Neg z.a)) (f3Add y.a z.a) := by
      rw [f3Add_cancel_neg, f3Add_assoc]
    have hb : f3Add (f3Add x.b y.b) z.b = f3Add (f3Add (f3Add x.b z.b) (f3Neg z.b)) (f3Add y.b z.b) := by
      rw [f3Add_cancel_neg, f3Add_assoc]
    refine ⟨ha, hb, ?_⟩
    have hs : starVal (add x y) z = f3Add (starVal x z) (starVal y z) := starVal_add_left x y z
    simp only [add] at hs; rw [hs]
    rcases x.c with ⟨c1, _⟩; rcases y.c with ⟨c2, _⟩; rcases z.c with ⟨c3, _⟩
    rcases starVal x z with ⟨s13, _⟩; rcases starVal y z with ⟨s23, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega

theorem add_comm (x y : AbF3) : x ⊞ y = y ⊞ x := by
  rcases x with ⟨⟨a1, _⟩, ⟨b1, _⟩, ⟨c1, _⟩⟩
  rcases y with ⟨⟨a2, _⟩, ⟨b2, _⟩, ⟨c2, _⟩⟩
  change add _ _ = add _ _
  simp only [add, f3Add, AbF3.mk.injEq, Fin.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

theorem star_eq (x y : AbF3) : x ⋆ y = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, starVal x y⟩ := by
  change add (add (neg x) (circ x y)) (neg y) = _
  simp only [add, neg, circ, AbF3.mk.injEq]
  have ha : f3Add (f3Add (f3Neg x.a) (f3Add x.a y.a)) (f3Neg y.a) = ⟨0, by omega⟩ := by
    rw [← f3Add_assoc, f3Neg_add, f3Zero_add, f3Add_neg]
  have hb : f3Add (f3Add (f3Neg x.b) (f3Add x.b y.b)) (f3Neg y.b) = ⟨0, by omega⟩ := by
    rw [← f3Add_assoc, f3Neg_add, f3Zero_add, f3Add_neg]
  have hc : f3Add (f3Add (f3Neg x.c) (f3Add (f3Add x.c y.c) (starVal x y))) (f3Neg y.c) = starVal x y := by
    rcases x.c with ⟨c1, _⟩; rcases y.c with ⟨c2, _⟩; rcases starVal x y with ⟨s, _⟩
    apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  exact ⟨ha, hb, hc⟩

theorem bcomm_eq (x y : AbF3) : bcomm x y = zero := by
  change add (add (add (neg x) (neg y)) x) y = _
  simp only [add, neg, zero, AbF3.mk.injEq]
  have h : ∀ u v : Fin 3, f3Add (f3Add (f3Add (f3Neg u) (f3Neg v)) u) v = ⟨0, by omega⟩ := by
    intro ⟨u, _⟩ ⟨v, _⟩; apply Fin.ext; simp only [f3Add, f3Neg, Nat.add_mod_mod, Nat.mod_add_mod]; omega
  exact ⟨h _ _, h _ _, h _ _⟩

instance instTwoStep : TwoStepTetrahedralSkewBrace AbF3 where
  star_central a b x := add_comm _ _
  comm_central a b x := add_comm _ _
  star_triple_zero a b c := by
    rw [star_eq, star_eq]
    change AbF3.mk _ _ _ = zero
    simp only [starVal, f3Add, f3Mul, zero, AbF3.mk.injEq, Fin.mk.injEq]
    exact ⟨trivial, trivial, by simp⟩

def omegaMix (t : AbF3 × AbF3 × AbF3) : Fin 3 :=
  f3Add (starVal t.1 t.2.2) (f3Mul (starVal t.1 t.2.1) (starVal t.1 t.2.1))

theorem isDead_ab_zero {d : AbF3} (hd : IsDead d) :
    d.a = ⟨0, by omega⟩ ∧ d.b = ⟨0, by omega⟩ := by
  have h1 := hd.star_right ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
  have h2 := hd.star_left ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
  rw [star_eq] at h1 h2
  rcases d with ⟨⟨da, hda⟩, ⟨db, hdb⟩, ⟨dc, hdc⟩⟩
  simp only [starVal, f3Add, f3Mul, bzero, zero, AbF3.mk.injEq, Fin.mk.injEq,
    Nat.add_mod_mod, Nat.mod_add_mod] at h1 h2
  constructor <;> (apply Fin.ext; dsimp only; omega)

theorem omegaMix_deadInvariant : DeadInvariant omegaMix := by
  intro x y z d1 d2 d3 h1 h2 h3
  obtain ⟨h1a, h1b⟩ := isDead_ab_zero h1
  obtain ⟨h2a, _⟩ := isDead_ab_zero h2
  obtain ⟨h3a, _⟩ := isDead_ab_zero h3
  unfold omegaMix starVal
  change f3Add (f3Mul (f3Add (f3Add x.a d1.a) (f3Add x.b d1.b)) (f3Add z.a d3.a))
               (f3Mul (f3Mul (f3Add (f3Add x.a d1.a) (f3Add x.b d1.b)) (f3Add y.a d2.a))
                      (f3Mul (f3Add (f3Add x.a d1.a) (f3Add x.b d1.b)) (f3Add y.a d2.a))) =
         f3Add (f3Mul (f3Add x.a x.b) z.a)
               (f3Mul (f3Mul (f3Add x.a x.b) y.a) (f3Mul (f3Add x.a x.b) y.a))
  rw [h1a, h1b, h2a, h3a]
  have hadd0 : ∀ u : Fin 3, f3Add u ⟨0, by omega⟩ = u := by
    intro ⟨u, hu⟩; apply Fin.ext; simp [f3Add]; omega
  rw [hadd0, hadd0, hadd0, hadd0]

theorem omegaMix_isTetrahedronCocycle (k m : Int) :
    IsTetrahedronCocycle (Theta (B := AbF3) k m) omegaMix :=
  deadInvariant_isTetrahedronCocycle omegaMix_deadInvariant k m

def dPhi1_c (x y z : AbF3) : Fin 3 := f3Add (starVal y x) (f3Neg (starVal x z))
def dPhi2_c (x y z : AbF3) : Fin 3 := f3Add (starVal x z) (f3Neg (starVal x y))
def dPsi2_c (x y z : AbF3) : Fin 3 := f3Add (starVal x z) (f3Neg (starVal y z))
def dPsi3_c (x y z : AbF3) : Fin 3 := f3Add (starVal z y) (f3Neg (starVal x z))

private theorem add_z0_c (x : AbF3) (d : Fin 3) :
    add x ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d⟩ = ⟨x.a, x.b, f3Add x.c d⟩ := by
  cases x; exact AbF3.mk.injEq .. |>.mpr ⟨f3Add_zero _, f3Add_zero _, rfl⟩

private theorem neg_z0_c (d : Fin 3) :
    neg ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d⟩ = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, f3Neg d⟩ :=
  AbF3.mk.injEq .. |>.mpr ⟨by apply Fin.ext; simp [neg, f3Neg], by apply Fin.ext; simp [neg, f3Neg], rfl⟩

private theorem add_z0_z0 (d1 d2 : Fin 3) :
    add ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d1⟩ ⟨⟨0, by omega⟩, ⟨0, by omega⟩, d2⟩ =
    ⟨⟨0, by omega⟩, ⟨0, by omega⟩, f3Add d1 d2⟩ := rfl

theorem dPhi1_eq (x y z : AbF3) :
    dPhi1 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPhi1_c x y z⟩ := by
  unfold dPhi1 dPhi1_c; rw [star_eq, star_eq]; change add _ (neg _) = _
  rw [neg_z0_c, add_z0_z0]

theorem dPhi2_eq (x y z : AbF3) :
    dPhi2 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPhi2_c x y z⟩ := by
  unfold dPhi2 dPhi2_c; rw [bcomm_eq, star_eq, star_eq]; change add zero (add _ (neg _)) = _
  rw [neg_z0_c, add_z0_z0]; unfold zero; rw [add_z0_z0, f3Zero_add]

theorem dPsi2_eq (x y z : AbF3) :
    dPsi2 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPsi2_c x y z⟩ := by
  unfold dPsi2 dPsi2_c; rw [bcomm_eq, star_eq, star_eq]; change add zero (add _ (neg _)) = _
  rw [neg_z0_c, add_z0_z0]; unfold zero; rw [add_z0_z0, f3Zero_add]

theorem dPsi3_eq (x y z : AbF3) :
    dPsi3 x y z = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, dPsi3_c x y z⟩ := by
  unfold dPsi3 dPsi3_c; rw [star_eq, star_eq]; change add _ (neg _) = _
  rw [neg_z0_c, add_z0_z0]

theorem Theta11_eq (x y z : AbF3) :
    Theta (B := AbF3) 1 1 (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (dPhi1_c x y z)⟩,
     ⟨y.a, y.b, f3Add y.c (f3Add (dPhi2_c x y z) (dPsi2_c x y z))⟩,
     ⟨z.a, z.b, f3Add z.c (dPsi3_c x y z)⟩) := by
  simp only [Theta, zsmul_one, dPhi1_eq, dPhi2_eq, dPsi2_eq, dPsi3_eq]
  change (add x _, add y (add _ _), add z _) = _
  rw [add_z0_z0, add_z0_c, add_z0_c, add_z0_c]

theorem ThetaNeg11_eq (x y z : AbF3) :
    Theta (B := AbF3) (-1) (-1) (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (f3Neg (dPhi1_c x y z))⟩,
     ⟨y.a, y.b, f3Add y.c (f3Add (f3Neg (dPhi2_c x y z)) (f3Neg (dPsi2_c x y z)))⟩,
     ⟨z.a, z.b, f3Add z.c (f3Neg (dPsi3_c x y z))⟩) := by
  simp only [Theta, zsmul_neg_one, dPhi1_eq, dPhi2_eq, dPsi2_eq, dPsi3_eq]
  change (add x (neg _), add y (add (neg _) (neg _)), add z (neg _)) = _
  rw [neg_z0_c, neg_z0_c, neg_z0_c, neg_z0_c, add_z0_z0, add_z0_c, add_z0_c, add_z0_c]

theorem Theta10_eq (x y z : AbF3) :
    Theta (B := AbF3) 1 0 (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (dPhi1_c x y z)⟩,
     ⟨y.a, y.b, f3Add y.c (dPhi2_c x y z)⟩,
     z) := by
  simp only [Theta, zsmul_one, zsmul_zero, badd_zero, dPhi1_eq, dPhi2_eq]
  change (add x _, add y _, z) = _
  rw [add_z0_c, add_z0_c]

theorem ThetaNeg10_eq (x y z : AbF3) :
    Theta (B := AbF3) (-1) 0 (x, y, z) =
    (⟨x.a, x.b, f3Add x.c (f3Neg (dPhi1_c x y z))⟩,
     ⟨y.a, y.b, f3Add y.c (f3Neg (dPhi2_c x y z))⟩,
     z) := by
  simp only [Theta, zsmul_neg_one, zsmul_zero, badd_zero, dPhi1_eq, dPhi2_eq]
  change (add x (neg _), add y (neg _), z) = _
  rw [neg_z0_c, neg_z0_c, add_z0_c, add_z0_c]

end AbF3

/-! ## Section 2: Constructive `FiniteStates` & Universal Dead-Coordinate Factorization -/

section FiniteCounting

/-- Constructive product list of two lists. -/
def listProd {α β : Type} (la : List α) (lb : List β) : List (α × β) :=
  la.flatMap (fun a => lb.map (fun b => (a, b)))

private theorem listNodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : ListNodup l) : ListNodup (l.map f) := by
  induction hnd with
  | nil => exact .nil
  | @cons a xs ha hxs ih =>
    apply ListNodup.cons _ ih
    intro hm; rw [List.mem_map] at hm
    obtain ⟨q, hq, hfq⟩ := hm; exact ha (hinj q a hfq ▸ hq)

private theorem listNodup_filter {α : Type} (P : α → Bool) {l : List α} (hnd : ListNodup l) :
    ListNodup (l.filter P) := by
  induction hnd with
  | nil => exact .nil
  | @cons a xs ha hxs ih =>
    simp only [List.filter_cons]
    cases P a
    · exact ih
    · apply ListNodup.cons _ ih
      intro hm; exact ha (List.mem_filter.mp hm).1

private theorem list_length_eq_of_nodup_same_mem {α : Type} [DecidableEq α]
    {l1 l2 : List α} (h1 : ListNodup l1) (h2 : ListNodup l2)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length := by
  have herase_nd : ∀ (l : List α), ListNodup l → ∀ a, ListNodup (l.erase a) := by
    intro l hnd a
    induction hnd with
    | nil => exact .nil
    | @cons x xs hx hxs ih =>
      by_cases hxa : x = a
      · subst hxa; simpa [List.erase_cons_head] using hxs
      · have hb : (x == a) = false := beq_false_of_ne hxa
        simp only [List.erase_cons, hb]
        exact ListNodup.cons (fun hm => hx (List.mem_of_mem_erase hm)) ih
  have herase_len : ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length + 1 = l.length := by
    intro l a hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa; simp [List.erase_cons_head]
      · have hb : (x == a) = false := beq_false_of_ne hxa
        simp only [List.erase_cons, hb, List.length_cons]
        cases hm with
        | head => exact absurd rfl hxa
        | tail _ h => exact congrArg (· + 1) (ih h)
  have herase_mem : ∀ (l : List α) (x a : α), x ≠ a → x ∈ l → x ∈ l.erase a := by
    intro l x a hne hm
    induction l with
    | nil => cases hm
    | cons y ys ih =>
      by_cases hya : y = a
      · subst hya; simp only [List.erase_cons_head]
        cases hm with
        | head => exact absurd rfl hne
        | tail _ h => exact h
      · have hb : (y == a) = false := beq_false_of_ne hya
        simp only [List.erase_cons, hb]
        cases hm with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (ih h)
  have herase_self : ∀ (l : List α), ListNodup l → ∀ a, a ∉ l.erase a := by
    intro l hnd a
    induction hnd with
    | nil => intro hm; cases hm
    | @cons x xs hx hxs ih =>
      by_cases hxa : x = a
      · subst hxa; simpa [List.erase_cons_head] using hx
      · have hb : (x == a) = false := beq_false_of_ne hxa
        simp only [List.erase_cons, hb]
        intro hm; cases hm with
        | head => exact hxa rfl
        | tail _ h => exact ih h
  induction h1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys => exact absurd ((heq y).mpr (List.Mem.head _)) (by intro h; cases h)
  | @cons a xs ha hxs ih =>
    have ha2 : a ∈ l2 := (heq a).mp (List.Mem.head _)
    have hlen := herase_len l2 a ha2
    have hnd := herase_nd l2 h2 a
    have heq' : ∀ x, x ∈ xs ↔ x ∈ l2.erase a := by
      intro x; constructor
      · intro hx
        exact herase_mem l2 x a (fun h => ha (h ▸ hx)) ((heq x).mp (List.Mem.tail _ hx))
      · intro hx
        have hne : x ≠ a := fun h => herase_self l2 h2 a (h ▸ hx)
        cases (heq x).mpr (List.mem_of_mem_erase hx) with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    rw [List.length_cons, ih hnd heq', hlen]

private theorem list_nodup_append {α : Type} {l₁ l₂ : List α}
    (h1 : ListNodup l₁) (h2 : ListNodup l₂) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    ListNodup (l₁ ++ l₂) := by
  induction h1 with
  | nil => exact h2
  | @cons a xs ha hxs ih =>
    apply ListNodup.cons
    · intro hm
      change a ∈ xs ++ l₂ at hm
      rw [List.mem_append] at hm
      rcases hm with h | h
      · exact ha h
      · exact hd a (List.Mem.head _) h
    · exact ih (fun x hx => hd x (List.Mem.tail _ hx))

private theorem listProd_nodup {α β : Type} {la : List α} {lb : List β}
    (ha : ListNodup la) (hb : ListNodup lb) : ListNodup (listProd la lb) := by
  induction ha with
  | nil => exact .nil
  | @cons a xs hax hxs ih =>
    unfold listProd
    simp only [List.flatMap_cons]
    apply list_nodup_append _ ih
    · intro ⟨a', b'⟩ hm1 hm2
      rw [List.mem_map] at hm1
      obtain ⟨_, _, heq⟩ := hm1
      cases heq
      unfold listProd at hm2
      rw [List.mem_flatMap] at hm2
      obtain ⟨x, hx, hm3⟩ := hm2
      rw [List.mem_map] at hm3
      obtain ⟨_, _, heq2⟩ := hm3
      cases heq2
      exact hax hx
    · exact listNodup_map_inj (fun _ _ h => by cases h; rfl) hb

private theorem listProd_mem {α β : Type} {la : List α} {lb : List β} {a : α} {b : β} :
    (a, b) ∈ listProd la lb ↔ a ∈ la ∧ b ∈ lb := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a', ha', hm⟩
    rw [List.mem_map] at hm
    obtain ⟨b', hb', heq⟩ := hm
    cases heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    refine ⟨a, ha, ?_⟩
    rw [List.mem_map]
    exact ⟨b, hb, rfl⟩

private theorem listProd_length {α β : Type} (la : List α) (lb : List β) :
    (listProd la lb).length = la.length * lb.length := by
  induction la with
  | nil => simp [listProd]
  | cons a xs ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Constructive `FiniteStates B L` from any finite complete `Nodup` list `elems : List B`. -/
def allFunList {B : Type} (elems : List B) : (L : Nat) → List (Fin L → B)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (listProd elems (allFunList elems n)).map (fun ⟨b, f⟩ => fun i : Fin (n + 1) =>
      match i with
      | ⟨0, _⟩ => b
      | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem allFunList_nodup {B : Type} {elems : List B} (hnd : ListNodup elems) :
    ∀ L : Nat, ListNodup (allFunList elems L)
  | 0 => ListNodup.cons (by intro h; cases h) .nil
  | n + 1 => by
    unfold allFunList
    apply listNodup_map_inj _ (listProd_nodup hnd (allFunList_nodup hnd n))
    rintro ⟨b1, f1⟩ ⟨b2, f2⟩ h
    have hb : b1 = b2 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    have hf : f1 = f2 := funext fun ⟨k, hk⟩ => congrFun h ⟨k + 1, Nat.succ_lt_succ hk⟩
    rw [hb, hf]

private theorem allFunList_complete {B : Type} {elems : List B} (hcomp : ∀ b : B, b ∈ elems) :
    ∀ (L : Nat) (f : Fin L → B), f ∈ allFunList elems L
  | 0, f => by
    have : f = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [this]; exact List.Mem.head _
  | n + 1, f => by
    unfold allFunList
    rw [List.mem_map]
    refine ⟨(f ⟨0, Nat.zero_lt_succ n⟩, fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩), ?_, ?_⟩
    · rw [listProd_mem]
      exact ⟨hcomp _, allFunList_complete hcomp n _⟩
    · funext ⟨i, hi⟩
      cases i <;> rfl

def mkFiniteStates {B : Type} (elems : List B) (hnd : ListNodup elems)
    (hcomp : ∀ b : B, b ∈ elems) (L : Nat) : FiniteStates B L :=
  ⟨allFunList elems L, allFunList_nodup hnd L, allFunList_complete hcomp L⟩

/-- **Exact Bijective Product Factorization Lemma**:
    Suppose `P : S → Bool` is a predicate on a finite state space `F : FiniteStates B L`,
    and every `st` with `P st = true` is uniquely parametrized by `(r, c) ∈ R × C` via
    `embed : α → γ → (Fin L → B)` with left inverse `proj` on fixed points, and
    `P (embed r c) = Q r` (independent of the Dead-fiber `c ∈ C`).
    Then `(F.all.filter P).length = C.length * (R.filter Q).length`! -/
theorem card_filter_eq_mul_reduced {B α γ : Type} [DecidableEq B] [DecidableEq α] [DecidableEq γ]
    {L : Nat} (F : FiniteStates B L)
    (R : List α) (hRnd : ListNodup R) (hRcomp : ∀ r : α, r ∈ R)
    (C : List γ) (hCnd : ListNodup C) (hCcomp : ∀ c : γ, c ∈ C)
    (P : (Fin L → B) → Bool) (Q : α → Bool)
    (embed : α → γ → (Fin L → B))
    (proj : (Fin L → B) → α × γ)
    (hproj_embed : ∀ r c, proj (embed r c) = (r, c))
    (hembed_proj : ∀ st, P st = true → embed (proj st).1 (proj st).2 = st)
    (hPQ : ∀ r c, P (embed r c) = Q r) :
    (F.all.filter P).length = C.length * (R.filter Q).length := by
  let L_red := listProd (R.filter Q) C
  have hL_red_len : L_red.length = (R.filter Q).length * C.length := listProd_length _ _
  have hL_red_nd : ListNodup L_red := listProd_nodup (listNodup_filter Q hRnd) hCnd
  have hinj : ∀ p q : α × γ, embed p.1 p.2 = embed q.1 q.2 → p = q := by
    intro ⟨r1, c1⟩ ⟨r2, c2⟩ h
    have := congrArg proj h
    simpa [hproj_embed] using this
  have hmap_nd : ListNodup (L_red.map (fun p => embed p.1 p.2)) :=
    listNodup_map_inj hinj hL_red_nd
  have hF_nd : ListNodup (F.all.filter P) := listNodup_filter P F.nodup
  have hsame : ∀ st, st ∈ F.all.filter P ↔ st ∈ L_red.map (fun p => embed p.1 p.2) := by
    intro st
    rw [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨_, hP⟩
      refine ⟨proj st, ?_, hembed_proj st hP⟩
      rw [listProd_mem, List.mem_filter]
      have hQ : Q (proj st).1 = true := by
        rw [← hPQ (proj st).1 (proj st).2, hembed_proj st hP, hP]
      exact ⟨⟨hRcomp _, hQ⟩, hCcomp _⟩
    · rintro ⟨⟨r, c⟩, hm, rfl⟩
      rw [listProd_mem, List.mem_filter] at hm
      exact ⟨F.complete _, by rw [hPQ, hm.1.2]⟩
  have hlen_eq : (F.all.filter P).length = (L_red.map (fun p => embed p.1 p.2)).length :=
    list_length_eq_of_nodup_same_mem hF_nd hmap_nd hsame
  rw [hlen_eq, List.length_map, hL_red_len, Nat.mul_comm]

/-- Canonical finite lists over `Fin 3`, `Fin 3 × Fin 3`, `H3F3`, `AbF3`, and `(Fin 3 × Fin 3)^3`. -/
def listF3 : List (Fin 3) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]

theorem listF3_nodup : ListNodup listF3 := by
  apply ListNodup.cons (by decide)
  apply ListNodup.cons (by decide)
  apply ListNodup.cons (by intro h; cases h)
  exact .nil

theorem listF3_complete : ∀ x : Fin 3, x ∈ listF3
  | ⟨0, _⟩ => List.Mem.head _
  | ⟨1, _⟩ => List.Mem.tail _ (List.Mem.head _)
  | ⟨2, _⟩ => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

def listAB : List (Fin 3 × Fin 3) := listProd listF3 listF3
theorem listAB_nodup : ListNodup listAB := listProd_nodup listF3_nodup listF3_nodup
theorem listAB_complete : ∀ p : Fin 3 × Fin 3, p ∈ listAB :=
  fun ⟨a, b⟩ => listProd_mem.mpr ⟨listF3_complete a, listF3_complete b⟩

def listC3 : List ((Fin 3 × Fin 3) × Fin 3) := listProd listAB listF3
theorem listC3_nodup : ListNodup listC3 := listProd_nodup listAB_nodup listF3_nodup
theorem listC3_complete : ∀ p : (Fin 3 × Fin 3) × Fin 3, p ∈ listC3 :=
  fun ⟨ab, c⟩ => listProd_mem.mpr ⟨listAB_complete ab, listF3_complete c⟩
theorem listC3_length : listC3.length = 27 := rfl

/-- The 729-element list of all 3-cycle `(ab_0, ab_1, ab_2)` representatives! -/
def listAB3 : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  listProd listAB (listProd listAB listAB)
theorem listAB3_nodup : ListNodup listAB3 :=
  listProd_nodup listAB_nodup (listProd_nodup listAB_nodup listAB_nodup)
theorem listAB3_complete : ∀ p, p ∈ listAB3 :=
  fun ⟨x, y, z⟩ => listProd_mem.mpr ⟨listAB_complete x, listProd_mem.mpr ⟨listAB_complete y, listAB_complete z⟩⟩

def listH3F3 : List H3F3 := listC3.map (fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩)
theorem listH3F3_nodup : ListNodup listH3F3 :=
  listNodup_map_inj (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl) listC3_nodup

theorem listH3F3_complete : ∀ x : H3F3, x ∈ listH3F3 := by
  intro ⟨a, b, c⟩
  unfold listH3F3; rw [List.mem_map]
  exact ⟨((a, b), c), listC3_complete _, rfl⟩

def listAbF3 : List AbF3 := listC3.map (fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩)
theorem listAbF3_nodup : ListNodup listAbF3 :=
  listNodup_map_inj (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl) listC3_nodup

theorem listAbF3_complete : ∀ x : AbF3, x ∈ listAbF3 := by
  intro ⟨a, b, c⟩
  unfold listAbF3; rw [List.mem_map]
  exact ⟨((a, b), c), listC3_complete _, rfl⟩

/-- Canonical `FiniteStates H3F3 L` (cardinality `27^L`, e.g. `10,460,353,203` for `L = 7`!). -/
def finiteStatesH3F3 (L : Nat) : FiniteStates H3F3 L :=
  mkFiniteStates listH3F3 listH3F3_nodup listH3F3_complete L

/-- Canonical `FiniteStates AbF3 L` (cardinality `27^L`). -/
def finiteStatesAbF3 (L : Nat) : FiniteStates AbF3 L :=
  mkFiniteStates listAbF3 listAbF3_nodup listAbF3_complete L

end FiniteCounting

/-! ## Section 3: Explicit 4D Braided Surfaces & Exact Kernel-Verified State Sums -/

/-- **4D Braided Surface 1 (`movieM6`)**: 2-triple-point braided surface on `W₆ = Δ₃²` (`L = 6`). -/
def movieM6 : Movie 6 :=
  [.r3 0 (by omega), .r3inv 3 (by omega), .rot 1]

/-- **4D Braided Surface 2 (`movieM6Triv`)**: 2-triple-point trivial braided surface on `W₆ = Δ₃²`. -/
def movieM6Triv : Movie 6 :=
  [.r3 0 (by omega), .r3inv 3 (by omega), .rot 3]

/-- **4D Braided Surface 3 (`movieCinquefoil`)**:
    Single-component 4D knotted 2-torus fibered over the cinquefoil `(2, 5)`-torus knot `5₁`
    represented as the 4-strand positive braid `W₀ = Δ₄ σ₃ = [0, 1, 0, 2, 1, 0, 2]` (`L = 7`, 4 triple points). -/
def movieCinquefoil : Movie 7 :=
  [ .swap 2 (by omega),
    .r3 3 (by omega),
    .r3 1 (by omega),
    .swap 3 (by omega),
    .r3inv 4 (by omega),
    .r3inv 2 (by omega),
    .rot 2 ]

/-! ### Fast `Fin 3` Shift-Tracking Evaluators (Proved Identical to `evalMovie`) -/

section FastReduction

-- Helper: `Theta (1) (1)` and `Theta (-1) (-1)` are exact two-sided inverses!
theorem H3F3_Theta11_inv_left (t : H3F3 × H3F3 × H3F3) :
    Theta (B := H3F3) (-1) (-1) (Theta (B := H3F3) 1 1 t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem H3F3_Theta11_inv_right (t : H3F3 × H3F3 × H3F3) :
    Theta (B := H3F3) 1 1 (Theta (B := H3F3) (-1) (-1) t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem H3F3_Theta10_inv_left (t : H3F3 × H3F3 × H3F3) :
    Theta (B := H3F3) (-1) 0 (Theta (B := H3F3) 1 0 t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem H3F3_Theta10_inv_right (t : H3F3 × H3F3 × H3F3) :
    Theta (B := H3F3) 1 0 (Theta (B := H3F3) (-1) 0 t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem AbF3_Theta11_inv_left (t : AbF3 × AbF3 × AbF3) :
    Theta (B := AbF3) (-1) (-1) (Theta (B := AbF3) 1 1 t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem AbF3_Theta11_inv_right (t : AbF3 × AbF3 × AbF3) :
    Theta (B := AbF3) 1 1 (Theta (B := AbF3) (-1) (-1) t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem AbF3_Theta10_inv_left (t : AbF3 × AbF3 × AbF3) :
    Theta (B := AbF3) (-1) 0 (Theta (B := AbF3) 1 0 t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

theorem AbF3_Theta10_inv_right (t : AbF3 × AbF3 × AbF3) :
    Theta (B := AbF3) 1 0 (Theta (B := AbF3) (-1) 0 t) = t := by
  rw [Theta_comp]; simp [Theta_zero]

/-- Universal 2-step shift-and-permutation evaluator on `Fin L → (Fin 3 × Fin 3) × Fin 3`:
    for ANY `Fin 3`-valued shift triple `s1, s2, s3` depending ONLY on `(ab_x, ab_y, ab_z)`,
    we define the exact base-state + shift-vector computation directly on `AB3`! -/
def mkH3 (p : Fin 3 × Fin 3) (c : Fin 3) : H3F3 := ⟨p.1, p.2, c⟩
def mkAb (p : Fin 3 × Fin 3) (c : Fin 3) : AbF3 := ⟨p.1, p.2, c⟩

-- Explicit 3-cycle embedding & reduced-predicate for `movieM6` (cycles `(0,1), (2,5), (3,4)`):
-- Note: on `movieM6`, `st_out(j)` has:
--   j=0: from old slot 1 (with shift δ0)
--   j=1: from old slot 0 (with shift δ1)
--   j=2: from old slot 5 (with shift δ2)
--   j=3: from old slot 4 (with shift δ3)
--   j=4: from old slot 3 (with shift δ4)
--   j=5: from old slot 2 (with shift δ5)
-- So for `st` to be a fixed point:
--   ab(1)=ab(0)=x,  ab(5)=ab(2)=y,  ab(4)=ab(3)=z,
--   c(1) = c(0) + δ0_neg  (specifically: c(0) = c(1) + δ0 ↔ c(1) = c(0) - δ0),
--   c(5) = c(2) - δ2,  c(4) = c(3) - δ3,
--   AND the 3 cycle closure equations: δ0 + δ1 = 0, δ2 + δ5 = 0, δ3 + δ4 = 0!
-- Let's compute the exact base evaluation `evalMovie ... M (baseState_M6 (x,y,z))`!

def baseStateM6_H3 (r : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : Fin 6 → H3F3 :=
  fun j => match j.val with
    | 0 => mkH3 r.1 ⟨0, by omega⟩
    | 1 => mkH3 r.1 ⟨0, by omega⟩
    | 2 => mkH3 r.2.1 ⟨0, by omega⟩
    | 3 => mkH3 r.2.2 ⟨0, by omega⟩
    | 4 => mkH3 r.2.2 ⟨0, by omega⟩
    | _ => mkH3 r.2.1 ⟨0, by omega⟩

def baseStateM6_Ab (r : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : Fin 6 → AbF3 :=
  fun j => match j.val with
    | 0 => mkAb r.1 ⟨0, by omega⟩
    | 1 => mkAb r.1 ⟨0, by omega⟩
    | 2 => mkAb r.2.1 ⟨0, by omega⟩
    | 3 => mkAb r.2.2 ⟨0, by omega⟩
    | 4 => mkAb r.2.2 ⟨0, by omega⟩
    | _ => mkAb r.2.1 ⟨0, by omega⟩

def baseStateMK_H3 (r : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : Fin 7 → H3F3 :=
  fun j => match j.val with
    | 0 => mkH3 r.1 ⟨0, by omega⟩
    | 1 => mkH3 r.2.1 ⟨0, by omega⟩
    | 2 => mkH3 r.2.2 ⟨0, by omega⟩
    | 3 => mkH3 r.2.2 ⟨0, by omega⟩
    | 4 => mkH3 r.2.1 ⟨0, by omega⟩
    | 5 => mkH3 r.1 ⟨0, by omega⟩
    | _ => mkH3 r.1 ⟨0, by omega⟩

-- Fast explicit 1-step evaluator for H3F3 (Theta 1 1 & Theta 1 0) and AbF3:
-- Using `Theta11_eq`, `ThetaNeg11_eq`, `Theta10_eq`, `ThetaNeg10_eq`, we can immediately
-- prove the exact affine-in-`c` formula for `evalMovie` on `M6`, `M6_inv`, `M6Triv`, `MK`, `MK_inv`!

/-- `H3F3.Theta11` depends on `c` strictly additively (preserving `a, b` and shifting `c` by a
    function of `a, b` alone). -/
def h3T11 (t : H3F3 × H3F3 × H3F3) : H3F3 × H3F3 × H3F3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (H3F3.dPhi1_c x y z)⟩,
   ⟨y.a, y.b, f3Add y.c (f3Add (H3F3.dPhi2_c x y z) (H3F3.dPsi2_c x y z))⟩,
   ⟨z.a, z.b, f3Add z.c (H3F3.dPsi3_c x y z)⟩)

def h3T11Inv (t : H3F3 × H3F3 × H3F3) : H3F3 × H3F3 × H3F3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (f3Neg (H3F3.dPhi1_c x y z))⟩,
   ⟨y.a, y.b, f3Add y.c (f3Add (f3Neg (H3F3.dPhi2_c x y z)) (f3Neg (H3F3.dPsi2_c x y z)))⟩,
   ⟨z.a, z.b, f3Add z.c (f3Neg (H3F3.dPsi3_c x y z))⟩)

def h3T10 (t : H3F3 × H3F3 × H3F3) : H3F3 × H3F3 × H3F3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (H3F3.dPhi1_c x y z)⟩,
   ⟨y.a, y.b, f3Add y.c (H3F3.dPhi2_c x y z)⟩,
   z)

def h3T10Inv (t : H3F3 × H3F3 × H3F3) : H3F3 × H3F3 × H3F3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (f3Neg (H3F3.dPhi1_c x y z))⟩,
   ⟨y.a, y.b, f3Add y.c (f3Neg (H3F3.dPhi2_c x y z))⟩,
   z)

def abT11 (t : AbF3 × AbF3 × AbF3) : AbF3 × AbF3 × AbF3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (AbF3.dPhi1_c x y z)⟩,
   ⟨y.a, y.b, f3Add y.c (f3Add (AbF3.dPhi2_c x y z) (AbF3.dPsi2_c x y z))⟩,
   ⟨z.a, z.b, f3Add z.c (AbF3.dPsi3_c x y z)⟩)

def abT11Inv (t : AbF3 × AbF3 × AbF3) : AbF3 × AbF3 × AbF3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (f3Neg (AbF3.dPhi1_c x y z))⟩,
   ⟨y.a, y.b, f3Add y.c (f3Add (f3Neg (AbF3.dPhi2_c x y z)) (f3Neg (AbF3.dPsi2_c x y z)))⟩,
   ⟨z.a, z.b, f3Add z.c (f3Neg (AbF3.dPsi3_c x y z))⟩)

def abT10 (t : AbF3 × AbF3 × AbF3) : AbF3 × AbF3 × AbF3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (AbF3.dPhi1_c x y z)⟩,
   ⟨y.a, y.b, f3Add y.c (AbF3.dPhi2_c x y z)⟩,
   z)

def abT10Inv (t : AbF3 × AbF3 × AbF3) : AbF3 × AbF3 × AbF3 :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (⟨x.a, x.b, f3Add x.c (f3Neg (AbF3.dPhi1_c x y z))⟩,
   ⟨y.a, y.b, f3Add y.c (f3Neg (AbF3.dPhi2_c x y z))⟩,
   z)

theorem H3F3_Theta11_fun : Theta (B := H3F3) 1 1 = h3T11 := funext fun ⟨x,y,z⟩ => H3F3.Theta11_eq x y z
theorem H3F3_ThetaNeg11_fun : Theta (B := H3F3) (-1) (-1) = h3T11Inv := funext fun ⟨x,y,z⟩ => H3F3.ThetaNeg11_eq x y z
theorem H3F3_Theta10_fun : Theta (B := H3F3) 1 0 = h3T10 := funext fun ⟨x,y,z⟩ => H3F3.Theta10_eq x y z
theorem H3F3_ThetaNeg10_fun : Theta (B := H3F3) (-1) 0 = h3T10Inv := funext fun ⟨x,y,z⟩ => H3F3.ThetaNeg10_eq x y z
theorem AbF3_Theta11_fun : Theta (B := AbF3) 1 1 = abT11 := funext fun ⟨x,y,z⟩ => AbF3.Theta11_eq x y z
theorem AbF3_ThetaNeg11_fun : Theta (B := AbF3) (-1) (-1) = abT11Inv := funext fun ⟨x,y,z⟩ => AbF3.ThetaNeg11_eq x y z
theorem AbF3_Theta10_fun : Theta (B := AbF3) 1 0 = abT10 := funext fun ⟨x,y,z⟩ => AbF3.Theta10_eq x y z
theorem AbF3_ThetaNeg10_fun : Theta (B := AbF3) (-1) 0 = abT10Inv := funext fun ⟨x,y,z⟩ => AbF3.ThetaNeg10_eq x y z

-- General affine-in-c decomposition for ANY shift-only operator `(T, Tinv)` on `H3F3` (and `AbF3`)!
-- Notice: if `st = (st_ab, st_c)` and we evaluate `evalMovie T Tinv ω M st`,
-- then:
--   1. `(evalMovie M st).1 j` has `.a = (st (perm j)).a`, `.b = (st (perm j)).b`,
--      `.c = f3Add (st (perm j)).c ((evalMovie M (zeroC st)).1 j).c`!
--   2. `(evalMovie M st).2 = (evalMovie M (zeroC st)).2`!
-- LET'S PROVE THIS ONCE FOR ALL MOVIES `M`! That turns EVERY 10-billion-state proof into 10 lines!!

def zeroC_H3 {L : Nat} (st : Fin L → H3F3) : Fin L → H3F3 :=
  fun j => ⟨(st j).a, (st j).b, ⟨0, by omega⟩⟩

def zeroC_Ab {L : Nat} (st : Fin L → AbF3) : Fin L → AbF3 :=
  fun j => ⟨(st j).a, (st j).b, ⟨0, by omega⟩⟩

/-- Slot permutation induced by a single 2-braid move `m` (purely combinatorial!). -/
def stepPerm {L : Nat} (m : Move2Braid L) (j : Fin L) : Fin L :=
  match m with
  | .r3 p hp =>
    if j.val = p then ⟨p + 2, by omega⟩
    else if j.val = p + 1 then ⟨p + 1, by omega⟩
    else if j.val = p + 2 then ⟨p, by omega⟩
    else j
  | .r3inv p hp =>
    if j.val = p then ⟨p + 2, by omega⟩
    else if j.val = p + 1 then ⟨p + 1, by omega⟩
    else if j.val = p + 2 then ⟨p, by omega⟩
    else j
  | .swap p hp =>
    if j.val = p then ⟨p + 1, by omega⟩
    else if j.val = p + 1 then ⟨p, by omega⟩
    else j
  | .rot k =>
    ⟨(j.val + k) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- Slot permutation induced by a movie `M`: `(evalMovie M st).1 j` comes from `st (moviePerm M j)`. -/
def moviePerm {L : Nat} : Movie L → Fin L → Fin L
  | [], j => j
  | m :: ms, j => stepPerm m (moviePerm ms j)

/-- Structure capturing any `H3F3`-operator `(T, Tinv, ω)` that is affine-in-`c` (shift depends only on `a, b`). -/
structure IsAffineH3 (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (ω : H3F3 × H3F3 × H3F3 → Fin 3) : Prop where
  T_ab : ∀ x y z,
    (T (x, y, z)).1.a = x.a ∧ (T (x, y, z)).1.b = x.b ∧
    (T (x, y, z)).2.1.a = y.a ∧ (T (x, y, z)).2.1.b = y.b ∧
    (T (x, y, z)).2.2.a = z.a ∧ (T (x, y, z)).2.2.b = z.b
  T_c : ∀ x y z,
    (T (x, y, z)).1.c = f3Add x.c (T (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).1.c ∧
    (T (x, y, z)).2.1.c = f3Add y.c (T (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.1.c ∧
    (T (x, y, z)).2.2.c = f3Add z.c (T (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.2.c
  Ti_ab : ∀ x y z,
    (Tinv (x, y, z)).1.a = x.a ∧ (Tinv (x, y, z)).1.b = x.b ∧
    (Tinv (x, y, z)).2.1.a = y.a ∧ (Tinv (x, y, z)).2.1.b = y.b ∧
    (Tinv (x, y, z)).2.2.a = z.a ∧ (Tinv (x, y, z)).2.2.b = z.b
  Ti_c : ∀ x y z,
    (Tinv (x, y, z)).1.c = f3Add x.c (Tinv (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).1.c ∧
    (Tinv (x, y, z)).2.1.c = f3Add y.c (Tinv (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.1.c ∧
    (Tinv (x, y, z)).2.2.c = f3Add z.c (Tinv (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.2.c
  om_ab : ∀ x y z,
    ω (x, y, z) = ω (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)

theorem isAffineH3_T11 : IsAffineH3 h3T11 h3T11Inv H3F3.omegaMix where
  T_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  T_c x y z := by
    simp only [h3T11, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.dPsi2_c, H3F3.dPsi3_c, H3F3.starVal]
    exact ⟨by simp [f3Add], by simp [f3Add], by simp [f3Add]⟩
  Ti_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  Ti_c x y z := by
    simp only [h3T11Inv, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.dPsi2_c, H3F3.dPsi3_c, H3F3.starVal]
    exact ⟨by simp [f3Add], by simp [f3Add], by simp [f3Add]⟩
  om_ab _ _ _ := rfl

theorem isAffineH3_T10 : IsAffineH3 h3T10 h3T10Inv H3F3.omegaMix where
  T_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  T_c x y z := by
    simp only [h3T10, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.starVal]
    refine ⟨by simp [f3Add], by simp [f3Add], ?_⟩
    rcases z with ⟨_, _, ⟨zc, hzc⟩⟩; apply Fin.ext; simp [f3Add]; omega
  Ti_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  Ti_c x y z := by
    simp only [h3T10Inv, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.starVal]
    refine ⟨by simp [f3Add], by simp [f3Add], ?_⟩
    rcases z with ⟨_, _, ⟨zc, hzc⟩⟩; apply Fin.ext; simp [f3Add]; omega
  om_ab _ _ _ := rfl

/-- **Universal Affine-in-`c` Decomposition for ANY 2-Braid Movie on `H3F3`**! -/
theorem evalStep_affine_H3 {L : Nat} {T Tinv ω} (hA : IsAffineH3 T Tinv ω)
    (m : Move2Braid L) (st : Fin L → H3F3) :
    (∀ j, ((evalStep T Tinv ω m st).1 j).a = (st (stepPerm m j)).a ∧
          ((evalStep T Tinv ω m st).1 j).b = (st (stepPerm m j)).b ∧
          ((evalStep T Tinv ω m st).1 j).c =
            f3Add (st (stepPerm m j)).c ((evalStep T Tinv ω m (zeroC_H3 st)).1 j).c) ∧
    (evalStep T Tinv ω m st).2 = (evalStep T Tinv ω m (zeroC_H3 st)).2 := by
  cases m with
  | r3 p hp =>
    constructor
    · intro j
      simp only [evalStep, upd3, stepPerm, zeroC_H3]
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hA.T_ab (st ⟨p, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p + 2, by omega⟩)
      obtain ⟨hc1, hc2, hc3⟩ := hA.T_c (st ⟨p, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p + 2, by omega⟩)
      have h10 : p + 1 ≠ p := by omega
      have h20 : p + 2 ≠ p := by omega
      have h21 : p + 2 ≠ p + 1 := by omega
      by_cases h0 : j.val = p
      · simp only [h0, ↓reduceIte]; exact ⟨ha3, hb3, hc3⟩
      · by_cases h1 : j.val = p + 1
        · simp only [h0, h1, h10, ↓reduceIte]; exact ⟨ha2, hb2, hc2⟩
        · by_cases h2 : j.val = p + 2
          · simp only [h0, h1, h2, h20, h21, ↓reduceIte]; exact ⟨ha1, hb1, hc1⟩
          · simp only [h0, h1, h2, ↓reduceIte]
            refine ⟨trivial, trivial, ?_⟩
            rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · simp only [evalStep, zeroC_H3]; exact hA.om_ab _ _ _
  | r3inv p hp =>
    constructor
    · intro j
      simp only [evalStep, upd3, stepPerm, zeroC_H3]
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hA.Ti_ab (st ⟨p + 2, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
      obtain ⟨hc1, hc2, hc3⟩ := hA.Ti_c (st ⟨p + 2, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
      have h10 : p + 1 ≠ p := by omega
      have h20 : p + 2 ≠ p := by omega
      have h21 : p + 2 ≠ p + 1 := by omega
      by_cases h0 : j.val = p
      · simp only [h0, ↓reduceIte]; exact ⟨ha1, hb1, hc1⟩
      · by_cases h1 : j.val = p + 1
        · simp only [h0, h1, h10, ↓reduceIte]; exact ⟨ha2, hb2, hc2⟩
        · by_cases h2 : j.val = p + 2
          · simp only [h0, h1, h2, h20, h21, ↓reduceIte]; exact ⟨ha3, hb3, hc3⟩
          · simp only [h0, h1, h2, ↓reduceIte]
            refine ⟨trivial, trivial, ?_⟩
            rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · simp only [evalStep, zeroC_H3]
      congr 1
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hA.Ti_ab (st ⟨p + 2, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
      obtain ⟨ha1', hb1', ha2', hb2', ha3', hb3'⟩ :=
        hA.Ti_ab ⟨(st ⟨p + 2, by omega⟩).a, (st ⟨p + 2, by omega⟩).b, ⟨0, by omega⟩⟩
                 ⟨(st ⟨p + 1, by omega⟩).a, (st ⟨p + 1, by omega⟩).b, ⟨0, by omega⟩⟩
                 ⟨(st ⟨p, by omega⟩).a, (st ⟨p, by omega⟩).b, ⟨0, by omega⟩⟩
      rw [hA.om_ab, hA.om_ab (Tinv _).1]
      simp only [ha1, hb1, ha2, hb2, ha3, hb3, ha1', hb1', ha2', hb2', ha3', hb3']
  | swap p hp =>
    constructor
    · intro j
      simp only [evalStep, upd2, stepPerm, zeroC_H3]
      have h10 : p + 1 ≠ p := by omega
      by_cases h0 : j.val = p
      · simp only [h0, ↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
        rcases st ⟨p + 1, by omega⟩ with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
      · by_cases h1 : j.val = p + 1
        · simp only [h0, h1, h10, ↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
          rcases st ⟨p, by omega⟩ with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
        · simp only [h0, h1, ↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
          rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · rfl
  | rot k =>
    constructor
    · intro j
      simp only [evalStep, stepPerm, zeroC_H3]
      refine ⟨trivial, trivial, ?_⟩
      rcases st ⟨(j.val + k) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ with ⟨_, _, ⟨c, hc⟩⟩
      apply Fin.ext; simp [f3Add]; omega
    · rfl

theorem evalMovie_affine_H3 {L : Nat} {T Tinv ω} (hA : IsAffineH3 T Tinv ω)
    (M : Movie L) (st : Fin L → H3F3) :
    (∀ j, ((evalMovie T Tinv ω M st).1 j).a = (st (moviePerm M j)).a ∧
          ((evalMovie T Tinv ω M st).1 j).b = (st (moviePerm M j)).b ∧
          ((evalMovie T Tinv ω M st).1 j).c =
            f3Add (st (moviePerm M j)).c ((evalMovie T Tinv ω M (zeroC_H3 st)).1 j).c) ∧
    (evalMovie T Tinv ω M st).2 = (evalMovie T Tinv ω M (zeroC_H3 st)).2 := by
  induction M generalizing st with
  | nil =>
    constructor
    · intro j; simp only [evalMovie, moviePerm, zeroC_H3]
      refine ⟨trivial, trivial, ?_⟩
      rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · rfl
  | cons m ms ih =>
    simp only [evalMovie, moviePerm]
    obtain ⟨hs1, hw1⟩ := evalStep_affine_H3 hA m st
    obtain ⟨hs2, hw2⟩ := ih (evalStep T Tinv ω m st).1
    have hz_eq : zeroC_H3 (evalStep T Tinv ω m st).1 = zeroC_H3 (evalStep T Tinv ω m (zeroC_H3 st)).1 := by
      funext j
      obtain ⟨ha, hb, _⟩ := hs1 j
      obtain ⟨ha0, hb0, _⟩ := (evalStep_affine_H3 hA m (zeroC_H3 st)).1 j
      simp only [zeroC_H3, ha, hb, ha0, hb0]
    obtain ⟨hs2z, hw2z⟩ := ih (evalStep T Tinv ω m (zeroC_H3 st)).1
    constructor
    · intro j
      obtain ⟨ha2, hb2, hc2⟩ := hs2 j
      obtain ⟨ha1, hb1, hc1⟩ := hs1 (moviePerm ms j)
      obtain ⟨_, _, hc2z⟩ := hs2z j
      refine ⟨ha2.trans ha1, hb2.trans hb1, ?_⟩
      rw [hc2, hc1, hz_eq, hc2z]
      exact AbGroupOps.aadd_assoc _ _ _
    · rw [hw1, hw2, hz_eq, hw2z]

/-- Exact twin structure `IsAffineAb` for `AbF3`. -/
structure IsAffineAb (T Tinv : AbF3 × AbF3 × AbF3 → AbF3 × AbF3 × AbF3)
    (ω : AbF3 × AbF3 × AbF3 → Fin 3) : Prop where
  T_ab : ∀ x y z,
    (T (x, y, z)).1.a = x.a ∧ (T (x, y, z)).1.b = x.b ∧
    (T (x, y, z)).2.1.a = y.a ∧ (T (x, y, z)).2.1.b = y.b ∧
    (T (x, y, z)).2.2.a = z.a ∧ (T (x, y, z)).2.2.b = z.b
  T_c : ∀ x y z,
    (T (x, y, z)).1.c = f3Add x.c (T (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).1.c ∧
    (T (x, y, z)).2.1.c = f3Add y.c (T (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.1.c ∧
    (T (x, y, z)).2.2.c = f3Add z.c (T (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.2.c
  Ti_ab : ∀ x y z,
    (Tinv (x, y, z)).1.a = x.a ∧ (Tinv (x, y, z)).1.b = x.b ∧
    (Tinv (x, y, z)).2.1.a = y.a ∧ (Tinv (x, y, z)).2.1.b = y.b ∧
    (Tinv (x, y, z)).2.2.a = z.a ∧ (Tinv (x, y, z)).2.2.b = z.b
  Ti_c : ∀ x y z,
    (Tinv (x, y, z)).1.c = f3Add x.c (Tinv (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).1.c ∧
    (Tinv (x, y, z)).2.1.c = f3Add y.c (Tinv (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.1.c ∧
    (Tinv (x, y, z)).2.2.c = f3Add z.c (Tinv (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)).2.2.c
  om_ab : ∀ x y z,
    ω (x, y, z) = ω (⟨x.a, x.b, ⟨0, by omega⟩⟩, ⟨y.a, y.b, ⟨0, by omega⟩⟩, ⟨z.a, z.b, ⟨0, by omega⟩⟩)

theorem isAffineAb_T11 : IsAffineAb abT11 abT11Inv AbF3.omegaMix where
  T_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  T_c x y z := by
    simp only [abT11, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.dPsi2_c, AbF3.dPsi3_c, AbF3.starVal]
    exact ⟨by simp [f3Add], by simp [f3Add], by simp [f3Add]⟩
  Ti_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  Ti_c x y z := by
    simp only [abT11Inv, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.dPsi2_c, AbF3.dPsi3_c, AbF3.starVal]
    exact ⟨by simp [f3Add], by simp [f3Add], by simp [f3Add]⟩
  om_ab _ _ _ := rfl

theorem isAffineAb_T10 : IsAffineAb abT10 abT10Inv AbF3.omegaMix where
  T_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  T_c x y z := by
    simp only [abT10, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.starVal]
    refine ⟨by simp [f3Add], by simp [f3Add], ?_⟩
    rcases z with ⟨_, _, ⟨zc, hzc⟩⟩; apply Fin.ext; simp [f3Add]; omega
  Ti_ab _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  Ti_c x y z := by
    simp only [abT10Inv, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.starVal]
    refine ⟨by simp [f3Add], by simp [f3Add], ?_⟩
    rcases z with ⟨_, _, ⟨zc, hzc⟩⟩; apply Fin.ext; simp [f3Add]; omega
  om_ab _ _ _ := rfl

theorem evalStep_affine_Ab {L : Nat} {T Tinv ω} (hA : IsAffineAb T Tinv ω)
    (m : Move2Braid L) (st : Fin L → AbF3) :
    (∀ j, ((evalStep T Tinv ω m st).1 j).a = (st (stepPerm m j)).a ∧
          ((evalStep T Tinv ω m st).1 j).b = (st (stepPerm m j)).b ∧
          ((evalStep T Tinv ω m st).1 j).c =
            f3Add (st (stepPerm m j)).c ((evalStep T Tinv ω m (zeroC_Ab st)).1 j).c) ∧
    (evalStep T Tinv ω m st).2 = (evalStep T Tinv ω m (zeroC_Ab st)).2 := by
  cases m with
  | r3 p hp =>
    constructor
    · intro j
      simp only [evalStep, upd3, stepPerm, zeroC_Ab]
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hA.T_ab (st ⟨p, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p + 2, by omega⟩)
      obtain ⟨hc1, hc2, hc3⟩ := hA.T_c (st ⟨p, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p + 2, by omega⟩)
      have h10 : p + 1 ≠ p := by omega
      have h20 : p + 2 ≠ p := by omega
      have h21 : p + 2 ≠ p + 1 := by omega
      by_cases h0 : j.val = p
      · simp only [h0, ↓reduceIte]; exact ⟨ha3, hb3, hc3⟩
      · by_cases h1 : j.val = p + 1
        · simp only [h0, h1, h10, ↓reduceIte]; exact ⟨ha2, hb2, hc2⟩
        · by_cases h2 : j.val = p + 2
          · simp only [h0, h1, h2, h20, h21, ↓reduceIte]; exact ⟨ha1, hb1, hc1⟩
          · simp only [h0, h1, h2, ↓reduceIte]
            refine ⟨trivial, trivial, ?_⟩
            rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · simp only [evalStep, zeroC_Ab]; exact hA.om_ab _ _ _
  | r3inv p hp =>
    constructor
    · intro j
      simp only [evalStep, upd3, stepPerm, zeroC_Ab]
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hA.Ti_ab (st ⟨p + 2, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
      obtain ⟨hc1, hc2, hc3⟩ := hA.Ti_c (st ⟨p + 2, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
      have h10 : p + 1 ≠ p := by omega
      have h20 : p + 2 ≠ p := by omega
      have h21 : p + 2 ≠ p + 1 := by omega
      by_cases h0 : j.val = p
      · simp only [h0, ↓reduceIte]; exact ⟨ha1, hb1, hc1⟩
      · by_cases h1 : j.val = p + 1
        · simp only [h0, h1, h10, ↓reduceIte]; exact ⟨ha2, hb2, hc2⟩
        · by_cases h2 : j.val = p + 2
          · simp only [h0, h1, h2, h20, h21, ↓reduceIte]; exact ⟨ha3, hb3, hc3⟩
          · simp only [h0, h1, h2, ↓reduceIte]
            refine ⟨trivial, trivial, ?_⟩
            rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · simp only [evalStep, zeroC_Ab]
      congr 1
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hA.Ti_ab (st ⟨p + 2, by omega⟩) (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
      obtain ⟨ha1', hb1', ha2', hb2', ha3', hb3'⟩ :=
        hA.Ti_ab ⟨(st ⟨p + 2, by omega⟩).a, (st ⟨p + 2, by omega⟩).b, ⟨0, by omega⟩⟩
                 ⟨(st ⟨p + 1, by omega⟩).a, (st ⟨p + 1, by omega⟩).b, ⟨0, by omega⟩⟩
                 ⟨(st ⟨p, by omega⟩).a, (st ⟨p, by omega⟩).b, ⟨0, by omega⟩⟩
      rw [hA.om_ab, hA.om_ab (Tinv _).1]
      simp only [ha1, hb1, ha2, hb2, ha3, hb3, ha1', hb1', ha2', hb2', ha3', hb3']
  | swap p hp =>
    constructor
    · intro j
      simp only [evalStep, upd2, stepPerm, zeroC_Ab]
      have h10 : p + 1 ≠ p := by omega
      by_cases h0 : j.val = p
      · simp only [h0, ↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
        rcases st ⟨p + 1, by omega⟩ with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
      · by_cases h1 : j.val = p + 1
        · simp only [h0, h1, h10, ↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
          rcases st ⟨p, by omega⟩ with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
        · simp only [h0, h1, ↓reduceIte]; refine ⟨trivial, trivial, ?_⟩
          rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · rfl
  | rot k =>
    constructor
    · intro j
      simp only [evalStep, stepPerm, zeroC_Ab]
      refine ⟨trivial, trivial, ?_⟩
      rcases st ⟨(j.val + k) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ with ⟨_, _, ⟨c, hc⟩⟩
      apply Fin.ext; simp [f3Add]; omega
    · rfl

theorem evalMovie_affine_Ab {L : Nat} {T Tinv ω} (hA : IsAffineAb T Tinv ω)
    (M : Movie L) (st : Fin L → AbF3) :
    (∀ j, ((evalMovie T Tinv ω M st).1 j).a = (st (moviePerm M j)).a ∧
          ((evalMovie T Tinv ω M st).1 j).b = (st (moviePerm M j)).b ∧
          ((evalMovie T Tinv ω M st).1 j).c =
            f3Add (st (moviePerm M j)).c ((evalMovie T Tinv ω M (zeroC_Ab st)).1 j).c) ∧
    (evalMovie T Tinv ω M st).2 = (evalMovie T Tinv ω M (zeroC_Ab st)).2 := by
  induction M generalizing st with
  | nil =>
    constructor
    · intro j; simp only [evalMovie, moviePerm, zeroC_Ab]
      refine ⟨trivial, trivial, ?_⟩
      rcases st j with ⟨_, _, ⟨c, hc⟩⟩; apply Fin.ext; simp [f3Add]; omega
    · rfl
  | cons m ms ih =>
    simp only [evalMovie, moviePerm]
    obtain ⟨hs1, hw1⟩ := evalStep_affine_Ab hA m st
    obtain ⟨hs2, hw2⟩ := ih (evalStep T Tinv ω m st).1
    have hz_eq : zeroC_Ab (evalStep T Tinv ω m st).1 = zeroC_Ab (evalStep T Tinv ω m (zeroC_Ab st)).1 := by
      funext j
      obtain ⟨ha, hb, _⟩ := hs1 j
      obtain ⟨ha0, hb0, _⟩ := (evalStep_affine_Ab hA m (zeroC_Ab st)).1 j
      simp only [zeroC_Ab, ha, hb, ha0, hb0]
    obtain ⟨hs2z, hw2z⟩ := ih (evalStep T Tinv ω m (zeroC_Ab st)).1
    constructor
    · intro j
      obtain ⟨ha2, hb2, hc2⟩ := hs2 j
      obtain ⟨ha1, hb1, hc1⟩ := hs1 (moviePerm ms j)
      obtain ⟨_, _, hc2z⟩ := hs2z j
      refine ⟨ha2.trans ha1, hb2.trans hb1, ?_⟩
      rw [hc2, hc1, hz_eq, hc2z]
      exact AbGroupOps.aadd_assoc _ _ _
    · rw [hw1, hw2, hz_eq, hw2z]

/-! ### Exact 729-Element Reduction Theorems for All Witness Movies -/

private theorem f3_eq_add_iff (x y d : Fin 3) : f3Add y d = x ↔ y = f3Add x (f3Neg d) := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases d with ⟨d, hd⟩
  simp only [f3Add, f3Neg, Fin.mk.injEq]; omega

private theorem f3_cycle2_iff (c0 c1 d0 d1 : Fin 3) :
    (f3Add c1 d0 = c0 ∧ f3Add c0 d1 = c1) ↔
    (c1 = f3Add c0 d1 ∧ f3Add d0 d1 = ⟨0, by omega⟩) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h1.symm, ?_⟩
    rw [← h1] at h0
    rcases c0 with ⟨c0, _⟩; rcases d0 with ⟨d0, _⟩; rcases d1 with ⟨d1, _⟩
    simp only [f3Add, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at h0 ⊢; omega
  · rintro ⟨rfl, hs⟩
    refine ⟨?_, rfl⟩
    rcases c0 with ⟨c0, _⟩; rcases d0 with ⟨d0, _⟩; rcases d1 with ⟨d1, _⟩
    simp only [f3Add, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at hs ⊢; omega

private theorem f3_cycle3_fwd_iff (c0 c5 c6 d0 d5 d6 : Fin 3) :
    (f3Add c6 d0 = c0 ∧ f3Add c0 d5 = c5 ∧ f3Add c5 d6 = c6) ↔
    (c5 = f3Add c0 d5 ∧ c6 = f3Add (f3Add c0 d5) d6 ∧ f3Add (f3Add d0 d5) d6 = ⟨0, by omega⟩) := by
  constructor
  · rintro ⟨h0, h5, h6⟩
    refine ⟨h5.symm, by rw [← h6, ← h5], ?_⟩
    rw [← h6, ← h5] at h0
    rcases c0 with ⟨c0, _⟩; rcases d0 with ⟨d0, _⟩; rcases d5 with ⟨d5, _⟩; rcases d6 with ⟨d6, _⟩
    simp only [f3Add, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at h0 ⊢; omega
  · rintro ⟨rfl, rfl, hs⟩
    refine ⟨?_, rfl, rfl⟩
    rcases c0 with ⟨c0, _⟩; rcases d0 with ⟨d0, _⟩; rcases d5 with ⟨d5, _⟩; rcases d6 with ⟨d6, _⟩
    simp only [f3Add, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at hs ⊢; omega

private theorem f3_cycle3_rev_iff (c0 c5 c6 d0 d5 d6 : Fin 3) :
    (f3Add c5 d0 = c0 ∧ f3Add c6 d5 = c5 ∧ f3Add c0 d6 = c6) ↔
    (c6 = f3Add c0 d6 ∧ c5 = f3Add (f3Add c0 d6) d5 ∧ f3Add (f3Add d0 d5) d6 = ⟨0, by omega⟩) := by
  constructor
  · rintro ⟨h0, h5, h6⟩
    refine ⟨h6.symm, by rw [← h5, ← h6], ?_⟩
    rw [← h5, ← h6] at h0
    rcases c0 with ⟨c0, _⟩; rcases d0 with ⟨d0, _⟩; rcases d5 with ⟨d5, _⟩; rcases d6 with ⟨d6, _⟩
    simp only [f3Add, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at h0 ⊢; omega
  · rintro ⟨rfl, rfl, hs⟩
    refine ⟨?_, rfl, rfl⟩
    rcases c0 with ⟨c0, _⟩; rcases d0 with ⟨d0, _⟩; rcases d5 with ⟨d5, _⟩; rcases d6 with ⟨d6, _⟩
    simp only [f3Add, Fin.mk.injEq, Nat.add_mod_mod, Nat.mod_add_mod] at hs ⊢; omega

private theorem f3_cycle2_mpr (c0 d0 d1 : Fin 3) (hs : f3Add d0 d1 = ⟨0, by omega⟩) :
    f3Add (f3Add c0 d1) d0 = c0 :=
  ((f3_cycle2_iff c0 (f3Add c0 d1) d0 d1).mpr ⟨rfl, hs⟩).1

private theorem f3_cycle3_fwd_mpr (c0 d0 d5 d6 : Fin 3)
    (hs : f3Add (f3Add d0 d5) d6 = ⟨0, by omega⟩) :
    f3Add (f3Add (f3Add c0 d5) d6) d0 = c0 :=
  ((f3_cycle3_fwd_iff c0 (f3Add c0 d5) (f3Add (f3Add c0 d5) d6) d0 d5 d6).mpr ⟨rfl, rfl, hs⟩).1

private theorem f3_cycle3_rev_mpr (c0 d0 d5 d6 : Fin 3)
    (hs : f3Add (f3Add d0 d5) d6 = ⟨0, by omega⟩) :
    f3Add (f3Add (f3Add c0 d6) d5) d0 = c0 :=
  ((f3_cycle3_rev_iff c0 (f3Add (f3Add c0 d6) d5) (f3Add c0 d6) d0 d5 d6).mpr ⟨rfl, rfl, hs⟩).1

private theorem bool_and_congr_iff {p r1 r2 r3 : Prop} {α : Type} {w1 w2 a : α}
    [Decidable p] [Decidable r1] [Decidable r2] [Decidable r3] [DecidableEq α]
    (h : p ↔ (r1 ∧ r2 ∧ r3)) (hw : w1 = w2) :
    (decide p && decide (w1 = a)) = (decide r1 && decide r2 && decide r3 && decide (w2 = a)) := by
  subst hw
  by_cases hp : p
  · obtain ⟨h1, h2, h3⟩ := h.mp hp; simp [hp, h1, h2, h3]
  · by_cases h1 : r1 <;> by_cases h2 : r2 <;> by_cases h3 : r3
    · exact absurd (h.mpr ⟨h1, h2, h3⟩) hp
    all_goals simp [hp, h1, h2, h3]

/-- **Exact Factorization for `movieCinquefoil` (`L = 7`, `27^7 = 10,460,353,203` states -> 729 cases!)**:
    Cycles of `moviePerm movieCinquefoil` are `(0 → 6 → 5 → 0)`, `(1 ↔ 4)`, `(2 ↔ 3)`. -/
def reducedPredMK (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (M : Movie 7) (a : Fin 3)
    (r : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : Bool :=
  let res := evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 r)
  let s := res.1
  decide (f3Add (f3Add (s ⟨0, by omega⟩).c (s ⟨5, by omega⟩).c) (s ⟨6, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (f3Add (s ⟨1, by omega⟩).c (s ⟨4, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (f3Add (s ⟨2, by omega⟩).c (s ⟨3, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (res.2 = a)

private theorem fin7_eq {α : Type} {f g : Fin 7 → α}
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩)
    (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩)
    (h3 : f ⟨3, by omega⟩ = g ⟨3, by omega⟩)
    (h4 : f ⟨4, by omega⟩ = g ⟨4, by omega⟩)
    (h5 : f ⟨5, by omega⟩ = g ⟨5, by omega⟩)
    (h6 : f ⟨6, by omega⟩ = g ⟨6, by omega⟩) : f = g := by
  funext ⟨j, hj⟩
  match j with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6
  | n + 7 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 7 n) hj)

private theorem fin6_eq {α : Type} {f g : Fin 6 → α}
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩)
    (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩)
    (h3 : f ⟨3, by omega⟩ = g ⟨3, by omega⟩)
    (h4 : f ⟨4, by omega⟩ = g ⟨4, by omega⟩)
    (h5 : f ⟨5, by omega⟩ = g ⟨5, by omega⟩) : f = g := by
  funext ⟨j, hj⟩
  match j with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  | n + 6 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 6 n) hj)

private theorem stateSum_MK_fwd_eq (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix) (F : FiniteStates H3F3 7) (M : Movie 7)
    (hp0 : moviePerm M ⟨0, by omega⟩ = ⟨6, by omega⟩)
    (hp1 : moviePerm M ⟨1, by omega⟩ = ⟨4, by omega⟩)
    (hp2 : moviePerm M ⟨2, by omega⟩ = ⟨3, by omega⟩)
    (hp3 : moviePerm M ⟨3, by omega⟩ = ⟨2, by omega⟩)
    (hp4 : moviePerm M ⟨4, by omega⟩ = ⟨1, by omega⟩)
    (hp5 : moviePerm M ⟨5, by omega⟩ = ⟨0, by omega⟩)
    (hp6 : moviePerm M ⟨6, by omega⟩ = ⟨5, by omega⟩)
    (a : Fin 3) :
    surfaceStateSum T Tinv H3F3.omegaMix F M a =
    27 * (listAB3.filter (reducedPredMK T Tinv M a)).length := by
  unfold surfaceStateSum
  let embed : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) → ((Fin 3 × Fin 3) × Fin 3) → (Fin 7 → H3F3) :=
    fun r ⟨⟨c0, c1⟩, c2⟩ =>
      let s := (evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 r)).1
      fun j => match j.val with
        | 0 => mkH3 r.1 c0
        | 1 => mkH3 r.2.1 c1
        | 2 => mkH3 r.2.2 c2
        | 3 => mkH3 r.2.2 (f3Add c2 (s ⟨3, by omega⟩).c)
        | 4 => mkH3 r.2.1 (f3Add c1 (s ⟨4, by omega⟩).c)
        | 5 => mkH3 r.1 (f3Add c0 (s ⟨5, by omega⟩).c)
        | _ => mkH3 r.1 (f3Add (f3Add c0 (s ⟨5, by omega⟩).c) (s ⟨6, by omega⟩).c)
  let proj : (Fin 7 → H3F3) → (((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × Fin 3)) :=
    fun st => ((((st ⟨0, by omega⟩).a, (st ⟨0, by omega⟩).b),
                ((st ⟨1, by omega⟩).a, (st ⟨1, by omega⟩).b),
                ((st ⟨2, by omega⟩).a, (st ⟨2, by omega⟩).b)),
               (((st ⟨0, by omega⟩).c, (st ⟨1, by omega⟩).c), (st ⟨2, by omega⟩).c))
  rw [← listC3_length]
  apply card_filter_eq_mul_reduced F listAB3 listAB3_nodup listAB3_complete
    listC3 listC3_nodup listC3_complete _ (reducedPredMK T Tinv M a) embed proj
  · intro ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ ⟨⟨c0, c1⟩, c2⟩; rfl
  · intro st hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨hfix, _⟩ := hP
    obtain ⟨haff, _⟩ := evalMovie_affine_H3 hA M st
    have hcoord : ∀ j k : Fin 7, moviePerm M j = k →
        (st k).a = (st j).a ∧
        (st k).b = (st j).b ∧
        f3Add (st k).c ((evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st)).1 j).c = (st j).c := by
      intro j k hjk; subst hjk
      obtain ⟨ha, hb, hc⟩ := haff j
      have hj := congrFun hfix j
      rw [hj] at ha hb hc
      exact ⟨ha.symm, hb.symm, hc.symm⟩
    have hc3 := hcoord ⟨3, by omega⟩ ⟨2, by omega⟩ hp3
    have hc4 := hcoord ⟨4, by omega⟩ ⟨1, by omega⟩ hp4
    have hc5 := hcoord ⟨5, by omega⟩ ⟨0, by omega⟩ hp5
    have hc6 := hcoord ⟨6, by omega⟩ ⟨5, by omega⟩ hp6
    have hz : zeroC_H3 st = baseStateMK_H3 (proj st).1 :=
      fin7_eq rfl rfl rfl
        (H3F3.ext_iff.mpr ⟨hc3.1.symm, hc3.2.1.symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨hc4.1.symm, hc4.2.1.symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨hc5.1.symm, hc5.2.1.symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨(hc5.1.trans hc6.1).symm, (hc5.2.1.trans hc6.2.1).symm, rfl⟩)
    have hev_c : ∀ j : Fin 7, ((evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st)).1 j).c =
        ((evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 (proj st).1)).1 j).c :=
      fun j => congrArg (fun p => (p.1 j).c) (congrArg (evalMovie T Tinv H3F3.omegaMix M) hz)
    have h3c := (congrArg (f3Add (st ⟨2, by omega⟩).c) (hev_c ⟨3, by omega⟩)).symm.trans hc3.2.2
    have h4c := (congrArg (f3Add (st ⟨1, by omega⟩).c) (hev_c ⟨4, by omega⟩)).symm.trans hc4.2.2
    have h5c := (congrArg (f3Add (st ⟨0, by omega⟩).c) (hev_c ⟨5, by omega⟩)).symm.trans hc5.2.2
    have h6c := (congrArg (f3Add (st ⟨5, by omega⟩).c) (hev_c ⟨6, by omega⟩)).symm.trans hc6.2.2
    exact fin7_eq
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨hc3.1, hc3.2.1, h3c⟩)
      (H3F3.ext_iff.mpr ⟨hc4.1, hc4.2.1, h4c⟩)
      (H3F3.ext_iff.mpr ⟨hc5.1, hc5.2.1, h5c⟩)
      (H3F3.ext_iff.mpr ⟨hc5.1.trans hc6.1, hc5.2.1.trans hc6.2.1,
        (congrArg (fun x => f3Add x _) h5c).trans h6c⟩)
  · intro r ⟨⟨c0, c1⟩, c2⟩
    let st := embed r ((c0, c1), c2)
    have hz : zeroC_H3 st = baseStateMK_H3 r := fin7_eq rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨haff0, hwt0⟩ := evalMovie_affine_H3 hA M st
    let res := evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 r)
    have hev : evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st) = res :=
      congrArg (evalMovie T Tinv H3F3.omegaMix M) hz
    have hwt : (evalMovie T Tinv H3F3.omegaMix M st).2 = res.2 :=
      hwt0.trans (congrArg Prod.snd hev)
    have haff : ∀ j : Fin 7,
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).a = (st (moviePerm M j)).a ∧
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).b = (st (moviePerm M j)).b ∧
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).c = f3Add (st (moviePerm M j)).c (res.1 j).c :=
      fun j => let ⟨ha, hb, hc⟩ := haff0 j
        ⟨ha, hb, hc.trans (congrArg (f3Add (st (moviePerm M j)).c) (congrArg (fun p => (p.1 j).c) hev))⟩
    have hfix_iff : (evalMovie T Tinv H3F3.omegaMix M st).1 = st ↔
        (f3Add (f3Add (res.1 ⟨0, by omega⟩).c (res.1 ⟨5, by omega⟩).c) (res.1 ⟨6, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨1, by omega⟩).c (res.1 ⟨4, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨2, by omega⟩).c (res.1 ⟨3, by omega⟩).c = ⟨0, by omega⟩) := by
      constructor
      · intro h
        have hc : ∀ j k : Fin 7, moviePerm M j = k → f3Add (st k).c (res.1 j).c = (st j).c := by
          intro j k hjk; subst hjk; have := (haff j).2.2; rw [congrFun h j] at this; exact this.symm
        have h0 := hc ⟨0, by omega⟩ ⟨6, by omega⟩ hp0
        have h1 := hc ⟨1, by omega⟩ ⟨4, by omega⟩ hp1
        have h2 := hc ⟨2, by omega⟩ ⟨3, by omega⟩ hp2
        have h3 := hc ⟨3, by omega⟩ ⟨2, by omega⟩ hp3
        have h4 := hc ⟨4, by omega⟩ ⟨1, by omega⟩ hp4
        have h5 := hc ⟨5, by omega⟩ ⟨0, by omega⟩ hp5
        have h6 := hc ⟨6, by omega⟩ ⟨5, by omega⟩ hp6
        exact ⟨((f3_cycle3_fwd_iff _ _ _ _ _ _).mp ⟨h0, h5, h6⟩).2.2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h1, h4⟩).2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h2, h3⟩).2⟩
      · rintro ⟨hs0, hs1, hs2⟩
        have haff_at : ∀ j k : Fin 7, moviePerm M j = k →
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).a = (st k).a ∧
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).b = (st k).b ∧
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).c = f3Add (st k).c (res.1 j).c := by
          intro j k hjk; subst hjk; exact haff j
        refine fin7_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨0, by omega⟩ ⟨6, by omega⟩ hp0
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle3_fwd_mpr c0 _ _ _ hs0)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨1, by omega⟩ ⟨4, by omega⟩ hp1
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c1 _ _ hs1)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨2, by omega⟩ ⟨3, by omega⟩ hp2
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c2 _ _ hs2)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨3, by omega⟩ ⟨2, by omega⟩ hp3
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨4, by omega⟩ ⟨1, by omega⟩ hp4
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨5, by omega⟩ ⟨0, by omega⟩ hp5
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨6, by omega⟩ ⟨5, by omega⟩ hp6
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
    exact bool_and_congr_iff hfix_iff hwt

theorem stateSum_movieCinquefoil_eq (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix) (a : Fin 3) :
    surfaceStateSum T Tinv H3F3.omegaMix (finiteStatesH3F3 7) movieCinquefoil a =
    27 * (listAB3.filter (reducedPredMK T Tinv movieCinquefoil a)).length :=
  stateSum_MK_fwd_eq T Tinv hA (finiteStatesH3F3 7) movieCinquefoil
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a

/-- Exact Factorization for `invertMovie movieCinquefoil` (cycles `(0 → 5 → 6 → 0)`, `(1 ↔ 4)`, `(2 ↔ 3)`). -/
private theorem stateSum_MK_rev_eq (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix) (F : FiniteStates H3F3 7) (M : Movie 7)
    (hp0 : moviePerm M ⟨0, by omega⟩ = ⟨5, by omega⟩)
    (hp1 : moviePerm M ⟨1, by omega⟩ = ⟨4, by omega⟩)
    (hp2 : moviePerm M ⟨2, by omega⟩ = ⟨3, by omega⟩)
    (hp3 : moviePerm M ⟨3, by omega⟩ = ⟨2, by omega⟩)
    (hp4 : moviePerm M ⟨4, by omega⟩ = ⟨1, by omega⟩)
    (hp5 : moviePerm M ⟨5, by omega⟩ = ⟨6, by omega⟩)
    (hp6 : moviePerm M ⟨6, by omega⟩ = ⟨0, by omega⟩)
    (a : Fin 3) :
    surfaceStateSum T Tinv H3F3.omegaMix F M a =
    27 * (listAB3.filter (reducedPredMK T Tinv M a)).length := by
  unfold surfaceStateSum
  let embed : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) → ((Fin 3 × Fin 3) × Fin 3) → (Fin 7 → H3F3) :=
    fun r ⟨⟨c0, c1⟩, c2⟩ =>
      let s := (evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 r)).1
      fun j => match j.val with
        | 0 => mkH3 r.1 c0
        | 1 => mkH3 r.2.1 c1
        | 2 => mkH3 r.2.2 c2
        | 3 => mkH3 r.2.2 (f3Add c2 (s ⟨3, by omega⟩).c)
        | 4 => mkH3 r.2.1 (f3Add c1 (s ⟨4, by omega⟩).c)
        | 5 => mkH3 r.1 (f3Add (f3Add c0 (s ⟨6, by omega⟩).c) (s ⟨5, by omega⟩).c)
        | _ => mkH3 r.1 (f3Add c0 (s ⟨6, by omega⟩).c)
  let proj : (Fin 7 → H3F3) → (((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × Fin 3)) :=
    fun st => ((((st ⟨0, by omega⟩).a, (st ⟨0, by omega⟩).b),
                ((st ⟨1, by omega⟩).a, (st ⟨1, by omega⟩).b),
                ((st ⟨2, by omega⟩).a, (st ⟨2, by omega⟩).b)),
               (((st ⟨0, by omega⟩).c, (st ⟨1, by omega⟩).c), (st ⟨2, by omega⟩).c))
  rw [← listC3_length]
  apply card_filter_eq_mul_reduced F listAB3 listAB3_nodup listAB3_complete
    listC3 listC3_nodup listC3_complete _ (reducedPredMK T Tinv M a) embed proj
  · intro ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ ⟨⟨c0, c1⟩, c2⟩; rfl
  · intro st hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨hfix, _⟩ := hP
    obtain ⟨haff, _⟩ := evalMovie_affine_H3 hA M st
    have hcoord : ∀ j k : Fin 7, moviePerm M j = k →
        (st k).a = (st j).a ∧
        (st k).b = (st j).b ∧
        f3Add (st k).c ((evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st)).1 j).c = (st j).c := by
      intro j k hjk; subst hjk; obtain ⟨ha, hb, hc⟩ := haff j; rw [congrFun hfix j] at ha hb hc
      exact ⟨ha.symm, hb.symm, hc.symm⟩
    have hc3 := hcoord ⟨3, by omega⟩ ⟨2, by omega⟩ hp3
    have hc4 := hcoord ⟨4, by omega⟩ ⟨1, by omega⟩ hp4
    have hc5 := hcoord ⟨5, by omega⟩ ⟨6, by omega⟩ hp5
    have hc6 := hcoord ⟨6, by omega⟩ ⟨0, by omega⟩ hp6
    have hz : zeroC_H3 st = baseStateMK_H3 (proj st).1 :=
      fin7_eq rfl rfl rfl
        (H3F3.ext_iff.mpr ⟨hc3.1.symm, hc3.2.1.symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨hc4.1.symm, hc4.2.1.symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨(hc6.1.trans hc5.1).symm, (hc6.2.1.trans hc5.2.1).symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨hc6.1.symm, hc6.2.1.symm, rfl⟩)
    have hev_c : ∀ j : Fin 7, ((evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st)).1 j).c =
        ((evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 (proj st).1)).1 j).c :=
      fun j => congrArg (fun p => (p.1 j).c) (congrArg (evalMovie T Tinv H3F3.omegaMix M) hz)
    have h3c := (congrArg (f3Add (st ⟨2, by omega⟩).c) (hev_c ⟨3, by omega⟩)).symm.trans hc3.2.2
    have h4c := (congrArg (f3Add (st ⟨1, by omega⟩).c) (hev_c ⟨4, by omega⟩)).symm.trans hc4.2.2
    have h5c := (congrArg (f3Add (st ⟨6, by omega⟩).c) (hev_c ⟨5, by omega⟩)).symm.trans hc5.2.2
    have h6c := (congrArg (f3Add (st ⟨0, by omega⟩).c) (hev_c ⟨6, by omega⟩)).symm.trans hc6.2.2
    exact fin7_eq
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨hc3.1, hc3.2.1, h3c⟩)
      (H3F3.ext_iff.mpr ⟨hc4.1, hc4.2.1, h4c⟩)
      (H3F3.ext_iff.mpr ⟨hc6.1.trans hc5.1, hc6.2.1.trans hc5.2.1,
        (congrArg (fun x => f3Add x _) h6c).trans h5c⟩)
      (H3F3.ext_iff.mpr ⟨hc6.1, hc6.2.1, h6c⟩)
  · intro r ⟨⟨c0, c1⟩, c2⟩
    let st := embed r ((c0, c1), c2)
    have hz : zeroC_H3 st = baseStateMK_H3 r := fin7_eq rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨haff0, hwt0⟩ := evalMovie_affine_H3 hA M st
    let res := evalMovie T Tinv H3F3.omegaMix M (baseStateMK_H3 r)
    have hev : evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st) = res :=
      congrArg (evalMovie T Tinv H3F3.omegaMix M) hz
    have hwt : (evalMovie T Tinv H3F3.omegaMix M st).2 = res.2 :=
      hwt0.trans (congrArg Prod.snd hev)
    have haff : ∀ j : Fin 7,
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).a = (st (moviePerm M j)).a ∧
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).b = (st (moviePerm M j)).b ∧
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).c = f3Add (st (moviePerm M j)).c (res.1 j).c :=
      fun j => let ⟨ha, hb, hc⟩ := haff0 j
        ⟨ha, hb, hc.trans (congrArg (f3Add (st (moviePerm M j)).c) (congrArg (fun p => (p.1 j).c) hev))⟩
    have hfix_iff : (evalMovie T Tinv H3F3.omegaMix M st).1 = st ↔
        (f3Add (f3Add (res.1 ⟨0, by omega⟩).c (res.1 ⟨5, by omega⟩).c) (res.1 ⟨6, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨1, by omega⟩).c (res.1 ⟨4, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨2, by omega⟩).c (res.1 ⟨3, by omega⟩).c = ⟨0, by omega⟩) := by
      constructor
      · intro h
        have hc : ∀ j k : Fin 7, moviePerm M j = k → f3Add (st k).c (res.1 j).c = (st j).c := by
          intro j k hjk; subst hjk; have := (haff j).2.2; rw [congrFun h j] at this; exact this.symm
        have h0 := hc ⟨0, by omega⟩ ⟨5, by omega⟩ hp0
        have h1 := hc ⟨1, by omega⟩ ⟨4, by omega⟩ hp1
        have h2 := hc ⟨2, by omega⟩ ⟨3, by omega⟩ hp2
        have h3 := hc ⟨3, by omega⟩ ⟨2, by omega⟩ hp3
        have h4 := hc ⟨4, by omega⟩ ⟨1, by omega⟩ hp4
        have h5 := hc ⟨5, by omega⟩ ⟨6, by omega⟩ hp5
        have h6 := hc ⟨6, by omega⟩ ⟨0, by omega⟩ hp6
        exact ⟨((f3_cycle3_rev_iff _ _ _ _ _ _).mp ⟨h0, h5, h6⟩).2.2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h1, h4⟩).2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h2, h3⟩).2⟩
      · rintro ⟨hs0, hs1, hs2⟩
        have haff_at : ∀ j k : Fin 7, moviePerm M j = k →
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).a = (st k).a ∧
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).b = (st k).b ∧
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).c = f3Add (st k).c (res.1 j).c := by
          intro j k hjk; subst hjk; exact haff j
        refine fin7_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨0, by omega⟩ ⟨5, by omega⟩ hp0
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle3_rev_mpr c0 _ _ _ hs0)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨1, by omega⟩ ⟨4, by omega⟩ hp1
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c1 _ _ hs1)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨2, by omega⟩ ⟨3, by omega⟩ hp2
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c2 _ _ hs2)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨3, by omega⟩ ⟨2, by omega⟩ hp3
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨4, by omega⟩ ⟨1, by omega⟩ hp4
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨5, by omega⟩ ⟨6, by omega⟩ hp5
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨6, by omega⟩ ⟨0, by omega⟩ hp6
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
    exact bool_and_congr_iff hfix_iff hwt

theorem stateSum_movieCinquefoilInv_eq (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix) (a : Fin 3) :
    surfaceStateSum T Tinv H3F3.omegaMix (finiteStatesH3F3 7) (invertMovie movieCinquefoil) a =
    27 * (listAB3.filter (reducedPredMK T Tinv (invertMovie movieCinquefoil) a)).length :=
  stateSum_MK_rev_eq T Tinv hA (finiteStatesH3F3 7) (invertMovie movieCinquefoil)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a

/-- Exact Factorization for `movieM6` and `invertMovie movieM6` on `H3F3` (cycles `(0↔1), (2↔5), (3↔4)`). -/
def reducedPredM6_H3 (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (M : Movie 6) (a : Fin 3)
    (r : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : Bool :=
  let res := evalMovie T Tinv H3F3.omegaMix M (baseStateM6_H3 r)
  let s := res.1
  decide (f3Add (s ⟨0, by omega⟩).c (s ⟨1, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (f3Add (s ⟨2, by omega⟩).c (s ⟨5, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (f3Add (s ⟨3, by omega⟩).c (s ⟨4, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (res.2 = a)

/-- Permutation signature `(0↔1)(2↔5)(3↔4)` for `movieM6` and `invertMovie movieM6`
    (expressed as 6 direct equalities to avoid any `Fin 6` match compilation overhead). -/
abbrev IsM6Perm (M : Movie 6) : Prop :=
  moviePerm M ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
  moviePerm M ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
  moviePerm M ⟨2, by omega⟩ = ⟨5, by omega⟩ ∧
  moviePerm M ⟨3, by omega⟩ = ⟨4, by omega⟩ ∧
  moviePerm M ⟨4, by omega⟩ = ⟨3, by omega⟩ ∧
  moviePerm M ⟨5, by omega⟩ = ⟨2, by omega⟩

private theorem stateSum_M6_H3_eq_aux (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix) (F : FiniteStates H3F3 6) (M : Movie 6)
    (hperm : IsM6Perm M) (a : Fin 3) :
    surfaceStateSum T Tinv H3F3.omegaMix F M a =
    27 * (listAB3.filter (reducedPredM6_H3 T Tinv M a)).length := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := hperm
  unfold surfaceStateSum
  let embed : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) → ((Fin 3 × Fin 3) × Fin 3) → (Fin 6 → H3F3) :=
    fun r ⟨⟨c0, c2⟩, c3⟩ =>
      let s := (evalMovie T Tinv H3F3.omegaMix M (baseStateM6_H3 r)).1
      fun j => match j.val with
        | 0 => mkH3 r.1 c0
        | 1 => mkH3 r.1 (f3Add c0 (s ⟨1, by omega⟩).c)
        | 2 => mkH3 r.2.1 c2
        | 3 => mkH3 r.2.2 c3
        | 4 => mkH3 r.2.2 (f3Add c3 (s ⟨4, by omega⟩).c)
        | _ => mkH3 r.2.1 (f3Add c2 (s ⟨5, by omega⟩).c)
  let proj : (Fin 6 → H3F3) → (((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × Fin 3)) :=
    fun st => ((((st ⟨0, by omega⟩).a, (st ⟨0, by omega⟩).b),
                ((st ⟨2, by omega⟩).a, (st ⟨2, by omega⟩).b),
                ((st ⟨3, by omega⟩).a, (st ⟨3, by omega⟩).b)),
               (((st ⟨0, by omega⟩).c, (st ⟨2, by omega⟩).c), (st ⟨3, by omega⟩).c))
  rw [← listC3_length]
  apply card_filter_eq_mul_reduced F listAB3 listAB3_nodup listAB3_complete
    listC3 listC3_nodup listC3_complete _ (reducedPredM6_H3 T Tinv M a) embed proj
  · intro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, _⟩; rfl
  · intro st hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨hfix, _⟩ := hP
    obtain ⟨haff, _⟩ := evalMovie_affine_H3 hA M st
    have hcoord : ∀ j k : Fin 6, moviePerm M j = k →
        (st k).a = (st j).a ∧
        (st k).b = (st j).b ∧
        f3Add (st k).c ((evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st)).1 j).c = (st j).c := by
      intro j k hjk; subst hjk; obtain ⟨ha, hb, hc⟩ := haff j; rw [congrFun hfix j] at ha hb hc
      exact ⟨ha.symm, hb.symm, hc.symm⟩
    have hc1 := hcoord ⟨1, by omega⟩ ⟨0, by omega⟩ hp1
    have hc4 := hcoord ⟨4, by omega⟩ ⟨3, by omega⟩ hp4
    have hc5 := hcoord ⟨5, by omega⟩ ⟨2, by omega⟩ hp5
    have hz : zeroC_H3 st = baseStateM6_H3 (proj st).1 :=
      fin6_eq rfl
        (H3F3.ext_iff.mpr ⟨hc1.1.symm, hc1.2.1.symm, rfl⟩)
        rfl rfl
        (H3F3.ext_iff.mpr ⟨hc4.1.symm, hc4.2.1.symm, rfl⟩)
        (H3F3.ext_iff.mpr ⟨hc5.1.symm, hc5.2.1.symm, rfl⟩)
    have hev_c : ∀ j : Fin 6, ((evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st)).1 j).c =
        ((evalMovie T Tinv H3F3.omegaMix M (baseStateM6_H3 (proj st).1)).1 j).c :=
      fun j => congrArg (fun p => (p.1 j).c) (congrArg (evalMovie T Tinv H3F3.omegaMix M) hz)
    have h1c := (congrArg (f3Add (st ⟨0, by omega⟩).c) (hev_c ⟨1, by omega⟩)).symm.trans hc1.2.2
    have h4c := (congrArg (f3Add (st ⟨3, by omega⟩).c) (hev_c ⟨4, by omega⟩)).symm.trans hc4.2.2
    have h5c := (congrArg (f3Add (st ⟨2, by omega⟩).c) (hev_c ⟨5, by omega⟩)).symm.trans hc5.2.2
    exact fin6_eq
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨hc1.1, hc1.2.1, h1c⟩)
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (H3F3.ext_iff.mpr ⟨hc4.1, hc4.2.1, h4c⟩)
      (H3F3.ext_iff.mpr ⟨hc5.1, hc5.2.1, h5c⟩)
  · intro r ⟨⟨c0, c2⟩, c3⟩
    let st := embed r ((c0, c2), c3)
    have hz : zeroC_H3 st = baseStateM6_H3 r := fin6_eq rfl rfl rfl rfl rfl rfl
    obtain ⟨haff0, hwt0⟩ := evalMovie_affine_H3 hA M st
    let res := evalMovie T Tinv H3F3.omegaMix M (baseStateM6_H3 r)
    have hev : evalMovie T Tinv H3F3.omegaMix M (zeroC_H3 st) = res :=
      congrArg (evalMovie T Tinv H3F3.omegaMix M) hz
    have hwt : (evalMovie T Tinv H3F3.omegaMix M st).2 = res.2 :=
      hwt0.trans (congrArg Prod.snd hev)
    have haff : ∀ j : Fin 6,
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).a = (st (moviePerm M j)).a ∧
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).b = (st (moviePerm M j)).b ∧
        ((evalMovie T Tinv H3F3.omegaMix M st).1 j).c = f3Add (st (moviePerm M j)).c (res.1 j).c :=
      fun j => let ⟨ha, hb, hc⟩ := haff0 j
        ⟨ha, hb, hc.trans (congrArg (f3Add (st (moviePerm M j)).c) (congrArg (fun p => (p.1 j).c) hev))⟩
    have hfix_iff : (evalMovie T Tinv H3F3.omegaMix M st).1 = st ↔
        (f3Add (res.1 ⟨0, by omega⟩).c (res.1 ⟨1, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨2, by omega⟩).c (res.1 ⟨5, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨3, by omega⟩).c (res.1 ⟨4, by omega⟩).c = ⟨0, by omega⟩) := by
      constructor
      · intro h
        have hc : ∀ j k : Fin 6, moviePerm M j = k → f3Add (st k).c (res.1 j).c = (st j).c := by
          intro j k hjk; subst hjk; have := (haff j).2.2; rw [congrFun h j] at this; exact this.symm
        have h0 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ hp0
        have h1 := hc ⟨1, by omega⟩ ⟨0, by omega⟩ hp1
        have h2 := hc ⟨2, by omega⟩ ⟨5, by omega⟩ hp2
        have h3 := hc ⟨3, by omega⟩ ⟨4, by omega⟩ hp3
        have h4 := hc ⟨4, by omega⟩ ⟨3, by omega⟩ hp4
        have h5 := hc ⟨5, by omega⟩ ⟨2, by omega⟩ hp5
        exact ⟨((f3_cycle2_iff _ _ _ _).mp ⟨h0, h1⟩).2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h2, h5⟩).2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h3, h4⟩).2⟩
      · rintro ⟨hs0, hs1, hs2⟩
        have haff_at : ∀ j k : Fin 6, moviePerm M j = k →
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).a = (st k).a ∧
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).b = (st k).b ∧
            ((evalMovie T Tinv H3F3.omegaMix M st).1 j).c = f3Add (st k).c (res.1 j).c := by
          intro j k hjk; subst hjk; exact haff j
        refine fin6_eq ?_ ?_ ?_ ?_ ?_ ?_
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨0, by omega⟩ ⟨1, by omega⟩ hp0
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c0 _ _ hs0)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨1, by omega⟩ ⟨0, by omega⟩ hp1
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨2, by omega⟩ ⟨5, by omega⟩ hp2
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c2 _ _ hs1)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨3, by omega⟩ ⟨4, by omega⟩ hp3
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c3 _ _ hs2)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨4, by omega⟩ ⟨3, by omega⟩ hp4
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨5, by omega⟩ ⟨2, by omega⟩ hp5
          exact H3F3.ext_iff.mpr ⟨ha, hb, hc⟩
    exact bool_and_congr_iff hfix_iff hwt

theorem stateSum_M6_H3_eq (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix) (M : Movie 6)
    (hperm : IsM6Perm M) (a : Fin 3) :
    surfaceStateSum T Tinv H3F3.omegaMix (finiteStatesH3F3 6) M a =
    27 * (listAB3.filter (reducedPredM6_H3 T Tinv M a)).length :=
  stateSum_M6_H3_eq_aux T Tinv hA (finiteStatesH3F3 6) M hperm a

/-- Exact Factorization for `movieM6` on abelian twin `AbF3`. -/
def reducedPredM6_Ab (T Tinv : AbF3 × AbF3 × AbF3 → AbF3 × AbF3 × AbF3)
    (M : Movie 6) (a : Fin 3)
    (r : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : Bool :=
  let res := evalMovie T Tinv AbF3.omegaMix M (baseStateM6_Ab r)
  let s := res.1
  decide (f3Add (s ⟨0, by omega⟩).c (s ⟨1, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (f3Add (s ⟨2, by omega⟩).c (s ⟨5, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (f3Add (s ⟨3, by omega⟩).c (s ⟨4, by omega⟩).c = ⟨0, by omega⟩) &&
  decide (res.2 = a)

private theorem stateSum_M6_Ab_eq_aux (T Tinv : AbF3 × AbF3 × AbF3 → AbF3 × AbF3 × AbF3)
    (hA : IsAffineAb T Tinv AbF3.omegaMix) (F : FiniteStates AbF3 6) (M : Movie 6)
    (hperm : IsM6Perm M) (a : Fin 3) :
    surfaceStateSum T Tinv AbF3.omegaMix F M a =
    27 * (listAB3.filter (reducedPredM6_Ab T Tinv M a)).length := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := hperm
  unfold surfaceStateSum
  let embed : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) → ((Fin 3 × Fin 3) × Fin 3) → (Fin 6 → AbF3) :=
    fun r ⟨⟨c0, c2⟩, c3⟩ =>
      let s := (evalMovie T Tinv AbF3.omegaMix M (baseStateM6_Ab r)).1
      fun j => match j.val with
        | 0 => mkAb r.1 c0
        | 1 => mkAb r.1 (f3Add c0 (s ⟨1, by omega⟩).c)
        | 2 => mkAb r.2.1 c2
        | 3 => mkAb r.2.2 c3
        | 4 => mkAb r.2.2 (f3Add c3 (s ⟨4, by omega⟩).c)
        | _ => mkAb r.2.1 (f3Add c2 (s ⟨5, by omega⟩).c)
  let proj : (Fin 6 → AbF3) → (((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × Fin 3)) :=
    fun st => ((((st ⟨0, by omega⟩).a, (st ⟨0, by omega⟩).b),
                ((st ⟨2, by omega⟩).a, (st ⟨2, by omega⟩).b),
                ((st ⟨3, by omega⟩).a, (st ⟨3, by omega⟩).b)),
               (((st ⟨0, by omega⟩).c, (st ⟨2, by omega⟩).c), (st ⟨3, by omega⟩).c))
  rw [← listC3_length]
  apply card_filter_eq_mul_reduced F listAB3 listAB3_nodup listAB3_complete
    listC3 listC3_nodup listC3_complete _ (reducedPredM6_Ab T Tinv M a) embed proj
  · intro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, _⟩; rfl
  · intro st hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨hfix, _⟩ := hP
    obtain ⟨haff, _⟩ := evalMovie_affine_Ab hA M st
    have hcoord : ∀ j k : Fin 6, moviePerm M j = k →
        (st k).a = (st j).a ∧
        (st k).b = (st j).b ∧
        f3Add (st k).c ((evalMovie T Tinv AbF3.omegaMix M (zeroC_Ab st)).1 j).c = (st j).c := by
      intro j k hjk; subst hjk; obtain ⟨ha, hb, hc⟩ := haff j; rw [congrFun hfix j] at ha hb hc
      exact ⟨ha.symm, hb.symm, hc.symm⟩
    have hc1 := hcoord ⟨1, by omega⟩ ⟨0, by omega⟩ hp1
    have hc4 := hcoord ⟨4, by omega⟩ ⟨3, by omega⟩ hp4
    have hc5 := hcoord ⟨5, by omega⟩ ⟨2, by omega⟩ hp5
    have hz : zeroC_Ab st = baseStateM6_Ab (proj st).1 :=
      fin6_eq rfl
        (AbF3.ext_iff.mpr ⟨hc1.1.symm, hc1.2.1.symm, rfl⟩)
        rfl rfl
        (AbF3.ext_iff.mpr ⟨hc4.1.symm, hc4.2.1.symm, rfl⟩)
        (AbF3.ext_iff.mpr ⟨hc5.1.symm, hc5.2.1.symm, rfl⟩)
    have hev_c : ∀ j : Fin 6, ((evalMovie T Tinv AbF3.omegaMix M (zeroC_Ab st)).1 j).c =
        ((evalMovie T Tinv AbF3.omegaMix M (baseStateM6_Ab (proj st).1)).1 j).c :=
      fun j => congrArg (fun p => (p.1 j).c) (congrArg (evalMovie T Tinv AbF3.omegaMix M) hz)
    have h1c := (congrArg (f3Add (st ⟨0, by omega⟩).c) (hev_c ⟨1, by omega⟩)).symm.trans hc1.2.2
    have h4c := (congrArg (f3Add (st ⟨3, by omega⟩).c) (hev_c ⟨4, by omega⟩)).symm.trans hc4.2.2
    have h5c := (congrArg (f3Add (st ⟨2, by omega⟩).c) (hev_c ⟨5, by omega⟩)).symm.trans hc5.2.2
    exact fin6_eq
      (AbF3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (AbF3.ext_iff.mpr ⟨hc1.1, hc1.2.1, h1c⟩)
      (AbF3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (AbF3.ext_iff.mpr ⟨rfl, rfl, rfl⟩)
      (AbF3.ext_iff.mpr ⟨hc4.1, hc4.2.1, h4c⟩)
      (AbF3.ext_iff.mpr ⟨hc5.1, hc5.2.1, h5c⟩)
  · intro r ⟨⟨c0, c2⟩, c3⟩
    let st := embed r ((c0, c2), c3)
    have hz : zeroC_Ab st = baseStateM6_Ab r := fin6_eq rfl rfl rfl rfl rfl rfl
    obtain ⟨haff0, hwt0⟩ := evalMovie_affine_Ab hA M st
    let res := evalMovie T Tinv AbF3.omegaMix M (baseStateM6_Ab r)
    have hev : evalMovie T Tinv AbF3.omegaMix M (zeroC_Ab st) = res :=
      congrArg (evalMovie T Tinv AbF3.omegaMix M) hz
    have hwt : (evalMovie T Tinv AbF3.omegaMix M st).2 = res.2 :=
      hwt0.trans (congrArg Prod.snd hev)
    have haff : ∀ j : Fin 6,
        ((evalMovie T Tinv AbF3.omegaMix M st).1 j).a = (st (moviePerm M j)).a ∧
        ((evalMovie T Tinv AbF3.omegaMix M st).1 j).b = (st (moviePerm M j)).b ∧
        ((evalMovie T Tinv AbF3.omegaMix M st).1 j).c = f3Add (st (moviePerm M j)).c (res.1 j).c :=
      fun j => let ⟨ha, hb, hc⟩ := haff0 j
        ⟨ha, hb, hc.trans (congrArg (f3Add (st (moviePerm M j)).c) (congrArg (fun p => (p.1 j).c) hev))⟩
    have hfix_iff : (evalMovie T Tinv AbF3.omegaMix M st).1 = st ↔
        (f3Add (res.1 ⟨0, by omega⟩).c (res.1 ⟨1, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨2, by omega⟩).c (res.1 ⟨5, by omega⟩).c = ⟨0, by omega⟩ ∧
         f3Add (res.1 ⟨3, by omega⟩).c (res.1 ⟨4, by omega⟩).c = ⟨0, by omega⟩) := by
      constructor
      · intro h
        have hc : ∀ j k : Fin 6, moviePerm M j = k → f3Add (st k).c (res.1 j).c = (st j).c := by
          intro j k hjk; subst hjk; have := (haff j).2.2; rw [congrFun h j] at this; exact this.symm
        have h0 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ hp0
        have h1 := hc ⟨1, by omega⟩ ⟨0, by omega⟩ hp1
        have h2 := hc ⟨2, by omega⟩ ⟨5, by omega⟩ hp2
        have h3 := hc ⟨3, by omega⟩ ⟨4, by omega⟩ hp3
        have h4 := hc ⟨4, by omega⟩ ⟨3, by omega⟩ hp4
        have h5 := hc ⟨5, by omega⟩ ⟨2, by omega⟩ hp5
        exact ⟨((f3_cycle2_iff _ _ _ _).mp ⟨h0, h1⟩).2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h2, h5⟩).2,
               ((f3_cycle2_iff _ _ _ _).mp ⟨h3, h4⟩).2⟩
      · rintro ⟨hs0, hs1, hs2⟩
        have haff_at : ∀ j k : Fin 6, moviePerm M j = k →
            ((evalMovie T Tinv AbF3.omegaMix M st).1 j).a = (st k).a ∧
            ((evalMovie T Tinv AbF3.omegaMix M st).1 j).b = (st k).b ∧
            ((evalMovie T Tinv AbF3.omegaMix M st).1 j).c = f3Add (st k).c (res.1 j).c := by
          intro j k hjk; subst hjk; exact haff j
        refine fin6_eq ?_ ?_ ?_ ?_ ?_ ?_
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨0, by omega⟩ ⟨1, by omega⟩ hp0
          exact AbF3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c0 _ _ hs0)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨1, by omega⟩ ⟨0, by omega⟩ hp1
          exact AbF3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨2, by omega⟩ ⟨5, by omega⟩ hp2
          exact AbF3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c2 _ _ hs1)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨3, by omega⟩ ⟨4, by omega⟩ hp3
          exact AbF3.ext_iff.mpr ⟨ha, hb, hc.trans (f3_cycle2_mpr c3 _ _ hs2)⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨4, by omega⟩ ⟨3, by omega⟩ hp4
          exact AbF3.ext_iff.mpr ⟨ha, hb, hc⟩
        · obtain ⟨ha, hb, hc⟩ := haff_at ⟨5, by omega⟩ ⟨2, by omega⟩ hp5
          exact AbF3.ext_iff.mpr ⟨ha, hb, hc⟩
    exact bool_and_congr_iff hfix_iff hwt

theorem stateSum_M6_Ab_eq (T Tinv : AbF3 × AbF3 × AbF3 → AbF3 × AbF3 × AbF3)
    (hA : IsAffineAb T Tinv AbF3.omegaMix) (M : Movie 6)
    (hperm : IsM6Perm M) (a : Fin 3) :
    surfaceStateSum T Tinv AbF3.omegaMix (finiteStatesAbF3 6) M a =
    27 * (listAB3.filter (reducedPredM6_Ab T Tinv M a)).length :=
  stateSum_M6_Ab_eq_aux T Tinv hA (finiteStatesAbF3 6) M hperm a

/-- Exact proof that on every fixed point of `movieM6Triv`, the accumulated weight vanishes identically,
    so `surfaceStateSum (Theta 1 1) (Theta (-1) (-1)) omegaMix (finiteStatesH3F3 6) movieM6Triv a = 0`
    for all `a ≠ 0`! -/
private theorem stateSum_M6Triv_nonzero_eq_zero_aux
    (T Tinv : H3F3 × H3F3 × H3F3 → H3F3 × H3F3 × H3F3)
    (hA : IsAffineH3 T Tinv H3F3.omegaMix)
    (hinv_om : ∀ x y z : H3F3, H3F3.omegaMix (Tinv (x, y, z)) = H3F3.omegaMix (x, y, z))
    (F : FiniteStates H3F3 6) (a : Fin 3) (ha : a ≠ ⟨0, by decide⟩) :
    surfaceStateSum T Tinv H3F3.omegaMix F movieM6Triv a = 0 := by
  unfold surfaceStateSum
  have hp0 : moviePerm movieM6Triv (0 : Fin 6) = (5 : Fin 6) := by decide
  have hp1 : moviePerm movieM6Triv (1 : Fin 6) = (4 : Fin 6) := by decide
  have hp2 : moviePerm movieM6Triv (2 : Fin 6) = (3 : Fin 6) := by decide
  have hwt_triv : ∀ s : Fin 6 → H3F3,
      (evalMovie T Tinv H3F3.omegaMix movieM6Triv s).2 =
      f3Add (H3F3.omegaMix (s (0 : Fin 6), s (1 : Fin 6), s (2 : Fin 6)))
        (f3Neg (H3F3.omegaMix (Tinv (s (5 : Fin 6), s (4 : Fin 6), s (3 : Fin 6))))) := by
    intro s
    have h3 : (evalStep T Tinv H3F3.omegaMix (.r3 0 (by decide)) s).1 (3 : Fin 6) = s (3 : Fin 6) := rfl
    have h4 : (evalStep T Tinv H3F3.omegaMix (.r3 0 (by decide)) s).1 (4 : Fin 6) = s (4 : Fin 6) := rfl
    have h5 : (evalStep T Tinv H3F3.omegaMix (.r3 0 (by decide)) s).1 (5 : Fin 6) = s (5 : Fin 6) := rfl
    dsimp only [movieM6Triv, evalMovie, evalStep,
      AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3]
    change f3Add (H3F3.omegaMix (s (0 : Fin 6), s (1 : Fin 6), s (2 : Fin 6)))
      (f3Add (f3Neg (H3F3.omegaMix (Tinv (
        (evalStep T Tinv H3F3.omegaMix (.r3 0 (by decide)) s).1 (5 : Fin 6),
        (evalStep T Tinv H3F3.omegaMix (.r3 0 (by decide)) s).1 (4 : Fin 6),
        (evalStep T Tinv H3F3.omegaMix (.r3 0 (by decide)) s).1 (3 : Fin 6)))))
        (f3Add ⟨0, by decide⟩ ⟨0, by decide⟩)) = _
    rw [h3, h4, h5, f3Zero_add, f3Add_zero]
  have hfalse : ∀ st : Fin 6 → H3F3,
      (decide ((evalMovie T Tinv H3F3.omegaMix movieM6Triv st).1 = st) &&
       decide ((evalMovie T Tinv H3F3.omegaMix movieM6Triv st).2 = a)) = false := by
    intro st
    by_cases hfix : (evalMovie T Tinv H3F3.omegaMix movieM6Triv st).1 = st
    · have haff := (evalMovie_affine_H3 hA movieM6Triv st).1
      have hcoord : ∀ j k : Fin 6, moviePerm movieM6Triv j = k → (st j).a = (st k).a ∧ (st j).b = (st k).b := by
        intro j k hjk; subst hjk; obtain ⟨ha, hb, _⟩ := haff j; rw [congrFun hfix j] at ha hb; exact ⟨ha, hb⟩
      have h0 := hcoord (0 : Fin 6) (5 : Fin 6) hp0
      have h1 := hcoord (1 : Fin 6) (4 : Fin 6) hp1
      have h2 := hcoord (2 : Fin 6) (3 : Fin 6) hp2
      have hstep :
          H3F3.omegaMix (Tinv (st (5 : Fin 6), st (4 : Fin 6), st (3 : Fin 6))) =
          H3F3.omegaMix (st (0 : Fin 6), st (1 : Fin 6), st (2 : Fin 6)) := by
        rw [hinv_om]
        unfold H3F3.omegaMix H3F3.starVal
        rw [← h0.1, ← h0.2, ← h1.1, ← h2.1]
      have hwt : (evalMovie T Tinv H3F3.omegaMix movieM6Triv st).2 = ⟨0, by decide⟩ := by
        rw [hwt_triv st, hstep, f3Add_neg]
      have hne : (evalMovie T Tinv H3F3.omegaMix movieM6Triv st).2 ≠ a := by
        rw [hwt]; exact fun h => ha h.symm
      rw [decide_eq_true hfix, decide_eq_false hne]; rfl
    · rw [decide_eq_false hfix]; rfl
  have hnil : ∀ (l : List (Fin 6 → H3F3)) (P : (Fin 6 → H3F3) → Bool),
      (∀ x, P x = false) → l.filter P = [] := by
    intro l P hP; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.filter_cons, hP x, ih]
  rw [hnil F.all _ hfalse]; rfl

theorem stateSum_M6Triv_nonzero_eq_zero (a : Fin 3) (ha : a ≠ ⟨0, by omega⟩) :
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 6) movieM6Triv a = 0 := by
  rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun]
  exact stateSum_M6Triv_nonzero_eq_zero_aux h3T11 h3T11Inv isAffineH3_T11
    (fun _ _ _ => rfl) (finiteStatesH3F3 6) a ha

end FastReduction

/-! ## Section 4: Pure-Kernel `F3` Accelerator & 4D Topological Separation Theorems (ZERO `native_decide`) -/

section KernelF3

/-- 3-constructor enum isomorphic to `Fin 3` for instantaneous pure-kernel `rfl` reduction
    (zero `Nat.mod`, zero closures, zero `native_decide`). -/
inductive F3 where
  | z0 | z1 | z2
  deriving DecidableEq

def F3.add : F3 → F3 → F3
  | .z0, y => y | x, .z0 => x
  | .z1, .z1 => .z2 | .z1, .z2 => .z0
  | .z2, .z1 => .z0 | .z2, .z2 => .z1

def F3.neg : F3 → F3
  | .z0 => .z0 | .z1 => .z2 | .z2 => .z1

def F3.mul : F3 → F3 → F3
  | .z0, _ => .z0 | _, .z0 => .z0
  | .z1, y => y | x, .z1 => x
  | .z2, .z2 => .z1

def F3.beq : F3 → F3 → Bool
  | .z0, .z0 | .z1, .z1 | .z2, .z2 => true
  | _, _ => false

def F3.toFin3 : F3 → Fin 3
  | .z0 => ⟨0, by omega⟩ | .z1 => ⟨1, by omega⟩ | .z2 => ⟨2, by omega⟩

private theorem F3.toFin3_add (x y : F3) : f3Add x.toFin3 y.toFin3 = (x.add y).toFin3 := by
  cases x <;> cases y <;> rfl

private theorem F3.toFin3_neg (x : F3) : f3Neg x.toFin3 = x.neg.toFin3 := by
  cases x <;> rfl

private theorem F3.toFin3_mul (x y : F3) : f3Mul x.toFin3 y.toFin3 = (x.mul y).toFin3 := by
  cases x <;> cases y <;> rfl

private theorem F3.decide_toFin3_eq (x y : F3) : decide (x.toFin3 = y.toFin3) = x.beq y := by
  cases x <;> cases y <;> rfl

abbrev E3 := F3 × F3 × F3
abbrev AB3F := (F3 × F3) × (F3 × F3) × (F3 × F3)

def toFin3AB (p : F3 × F3) : Fin 3 × Fin 3 := (p.1.toFin3, p.2.toFin3)
def toFin3AB3 (r : AB3F) : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) :=
  (toFin3AB r.1, toFin3AB r.2.1, toFin3AB r.2.2)

def listF3E : List F3 := [.z0, .z1, .z2]
def listABE : List (F3 × F3) := listProd listF3E listF3E
def listAB3E : List AB3F := listProd listABE (listProd listABE listABE)

private theorem listAB3_eq_map : listAB3 = listAB3E.map toFin3AB3 := by
  -- Both are 729-element products of `[0, 1, 2]`; prove structurally via listProd_map!
  have hmapProd : ∀ {α β α' β' : Type} (f : α → α') (g : β → β') (la : List α) (lb : List β),
      listProd (la.map f) (lb.map g) = (listProd la lb).map (fun p => (f p.1, g p.2)) := by
    intro α β α' β' f g la lb
    induction la with
    | nil => rfl
    | cons a xs ih =>
      simp only [listProd, List.map_cons, List.flatMap_cons, List.map_append, List.map_map] at ih ⊢
      rw [ih]; rfl
  have hf3 : listF3 = listF3E.map F3.toFin3 := rfl
  have hab : listAB = listABE.map toFin3AB := by
    unfold listAB listABE; rw [hf3, hmapProd]; rfl
  unfold listAB3 listAB3E
  rw [hab, hmapProd, hmapProd]
  rfl

private theorem filter_length_map_eq {α β : Type} (f : α → β) (l : List α)
    (P : β → Bool) (Q : α → Bool) (h : ∀ x, P (f x) = Q x) :
    ((l.map f).filter P).length = (l.filter Q).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, h x]
    cases Q x <;> simp [ih]

def starE (x y : E3) : F3 := (x.1.add x.2.1).mul y.1
def omE (x y z : E3) : F3 := (starE x z).add ((starE x y).mul (starE x y))
def dPhi1E (x y z : E3) : F3 := (starE y x).add (starE x z).neg
def dPhi2E_H3 (x y z : E3) : F3 :=
  ((y.1.mul x.2.1).add (x.1.mul y.2.1).neg).add ((starE x z).add (starE x y).neg)
def dPsi2E_H3 (x y z : E3) : F3 :=
  ((y.1.mul z.2.1.neg).add (z.1.neg.mul y.2.1).neg).add ((starE x z).add (starE y z).neg)
def dPsi3E (x y z : E3) : F3 := (starE z y).add (starE x z).neg
def dPhi2E_Ab (x y z : E3) : F3 := (starE x z).add (starE x y).neg
def dPsi2E_Ab (x y z : E3) : F3 := (starE x z).add (starE y z).neg

def h3T11E (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z)),
   (y.1, y.2.1, y.2.2.add ((dPhi2E_H3 x y z).add (dPsi2E_H3 x y z))),
   (z.1, z.2.1, z.2.2.add (dPsi3E x y z)))

def h3T11InvE (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z).neg),
   (y.1, y.2.1, y.2.2.add ((dPhi2E_H3 x y z).neg.add (dPsi2E_H3 x y z).neg)),
   (z.1, z.2.1, z.2.2.add (dPsi3E x y z).neg))

def h3T10E (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z)),
   (y.1, y.2.1, y.2.2.add (dPhi2E_H3 x y z)),
   z)

def h3T10InvE (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z).neg),
   (y.1, y.2.1, y.2.2.add (dPhi2E_H3 x y z).neg),
   z)

def abT11E (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z)),
   (y.1, y.2.1, y.2.2.add ((dPhi2E_Ab x y z).add (dPsi2E_Ab x y z))),
   (z.1, z.2.1, z.2.2.add (dPsi3E x y z)))

def abT11InvE (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z).neg),
   (y.1, y.2.1, y.2.2.add ((dPhi2E_Ab x y z).neg.add (dPsi2E_Ab x y z).neg)),
   (z.1, z.2.1, z.2.2.add (dPsi3E x y z).neg))

def abT10E (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z)),
   (y.1, y.2.1, y.2.2.add (dPhi2E_Ab x y z)),
   z)

def abT10InvE (x y z : E3) : E3 × E3 × E3 :=
  ((x.1, x.2.1, x.2.2.add (dPhi1E x y z).neg),
   (y.1, y.2.1, y.2.2.add (dPhi2E_Ab x y z).neg),
   z)

def toH3 (e : E3) : H3F3 := ⟨e.1.toFin3, e.2.1.toFin3, e.2.2.toFin3⟩
def toAb (e : E3) : AbF3 := ⟨e.1.toFin3, e.2.1.toFin3, e.2.2.toFin3⟩

private theorem omE_H3 (x y z : E3) : H3F3.omegaMix (toH3 x, toH3 y, toH3 z) = (omE x y z).toFin3 := by
  simp only [H3F3.omegaMix, H3F3.starVal, toH3, omE, starE, F3.toFin3_add, F3.toFin3_mul]

private theorem omE_Ab (x y z : E3) : AbF3.omegaMix (toAb x, toAb y, toAb z) = (omE x y z).toFin3 := by
  simp only [AbF3.omegaMix, AbF3.starVal, toAb, omE, starE, F3.toFin3_add, F3.toFin3_mul]

private theorem h3T11E_eq (x y z : E3) :
    h3T11 (toH3 x, toH3 y, toH3 z) =
    let t := h3T11E x y z; (toH3 t.1, toH3 t.2.1, toH3 t.2.2) := by
  simp only [h3T11, h3T11E, toH3, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.dPsi2_c, H3F3.dPsi3_c, H3F3.starVal,
    dPhi1E, dPhi2E_H3, dPsi2E_H3, dPsi3E, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem h3T11InvE_eq (x y z : E3) :
    h3T11Inv (toH3 x, toH3 y, toH3 z) =
    let t := h3T11InvE x y z; (toH3 t.1, toH3 t.2.1, toH3 t.2.2) := by
  simp only [h3T11Inv, h3T11InvE, toH3, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.dPsi2_c, H3F3.dPsi3_c, H3F3.starVal,
    dPhi1E, dPhi2E_H3, dPsi2E_H3, dPsi3E, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem h3T10E_eq (x y z : E3) :
    h3T10 (toH3 x, toH3 y, toH3 z) =
    let t := h3T10E x y z; (toH3 t.1, toH3 t.2.1, toH3 t.2.2) := by
  simp only [h3T10, h3T10E, toH3, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.starVal,
    dPhi1E, dPhi2E_H3, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem h3T10InvE_eq (x y z : E3) :
    h3T10Inv (toH3 x, toH3 y, toH3 z) =
    let t := h3T10InvE x y z; (toH3 t.1, toH3 t.2.1, toH3 t.2.2) := by
  simp only [h3T10Inv, h3T10InvE, toH3, H3F3.dPhi1_c, H3F3.dPhi2_c, H3F3.starVal,
    dPhi1E, dPhi2E_H3, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem abT11E_eq (x y z : E3) :
    abT11 (toAb x, toAb y, toAb z) =
    let t := abT11E x y z; (toAb t.1, toAb t.2.1, toAb t.2.2) := by
  simp only [abT11, abT11E, toAb, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.dPsi2_c, AbF3.dPsi3_c, AbF3.starVal,
    dPhi1E, dPhi2E_Ab, dPsi2E_Ab, dPsi3E, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem abT11InvE_eq (x y z : E3) :
    abT11Inv (toAb x, toAb y, toAb z) =
    let t := abT11InvE x y z; (toAb t.1, toAb t.2.1, toAb t.2.2) := by
  simp only [abT11Inv, abT11InvE, toAb, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.dPsi2_c, AbF3.dPsi3_c, AbF3.starVal,
    dPhi1E, dPhi2E_Ab, dPsi2E_Ab, dPsi3E, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem abT10E_eq (x y z : E3) :
    abT10 (toAb x, toAb y, toAb z) =
    let t := abT10E x y z; (toAb t.1, toAb t.2.1, toAb t.2.2) := by
  simp only [abT10, abT10E, toAb, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.starVal,
    dPhi1E, dPhi2E_Ab, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

private theorem abT10InvE_eq (x y z : E3) :
    abT10Inv (toAb x, toAb y, toAb z) =
    let t := abT10InvE x y z; (toAb t.1, toAb t.2.1, toAb t.2.2) := by
  simp only [abT10Inv, abT10InvE, toAb, AbF3.dPhi1_c, AbF3.dPhi2_c, AbF3.starVal,
    dPhi1E, dPhi2E_Ab, starE, F3.toFin3_add, F3.toFin3_neg, F3.toFin3_mul]

/-- Flat strict-`match` `F3` weight evaluators returning `Option F3` (evaluates each triple point
    EXACTLY ONCE in Lean's call-by-name kernel — zero exponential re-evaluation!). -/
def fastWeightMK (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (r : AB3F) : Option F3 :=
  match r with
  | ((a0, b0), (a1, b1), (a2, b2)) =>
    let s0 : E3 := (a0, b0, .z0)
    let s1 : E3 := (a1, b1, .z0)
    let s2 : E3 := (a2, b2, .z0)
    match T s2 s1 s0 with
    | (x0, x1, x2) =>
      match T s1 s2 x2 with
      | (y0, y1, y2) =>
        match Ti s0 x0 y0 with
        | (c0, c1, c2) =>
          match Ti c0 x1 y1 with
          | (d0, d1, d2) =>
            if ((d0.2.2.add s0.2.2).add y2.2.2).beq .z0 &&
               (d1.2.2.add c2.2.2).beq .z0 &&
               (d2.2.2.add c1.2.2).beq .z0 then
              some ((omE s2 s1 s0).add ((omE s1 s2 x2).add (((omE c0 c1 c2).neg).add (omE d0 d1 d2).neg)))
            else none

def fastWeightMKInv (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (r : AB3F) : Option F3 :=
  match r with
  | ((a0, b0), (a1, b1), (a2, b2)) =>
    let s0 : E3 := (a0, b0, .z0)
    let s1 : E3 := (a1, b1, .z0)
    let s2 : E3 := (a2, b2, .z0)
    match T s0 s1 s2 with
    | (x0, x1, x2) =>
      match T x0 s2 s1 with
      | (y0, y1, y2) =>
        match Ti y2 x2 s0 with
        | (c0, c1, c2) =>
          match Ti y1 x1 c2 with
          | (d0, d1, d2) =>
            if ((s0.2.2.add d2.2.2).add y0.2.2).beq .z0 &&
               (c0.2.2.add d1.2.2).beq .z0 &&
               (d0.2.2.add c1.2.2).beq .z0 then
              some ((omE s0 s1 s2).add ((omE x0 s2 s1).add (((omE c0 c1 c2).neg).add (omE d0 d1 d2).neg)))
            else none

def fastWeightM6 (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (r : AB3F) : Option F3 :=
  match r with
  | ((a0, b0), (a1, b1), (a2, b2)) =>
    let s0 : E3 := (a0, b0, .z0)
    let s1 : E3 := (a1, b1, .z0)
    let s2 : E3 := (a2, b2, .z0)
    match T s0 s0 s1 with
    | (u0, u1, u2) =>
      match Ti s1 s2 s2 with
      | (v0, v1, v2) =>
        if (u1.2.2.add u0.2.2).beq .z0 &&
           (v0.2.2.add u2.2.2).beq .z0 &&
           (v1.2.2.add v2.2.2).beq .z0 then
          some ((omE s0 s0 s1).add (omE v0 v1 v2).neg)
        else none

def fastWeightM6Inv (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (r : AB3F) : Option F3 :=
  match r with
  | ((a0, b0), (a1, b1), (a2, b2)) =>
    let s0 : E3 := (a0, b0, .z0)
    let s1 : E3 := (a1, b1, .z0)
    let s2 : E3 := (a2, b2, .z0)
    match T s1 s2 s2 with
    | (u0, u1, u2) =>
      match Ti s0 s0 s1 with
      | (v0, v1, v2) =>
        if (v0.2.2.add v1.2.2).beq .z0 &&
           (v2.2.2.add u0.2.2).beq .z0 &&
           (u2.2.2.add u1.2.2).beq .z0 then
          some ((omE s1 s2 s2).add (omE v0 v1 v2).neg)
        else none

def matchOptWeight (w : F3) : Option F3 → Bool
  | none => false
  | some u => u.beq w

def fastPredMK (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (w : F3) (r : AB3F) : Bool :=
  matchOptWeight w (fastWeightMK T Ti r)

def fastPredMKInv (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (w : F3) (r : AB3F) : Bool :=
  matchOptWeight w (fastWeightMKInv T Ti r)

def fastPredM6 (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (w : F3) (r : AB3F) : Bool :=
  matchOptWeight w (fastWeightM6 T Ti r)

def fastPredM6Inv (T Ti : E3 → E3 → E3 → E3 × E3 × E3) (w : F3) (r : AB3F) : Bool :=
  matchOptWeight w (fastWeightM6Inv T Ti r)

/-- Depth-6 tree-fold 3-weight counter over `F3^6` (729 leaves, recursion depth 6, ZERO `maxRecDepth` issues!). -/
def add3 (p q : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

def optTo3 : Option F3 → Nat × Nat × Nat
  | none => (0, 0, 0)
  | some .z0 => (1, 0, 0)
  | some .z1 => (0, 1, 0)
  | some .z2 => (0, 0, 1)

def sumF3 (g : F3 → Nat × Nat × Nat) : Nat × Nat × Nat :=
  add3 (g .z0) (add3 (g .z1) (g .z2))

def sumABE (g : F3 × F3 → Nat × Nat × Nat) : Nat × Nat × Nat :=
  sumF3 fun a => sumF3 fun b => g (a, b)

def sumAB3E (f : AB3F → Option F3) : Nat × Nat × Nat :=
  sumABE fun p0 => sumABE fun p1 => sumABE fun p2 => optTo3 (f (p0, p1, p2))

def cntList {α : Type} (f : α → Option F3) : List α → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | x :: xs => add3 (optTo3 (f x)) (cntList f xs)

private theorem add3_zero_right (p : Nat × Nat × Nat) : add3 p (0, 0, 0) = p := by
  rcases p with ⟨a, b, c⟩; simp [add3]

private theorem add3_assoc (p q r : Nat × Nat × Nat) : add3 (add3 p q) r = add3 p (add3 q r) := by
  rcases p with ⟨a1, b1, c1⟩; rcases q with ⟨a2, b2, c2⟩; rcases r with ⟨a3, b3, c3⟩
  simp [add3, Nat.add_assoc]

private theorem cntList_append {α : Type} (f : α → Option F3) (l1 l2 : List α) :
    cntList f (l1 ++ l2) = add3 (cntList f l1) (cntList f l2) := by
  induction l1 with
  | nil => simp [cntList, add3]
  | cons x xs ih => simp only [List.cons_append, cntList, ih, add3_assoc]

private theorem cntList_map {α β : Type} (f : β → Option F3) (g : α → β) (l : List α) :
    cntList f (l.map g) = cntList (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, cntList, ih]

private theorem cntList_listProd {α β : Type} (la : List α) (lb : List β) (g : α × β → Option F3) :
    cntList g (listProd la lb) =
    la.foldr (fun a acc => add3 (cntList (fun b => g (a, b)) lb) acc) (0, 0, 0) := by
  induction la with
  | nil => rfl
  | cons a xs ih =>
    unfold listProd
    rw [List.flatMap_cons, cntList_append, cntList_map]
    exact congrArg (add3 _) ih

private theorem foldr_listABE (h : F3 × F3 → Nat × Nat × Nat) :
    listABE.foldr (fun a acc => add3 (h a) acc) (0, 0, 0) = sumABE h := by
  simp only [listABE, listProd, listF3E, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.foldr_cons, List.foldr_nil, sumABE, sumF3, add3_zero_right, add3_assoc]

private theorem cntList_listABE (g : F3 × F3 → Option F3) :
    cntList g listABE = sumABE (fun p => optTo3 (g p)) := by
  simp only [listABE, listProd, listF3E, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    cntList, sumABE, sumF3, add3_zero_right, add3_assoc]

private theorem sumABE_congr {g1 g2 : F3 × F3 → Nat × Nat × Nat} (h : ∀ p, g1 p = g2 p) :
    sumABE g1 = sumABE g2 := by
  simp only [sumABE, sumF3, h]

private theorem cntList_listProd_ABE {β : Type} (lb : List β) (g : (F3 × F3) × β → Option F3) :
    cntList g (listProd listABE lb) = sumABE (fun p => cntList (fun b => g (p, b)) lb) := by
  rw [cntList_listProd, foldr_listABE]

private theorem cntList_listAB3E (f : AB3F → Option F3) :
    cntList f listAB3E = sumAB3E f := by
  unfold listAB3E sumAB3E
  rw [cntList_listProd_ABE]
  apply sumABE_congr; intro p0
  rw [cntList_listProd_ABE]
  apply sumABE_congr; intro p1
  exact cntList_listABE _

private theorem cntList_spec {α : Type} (f : α → Option F3) (l : List α) :
    cntList f l =
      ((l.filter (fun r => matchOptWeight .z0 (f r))).length,
       (l.filter (fun r => matchOptWeight .z1 (f r))).length,
       (l.filter (fun r => matchOptWeight .z2 (f r))).length) := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    simp only [cntList, List.filter_cons, ih]
    cases f r with
    | none => simp [optTo3, add3, matchOptWeight]
    | some w => cases w <;> simp [optTo3, add3, matchOptWeight, F3.beq, Nat.add_comm]

private theorem countWeights_eq (f : AB3F → Option F3) (n0 n1 n2 : Nat)
    (h : sumAB3E f = (n0, n1, n2)) :
    (listAB3E.filter (fun r => matchOptWeight .z0 (f r))).length = n0 ∧
    (listAB3E.filter (fun r => matchOptWeight .z1 (f r))).length = n1 ∧
    (listAB3E.filter (fun r => matchOptWeight .z2 (f r))).length = n2 := by
  rw [← cntList_listAB3E, cntList_spec] at h
  simp only [Prod.mk.injEq] at h
  exact h

private theorem F3_add_z0 (x : F3) : x.add .z0 = x := by cases x <;> rfl
private theorem F3_z0_add (x : F3) : F3.z0.add x = x := by cases x <;> rfl

-- Flat tuple constructors & 1-step rewrite lemmas (zero nested `if` / closure blowup!)
def ofTuple6 {B : Type} (x0 x1 x2 x3 x4 x5 : B) : Fin 6 → B :=
  fun j => match j.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5

def ofTuple7 {B : Type} (x0 x1 x2 x3 x4 x5 x6 : B) : Fin 7 → B :=
  fun j => match j.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => x6

section TupleSteps
variable {B A : Type} [AbGroupOps A] (T Tinv : B × B × B → B × B × B) (ω : B × B × B → A)

private theorem evalStep6_r3_0 (x0 x1 x2 x3 x4 x5 : B) :
    evalStep T Tinv ω (.r3 0 (by omega)) (ofTuple6 x0 x1 x2 x3 x4 x5) =
    let r := T (x0, x1, x2); (ofTuple6 r.2.2 r.2.1 r.1 x3 x4 x5, ω (x0, x1, x2)) :=
  Prod.ext (fin6_eq rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep6_r3_3 (x0 x1 x2 x3 x4 x5 : B) :
    evalStep T Tinv ω (.r3 3 (by omega)) (ofTuple6 x0 x1 x2 x3 x4 x5) =
    let r := T (x3, x4, x5); (ofTuple6 x0 x1 x2 r.2.2 r.2.1 r.1, ω (x3, x4, x5)) :=
  Prod.ext (fin6_eq rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep6_r3inv_0 (x0 x1 x2 x3 x4 x5 : B) :
    evalStep T Tinv ω (.r3inv 0 (by omega)) (ofTuple6 x0 x1 x2 x3 x4 x5) =
    let r := Tinv (x2, x1, x0); (ofTuple6 r.1 r.2.1 r.2.2 x3 x4 x5, AbGroupOps.aneg (ω r)) :=
  Prod.ext (fin6_eq rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep6_r3inv_3 (x0 x1 x2 x3 x4 x5 : B) :
    evalStep T Tinv ω (.r3inv 3 (by omega)) (ofTuple6 x0 x1 x2 x3 x4 x5) =
    let r := Tinv (x5, x4, x3); (ofTuple6 x0 x1 x2 r.1 r.2.1 r.2.2, AbGroupOps.aneg (ω r)) :=
  Prod.ext (fin6_eq rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep6_rot_1 (x0 x1 x2 x3 x4 x5 : B) :
    evalStep T Tinv ω (.rot 1) (ofTuple6 x0 x1 x2 x3 x4 x5) =
    (ofTuple6 x1 x2 x3 x4 x5 x0, AbGroupOps.azero) :=
  Prod.ext (fin6_eq rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep6_rot_5 (x0 x1 x2 x3 x4 x5 : B) :
    evalStep T Tinv ω (.rot 5) (ofTuple6 x0 x1 x2 x3 x4 x5) =
    (ofTuple6 x5 x0 x1 x2 x3 x4, AbGroupOps.azero) :=
  Prod.ext (fin6_eq rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_swap_2 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.swap 2 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    (ofTuple7 x0 x1 x3 x2 x4 x5 x6, AbGroupOps.azero) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_swap_3 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.swap 3 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    (ofTuple7 x0 x1 x2 x4 x3 x5 x6, AbGroupOps.azero) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3_1 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3 1 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := T (x1, x2, x3); (ofTuple7 x0 r.2.2 r.2.1 r.1 x4 x5 x6, ω (x1, x2, x3)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3_2 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3 2 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := T (x2, x3, x4); (ofTuple7 x0 x1 r.2.2 r.2.1 r.1 x5 x6, ω (x2, x3, x4)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3_3 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3 3 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := T (x3, x4, x5); (ofTuple7 x0 x1 x2 r.2.2 r.2.1 r.1 x6, ω (x3, x4, x5)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3_4 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3 4 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := T (x4, x5, x6); (ofTuple7 x0 x1 x2 x3 r.2.2 r.2.1 r.1, ω (x4, x5, x6)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3inv_1 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3inv 1 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := Tinv (x3, x2, x1); (ofTuple7 x0 r.1 r.2.1 r.2.2 x4 x5 x6, AbGroupOps.aneg (ω r)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3inv_2 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3inv 2 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := Tinv (x4, x3, x2); (ofTuple7 x0 x1 r.1 r.2.1 r.2.2 x5 x6, AbGroupOps.aneg (ω r)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3inv_3 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3inv 3 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := Tinv (x5, x4, x3); (ofTuple7 x0 x1 x2 r.1 r.2.1 r.2.2 x6, AbGroupOps.aneg (ω r)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_r3inv_4 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.r3inv 4 (by omega)) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    let r := Tinv (x6, x5, x4); (ofTuple7 x0 x1 x2 x3 r.1 r.2.1 r.2.2, AbGroupOps.aneg (ω r)) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_rot_2 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.rot 2) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    (ofTuple7 x2 x3 x4 x5 x6 x0 x1, AbGroupOps.azero) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem evalStep7_rot_5 (x0 x1 x2 x3 x4 x5 x6 : B) :
    evalStep T Tinv ω (.rot 5) (ofTuple7 x0 x1 x2 x3 x4 x5 x6) =
    (ofTuple7 x5 x6 x0 x1 x2 x3 x4, AbGroupOps.azero) :=
  Prod.ext (fin7_eq rfl rfl rfl rfl rfl rfl rfl) rfl

end TupleSteps

private theorem baseStateMK_eq_tuple (r : AB3F) :
    baseStateMK_H3 (toFin3AB3 r) =
    let s0 := toH3 (r.1.1, r.1.2, .z0)
    let s1 := toH3 (r.2.1.1, r.2.1.2, .z0)
    let s2 := toH3 (r.2.2.1, r.2.2.2, .z0)
    ofTuple7 s0 s1 s2 s2 s1 s0 s0 :=
  fin7_eq rfl rfl rfl rfl rfl rfl rfl

private theorem baseStateM6_H3_eq_tuple (r : AB3F) :
    baseStateM6_H3 (toFin3AB3 r) =
    let s0 := toH3 (r.1.1, r.1.2, .z0)
    let s1 := toH3 (r.2.1.1, r.2.1.2, .z0)
    let s2 := toH3 (r.2.2.1, r.2.2.2, .z0)
    ofTuple6 s0 s0 s1 s2 s2 s1 :=
  fin6_eq rfl rfl rfl rfl rfl rfl

private theorem baseStateM6_Ab_eq_tuple (r : AB3F) :
    baseStateM6_Ab (toFin3AB3 r) =
    let s0 := toAb (r.1.1, r.1.2, .z0)
    let s1 := toAb (r.2.1.1, r.2.1.2, .z0)
    let s2 := toAb (r.2.2.1, r.2.2.2, .z0)
    ofTuple6 s0 s0 s1 s2 s2 s1 :=
  fin6_eq rfl rfl rfl rfl rfl rfl

private theorem invertMovie_MK : invertMovie movieCinquefoil =
    [.rot 5, .r3 2 (by omega), .r3 4 (by omega), .swap 3 (by omega),
     .r3inv 1 (by omega), .r3inv 3 (by omega), .swap 2 (by omega)] := rfl

private theorem invertMovie_M6 : invertMovie movieM6 =
    [.rot 5, .r3 3 (by omega), .r3inv 0 (by omega)] := rfl

private theorem matchOptWeight_if (c : Bool) (u w : F3) :
    matchOptWeight w (if c then some u else none) = (c && u.beq w) := by
  cases c <;> rfl

-- Symbolic 1-shot proofs equating `reducedPred` on `toFin3AB3 r` to `fastPred r` (INSTANT via step `rcases`!)
private theorem reducedPredMK_eq_fast (w : F3) (r : AB3F) :
    reducedPredMK h3T11 h3T11Inv movieCinquefoil w.toFin3 (toFin3AB3 r) =
    fastPredMK h3T11E h3T11InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredMK fastPredMK fastWeightMK
  rw [baseStateMK_eq_tuple]
  dsimp only [movieCinquefoil, evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep7_swap_2]; dsimp only
  rw [evalStep7_r3_3, h3T11E_eq, omE_H3]
  rcases h1 : h3T11E (a2, b2, .z0) (a1, b1, .z0) (a0, b0, .z0) with ⟨x0, x1, x2⟩; dsimp only
  rw [evalStep7_r3_1, h3T11E_eq, omE_H3]
  rcases h2 : h3T11E (a1, b1, .z0) (a2, b2, .z0) x2 with ⟨y0, y1, y2⟩; dsimp only
  rw [evalStep7_swap_3]; dsimp only
  rw [evalStep7_r3inv_4, h3T11InvE_eq]
  rcases h3 : h3T11InvE (a0, b0, .z0) x0 y0 with ⟨c0, c1, c2⟩; dsimp only
  rw [omE_H3, evalStep7_r3inv_2, h3T11InvE_eq]
  rcases h4 : h3T11InvE c0 x1 y1 with ⟨d0, d1, d2⟩; dsimp only
  rw [omE_H3, evalStep7_rot_2]; dsimp only
  simp only [ofTuple7, toH3, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

private theorem reducedPredMKInv_eq_fast (w : F3) (r : AB3F) :
    reducedPredMK h3T11 h3T11Inv (invertMovie movieCinquefoil) w.toFin3 (toFin3AB3 r) =
    fastPredMKInv h3T11E h3T11InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredMK fastPredMKInv fastWeightMKInv
  rw [baseStateMK_eq_tuple, invertMovie_MK]
  dsimp only [evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep7_rot_5]; dsimp only
  rw [evalStep7_r3_2, h3T11E_eq, omE_H3]
  rcases h1 : h3T11E (a0, b0, .z0) (a1, b1, .z0) (a2, b2, .z0) with ⟨x0, x1, x2⟩; dsimp only
  rw [evalStep7_r3_4, h3T11E_eq, omE_H3]
  rcases h2 : h3T11E x0 (a2, b2, .z0) (a1, b1, .z0) with ⟨y0, y1, y2⟩; dsimp only
  rw [evalStep7_swap_3]; dsimp only
  rw [evalStep7_r3inv_1, h3T11InvE_eq]
  rcases h3 : h3T11InvE y2 x2 (a0, b0, .z0) with ⟨c0, c1, c2⟩; dsimp only
  rw [omE_H3, evalStep7_r3inv_3, h3T11InvE_eq]
  rcases h4 : h3T11InvE y1 x1 c2 with ⟨d0, d1, d2⟩; dsimp only
  rw [omE_H3, evalStep7_swap_2]; dsimp only
  simp only [ofTuple7, toH3, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

private theorem reducedPredM6_H3_T11_eq_fast (w : F3) (r : AB3F) :
    reducedPredM6_H3 h3T11 h3T11Inv movieM6 w.toFin3 (toFin3AB3 r) =
    fastPredM6 h3T11E h3T11InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredM6_H3 fastPredM6 fastWeightM6
  rw [baseStateM6_H3_eq_tuple]
  dsimp only [movieM6, evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep6_r3_0, h3T11E_eq, omE_H3]
  rcases h1 : h3T11E (a0, b0, .z0) (a0, b0, .z0) (a1, b1, .z0) with ⟨u0, u1, u2⟩; dsimp only
  rw [evalStep6_r3inv_3, h3T11InvE_eq]
  rcases h2 : h3T11InvE (a1, b1, .z0) (a2, b2, .z0) (a2, b2, .z0) with ⟨v0, v1, v2⟩; dsimp only
  rw [omE_H3, evalStep6_rot_1]; dsimp only
  simp only [ofTuple6, toH3, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

private theorem reducedPredM6Inv_H3_T11_eq_fast (w : F3) (r : AB3F) :
    reducedPredM6_H3 h3T11 h3T11Inv (invertMovie movieM6) w.toFin3 (toFin3AB3 r) =
    fastPredM6Inv h3T11E h3T11InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredM6_H3 fastPredM6Inv fastWeightM6Inv
  rw [baseStateM6_H3_eq_tuple, invertMovie_M6]
  dsimp only [evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep6_rot_5]; dsimp only
  rw [evalStep6_r3_3, h3T11E_eq, omE_H3]
  rcases h1 : h3T11E (a1, b1, .z0) (a2, b2, .z0) (a2, b2, .z0) with ⟨u0, u1, u2⟩; dsimp only
  rw [evalStep6_r3inv_0, h3T11InvE_eq]
  rcases h2 : h3T11InvE (a0, b0, .z0) (a0, b0, .z0) (a1, b1, .z0) with ⟨v0, v1, v2⟩; dsimp only
  rw [omE_H3]
  simp only [ofTuple6, toH3, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

private theorem reducedPredM6_H3_T10_eq_fast (w : F3) (r : AB3F) :
    reducedPredM6_H3 h3T10 h3T10Inv movieM6 w.toFin3 (toFin3AB3 r) =
    fastPredM6 h3T10E h3T10InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredM6_H3 fastPredM6 fastWeightM6
  rw [baseStateM6_H3_eq_tuple]
  dsimp only [movieM6, evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep6_r3_0, h3T10E_eq, omE_H3]
  rcases h1 : h3T10E (a0, b0, .z0) (a0, b0, .z0) (a1, b1, .z0) with ⟨u0, u1, u2⟩; dsimp only
  rw [evalStep6_r3inv_3, h3T10InvE_eq]
  rcases h2 : h3T10InvE (a1, b1, .z0) (a2, b2, .z0) (a2, b2, .z0) with ⟨v0, v1, v2⟩; dsimp only
  rw [omE_H3, evalStep6_rot_1]; dsimp only
  simp only [ofTuple6, toH3, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

private theorem reducedPredM6_Ab_T10_eq_fast (w : F3) (r : AB3F) :
    reducedPredM6_Ab abT10 abT10Inv movieM6 w.toFin3 (toFin3AB3 r) =
    fastPredM6 abT10E abT10InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredM6_Ab fastPredM6 fastWeightM6
  rw [baseStateM6_Ab_eq_tuple]
  dsimp only [movieM6, evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep6_r3_0, abT10E_eq, omE_Ab]
  rcases h1 : abT10E (a0, b0, .z0) (a0, b0, .z0) (a1, b1, .z0) with ⟨u0, u1, u2⟩; dsimp only
  rw [evalStep6_r3inv_3, abT10InvE_eq]
  rcases h2 : abT10InvE (a1, b1, .z0) (a2, b2, .z0) (a2, b2, .z0) with ⟨v0, v1, v2⟩; dsimp only
  rw [omE_Ab, evalStep6_rot_1]; dsimp only
  simp only [ofTuple6, toAb, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

private theorem reducedPredM6_Ab_T11_eq_fast (w : F3) (r : AB3F) :
    reducedPredM6_Ab abT11 abT11Inv movieM6 w.toFin3 (toFin3AB3 r) =
    fastPredM6 abT11E abT11InvE w r := by
  rcases r with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
  unfold reducedPredM6_Ab fastPredM6 fastWeightM6
  rw [baseStateM6_Ab_eq_tuple]
  dsimp only [movieM6, evalMovie, toFin3AB3, toFin3AB]
  rw [evalStep6_r3_0, abT11E_eq, omE_Ab]
  rcases h1 : abT11E (a0, b0, .z0) (a0, b0, .z0) (a1, b1, .z0) with ⟨u0, u1, u2⟩; dsimp only
  rw [evalStep6_r3inv_3, abT11InvE_eq]
  rcases h2 : abT11InvE (a1, b1, .z0) (a2, b2, .z0) (a2, b2, .z0) with ⟨v0, v1, v2⟩; dsimp only
  rw [omE_Ab, evalStep6_rot_1]; dsimp only
  simp only [ofTuple6, toAb, matchOptWeight_if,
    AbGroupOps.aadd, AbGroupOps.azero, AbGroupOps.aneg, instAbGroupFin3,
    show (⟨0, by omega⟩ : Fin 3) = F3.z0.toFin3 from rfl,
    F3.toFin3_add, F3.toFin3_neg, F3.decide_toFin3_eq, F3_add_z0, F3_z0_add]

-- Single-pass pure-kernel `rfl` counts on 729 `F3` triples (depth-6 tree fold, ZERO `native_decide`!)
private theorem cntMK : sumAB3E (fastWeightMK h3T11E h3T11InvE) = (101, 8, 44) := rfl
private theorem cntMKInv : sumAB3E (fastWeightMKInv h3T11E h3T11InvE) = (101, 44, 8) := rfl
private theorem cntM6_H3_T11 : sumAB3E (fastWeightM6 h3T11E h3T11InvE) = (101, 44, 8) := rfl
private theorem cntM6Inv_H3_T11 : sumAB3E (fastWeightM6Inv h3T11E h3T11InvE) = (101, 8, 44) := rfl
private theorem cntM6_H3_T10 : sumAB3E (fastWeightM6 h3T10E h3T10InvE) = (157, 94, 46) := rfl
private theorem cntM6_Ab_T10 : sumAB3E (fastWeightM6 abT10E abT10InvE) = (157, 94, 46) := rfl
private theorem cntM6_Ab_T11 : sumAB3E (fastWeightM6 abT11E abT11InvE) = (151, 88, 58) := rfl

private theorem fastMK_0 : (listAB3E.filter (fastPredMK h3T11E h3T11InvE .z0)).length = 101 := (countWeights_eq _ _ _ _ cntMK).1
private theorem fastMK_1 : (listAB3E.filter (fastPredMK h3T11E h3T11InvE .z1)).length = 8 := (countWeights_eq _ _ _ _ cntMK).2.1
private theorem fastMK_2 : (listAB3E.filter (fastPredMK h3T11E h3T11InvE .z2)).length = 44 := (countWeights_eq _ _ _ _ cntMK).2.2
private theorem fastMKInv_0 : (listAB3E.filter (fastPredMKInv h3T11E h3T11InvE .z0)).length = 101 := (countWeights_eq _ _ _ _ cntMKInv).1
private theorem fastMKInv_1 : (listAB3E.filter (fastPredMKInv h3T11E h3T11InvE .z1)).length = 44 := (countWeights_eq _ _ _ _ cntMKInv).2.1
private theorem fastMKInv_2 : (listAB3E.filter (fastPredMKInv h3T11E h3T11InvE .z2)).length = 8 := (countWeights_eq _ _ _ _ cntMKInv).2.2

private theorem fastM6_H3_T11_0 : (listAB3E.filter (fastPredM6 h3T11E h3T11InvE .z0)).length = 101 := (countWeights_eq _ _ _ _ cntM6_H3_T11).1
private theorem fastM6_H3_T11_1 : (listAB3E.filter (fastPredM6 h3T11E h3T11InvE .z1)).length = 44 := (countWeights_eq _ _ _ _ cntM6_H3_T11).2.1
private theorem fastM6_H3_T11_2 : (listAB3E.filter (fastPredM6 h3T11E h3T11InvE .z2)).length = 8 := (countWeights_eq _ _ _ _ cntM6_H3_T11).2.2
private theorem fastM6Inv_H3_T11_1 : (listAB3E.filter (fastPredM6Inv h3T11E h3T11InvE .z1)).length = 8 := (countWeights_eq _ _ _ _ cntM6Inv_H3_T11).2.1
private theorem fastM6Inv_H3_T11_2 : (listAB3E.filter (fastPredM6Inv h3T11E h3T11InvE .z2)).length = 44 := (countWeights_eq _ _ _ _ cntM6Inv_H3_T11).2.2

private theorem fastM6_H3_T10_0 : (listAB3E.filter (fastPredM6 h3T10E h3T10InvE .z0)).length = 157 := (countWeights_eq _ _ _ _ cntM6_H3_T10).1
private theorem fastM6_H3_T10_1 : (listAB3E.filter (fastPredM6 h3T10E h3T10InvE .z1)).length = 94 := (countWeights_eq _ _ _ _ cntM6_H3_T10).2.1
private theorem fastM6_H3_T10_2 : (listAB3E.filter (fastPredM6 h3T10E h3T10InvE .z2)).length = 46 := (countWeights_eq _ _ _ _ cntM6_H3_T10).2.2

private theorem fastM6_Ab_T10_0 : (listAB3E.filter (fastPredM6 abT10E abT10InvE .z0)).length = 157 := (countWeights_eq _ _ _ _ cntM6_Ab_T10).1
private theorem fastM6_Ab_T10_1 : (listAB3E.filter (fastPredM6 abT10E abT10InvE .z1)).length = 94 := (countWeights_eq _ _ _ _ cntM6_Ab_T10).2.1
private theorem fastM6_Ab_T10_2 : (listAB3E.filter (fastPredM6 abT10E abT10InvE .z2)).length = 46 := (countWeights_eq _ _ _ _ cntM6_Ab_T10).2.2

private theorem fastM6_Ab_T11_0 : (listAB3E.filter (fastPredM6 abT11E abT11InvE .z0)).length = 151 := (countWeights_eq _ _ _ _ cntM6_Ab_T11).1
private theorem fastM6_Ab_T11_1 : (listAB3E.filter (fastPredM6 abT11E abT11InvE .z1)).length = 88 := (countWeights_eq _ _ _ _ cntM6_Ab_T11).2.1
private theorem fastM6_Ab_T11_2 : (listAB3E.filter (fastPredM6 abT11E abT11InvE .z2)).length = 58 := (countWeights_eq _ _ _ _ cntM6_Ab_T11).2.2

private theorem redMK_0 : (listAB3.filter (reducedPredMK h3T11 h3T11Inv movieCinquefoil ⟨0, by omega⟩)).length = 101 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredMK_eq_fast .z0)).trans fastMK_0
private theorem redMK_1 : (listAB3.filter (reducedPredMK h3T11 h3T11Inv movieCinquefoil ⟨1, by omega⟩)).length = 8 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredMK_eq_fast .z1)).trans fastMK_1
private theorem redMK_2 : (listAB3.filter (reducedPredMK h3T11 h3T11Inv movieCinquefoil ⟨2, by omega⟩)).length = 44 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredMK_eq_fast .z2)).trans fastMK_2
private theorem redMKInv_0 : (listAB3.filter (reducedPredMK h3T11 h3T11Inv (invertMovie movieCinquefoil) ⟨0, by omega⟩)).length = 101 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredMKInv_eq_fast .z0)).trans fastMKInv_0
private theorem redMKInv_1 : (listAB3.filter (reducedPredMK h3T11 h3T11Inv (invertMovie movieCinquefoil) ⟨1, by omega⟩)).length = 44 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredMKInv_eq_fast .z1)).trans fastMKInv_1
private theorem redMKInv_2 : (listAB3.filter (reducedPredMK h3T11 h3T11Inv (invertMovie movieCinquefoil) ⟨2, by omega⟩)).length = 8 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredMKInv_eq_fast .z2)).trans fastMKInv_2

private theorem redM6_H3_T11_0 : (listAB3.filter (reducedPredM6_H3 h3T11 h3T11Inv movieM6 ⟨0, by omega⟩)).length = 101 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_H3_T11_eq_fast .z0)).trans fastM6_H3_T11_0
private theorem redM6_H3_T11_1 : (listAB3.filter (reducedPredM6_H3 h3T11 h3T11Inv movieM6 ⟨1, by omega⟩)).length = 44 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_H3_T11_eq_fast .z1)).trans fastM6_H3_T11_1
private theorem redM6_H3_T11_2 : (listAB3.filter (reducedPredM6_H3 h3T11 h3T11Inv movieM6 ⟨2, by omega⟩)).length = 8 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_H3_T11_eq_fast .z2)).trans fastM6_H3_T11_2
private theorem redM6Inv_H3_T11_1 : (listAB3.filter (reducedPredM6_H3 h3T11 h3T11Inv (invertMovie movieM6) ⟨1, by omega⟩)).length = 8 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6Inv_H3_T11_eq_fast .z1)).trans fastM6Inv_H3_T11_1
private theorem redM6Inv_H3_T11_2 : (listAB3.filter (reducedPredM6_H3 h3T11 h3T11Inv (invertMovie movieM6) ⟨2, by omega⟩)).length = 44 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6Inv_H3_T11_eq_fast .z2)).trans fastM6Inv_H3_T11_2

private theorem redM6_H3_T10_0 : (listAB3.filter (reducedPredM6_H3 h3T10 h3T10Inv movieM6 ⟨0, by omega⟩)).length = 157 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_H3_T10_eq_fast .z0)).trans fastM6_H3_T10_0
private theorem redM6_H3_T10_1 : (listAB3.filter (reducedPredM6_H3 h3T10 h3T10Inv movieM6 ⟨1, by omega⟩)).length = 94 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_H3_T10_eq_fast .z1)).trans fastM6_H3_T10_1
private theorem redM6_H3_T10_2 : (listAB3.filter (reducedPredM6_H3 h3T10 h3T10Inv movieM6 ⟨2, by omega⟩)).length = 46 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_H3_T10_eq_fast .z2)).trans fastM6_H3_T10_2

private theorem redM6_Ab_T10_0 : (listAB3.filter (reducedPredM6_Ab abT10 abT10Inv movieM6 ⟨0, by omega⟩)).length = 157 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_Ab_T10_eq_fast .z0)).trans fastM6_Ab_T10_0
private theorem redM6_Ab_T10_1 : (listAB3.filter (reducedPredM6_Ab abT10 abT10Inv movieM6 ⟨1, by omega⟩)).length = 94 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_Ab_T10_eq_fast .z1)).trans fastM6_Ab_T10_1
private theorem redM6_Ab_T10_2 : (listAB3.filter (reducedPredM6_Ab abT10 abT10Inv movieM6 ⟨2, by omega⟩)).length = 46 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_Ab_T10_eq_fast .z2)).trans fastM6_Ab_T10_2

private theorem redM6_Ab_T11_0 : (listAB3.filter (reducedPredM6_Ab abT11 abT11Inv movieM6 ⟨0, by omega⟩)).length = 151 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_Ab_T11_eq_fast .z0)).trans fastM6_Ab_T11_0
private theorem redM6_Ab_T11_1 : (listAB3.filter (reducedPredM6_Ab abT11 abT11Inv movieM6 ⟨1, by omega⟩)).length = 88 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_Ab_T11_eq_fast .z1)).trans fastM6_Ab_T11_1
private theorem redM6_Ab_T11_2 : (listAB3.filter (reducedPredM6_Ab abT11 abT11Inv movieM6 ⟨2, by omega⟩)).length = 58 := by
  rw [listAB3_eq_map]; exact (filter_length_map_eq _ _ _ _ (reducedPredM6_Ab_T11_eq_fast .z2)).trans fastM6_Ab_T11_2

end KernelF3

/-- **MAIN 4D THEOREM 1 (Exact State-Sum Polynomial of the Cinquefoil `5₁` Knotted 2-Torus)**:
    Over all `27^7 = 10,460,353,203` states of `H3F3`, the 3-way mixing operator `Θ_{1,1}`
    with universal Tetrahedron cocycle `omegaMix` yields:
      `ℐ(movieCinquefoil)     = 2727 +  216 t + 1188 t²`
      `ℐ(movieCinquefoil⁻¹)   = 2727 + 1188 t +  216 t²`. -/
theorem cinquefoilTorus_stateSum :
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 7) movieCinquefoil ⟨0, by omega⟩ = 2727 ∧
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 7) movieCinquefoil ⟨1, by omega⟩ = 216 ∧
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 7) movieCinquefoil ⟨2, by omega⟩ = 1188 ∧
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 7) (invertMovie movieCinquefoil) ⟨0, by omega⟩ = 2727 ∧
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 7) (invertMovie movieCinquefoil) ⟨1, by omega⟩ = 1188 ∧
    surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
      H3F3.omegaMix (finiteStatesH3F3 7) (invertMovie movieCinquefoil) ⟨2, by omega⟩ = 216 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_movieCinquefoil_eq _ _ isAffineH3_T11, redMK_0]
  · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_movieCinquefoil_eq _ _ isAffineH3_T11, redMK_1]
  · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_movieCinquefoil_eq _ _ isAffineH3_T11, redMK_2]
  · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_movieCinquefoilInv_eq _ _ isAffineH3_T11, redMKInv_0]
  · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_movieCinquefoilInv_eq _ _ isAffineH3_T11, redMKInv_1]
  · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_movieCinquefoilInv_eq _ _ isAffineH3_T11, redMKInv_2]

/-- **MAIN 4D THEOREM 2 (Strict 4D Non-Invertibility of the Cinquefoil Knotted 2-Torus)**:
    `movieCinquefoil` is NOT equivalent to its orientation reversal `invertMovie movieCinquefoil`
    under any sequence of Zamolodchikov quadruple-point moves, triple-point cancellations,
    far commutativity, cyclic shifts, and movie conjugations! -/
theorem cinquefoilTorus_nonInvertible :
    ¬ ClosedMovieEquiv 7 movieCinquefoil (invertMovie movieCinquefoil) := by
  apply nonInvertible_of_stateSum_ne (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
    H3F3.omegaMix H3F3_Theta11_inv_left H3F3_Theta11_inv_right
    (Theta_satisfies_TE 1 1) (H3F3.omegaMix_isTetrahedronCocycle 1 1)
    (finiteStatesH3F3 7) movieCinquefoil ⟨1, by omega⟩
  have h := cinquefoilTorus_stateSum
  rw [h.2.1, h.2.2.2.2.1]
  omega

/-- **MAIN 4D THEOREM 3 (Triple-Point Obstruction for the Cinquefoil Knotted 2-Torus)**:
    `movieCinquefoil` cannot be isotoped to ANY 0-triple-point braided surface! -/
theorem cinquefoilTorus_triplePoint_obstruction :
    ∀ M' : Movie 7, NoTriplePoints M' → ¬ ClosedMovieEquiv 7 movieCinquefoil M' := by
  apply triplePoint_obstruction_of_nonzero_weight (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
    H3F3.omegaMix H3F3_Theta11_inv_left H3F3_Theta11_inv_right
    (Theta_satisfies_TE 1 1) (H3F3.omegaMix_isTetrahedronCocycle 1 1)
    (finiteStatesH3F3 7) movieCinquefoil (a := ⟨1, by omega⟩) (by decide)
  rw [cinquefoilTorus_stateSum.2.1]
  omega

private theorem movieM6_perm : IsM6Perm movieM6 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem movieM6Inv_perm : IsM6Perm (invertMovie movieM6) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **MAIN 4D THEOREM 4 (Strict 4D Non-Invertibility of `movieM6`)**:
    On `W₆ = Δ₃²` (`27^6 = 387,420,489` states), `movieM6` has
    `ℐ(movieM6) = 2727 + 1188 t + 216 t² ≠ 2727 + 216 t + 1188 t² = ℐ(movieM6⁻¹)`. -/
theorem torusLinkM6_nonInvertible :
    ¬ ClosedMovieEquiv 6 movieM6 (invertMovie movieM6) := by
  apply nonInvertible_of_stateSum_ne (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
    H3F3.omegaMix H3F3_Theta11_inv_left H3F3_Theta11_inv_right
    (Theta_satisfies_TE 1 1) (H3F3.omegaMix_isTetrahedronCocycle 1 1)
    (finiteStatesH3F3 6) movieM6 ⟨1, by omega⟩
  rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun,
      stateSum_M6_H3_eq _ _ isAffineH3_T11 movieM6 movieM6_perm,
      stateSum_M6_H3_eq _ _ isAffineH3_T11 (invertMovie movieM6) movieM6Inv_perm,
      redM6_H3_T11_1, redM6Inv_H3_T11_1]
  omega

/-- **MAIN 4D THEOREM 4b (Strict Separation from `movieM6Triv` & Triple-Point Obstruction)**:
    `movieM6` and `movieM6Triv` act on the exact same braid slice `W₆ = Δ₃²` with the same
    number of triple points (2), yet `movieM6` has weight-1 coefficient `1188` while
    `movieM6Triv` has weight-1 coefficient `0` (`¬ ClosedMovieEquiv 6 movieM6 movieM6Triv`).
    Moreover, `movieM6` cannot be isotoped to any 0-triple-point surface. -/
theorem torusLinkM6_ne_triv :
    ¬ ClosedMovieEquiv 6 movieM6 movieM6Triv := by
  intro heq
  have hinv := surfaceStateSum_invariant (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
    H3F3.omegaMix H3F3_Theta11_inv_left H3F3_Theta11_inv_right
    (Theta_satisfies_TE 1 1) (H3F3.omegaMix_isTetrahedronCocycle 1 1)
    (finiteStatesH3F3 6) heq ⟨1, by omega⟩
  rw [stateSum_M6Triv_nonzero_eq_zero ⟨1, by omega⟩ (by decide)] at hinv
  rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun,
      stateSum_M6_H3_eq _ _ isAffineH3_T11 movieM6 movieM6_perm,
      redM6_H3_T11_1] at hinv
  omega

theorem torusLinkM6_triplePoint_obstruction :
    ∀ M' : Movie 6, NoTriplePoints M' → ¬ ClosedMovieEquiv 6 movieM6 M' := by
  apply triplePoint_obstruction_of_nonzero_weight (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
    H3F3.omegaMix H3F3_Theta11_inv_left H3F3_Theta11_inv_right
    (Theta_satisfies_TE 1 1) (H3F3.omegaMix_isTetrahedronCocycle 1 1)
    (finiteStatesH3F3 6) movieM6 (a := ⟨1, by omega⟩) (by decide)
  rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun,
      stateSum_M6_H3_eq _ _ isAffineH3_T11 movieM6 movieM6_perm,
      redM6_H3_T11_1]
  omega

/-- **MAIN 4D THEOREM 5 (Non-Abelian + 3-Way Mixing Synergy Theorem)**:
    On the exact same 4D braided surface `movieM6`:
    (1) Under `Φ = Θ_{1,0}` alone, the non-abelian brace `H3F3` and its abelian twin `AbF3`
        give the **exact same** state-sum polynomial `4239 + 2538 t + 1242 t²` (total `|Fix| = 8019`).
    (2) Under the 3-way mixing operator `Θ_{1,1} = Φ ∘ Ψ`:
        - Abelian `AbF3` keeps total `|Fix| = 8019` (`4077 + 2376 t + 1566 t²`),
        - Non-abelian `H3F3` drops strictly to total `|Fix| = 4131` (`2727 + 1188 t + 216 t²`)! -/
theorem nonAbelian_threeWayMixing_separation :
    -- (1) Under Phi alone, H3F3 and AbF3 coincide identically on all 3 weights (total 8019):
    (∀ a : Fin 3,
      surfaceStateSum (Theta (B := H3F3) 1 0) (Theta (B := H3F3) (-1) 0)
        H3F3.omegaMix (finiteStatesH3F3 6) movieM6 a =
      surfaceStateSum (Theta (B := AbF3) 1 0) (Theta (B := AbF3) (-1) 0)
        AbF3.omegaMix (finiteStatesAbF3 6) movieM6 a) ∧
    -- (2) Under Theta_{1,1} (3-way mixing), H3F3 gives (2727, 1188, 216) (total 4131)
    --     while AbF3 gives (4077, 2376, 1566) (total 8019)!
    (surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
        H3F3.omegaMix (finiteStatesH3F3 6) movieM6 ⟨0, by omega⟩ = 2727 ∧
     surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
        H3F3.omegaMix (finiteStatesH3F3 6) movieM6 ⟨1, by omega⟩ = 1188 ∧
     surfaceStateSum (Theta (B := H3F3) 1 1) (Theta (B := H3F3) (-1) (-1))
        H3F3.omegaMix (finiteStatesH3F3 6) movieM6 ⟨2, by omega⟩ = 216 ∧
     surfaceStateSum (Theta (B := AbF3) 1 1) (Theta (B := AbF3) (-1) (-1))
        AbF3.omegaMix (finiteStatesAbF3 6) movieM6 ⟨0, by omega⟩ = 4077 ∧
     surfaceStateSum (Theta (B := AbF3) 1 1) (Theta (B := AbF3) (-1) (-1))
        AbF3.omegaMix (finiteStatesAbF3 6) movieM6 ⟨1, by omega⟩ = 2376 ∧
     surfaceStateSum (Theta (B := AbF3) 1 1) (Theta (B := AbF3) (-1) (-1))
        AbF3.omegaMix (finiteStatesAbF3 6) movieM6 ⟨2, by omega⟩ = 1566) := by
  constructor
  · intro a
    rw [H3F3_Theta10_fun, H3F3_ThetaNeg10_fun, AbF3_Theta10_fun, AbF3_ThetaNeg10_fun,
        stateSum_M6_H3_eq _ _ isAffineH3_T10 movieM6 movieM6_perm,
        stateSum_M6_Ab_eq _ _ isAffineAb_T10 movieM6 movieM6_perm]
    rcases a with ⟨a, ha⟩
    match a with
    | 0 => rw [redM6_H3_T10_0, redM6_Ab_T10_0]
    | 1 => rw [redM6_H3_T10_1, redM6_Ab_T10_1]
    | 2 => rw [redM6_H3_T10_2, redM6_Ab_T10_2]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_M6_H3_eq _ _ isAffineH3_T11 movieM6 movieM6_perm, redM6_H3_T11_0]
    · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_M6_H3_eq _ _ isAffineH3_T11 movieM6 movieM6_perm, redM6_H3_T11_1]
    · rw [H3F3_Theta11_fun, H3F3_ThetaNeg11_fun, stateSum_M6_H3_eq _ _ isAffineH3_T11 movieM6 movieM6_perm, redM6_H3_T11_2]
    · rw [AbF3_Theta11_fun, AbF3_ThetaNeg11_fun, stateSum_M6_Ab_eq _ _ isAffineAb_T11 movieM6 movieM6_perm, redM6_Ab_T11_0]
    · rw [AbF3_Theta11_fun, AbF3_ThetaNeg11_fun, stateSum_M6_Ab_eq _ _ isAffineAb_T11 movieM6 movieM6_perm, redM6_Ab_T11_1]
    · rw [AbF3_Theta11_fun, AbF3_ThetaNeg11_fun, stateSum_M6_Ab_eq _ _ isAffineAb_T11 movieM6 movieM6_perm, redM6_Ab_T11_2]

end TetrahedralSkewBraces
