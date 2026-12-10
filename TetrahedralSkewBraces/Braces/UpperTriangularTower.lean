import TetrahedralSkewBraces.Braces.Basic

/-!
  TetrahedralSkewBraces/UpperTriangularTower.lean

  The Matrix-Free Upper-Triangular Skew-Brace Tower 𝒢_n(B) (n : Nat)
  over arbitrary non-abelian Tetrahedral Skew Braces B.

  Part A (𝒢_3(B) = BimoduleTriple B):
  - Exact characterization: associativity of the bimodule multiplication on B³
    holds if and only if λ_a and μ_c commute (equivalently B ⋆ B ⊆ Z(B, ⊞)).
  - Closed-form TetrahedralSkewBrace structure on 𝒢_3(B).
  - Exact 3-body non-abelian Lax factorization:
      ι₁₂(u) • ι₁₃(v) • ι₂₃(w) = ι₂₃(z) • ι₁₃(y) • ι₁₂(x) ↔ (u, v, w) = Φ(x, y, z).

  Part B (Full Tower 𝒢_n(B) = UpperTri n B for every n : Nat):
  - Matrix-free non-abelian upper-triangular circle multiplication using μ, λ, and central ∑ ⋆.
  - Constructive superdiagonal-recursive inverse (no Mathlib, no axioms).
  - Proof that UpperTri n B is a TetrahedralSkewBrace for all n : Nat.
  - Exact endofunctoriality on SkewBraceHom (identity and composition laws).
  - Preservation of additive non-abelianness for all n ≥ 1.
-/

namespace TetrahedralSkewBraces

universe u v w

/-! ## Part A: The Bimodule Brace `𝒢_3(B)` and Exact Associativity Equivalence -/

/-- Underlying carrier of `𝒢_3(B)` over any two-sided skew brace `B`. -/
structure BimoduleTriple (B : Type u) where
  diag1 : B
  off : B
  diag2 : B
  deriving DecidableEq

namespace BimoduleTriple

/-- Canonical bimodule multiplication on `B × B × B` defined for *any* two-sided skew brace:
    `(a₁, b₁, d₁) • (a₂, b₂, d₂) = (a₁ ∘ᵇ a₂, μ_{d₂}(b₁) ⊞ λ_{a₁}(b₂), d₁ ∘ᵇ d₂)`. -/
def bmul {B : Type u} [TwoSidedSkewBrace B] (x y : BimoduleTriple B) : BimoduleTriple B where
  diag1 := x.diag1 ∘ᵇ y.diag1
  off := mu y.diag2 x.off ⊞ lam x.diag1 y.off
  diag2 := x.diag2 ∘ᵇ y.diag2

theorem ext {B : Type u} {x y : BimoduleTriple B}
    (h1 : x.diag1 = y.diag1) (h2 : x.off = y.off) (h3 : x.diag2 = y.diag2) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl

/-- **Equivalence (1) ↔ (3)**: The canonical bimodule multiplication on `𝒢_3(B)` is associative
    if and only if `λ_a` and `μ_c` commute for all `a, c ∈ B`. -/
theorem bimodule_assoc_iff_bicommuting {B : Type u} [TwoSidedSkewBrace B] :
    (∀ x y z : BimoduleTriple B, bmul (bmul x y) z = bmul x (bmul y z)) ↔
    (∀ a b c : B, lam a (mu c b) = mu c (lam a b)) := by
  constructor
  · intro hassoc a b c
    have h := congrArg BimoduleTriple.off
      (hassoc ⟨a, bzero, bzero⟩ ⟨bzero, b, bzero⟩ ⟨bzero, bzero, c⟩)
    simp only [bmul, mu_apply_zero, lam_apply_zero, bzero_add, badd_zero,
      mu_zero, lam_zero, bzero_circ, bcirc_zero] at h
    exact h.symm
  · intro hcomm x y z
    apply ext
    · exact bcirc_assoc x.diag1 y.diag1 z.diag1
    · simp only [bmul, mu_add, lam_add, mu_comp, lam_comp]
      rw [← hcomm x.diag1 y.off z.diag2, badd_assoc]
    · exact bcirc_assoc x.diag2 y.diag2 z.diag2

/-- **Equivalence (2) ↔ (3)**: Associativity of `𝒢_3(B)` is equivalent to centrality of `⋆`. -/
theorem bimodule_assoc_iff_star_central {B : Type u} [TwoSidedSkewBrace B] :
    (∀ x y z : BimoduleTriple B, bmul (bmul x y) z = bmul x (bmul y z)) ↔
    (∀ a c x : B, (a ⋆ c) ⊞ x = x ⊞ (a ⋆ c)) :=
  bimodule_assoc_iff_bicommuting.trans bicommuting_iff_star_central

/-- Closed-form inverse in `(𝒢_3(B), bmul)` for any tetrahedral skew brace `B`. -/
def bmulInv {B : Type u} [TetrahedralSkewBrace B] (x : BimoduleTriple B) : BimoduleTriple B where
  diag1 := x.diag1⁻¹ᵇ
  off := ⊝(lam x.diag1⁻¹ᵇ (mu x.diag2⁻¹ᵇ x.off))
  diag2 := x.diag2⁻¹ᵇ

instance instTwoSidedSkewBrace {B : Type u} [TetrahedralSkewBrace B] :
    TwoSidedSkewBrace (BimoduleTriple B) where
  badd := fun x y => ⟨x.diag1 ⊞ y.diag1, x.off ⊞ y.off, x.diag2 ⊞ y.diag2⟩
  bzero := ⟨bzero, bzero, bzero⟩
  bneg := fun x => ⟨⊝x.diag1, ⊝x.off, ⊝x.diag2⟩
  bcirc := bmul
  binv := bmulInv
  add_assoc := fun x y z => ext (badd_assoc _ _ _) (badd_assoc _ _ _) (badd_assoc _ _ _)
  zero_add := fun x => ext (bzero_add _) (bzero_add _) (bzero_add _)
  add_zero := fun x => ext (badd_zero _) (badd_zero _) (badd_zero _)
  neg_add := fun x => ext (bneg_add _) (bneg_add _) (bneg_add _)
  add_neg := fun x => ext (badd_neg _) (badd_neg _) (badd_neg _)
  circ_assoc := fun x y z =>
    (bimodule_assoc_iff_star_central.mpr star_central) x y z
  zero_circ := fun x => by
    apply ext (bzero_circ _) _ (bzero_circ _)
    simp only [bmul, mu_apply_zero, lam_zero, bzero_add]
  circ_zero := fun x => by
    apply ext (bcirc_zero _) _ (bcirc_zero _)
    simp only [bmul, mu_zero, lam_apply_zero, badd_zero]
  inv_circ := fun x => by
    apply ext (binv_circ _) _ (binv_circ _)
    simp only [bmul, bmulInv, mu_neg, ← lam_mu_comm, mu_inv_right, lam_inv_left, bneg_add]
  circ_inv := fun x => by
    apply ext (bcirc_inv _) _ (bcirc_inv _)
    simp only [bmul, bmulInv, lam_neg, lam_inv_right, badd_neg]
  left_distrib := fun x y z => by
    apply ext (TwoSidedSkewBrace.left_distrib _ _ _) _ (TwoSidedSkewBrace.left_distrib _ _ _)
    simp only [bmul, lam_add]
    calc
      mu (y.diag2 ⊞ z.diag2) x.off ⊞ (lam x.diag1 y.off ⊞ lam x.diag1 z.off)
          = (x.off ⊞ (x.off ⋆ (y.diag2 ⊞ z.diag2))) ⊞ (lam x.diag1 y.off ⊞ lam x.diag1 z.off) := by
              rw [mu_eq_add_star]
      _   = (x.off ⊞ ((x.off ⋆ y.diag2) ⊞ (x.off ⋆ z.diag2))) ⊞
            (lam x.diag1 y.off ⊞ lam x.diag1 z.off) := by rw [star_add_right]
      _   = ((x.off ⊞ (x.off ⋆ y.diag2)) ⊞ (x.off ⋆ z.diag2)) ⊞
            (lam x.diag1 y.off ⊞ lam x.diag1 z.off) := by rw [← badd_assoc x.off]
      _   = (mu y.diag2 x.off ⊞ (x.off ⋆ z.diag2)) ⊞
            (lam x.diag1 y.off ⊞ lam x.diag1 z.off) := by rw [← mu_eq_add_star]
      _   = mu y.diag2 x.off ⊞ ((x.off ⋆ z.diag2) ⊞ (lam x.diag1 y.off ⊞ lam x.diag1 z.off)) :=
              badd_assoc _ _ _
      _   = mu y.diag2 x.off ⊞ (((x.off ⋆ z.diag2) ⊞ lam x.diag1 y.off) ⊞ lam x.diag1 z.off) := by
              rw [← badd_assoc (x.off ⋆ z.diag2)]
      _   = mu y.diag2 x.off ⊞ ((lam x.diag1 y.off ⊞ (x.off ⋆ z.diag2)) ⊞ lam x.diag1 z.off) := by
              rw [star_central x.off z.diag2 (lam x.diag1 y.off)]
      _   = ((mu y.diag2 x.off ⊞ lam x.diag1 y.off) ⊞ (x.off ⋆ z.diag2)) ⊞ lam x.diag1 z.off := by
              rw [← badd_assoc (mu y.diag2 x.off), ← badd_assoc (mu y.diag2 x.off)]
      _   = ((mu y.diag2 x.off ⊞ lam x.diag1 y.off) ⊞ ((⊝x.off) ⊞ mu z.diag2 x.off)) ⊞
            lam x.diag1 z.off := by rw [star_eq_neg_add_mu]
      _   = (((mu y.diag2 x.off ⊞ lam x.diag1 y.off) ⊞ (⊝x.off)) ⊞ mu z.diag2 x.off) ⊞
            lam x.diag1 z.off := by rw [← badd_assoc (mu y.diag2 x.off ⊞ lam x.diag1 y.off)]
      _   = ((mu y.diag2 x.off ⊞ lam x.diag1 y.off) ⊞ (⊝x.off)) ⊞
            (mu z.diag2 x.off ⊞ lam x.diag1 z.off) := badd_assoc _ _ _
  right_distrib := fun x y z => by
    apply ext (TwoSidedSkewBrace.right_distrib _ _ _) _ (TwoSidedSkewBrace.right_distrib _ _ _)
    simp only [bmul, mu_add]
    calc
      (mu z.diag2 x.off ⊞ mu z.diag2 y.off) ⊞ lam (x.diag1 ⊞ y.diag1) z.off
          = (mu z.diag2 x.off ⊞ mu z.diag2 y.off) ⊞ (((x.diag1 ⊞ y.diag1) ⋆ z.off) ⊞ z.off) := by
              rw [lam_eq_star_add]
      _   = (mu z.diag2 x.off ⊞ mu z.diag2 y.off) ⊞
            (((x.diag1 ⋆ z.off) ⊞ (y.diag1 ⋆ z.off)) ⊞ z.off) := by rw [star_add_left]
      _   = (mu z.diag2 x.off ⊞ mu z.diag2 y.off) ⊞
            ((x.diag1 ⋆ z.off) ⊞ ((y.diag1 ⋆ z.off) ⊞ z.off)) := by rw [badd_assoc (x.diag1 ⋆ z.off)]
      _   = (mu z.diag2 x.off ⊞ mu z.diag2 y.off) ⊞ ((x.diag1 ⋆ z.off) ⊞ lam y.diag1 z.off) := by
              rw [← lam_eq_star_add]
      _   = ((mu z.diag2 x.off ⊞ mu z.diag2 y.off) ⊞ (x.diag1 ⋆ z.off)) ⊞ lam y.diag1 z.off :=
              (badd_assoc _ _ _).symm
      _   = (mu z.diag2 x.off ⊞ (mu z.diag2 y.off ⊞ (x.diag1 ⋆ z.off))) ⊞ lam y.diag1 z.off := by
              rw [badd_assoc (mu z.diag2 x.off)]
      _   = (mu z.diag2 x.off ⊞ ((x.diag1 ⋆ z.off) ⊞ mu z.diag2 y.off)) ⊞ lam y.diag1 z.off := by
              rw [← star_central x.diag1 z.off (mu z.diag2 y.off)]
      _   = ((mu z.diag2 x.off ⊞ (x.diag1 ⋆ z.off)) ⊞ mu z.diag2 y.off) ⊞ lam y.diag1 z.off := by
              rw [← badd_assoc (mu z.diag2 x.off)]
      _   = ((mu z.diag2 x.off ⊞ (lam x.diag1 z.off ⊞ (⊝z.off))) ⊞ mu z.diag2 y.off) ⊞
            lam y.diag1 z.off := by rw [star_eq_lam_sub]
      _   = (((mu z.diag2 x.off ⊞ lam x.diag1 z.off) ⊞ (⊝z.off)) ⊞ mu z.diag2 y.off) ⊞
            lam y.diag1 z.off := by rw [← badd_assoc (mu z.diag2 x.off)]
      _   = ((mu z.diag2 x.off ⊞ lam x.diag1 z.off) ⊞ (⊝z.off)) ⊞
            (mu z.diag2 y.off ⊞ lam y.diag1 z.off) := badd_assoc _ _ _

/-- `𝒢_3(B)` is itself a `TetrahedralSkewBrace` under entrywise `⊞` and `bmul`. -/
instance instTetrahedralSkewBrace {B : Type u} [TetrahedralSkewBrace B] :
    TetrahedralSkewBrace (BimoduleTriple B) where
  star_central := fun x y z => by
    apply ext (star_central _ _ _) _ (star_central _ _ _)
    have hoff : (x ⋆ y).off = (x.off ⋆ y.diag2) ⊞ (x.diag1 ⋆ y.off) := by
      change ((⊝x.off) ⊞ (mu y.diag2 x.off ⊞ lam x.diag1 y.off)) ⊞ (⊝y.off) = _
      calc
        ((⊝x.off) ⊞ (mu y.diag2 x.off ⊞ lam x.diag1 y.off)) ⊞ (⊝y.off)
            = (((⊝x.off) ⊞ mu y.diag2 x.off) ⊞ lam x.diag1 y.off) ⊞ (⊝y.off) := by
                rw [← badd_assoc (⊝x.off)]
        _   = ((⊝x.off) ⊞ mu y.diag2 x.off) ⊞ (lam x.diag1 y.off ⊞ (⊝y.off)) := badd_assoc _ _ _
        _   = (x.off ⋆ y.diag2) ⊞ (x.diag1 ⋆ y.off) := by
                rw [← star_eq_neg_add_mu, ← star_eq_lam_sub]
    change (x ⋆ y).off ⊞ z.off = z.off ⊞ (x ⋆ y).off
    rw [hoff, badd_assoc, star_central x.diag1 y.off z.off, ← badd_assoc,
        star_central x.off y.diag2 z.off, badd_assoc]

/-! ### Exact 3-Body Non-Abelian Lax Embeddings into `𝒢_3(B)` -/

section Lax3

variable {B : Type u} [TetrahedralSkewBrace B]

def iota12 (x : B) : BimoduleTriple B := ⟨x, x, bzero⟩
def iota13 (y : B) : BimoduleTriple B := ⟨y, bzero, bzero⟩
def iota23 (z : B) : BimoduleTriple B := ⟨bzero, bzero, z⟩

theorem iota12_hom (x y : B) : bmul (iota12 x) (iota12 y) = iota12 (x ∘ᵇ y) := by
  apply ext
  · rfl
  · simp only [bmul, iota12, mu_zero, add_lam]
  · exact bzero_circ bzero

theorem iota13_hom (x y : B) : bmul (iota13 x) (iota13 y) = iota13 (x ∘ᵇ y) := by
  apply ext
  · rfl
  · simp only [bmul, iota13, mu_apply_zero, lam_apply_zero, bzero_add]
  · exact bzero_circ bzero

theorem iota23_hom (x y : B) : bmul (iota23 x) (iota23 y) = iota23 (x ∘ᵇ y) := by
  apply ext
  · exact bzero_circ bzero
  · simp only [bmul, iota23, mu_apply_zero, lam_apply_zero, bzero_add]
  · rfl

theorem lax3_lhs (u v w : B) :
    bmul (bmul (iota12 u) (iota13 v)) (iota23 w) = ⟨u ∘ᵇ v, mu w u, w⟩ := by
  apply ext
  · simp only [bmul, iota12, iota13, iota23, bcirc_zero]
  · simp only [bmul, iota12, iota13, iota23, mu_zero, lam_apply_zero, badd_zero]
  · simp only [bmul, iota12, iota13, iota23, bzero_circ]

theorem lax3_rhs (x y z : B) :
    bmul (bmul (iota23 z) (iota13 y)) (iota12 x) = ⟨y ∘ᵇ x, lam y x, z⟩ := by
  apply ext
  · simp only [bmul, iota12, iota13, iota23, bzero_circ]
  · simp only [bmul, iota12, iota13, iota23, mu_apply_zero, lam_apply_zero, bzero_add, bzero_circ]
  · simp only [bmul, iota12, iota13, iota23, bcirc_zero]

/-- **Theorem (Exact 3-Body Non-Abelian Lax Factorization in `𝒢_3(B)`)**:
    In every tetrahedral skew brace `B` (without ring structure or commutativity),
    the triple refactorization `ι₁₂(u) • ι₁₃(v) • ι₂₃(w) = ι₂₃(z) • ι₁₃(y) • ι₁₂(x)`
    holds if and only if `u = μ_z⁻¹(λ_y(x))`, `v = u⁻¹ᵇ ∘ᵇ (y ∘ᵇ x)`, and `w = z`. -/
theorem lax3_exact_factorization (x y z u v w : B) :
    bmul (bmul (iota12 u) (iota13 v)) (iota23 w) =
    bmul (bmul (iota23 z) (iota13 y)) (iota12 x) ↔
    (u = mu (z⁻¹ᵇ) (lam y x) ∧ v = (u⁻¹ᵇ) ∘ᵇ (y ∘ᵇ x) ∧ w = z) := by
  rw [lax3_lhs, lax3_rhs]
  constructor
  · intro h
    have h1 := congrArg BimoduleTriple.diag1 h
    have h2 := congrArg BimoduleTriple.off h
    have h3 := congrArg BimoduleTriple.diag2 h
    dsimp only at h1 h2 h3
    subst h3
    have hu : u = mu (w⁻¹ᵇ) (lam y x) := by
      rw [← h2, mu_inv_left]
    have hv : v = (u⁻¹ᵇ) ∘ᵇ (y ∘ᵇ x) := by
      rw [← h1, binv_circ_cancel_left]
    exact ⟨hu, hv, rfl⟩
  · rintro ⟨hu, hv, hw⟩
    subst hw
    apply ext
    · rw [hv, bcirc_inv_cancel_left]
    · rw [hu, mu_inv_right]
    · rfl

end Lax3
end BimoduleTriple

/-! ## Part B: Central Finite Sums and the General `n × n` Tower `𝒢_n(B)` -/

section CentralSums

variable {B : Type u} [TetrahedralSkewBrace B]

/-- Finite left-associated sum `f 0 ⊞ f 1 ⊞ ⋯ ⊞ f (m - 1)` in `(B, ⊞)`. -/
def sumNat : Nat → (Nat → B) → B
  | 0, _ => bzero
  | m + 1, f => sumNat m f ⊞ f m

/-- Predicate asserting that `z` lies in the additive center `Z(B, ⊞)`. -/
def IsCentral (z : B) : Prop := ∀ x : B, z ⊞ x = x ⊞ z

theorem isCentral_zero : IsCentral (bzero : B) := fun x => by rw [bzero_add, badd_zero]

theorem isCentral_star (a b : B) : IsCentral (a ⋆ b) := fun x => star_central a b x

theorem isCentral_add {a b : B} (ha : IsCentral a) (hb : IsCentral b) : IsCentral (a ⊞ b) :=
  fun x => by rw [badd_assoc, hb x, ← badd_assoc, ha x, badd_assoc]

theorem isCentral_neg {a : B} (ha : IsCentral a) : IsCentral (⊝a) := by
  intro x
  apply badd_left_cancel (a := a)
  rw [badd_neg_cancel_left, ← badd_assoc, ha x, badd_assoc, badd_neg, badd_zero]

theorem isCentral_sumNat (m : Nat) (f : Nat → B) (hf : ∀ k, k < m → IsCentral (f k)) :
    IsCentral (sumNat m f) := by
  induction m with
  | zero => exact isCentral_zero
  | succ m ih =>
    apply isCentral_add
    · exact ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    · exact hf m (Nat.lt_succ_self m)

theorem sumNat_congr (m : Nat) {f g : Nat → B} (h : ∀ k, k < m → f k = g k) :
    sumNat m f = sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumNat_zero (m : Nat) {f : Nat → B} (h : ∀ k, k < m → f k = bzero) :
    sumNat m f = bzero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m), bzero_add]

theorem sumNat_add (m : Nat) (f g : Nat → B)
    (hf : ∀ k, k < m → IsCentral (f k)) (hg : ∀ k, k < m → IsCentral (g k)) :
    sumNat m (fun k => f k ⊞ g k) = sumNat m f ⊞ sumNat m g := by
  induction m with
  | zero => simp [sumNat, bzero_add]
  | succ m ih =>
    simp only [sumNat]
    have hih := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
                   (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    have hgm : IsCentral (sumNat m g) :=
      isCentral_sumNat m g (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    rw [hih]
    calc
      (sumNat m f ⊞ sumNat m g) ⊞ (f m ⊞ g m)
          = sumNat m f ⊞ (sumNat m g ⊞ (f m ⊞ g m)) := badd_assoc _ _ _
      _   = sumNat m f ⊞ ((sumNat m g ⊞ f m) ⊞ g m) := by rw [← badd_assoc (sumNat m g)]
      _   = sumNat m f ⊞ ((f m ⊞ sumNat m g) ⊞ g m) := by rw [hgm (f m)]
      _   = sumNat m f ⊞ (f m ⊞ (sumNat m g ⊞ g m)) := by rw [badd_assoc (f m)]
      _   = (sumNat m f ⊞ f m) ⊞ (sumNat m g ⊞ g m) := (badd_assoc _ _ _).symm

theorem star_sumNat_left (m : Nat) (f : Nat → B) (c : B) :
    sumNat m f ⋆ c = sumNat m (fun k => f k ⋆ c) := by
  induction m with
  | zero => exact star_zero_left c
  | succ m ih => simp only [sumNat, star_add_left, ih]

theorem star_sumNat_right (m : Nat) (a : B) (f : Nat → B) :
    a ⋆ sumNat m f = sumNat m (fun k => a ⋆ f k) := by
  induction m with
  | zero => exact star_zero_right a
  | succ m ih => simp only [sumNat, star_add_right, ih]

theorem lam_sumNat (m : Nat) (a : B) (f : Nat → B) :
    lam a (sumNat m f) = sumNat m (fun k => lam a (f k)) := by
  induction m with
  | zero => exact lam_apply_zero a
  | succ m ih => simp only [sumNat, lam_add, ih]

theorem mu_sumNat (m : Nat) (c : B) (f : Nat → B) :
    mu c (sumNat m f) = sumNat m (fun k => mu c (f k)) := by
  induction m with
  | zero => exact mu_apply_zero c
  | succ m ih => simp only [sumNat, mu_add, ih]

theorem sumNat_swap (m₁ m₂ : Nat) (F : Nat → Nat → B)
    (hF : ∀ k l, k < m₁ → l < m₂ → IsCentral (F k l)) :
    sumNat m₁ (fun k => sumNat m₂ (fun l => F k l)) =
    sumNat m₂ (fun l => sumNat m₁ (fun k => F k l)) := by
  induction m₁ with
  | zero =>
    simp only [sumNat]
    exact (sumNat_zero m₂ (fun _ _ => rfl)).symm
  | succ m₁ ih =>
    simp only [sumNat]
    have h1 := ih (fun k l hk hl => hF k l (Nat.lt_succ_of_lt hk) hl)
    rw [h1]
    symm
    apply sumNat_add m₂
    · intro l hl
      exact isCentral_sumNat m₁ (fun k => F k l)
        (fun k hk => hF k l (Nat.lt_succ_of_lt hk) hl)
    · intro l hl
      exact hF m₁ l (Nat.lt_succ_self m₁) hl

theorem map_sumNat {A : Type v} [TetrahedralSkewBrace A] (f : SkewBraceHom A B)
    (m : Nat) (g : Nat → A) :
    f.toFun (sumNat m g) = sumNat m (fun k => f.toFun (g k)) := by
  induction m with
  | zero => exact f.map_zero
  | succ m ih => simp only [sumNat, f.map_add, ih]

/-- Guarded sum over `k` with `i < k < j` inside `Fin n`. -/
def sumBetween (n : Nat) (i j : Fin n) (g : Fin n → B) : B :=
  sumNat n (fun k =>
    if hk : k < n then
      if i.val < k ∧ k < j.val then g ⟨k, hk⟩ else bzero
    else bzero)

theorem isCentral_sumBetween (n : Nat) (i j : Fin n) (g : Fin n → B)
    (hg : ∀ k : Fin n, i.val < k.val ∧ k.val < j.val → IsCentral (g k)) :
    IsCentral (sumBetween n i j g) := by
  apply isCentral_sumNat
  intro k _
  by_cases hk : k < n
  · simp only [hk, dite_true]
    by_cases hcond : i.val < k ∧ k < j.val
    · simp only [hcond, if_true]
      exact hg ⟨k, hk⟩ hcond
    · simp only [hcond, if_false]
      exact isCentral_zero
  · simp only [hk, dite_false]
    exact isCentral_zero

theorem sumBetween_congr (n : Nat) (i j : Fin n) {g₁ g₂ : Fin n → B}
    (h : ∀ k : Fin n, i.val < k.val ∧ k.val < j.val → g₁ k = g₂ k) :
    sumBetween n i j g₁ = sumBetween n i j g₂ := by
  apply sumNat_congr
  intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp only [hcond, if_true]; exact h ⟨k, hk⟩ hcond
  · simp only [hcond, if_false]

theorem sumBetween_zero (n : Nat) (i j : Fin n) {g : Fin n → B}
    (h : ∀ k : Fin n, i.val < k.val ∧ k.val < j.val → g k = bzero) :
    sumBetween n i j g = bzero := by
  apply sumNat_zero
  intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp only [hcond, if_true]; exact h ⟨k, hk⟩ hcond
  · simp only [hcond, if_false]

theorem sumBetween_add (n : Nat) (i j : Fin n) (g₁ g₂ : Fin n → B)
    (h1 : ∀ k : Fin n, i.val < k.val ∧ k.val < j.val → IsCentral (g₁ k))
    (h2 : ∀ k : Fin n, i.val < k.val ∧ k.val < j.val → IsCentral (g₂ k)) :
    sumBetween n i j (fun k => g₁ k ⊞ g₂ k) = sumBetween n i j g₁ ⊞ sumBetween n i j g₂ := by
  unfold sumBetween
  rw [← sumNat_add]
  · apply sumNat_congr; intro k hk
    simp only [hk, dite_true]
    by_cases hcond : i.val < k ∧ k < j.val
    · simp [hcond]
    · simp [hcond, bzero_add]
  · intro k hk
    simp only [hk, dite_true]
    by_cases hcond : i.val < k ∧ k < j.val
    · simp only [hcond, if_true]; exact h1 ⟨k, hk⟩ hcond
    · simp only [hcond, if_false]; exact isCentral_zero
  · intro k hk
    simp only [hk, dite_true]
    by_cases hcond : i.val < k ∧ k < j.val
    · simp only [hcond, if_true]; exact h2 ⟨k, hk⟩ hcond
    · simp only [hcond, if_false]; exact isCentral_zero

theorem lam_sumBetween (n : Nat) (i j : Fin n) (a : B) (g : Fin n → B) :
    lam a (sumBetween n i j g) = sumBetween n i j (fun k => lam a (g k)) := by
  unfold sumBetween
  rw [lam_sumNat]
  apply sumNat_congr; intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp [hcond]
  · simp [hcond, lam_apply_zero]

theorem mu_sumBetween (n : Nat) (i j : Fin n) (c : B) (g : Fin n → B) :
    mu c (sumBetween n i j g) = sumBetween n i j (fun k => mu c (g k)) := by
  unfold sumBetween
  rw [mu_sumNat]
  apply sumNat_congr; intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp [hcond]
  · simp [hcond, mu_apply_zero]

theorem star_sumBetween_left (n : Nat) (i j : Fin n) (g : Fin n → B) (c : B) :
    sumBetween n i j g ⋆ c = sumBetween n i j (fun k => g k ⋆ c) := by
  unfold sumBetween
  rw [star_sumNat_left]
  apply sumNat_congr; intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp [hcond]
  · simp [hcond, star_zero_left]

theorem star_sumBetween_right (n : Nat) (i j : Fin n) (a : B) (g : Fin n → B) :
    a ⋆ sumBetween n i j g = sumBetween n i j (fun k => a ⋆ g k) := by
  unfold sumBetween
  rw [star_sumNat_right]
  apply sumNat_congr; intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp [hcond]
  · simp [hcond, star_zero_right]

theorem map_sumBetween {A : Type v} [TetrahedralSkewBrace A] (f : SkewBraceHom A B)
    (n : Nat) (i j : Fin n) (g : Fin n → A) :
    f.toFun (sumBetween n i j g) = sumBetween n i j (fun k => f.toFun (g k)) := by
  unfold sumBetween
  rw [map_sumNat f]
  apply sumNat_congr; intro k hk
  simp only [hk, dite_true]
  by_cases hcond : i.val < k ∧ k < j.val
  · simp [hcond]
  · simp [hcond, f.map_zero]

/-- Clean algebraic rearrangement helper for `uCirc_assoc`. -/
private theorem assoc_rearrange {T1 S1 T2 S2 S3 S4 T3 : B}
    (hS2 : IsCentral S2) (hS3 : IsCentral S3) :
    (((T1 ⊞ S1) ⊞ T2) ⊞ ((S2 ⊞ S3) ⊞ S4)) ⊞ T3 =
    (T1 ⊞ ((S1 ⊞ S3) ⊞ S2)) ⊞ ((T2 ⊞ S4) ⊞ T3) := by
  have hS23 : IsCentral (S2 ⊞ S3) := isCentral_add hS2 hS3
  calc
    (((T1 ⊞ S1) ⊞ T2) ⊞ ((S2 ⊞ S3) ⊞ S4)) ⊞ T3
        = (((T1 ⊞ S1) ⊞ T2) ⊞ (S2 ⊞ S3)) ⊞ (S4 ⊞ T3) := by
            rw [← badd_assoc ((T1 ⊞ S1) ⊞ T2) (S2 ⊞ S3) S4, badd_assoc]
    _   = ((T1 ⊞ S1) ⊞ (T2 ⊞ (S2 ⊞ S3))) ⊞ (S4 ⊞ T3) := by
            rw [badd_assoc (T1 ⊞ S1) T2 (S2 ⊞ S3)]
    _   = ((T1 ⊞ S1) ⊞ ((S2 ⊞ S3) ⊞ T2)) ⊞ (S4 ⊞ T3) := by
            rw [← hS23 T2]
    _   = (((T1 ⊞ S1) ⊞ (S2 ⊞ S3)) ⊞ T2) ⊞ (S4 ⊞ T3) := by
            rw [← badd_assoc (T1 ⊞ S1) (S2 ⊞ S3) T2]
    _   = ((T1 ⊞ S1) ⊞ (S2 ⊞ S3)) ⊞ (T2 ⊞ (S4 ⊞ T3)) := badd_assoc _ _ _
    _   = (T1 ⊞ (S1 ⊞ (S2 ⊞ S3))) ⊞ ((T2 ⊞ S4) ⊞ T3) := by
            rw [badd_assoc T1 S1 (S2 ⊞ S3), badd_assoc T2 S4 T3]
    _   = (T1 ⊞ (S1 ⊞ (S3 ⊞ S2))) ⊞ ((T2 ⊞ S4) ⊞ T3) := by
            rw [hS2 S3]
    _   = (T1 ⊞ ((S1 ⊞ S3) ⊞ S2)) ⊞ ((T2 ⊞ S4) ⊞ T3) := by
            rw [← badd_assoc S1 S3 S2]

private theorem left_distrib_rearrange (a d1 d2 l1 l2 s1 s2 : B)
    (hs2 : IsCentral s2) :
    (mu (d1 ⊞ d2) a ⊞ (s1 ⊞ s2)) ⊞ (l1 ⊞ l2) =
    (((mu d1 a ⊞ s1) ⊞ l1) ⊞ (⊝a)) ⊞ ((mu d2 a ⊞ s2) ⊞ l2) := by
  calc
    (mu (d1 ⊞ d2) a ⊞ (s1 ⊞ s2)) ⊞ (l1 ⊞ l2)
        = ((a ⊞ ((a ⋆ d1) ⊞ (a ⋆ d2))) ⊞ (s1 ⊞ s2)) ⊞ (l1 ⊞ l2) := by
            rw [mu_eq_add_star, star_add_right]
    _   = (((a ⊞ (a ⋆ d1)) ⊞ (a ⋆ d2)) ⊞ (s1 ⊞ s2)) ⊞ (l1 ⊞ l2) := by
            rw [← badd_assoc a (a ⋆ d1) (a ⋆ d2)]
    _   = ((mu d1 a ⊞ (a ⋆ d2)) ⊞ (s1 ⊞ s2)) ⊞ (l1 ⊞ l2) := by
            rw [← mu_eq_add_star]
    _   = (mu d1 a ⊞ ((a ⋆ d2) ⊞ (s1 ⊞ s2))) ⊞ (l1 ⊞ l2) := by
            rw [badd_assoc (mu d1 a)]
    _   = (mu d1 a ⊞ (s1 ⊞ ((a ⋆ d2) ⊞ s2))) ⊞ (l1 ⊞ l2) := by
            rw [← badd_assoc (a ⋆ d2) s1 s2, star_central a d2 s1, badd_assoc s1]
    _   = ((mu d1 a ⊞ s1) ⊞ ((a ⋆ d2) ⊞ s2)) ⊞ (l1 ⊞ l2) := by
            rw [← badd_assoc (mu d1 a) s1]
    _   = (mu d1 a ⊞ s1) ⊞ (((a ⋆ d2) ⊞ s2) ⊞ (l1 ⊞ l2)) := badd_assoc _ _ _
    _   = (mu d1 a ⊞ s1) ⊞ ((((a ⋆ d2) ⊞ s2) ⊞ l1) ⊞ l2) := by
            rw [← badd_assoc ((a ⋆ d2) ⊞ s2) l1 l2]
    _   = (mu d1 a ⊞ s1) ⊞ ((l1 ⊞ ((a ⋆ d2) ⊞ s2)) ⊞ l2) := by
            rw [(isCentral_add (isCentral_star a d2) hs2) l1]
    _   = (((mu d1 a ⊞ s1) ⊞ l1) ⊞ ((a ⋆ d2) ⊞ s2)) ⊞ l2 := by
            rw [← badd_assoc (mu d1 a ⊞ s1), ← badd_assoc (mu d1 a ⊞ s1)]
    _   = (((mu d1 a ⊞ s1) ⊞ l1) ⊞ (((⊝a) ⊞ mu d2 a) ⊞ s2)) ⊞ l2 := by
            rw [star_eq_neg_add_mu]
    _   = ((((mu d1 a ⊞ s1) ⊞ l1) ⊞ (⊝a)) ⊞ (mu d2 a ⊞ s2)) ⊞ l2 := by
            rw [badd_assoc (⊝a) (mu d2 a) s2, ← badd_assoc ((mu d1 a ⊞ s1) ⊞ l1) (⊝a)]
    _   = (((mu d1 a ⊞ s1) ⊞ l1) ⊞ (⊝a)) ⊞ ((mu d2 a ⊞ s2) ⊞ l2) := badd_assoc _ _ _

private theorem right_distrib_rearrange (c a1 a2 m1 m2 s1 s2 : B)
    (hs1 : IsCentral s1) :
    ((m1 ⊞ m2) ⊞ (s1 ⊞ s2)) ⊞ lam (a1 ⊞ a2) c =
    (((m1 ⊞ s1) ⊞ lam a1 c) ⊞ (⊝c)) ⊞ ((m2 ⊞ s2) ⊞ lam a2 c) := by
  calc
    ((m1 ⊞ m2) ⊞ (s1 ⊞ s2)) ⊞ lam (a1 ⊞ a2) c
        = ((m1 ⊞ m2) ⊞ (s1 ⊞ s2)) ⊞ (((a1 ⋆ c) ⊞ (a2 ⋆ c)) ⊞ c) := by
            rw [lam_eq_star_add, star_add_left]
    _   = ((m1 ⊞ m2) ⊞ (s1 ⊞ s2)) ⊞ ((a1 ⋆ c) ⊞ lam a2 c) := by
            rw [badd_assoc (a1 ⋆ c), ← lam_eq_star_add]
    _   = (((m1 ⊞ m2) ⊞ (s1 ⊞ s2)) ⊞ (a1 ⋆ c)) ⊞ lam a2 c := (badd_assoc _ _ _).symm
    _   = ((m1 ⊞ m2) ⊞ ((s1 ⊞ s2) ⊞ (a1 ⋆ c))) ⊞ lam a2 c := by
            rw [badd_assoc (m1 ⊞ m2)]
    _   = ((m1 ⊞ m2) ⊞ ((s1 ⊞ (a1 ⋆ c)) ⊞ s2)) ⊞ lam a2 c := by
            rw [badd_assoc s1 s2 (a1 ⋆ c), ← star_central a1 c s2, ← badd_assoc s1]
    _   = (((m1 ⊞ m2) ⊞ (s1 ⊞ (a1 ⋆ c))) ⊞ s2) ⊞ lam a2 c := by
            rw [← badd_assoc (m1 ⊞ m2) (s1 ⊞ (a1 ⋆ c)) s2]
    _   = ((m1 ⊞ (m2 ⊞ (s1 ⊞ (a1 ⋆ c)))) ⊞ s2) ⊞ lam a2 c := by
            rw [badd_assoc m1 m2 (s1 ⊞ (a1 ⋆ c))]
    _   = ((m1 ⊞ ((s1 ⊞ (a1 ⋆ c)) ⊞ m2)) ⊞ s2) ⊞ lam a2 c := by
            rw [← (isCentral_add hs1 (isCentral_star a1 c)) m2]
    _   = (((m1 ⊞ (s1 ⊞ (a1 ⋆ c))) ⊞ m2) ⊞ s2) ⊞ lam a2 c := by
            rw [← badd_assoc m1 (s1 ⊞ (a1 ⋆ c)) m2]
    _   = (((m1 ⊞ (s1 ⊞ (lam a1 c ⊞ (⊝c)))) ⊞ m2) ⊞ s2) ⊞ lam a2 c := by
            rw [star_eq_lam_sub]
    _   = ((((m1 ⊞ s1) ⊞ lam a1 c) ⊞ (⊝c)) ⊞ (m2 ⊞ s2)) ⊞ lam a2 c := by
            rw [← badd_assoc m1 s1, ← badd_assoc (m1 ⊞ s1) (lam a1 c) (⊝c),
                badd_assoc (((m1 ⊞ s1) ⊞ lam a1 c) ⊞ (⊝c)) m2 s2]
    _   = (((m1 ⊞ s1) ⊞ lam a1 c) ⊞ (⊝c)) ⊞ ((m2 ⊞ s2) ⊞ lam a2 c) := badd_assoc _ _ _

end CentralSums

/-! ### The General `n × n` Matrix-Free Upper-Triangular Skew-Brace Tower `UpperTri n B` -/

/-- An element of `𝒢_n(B) = UpperTri n B` is an `n × n` upper-triangular array over `B`
    with `entry i j = bzero` whenever `j < i`. -/
structure UpperTri (n : Nat) (B : Type u) [TwoSidedSkewBrace B] where
  entry : Fin n → Fin n → B
  lower_zero : ∀ i j : Fin n, j.val < i.val → entry i j = bzero

namespace UpperTri

variable {n : Nat} {B : Type u}

theorem ext [TwoSidedSkewBrace B] {X Y : UpperTri n B}
    (h : ∀ i j : Fin n, X.entry i j = Y.entry i j) : X = Y := by
  cases X; cases Y
  simp only [mk.injEq]
  funext i j
  exact h i j

section TetrahedralTower

variable [TetrahedralSkewBrace B]

/-- Entrywise additive operations on `UpperTri n B`. -/
def uAdd (X Y : UpperTri n B) : UpperTri n B where
  entry := fun i j => X.entry i j ⊞ Y.entry i j
  lower_zero := fun i j h => by dsimp only; rw [X.lower_zero i j h, Y.lower_zero i j h, bzero_add]

def uZero : UpperTri n B where
  entry := fun _ _ => bzero
  lower_zero := fun _ _ _ => rfl

def uNeg (X : UpperTri n B) : UpperTri n B where
  entry := fun i j => ⊝(X.entry i j)
  lower_zero := fun i j h => by dsimp only; rw [X.lower_zero i j h, bneg_zero]

/-- Central strictly-intermediate star sum `∑_{i < k < j} X_{i,k} ⋆ Y_{k,j}`. -/
def starSum (X Y : UpperTri n B) (i j : Fin n) : B :=
  sumBetween n i j (fun k => X.entry i k ⋆ Y.entry k j)

theorem isCentral_starSum (X Y : UpperTri n B) (i j : Fin n) :
    IsCentral (starSum X Y i j) :=
  isCentral_sumBetween n i j _ (fun _ _ => isCentral_star _ _)

theorem starSum_zero_left (Y : UpperTri n B) (i j : Fin n) :
    starSum (uZero (n := n) (B := B)) Y i j = bzero :=
  sumBetween_zero n i j (fun _ _ => star_zero_left _)

theorem starSum_zero_right (X : UpperTri n B) (i j : Fin n) :
    starSum X (uZero (n := n) (B := B)) i j = bzero :=
  sumBetween_zero n i j (fun _ _ => star_zero_right _)

/-- Matrix-free non-abelian upper-triangular circle product on `𝒢_n(B)`:
    - Diagonal (`i = j`): `X_{ii} ∘ᵇ Y_{ii}`
    - Strictly upper (`i < j`): `μ_{Y_{jj}}(X_{ij}) ⊞ (∑_{i<k<j} X_{ik} ⋆ Y_{kj}) ⊞ λ_{X_{ii}}(Y_{ij})`
    - Strictly lower (`j < i`): `bzero`. -/
def uCirc (X Y : UpperTri n B) : UpperTri n B where
  entry := fun i j =>
    if j.val < i.val then bzero
    else if i.val = j.val then X.entry i j ∘ᵇ Y.entry i j
    else (mu (Y.entry j j) (X.entry i j) ⊞ starSum X Y i j) ⊞ lam (X.entry i i) (Y.entry i j)
  lower_zero := fun i j h => by simp [h]

theorem uCirc_diag (X Y : UpperTri n B) (i : Fin n) :
    (uCirc X Y).entry i i = X.entry i i ∘ᵇ Y.entry i i := by
  simp [uCirc]

theorem uCirc_strict (X Y : UpperTri n B) {i j : Fin n} (hij : i.val < j.val) :
    (uCirc X Y).entry i j =
      (mu (Y.entry j j) (X.entry i j) ⊞ starSum X Y i j) ⊞ lam (X.entry i i) (Y.entry i j) := by
  have h1 : ¬ (j.val < i.val) := by omega
  have h2 : ¬ (i.val = j.val) := by omega
  simp [uCirc, h1, h2]

theorem uCirc_zero_left (Y : UpperTri n B) : uCirc uZero Y = Y := by
  apply ext; intro i j
  by_cases hlt : j.val < i.val
  · rw [(uCirc uZero Y).lower_zero i j hlt, Y.lower_zero i j hlt]
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [uCirc_diag]; exact bzero_circ _
    · have hij : i.val < j.val := by omega
      rw [uCirc_strict uZero Y hij, starSum_zero_left]
      simp only [uZero, mu_apply_zero, lam_zero, bzero_add]

theorem uCirc_zero_right (X : UpperTri n B) : uCirc X uZero = X := by
  apply ext; intro i j
  by_cases hlt : j.val < i.val
  · rw [(uCirc X uZero).lower_zero i j hlt, X.lower_zero i j hlt]
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [uCirc_diag]; exact bcirc_zero _
    · have hij : i.val < j.val := by omega
      rw [uCirc_strict X uZero hij, starSum_zero_right]
      simp only [uZero, mu_zero, lam_apply_zero, badd_zero]

/-- **Associativity of `uCirc` on `𝒢_n(B)` for arbitrary `n : Nat`**. -/
theorem uCirc_assoc (X Y Z : UpperTri n B) :
    uCirc (uCirc X Y) Z = uCirc X (uCirc Y Z) := by
  apply ext; intro i j
  by_cases hlt : j.val < i.val
  · rw [(uCirc (uCirc X Y) Z).lower_zero i j hlt, (uCirc X (uCirc Y Z)).lower_zero i j hlt]
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      simp only [uCirc_diag, bcirc_assoc]
    · have hij : i.val < j.val := by omega
      rw [uCirc_strict (uCirc X Y) Z hij, uCirc_strict X (uCirc Y Z) hij]
      rw [uCirc_diag X Y i, uCirc_diag Y Z j]
      rw [uCirc_strict X Y hij, uCirc_strict Y Z hij]
      simp only [mu_add, lam_add, mu_comp, lam_comp]
      -- LHS intermediate sum split into 3 central sums
      have hL_sum : starSum (uCirc X Y) Z i j =
          (sumBetween n i j (fun l => X.entry i l ⋆ lam (Y.entry l l) (Z.entry l j))
           ⊞ sumBetween n i j (fun l => starSum X Y i l ⋆ Z.entry l j))
          ⊞ lam (X.entry i i) (starSum Y Z i j) := by
        unfold starSum
        rw [lam_sumBetween]
        rw [← sumBetween_add n i j _ _
              (fun _ _ => isCentral_star _ _)
              (fun _ _ => isCentral_star _ _)]
        rw [← sumBetween_add n i j _ _
              (fun _ _ => isCentral_add (isCentral_star _ _) (isCentral_star _ _))
              (fun l _ => by rw [lam_star]; exact isCentral_star _ _)]
        apply sumBetween_congr; intro l hl
        rw [uCirc_strict X Y hl.1, star_add_left, star_add_left, star_mu_eq_star_lam, ← lam_star]
        rfl
      -- RHS intermediate sum split into 3 central sums
      have hR_sum : starSum X (uCirc Y Z) i j =
          (mu (Z.entry j j) (starSum X Y i j)
           ⊞ sumBetween n i j (fun k => X.entry i k ⋆ starSum Y Z k j))
          ⊞ sumBetween n i j (fun k => X.entry i k ⋆ lam (Y.entry k k) (Z.entry k j)) := by
        unfold starSum
        rw [mu_sumBetween]
        rw [← sumBetween_add n i j _ _
              (fun k _ => by rw [mu_star]; exact isCentral_star _ _)
              (fun _ _ => isCentral_star _ _)]
        rw [← sumBetween_add n i j _ _
              (fun k _ => isCentral_add (by rw [mu_star]; exact isCentral_star _ _) (isCentral_star _ _))
              (fun _ _ => isCentral_star _ _)]
        apply sumBetween_congr; intro k hk
        rw [uCirc_strict Y Z hk.2, star_add_right, star_add_right, ← mu_star]
        rfl
      -- Fubini double-sum swap: ∑_{i<l<j} (∑_{i<k<l} X_{ik}⋆Y_{kl})⋆Z_{lj}
      --                       = ∑_{i<k<j} X_{ik}⋆(∑_{k<l<j} Y_{kl}⋆Z_{lj})
      have hDouble :
          sumBetween n i j (fun l => starSum X Y i l ⋆ Z.entry l j) =
          sumBetween n i j (fun k => X.entry i k ⋆ starSum Y Z k j) := by
        let F : Nat → Nat → B := fun k l =>
          if hk : k < n then
            if hl : l < n then
              if i.val < k ∧ k < l ∧ l < j.val then
                (X.entry i ⟨k, hk⟩ ⋆ Y.entry ⟨k, hk⟩ ⟨l, hl⟩) ⋆ Z.entry ⟨l, hl⟩ j
              else bzero
            else bzero
          else bzero
        have hF_cent : ∀ k l, k < n → l < n → IsCentral (F k l) := by
          intro k l hk hl
          dsimp only [F]
          simp only [hk, hl, dite_true]
          by_cases hcond : i.val < k ∧ k < l ∧ l < j.val
          · simp only [hcond, if_true]; exact isCentral_star _ _
          · simp only [hcond, if_false]; exact isCentral_zero
        have h1 : sumBetween n i j (fun l => starSum X Y i l ⋆ Z.entry l j) =
            sumNat n (fun l => sumNat n (fun k => F k l)) := by
          unfold sumBetween
          apply sumNat_congr; intro l hl
          simp only [hl, dite_true]
          by_cases hlj : i.val < l ∧ l < j.val
          · rw [if_pos hlj]
            rw [starSum, star_sumBetween_left]
            unfold sumBetween
            apply sumNat_congr; intro k hk
            dsimp only [F]
            simp only [hk, hl, dite_true]
            by_cases hkl : i.val < k ∧ k < l
            · have htr : i.val < k ∧ k < l ∧ l < j.val := ⟨hkl.1, hkl.2, hlj.2⟩
              simp [hkl, htr]
            · have hnt : ¬ (i.val < k ∧ k < l ∧ l < j.val) := fun h => hkl ⟨h.1, h.2.1⟩
              simp [hkl, hnt]
          · rw [if_neg hlj]
            symm; apply sumNat_zero; intro k hk
            dsimp only [F]
            have hnt : ¬ (i.val < k ∧ k < l ∧ l < j.val) :=
              fun h => hlj ⟨Nat.lt_trans h.1 h.2.1, h.2.2⟩
            simp [hk, hl, hnt]
        have h2 : sumBetween n i j (fun k => X.entry i k ⋆ starSum Y Z k j) =
            sumNat n (fun k => sumNat n (fun l => F k l)) := by
          unfold sumBetween
          apply sumNat_congr; intro k hk
          simp only [hk, dite_true]
          by_cases hkj : i.val < k ∧ k < j.val
          · rw [if_pos hkj]
            rw [starSum, star_sumBetween_right]
            unfold sumBetween
            apply sumNat_congr; intro l hl
            dsimp only [F]
            simp only [hk, hl, dite_true]
            by_cases hkl : k < l ∧ l < j.val
            · have htr : i.val < k ∧ k < l ∧ l < j.val := ⟨hkj.1, hkl.1, hkl.2⟩
              simp [hkl, htr, star_assoc]
            · have hnt : ¬ (i.val < k ∧ k < l ∧ l < j.val) := fun h => hkl ⟨h.2.1, h.2.2⟩
              simp [hkl, hnt]
          · rw [if_neg hkj]
            symm; apply sumNat_zero; intro l hl
            dsimp only [F]
            have hnt : ¬ (i.val < k ∧ k < l ∧ l < j.val) :=
              fun h => hkj ⟨h.1, Nat.lt_trans h.2.1 h.2.2⟩
            simp [hk, hl, hnt]
        rw [h1, h2]
        exact (sumNat_swap n n F hF_cent).symm
      rw [hL_sum, hR_sum, ← hDouble, lam_mu_comm (X.entry i i) (Z.entry j j) (Y.entry i j)]
      exact assoc_rearrange
        (isCentral_sumBetween n i j _ (fun _ _ => isCentral_star _ _))
        (isCentral_sumBetween n i j _ (fun _ _ => isCentral_star _ _))

/-- Constructive superdiagonal-recursive inverse entries for `𝒢_n(B)`. -/
def uInvEntry (X : UpperTri n B) : Nat → Fin n → Fin n → B
  | 0, i, j => if i.val = j.val then (X.entry i j)⁻¹ᵇ else bzero
  | d + 1, i, j =>
      if j.val < i.val then bzero
      else if i.val = j.val then (X.entry i j)⁻¹ᵇ
      else
        ⊝(lam (X.entry i i)⁻¹ᵇ
          (mu (X.entry j j)⁻¹ᵇ (X.entry i j) ⊞
           sumBetween n i j (fun k => X.entry i k ⋆ uInvEntry X d k j)))

theorem uInvEntry_lower (X : UpperTri n B) (d : Nat) (i j : Fin n) (h : j.val < i.val) :
    uInvEntry X d i j = bzero := by
  cases d with
  | zero =>
    have hne : i.val ≠ j.val := Nat.ne_of_gt h
    simp [uInvEntry, hne]
  | succ d => simp [uInvEntry, h]

theorem uInvEntry_diag (X : UpperTri n B) (d : Nat) (i : Fin n) :
    uInvEntry X d i i = (X.entry i i)⁻¹ᵇ := by
  cases d <;> simp [uInvEntry]

/-- Stability: `uInvEntry X d i j` is independent of `d` once `j.val - i.val ≤ d`. -/
theorem uInvEntry_stable (X : UpperTri n B) :
    ∀ d₁ d₂ (i j : Fin n), j.val - i.val ≤ d₁ → j.val - i.val ≤ d₂ →
      uInvEntry X d₁ i j = uInvEntry X d₂ i j := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ i j h1 _
    by_cases hlt : j.val < i.val
    · rw [uInvEntry_lower X 0 i j hlt, uInvEntry_lower X d₂ i j hlt]
    · have heq : i.val = j.val := by omega
      have hij : i = j := Fin.ext heq
      subst hij
      rw [uInvEntry_diag, uInvEntry_diag]
  | succ d₁ ih =>
    intro d₂ i j h1 h2
    cases d₂ with
    | zero =>
      by_cases hlt : j.val < i.val
      · rw [uInvEntry_lower X (d₁ + 1) i j hlt, uInvEntry_lower X 0 i j hlt]
      · have heq : i.val = j.val := by omega
        have hij : i = j := Fin.ext heq
        subst hij
        rw [uInvEntry_diag, uInvEntry_diag]
    | succ d₂ =>
      by_cases hlt : j.val < i.val
      · rw [uInvEntry_lower X (d₁ + 1) i j hlt, uInvEntry_lower X (d₂ + 1) i j hlt]
      · by_cases heq : i.val = j.val
        · have hij : i = j := Fin.ext heq
          subst hij
          rw [uInvEntry_diag, uInvEntry_diag]
        · simp only [uInvEntry, hlt, heq, if_false]
          congr 3
          apply sumBetween_congr; intro k hk
          congr 1
          exact ih d₂ k j (by omega) (by omega)

/-- Constructive `∘_G`-inverse in `UpperTri n B`. -/
def uInv (X : UpperTri n B) : UpperTri n B where
  entry := fun i j => uInvEntry X n i j
  lower_zero := fun i j h => uInvEntry_lower X n i j h

theorem uCirc_inv (X : UpperTri n B) : uCirc X (uInv X) = uZero := by
  apply ext; intro i j
  by_cases hlt : j.val < i.val
  · rw [(uCirc X (uInv X)).lower_zero i j hlt]; rfl
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [uCirc_diag]
      simp only [uInv, uInvEntry_diag, bcirc_inv, uZero]
    · have hij : i.val < j.val := by omega
      rw [uCirc_strict X (uInv X) hij]
      have hinv_j : (uInv X).entry j j = (X.entry j j)⁻¹ᵇ := uInvEntry_diag X n j
      have hinv_ij : (uInv X).entry i j =
          ⊝(lam (X.entry i i)⁻¹ᵇ
            (mu (X.entry j j)⁻¹ᵇ (X.entry i j) ⊞ starSum X (uInv X) i j)) := by
        change uInvEntry X n i j = _
        have hstep : uInvEntry X n i j = uInvEntry X ((j.val - i.val - 1) + 1) i j :=
          uInvEntry_stable X n ((j.val - i.val - 1) + 1) i j (by omega) (by omega)
        rw [hstep]
        simp only [uInvEntry, hlt, heq, if_false]
        congr 3
        unfold starSum
        apply sumBetween_congr; intro k hk
        congr 1
        exact uInvEntry_stable X (j.val - i.val - 1) n k j (by omega) (by omega)
      rw [hinv_j, hinv_ij, lam_neg, lam_inv_right, badd_neg]
      rfl

/-- Left inverse follows automatically from associativity and universal right inverses. -/
theorem uInv_circ (X : UpperTri n B) : uCirc (uInv X) X = uZero := by
  calc
    uCirc (uInv X) X
        = uCirc (uCirc (uInv X) X) (uCirc (uInv X) (uInv (uInv X))) := by
            rw [uCirc_inv (uInv X), uCirc_zero_right]
    _   = uCirc (uInv X) (uCirc (uCirc X (uInv X)) (uInv (uInv X))) := by
            rw [uCirc_assoc (uInv X) X, uCirc_assoc X (uInv X)]
    _   = uCirc (uInv X) (uInv (uInv X)) := by
            rw [uCirc_inv X, uCirc_zero_left]
    _   = uZero := uCirc_inv (uInv X)

/-- Left brace distributivity in `𝒢_n(B)`. -/
theorem uLeft_distrib (X Y Z : UpperTri n B) :
    uCirc X (uAdd Y Z) = uAdd (uAdd (uCirc X Y) (uNeg X)) (uCirc X Z) := by
  apply ext; intro i j
  by_cases hlt : j.val < i.val
  · rw [(uCirc X (uAdd Y Z)).lower_zero i j hlt,
        (uAdd (uAdd (uCirc X Y) (uNeg X)) (uCirc X Z)).lower_zero i j hlt]
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      change (uCirc X (uAdd Y Z)).entry i i =
        ((uCirc X Y).entry i i ⊞ (⊝(X.entry i i))) ⊞ (uCirc X Z).entry i i
      rw [uCirc_diag, uCirc_diag, uCirc_diag]
      exact TwoSidedSkewBrace.left_distrib _ _ _
    · have hij : i.val < j.val := by omega
      change (uCirc X (uAdd Y Z)).entry i j =
        ((uCirc X Y).entry i j ⊞ (⊝(X.entry i j))) ⊞ (uCirc X Z).entry i j
      rw [uCirc_strict X (uAdd Y Z) hij, uCirc_strict X Y hij, uCirc_strict X Z hij]
      have hss : starSum X (uAdd Y Z) i j = starSum X Y i j ⊞ starSum X Z i j := by
        unfold starSum
        rw [← sumBetween_add n i j _ _ (fun _ _ => isCentral_star _ _) (fun _ _ => isCentral_star _ _)]
        apply sumBetween_congr; intro k _
        exact star_add_right _ _ _
      rw [hss]
      change (mu (Y.entry j j ⊞ Z.entry j j) (X.entry i j) ⊞ (starSum X Y i j ⊞ starSum X Z i j)) ⊞
              lam (X.entry i i) (Y.entry i j ⊞ Z.entry i j) = _
      rw [lam_add]
      exact left_distrib_rearrange _ _ _ _ _ _ _ (isCentral_starSum X Z i j)

/-- Right brace distributivity in `𝒢_n(B)`. -/
theorem uRight_distrib (X Y Z : UpperTri n B) :
    uCirc (uAdd X Y) Z = uAdd (uAdd (uCirc X Z) (uNeg Z)) (uCirc Y Z) := by
  apply ext; intro i j
  by_cases hlt : j.val < i.val
  · rw [(uCirc (uAdd X Y) Z).lower_zero i j hlt,
        (uAdd (uAdd (uCirc X Z) (uNeg Z)) (uCirc Y Z)).lower_zero i j hlt]
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      change (uCirc (uAdd X Y) Z).entry i i =
        ((uCirc X Z).entry i i ⊞ (⊝(Z.entry i i))) ⊞ (uCirc Y Z).entry i i
      rw [uCirc_diag, uCirc_diag, uCirc_diag]
      exact TwoSidedSkewBrace.right_distrib _ _ _
    · have hij : i.val < j.val := by omega
      change (uCirc (uAdd X Y) Z).entry i j =
        ((uCirc X Z).entry i j ⊞ (⊝(Z.entry i j))) ⊞ (uCirc Y Z).entry i j
      rw [uCirc_strict (uAdd X Y) Z hij, uCirc_strict X Z hij, uCirc_strict Y Z hij]
      have hss : starSum (uAdd X Y) Z i j = starSum X Z i j ⊞ starSum Y Z i j := by
        unfold starSum
        rw [← sumBetween_add n i j _ _ (fun _ _ => isCentral_star _ _) (fun _ _ => isCentral_star _ _)]
        apply sumBetween_congr; intro k _
        exact star_add_left _ _ _
      rw [hss]
      change (mu (Z.entry j j) (X.entry i j ⊞ Y.entry i j) ⊞ (starSum X Z i j ⊞ starSum Y Z i j)) ⊞
              lam (X.entry i i ⊞ Y.entry i i) (Z.entry i j) = _
      rw [mu_add]
      exact right_distrib_rearrange _ _ _ _ _ _ _ (isCentral_starSum X Z i j)

instance instTwoSidedSkewBrace : TwoSidedSkewBrace (UpperTri n B) where
  badd := uAdd
  bzero := uZero
  bneg := uNeg
  bcirc := uCirc
  binv := uInv
  add_assoc := fun _ _ _ => ext fun _ _ => badd_assoc _ _ _
  zero_add := fun _ => ext fun _ _ => bzero_add _
  add_zero := fun _ => ext fun _ _ => badd_zero _
  neg_add := fun _ => ext fun _ _ => bneg_add _
  add_neg := fun _ => ext fun _ _ => badd_neg _
  circ_assoc := uCirc_assoc
  zero_circ := uCirc_zero_left
  circ_zero := uCirc_zero_right
  inv_circ := uInv_circ
  circ_inv := uCirc_inv
  left_distrib := uLeft_distrib
  right_distrib := uRight_distrib

/-- **Main Tower Theorem**: For every `n : Nat` and every tetrahedral skew brace `B`,
    the matrix-free upper-triangular structure `𝒢_n(B) = UpperTri n B` is itself
    a `TetrahedralSkewBrace`. -/
instance instTetrahedralSkewBrace : TetrahedralSkewBrace (UpperTri n B) where
  star_central := fun X Y Z => by
    apply ext; intro i j
    change ((⊝(X.entry i j) ⊞ (uCirc X Y).entry i j) ⊞ ⊝(Y.entry i j)) ⊞ Z.entry i j
         = Z.entry i j ⊞ ((⊝(X.entry i j) ⊞ (uCirc X Y).entry i j) ⊞ ⊝(Y.entry i j))
    by_cases hlt : j.val < i.val
    · rw [X.lower_zero i j hlt, Y.lower_zero i j hlt, (uCirc X Y).lower_zero i j hlt,
          bneg_zero, bzero_add, bzero_add, bzero_add, badd_zero]
    · by_cases heq : i.val = j.val
      · have hij : i = j := Fin.ext heq
        subst hij
        rw [uCirc_diag]
        exact star_central (X.entry i i) (Y.entry i i) (Z.entry i i)
      · have hij : i.val < j.val := by omega
        rw [uCirc_strict X Y hij]
        have hst : ((⊝(X.entry i j) ⊞ ((mu (Y.entry j j) (X.entry i j) ⊞ starSum X Y i j) ⊞
              lam (X.entry i i) (Y.entry i j))) ⊞ ⊝(Y.entry i j))
            = ((X.entry i j ⋆ Y.entry j j) ⊞ starSum X Y i j) ⊞ (X.entry i i ⋆ Y.entry i j) := by
          calc
            ((⊝(X.entry i j) ⊞ ((mu (Y.entry j j) (X.entry i j) ⊞ starSum X Y i j) ⊞
                lam (X.entry i i) (Y.entry i j))) ⊞ ⊝(Y.entry i j))
                = (((⊝(X.entry i j) ⊞ (mu (Y.entry j j) (X.entry i j) ⊞ starSum X Y i j)) ⊞
                    lam (X.entry i i) (Y.entry i j)) ⊞ ⊝(Y.entry i j)) := by
                      rw [← badd_assoc (⊝(X.entry i j))]
            _   = (⊝(X.entry i j) ⊞ (mu (Y.entry j j) (X.entry i j) ⊞ starSum X Y i j)) ⊞
                  (lam (X.entry i i) (Y.entry i j) ⊞ ⊝(Y.entry i j)) := badd_assoc _ _ _
            _   = (((⊝(X.entry i j) ⊞ mu (Y.entry j j) (X.entry i j)) ⊞ starSum X Y i j)) ⊞
                  (X.entry i i ⋆ Y.entry i j) := by
                    rw [← badd_assoc (⊝(X.entry i j)), ← star_eq_lam_sub]
            _   = ((X.entry i j ⋆ Y.entry j j) ⊞ starSum X Y i j) ⊞
                  (X.entry i i ⋆ Y.entry i j) := by rw [← star_eq_neg_add_mu]
        rw [hst]
        exact isCentral_add
          (isCentral_add (isCentral_star _ _) (isCentral_starSum X Y i j))
          (isCentral_star _ _) (Z.entry i j)

/-- **Endofunctoriality of `𝒢_n`**: Every morphism `f : A → C` of tetrahedral skew braces
    induces a morphism `𝒢_n(f) : UpperTri n A → UpperTri n C`. -/
def mapHom {A : Type u} {C : Type v} [TetrahedralSkewBrace A] [TetrahedralSkewBrace C]
    (n : Nat) (f : SkewBraceHom A C) : SkewBraceHom (UpperTri n A) (UpperTri n C) where
  toFun := fun X =>
    { entry := fun i j => f.toFun (X.entry i j)
      lower_zero := fun i j h => by dsimp only; rw [X.lower_zero i j h, f.map_zero] }
  map_add := fun X Y => ext fun i j => f.map_add (X.entry i j) (Y.entry i j)
  map_circ := fun X Y => by
    apply ext; intro i j
    change f.toFun ((uCirc X Y).entry i j) = (uCirc _ _).entry i j
    by_cases hlt : j.val < i.val
    · have hL : (uCirc X Y).entry i j = bzero := (uCirc X Y).lower_zero i j hlt
      rw [hL]
      exact Eq.trans f.map_zero (by simp [uCirc, hlt])
    · by_cases heq : i.val = j.val
      · have hij : i = j := Fin.ext heq
        subst hij
        rw [uCirc_diag, uCirc_diag, f.map_circ]
      · have hij : i.val < j.val := by omega
        rw [uCirc_strict X Y hij, uCirc_strict _ _ hij]
        rw [f.map_add, f.map_add, f.map_mu, f.map_lam]
        congr 2
        unfold starSum
        rw [map_sumBetween f]
        apply sumBetween_congr; intro k _
        exact f.map_star _ _

theorem mapHom_id (n : Nat) :
    mapHom (n := n) (SkewBraceHom.id B) = SkewBraceHom.id (UpperTri n B) := by
  apply SkewBraceHom.ext; intro X; apply ext; intro i j; rfl

theorem mapHom_comp {A : Type u} {C : Type v} {D : Type w}
    [TetrahedralSkewBrace A] [TetrahedralSkewBrace C] [TetrahedralSkewBrace D]
    (n : Nat) (g : SkewBraceHom C D) (f : SkewBraceHom A C) :
    mapHom n (SkewBraceHom.comp g f) = SkewBraceHom.comp (mapHom n g) (mapHom n f) := by
  apply SkewBraceHom.ext; intro X; apply ext; intro i j; rfl

/-- Preservation of non-abelianness: for every `n ≥ 1`, if `(B, ⊞)` is non-abelian,
    then `(UpperTri n B, ⊞)` is also non-abelian. -/
theorem nonabelian_of_nonabelian {n : Nat} (hn : 0 < n)
    (hnonab : ∃ a b : B, a ⊞ b ≠ b ⊞ a) :
    ∃ X Y : UpperTri n B, X ⊞ Y ≠ Y ⊞ X := by
  rcases hnonab with ⟨a, b, hab⟩
  let i0 : Fin n := ⟨0, hn⟩
  let X : UpperTri n B :=
    { entry := fun i j => if i = i0 ∧ j = i0 then a else bzero
      lower_zero := fun i j h => by
        have : ¬ (i = i0 ∧ j = i0) := by
          rintro ⟨rfl, rfl⟩; exact Nat.lt_irrefl 0 h
        simp [this] }
  let Y : UpperTri n B :=
    { entry := fun i j => if i = i0 ∧ j = i0 then b else bzero
      lower_zero := fun i j h => by
        have : ¬ (i = i0 ∧ j = i0) := by
          rintro ⟨rfl, rfl⟩; exact Nat.lt_irrefl 0 h
        simp [this] }
  refine ⟨X, Y, ?_⟩
  intro hEq
  have h00 := congrArg (fun M : UpperTri n B => M.entry i0 i0) hEq
  exact hab (by simpa [X, Y, TwoSidedSkewBrace.badd, uAdd] using h00)

end TetrahedralTower
end UpperTri
end TetrahedralSkewBraces
