/-!
  TetrahedralSkewBraces/Basic.lean

  Foundations of Two-Sided Skew Braces and Tetrahedral (Bicommuting/Central)
  Skew Braces, purely in Lean 4 core (no Mathlib, no custom axioms).

  Key universal results proved here:
  - Universal conjugation-commutator identity:
      lam a (mu c b) = (a ⋆ c) ⊞ mu c (lam a b) ⊞ (⊝(a ⋆ c))
  - Equivalence between bicommutativity (lam_a ∘ mu_c = mu_c ∘ lam_a)
    and centrality of the star product (a ⋆ c ∈ Z(B, ⊞))
  - Bi-additivity and associativity of ⋆ in every TetrahedralSkewBrace
  - Universal Commutator-Annihilation and Conjugation-Invariance theorems
  - Opposite-brace duality functor B ↦ Opp B
-/

namespace TetrahedralSkewBraces

universe u v w

/-- A two-sided skew brace `(B, ⊞, ∘ᵇ)` consists of two group structures
    `(B, ⊞, bzero, bneg)` and `(B, ∘ᵇ, bzero, binv)` sharing the identity element `bzero`
    and satisfying both left and right skew-brace distributivity.
    Neither group is assumed abelian. -/
class TwoSidedSkewBrace (B : Type u) where
  badd : B → B → B
  bzero : B
  bneg : B → B
  bcirc : B → B → B
  binv : B → B
  add_assoc : ∀ a b c : B, badd (badd a b) c = badd a (badd b c)
  zero_add : ∀ a : B, badd bzero a = a
  add_zero : ∀ a : B, badd a bzero = a
  neg_add : ∀ a : B, badd (bneg a) a = bzero
  add_neg : ∀ a : B, badd a (bneg a) = bzero
  circ_assoc : ∀ a b c : B, bcirc (bcirc a b) c = bcirc a (bcirc b c)
  zero_circ : ∀ a : B, bcirc bzero a = a
  circ_zero : ∀ a : B, bcirc a bzero = a
  inv_circ : ∀ a : B, bcirc (binv a) a = bzero
  circ_inv : ∀ a : B, bcirc a (binv a) = bzero
  left_distrib : ∀ a b c : B,
    bcirc a (badd b c) = badd (badd (bcirc a b) (bneg a)) (bcirc a c)
  right_distrib : ∀ a b c : B,
    bcirc (badd a b) c = badd (badd (bcirc a c) (bneg c)) (bcirc b c)

export TwoSidedSkewBrace (badd bzero bneg bcirc binv)

scoped infixl:65 " ⊞ " => TwoSidedSkewBrace.badd
scoped prefix:75 "⊝" => TwoSidedSkewBrace.bneg
scoped infixl:70 " ∘ᵇ " => TwoSidedSkewBrace.bcirc
scoped postfix:max "⁻¹ᵇ" => TwoSidedSkewBrace.binv

section TwoSided

variable {B : Type u} [TwoSidedSkewBrace B]

/-- Left brace automorphism `λ_a(b) = (-a) + (a ∘ b)`. -/
def lam (a b : B) : B := (⊝a) ⊞ (a ∘ᵇ b)

/-- Right brace automorphism `μ_b(a) = (a ∘ b) + (-b)`. -/
def mu (b a : B) : B := (a ∘ᵇ b) ⊞ (⊝b)

/-- Brace star product `a ⋆ b = (-a) + (a ∘ b) + (-b)`. -/
def star (a b : B) : B := ((⊝a) ⊞ (a ∘ᵇ b)) ⊞ (⊝b)

scoped infixl:72 " ⋆ " => star

/-- Additive commutator `[a, b]_+ = (-a) + (-b) + a + b`. -/
def bcomm (a b : B) : B := (((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ b

/-- Additive conjugation `(-g) + x + g`. -/
def bconj (g x : B) : B := ((⊝g) ⊞ x) ⊞ g

/-! ### Basic group lemmas for `(B, ⊞)` and `(B, ∘ᵇ)` -/

theorem badd_assoc (a b c : B) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) :=
  TwoSidedSkewBrace.add_assoc a b c

theorem bzero_add (a : B) : (bzero : B) ⊞ a = a :=
  TwoSidedSkewBrace.zero_add a

theorem badd_zero (a : B) : a ⊞ (bzero : B) = a :=
  TwoSidedSkewBrace.add_zero a

theorem bneg_add (a : B) : (⊝a) ⊞ a = bzero :=
  TwoSidedSkewBrace.neg_add a

theorem badd_neg (a : B) : a ⊞ (⊝a) = bzero :=
  TwoSidedSkewBrace.add_neg a

theorem bcirc_assoc (a b c : B) : (a ∘ᵇ b) ∘ᵇ c = a ∘ᵇ (b ∘ᵇ c) :=
  TwoSidedSkewBrace.circ_assoc a b c

theorem bzero_circ (a : B) : (bzero : B) ∘ᵇ a = a :=
  TwoSidedSkewBrace.zero_circ a

theorem bcirc_zero (a : B) : a ∘ᵇ (bzero : B) = a :=
  TwoSidedSkewBrace.circ_zero a

theorem binv_circ (a : B) : (a⁻¹ᵇ) ∘ᵇ a = bzero :=
  TwoSidedSkewBrace.inv_circ a

theorem bcirc_inv (a : B) : a ∘ᵇ (a⁻¹ᵇ) = bzero :=
  TwoSidedSkewBrace.circ_inv a

theorem badd_left_cancel {a b c : B} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun x => (⊝a) ⊞ x) h
  simpa [← badd_assoc, bneg_add, bzero_add] using h1

theorem badd_right_cancel {a b c : B} (h : b ⊞ a = c ⊞ a) : b = c := by
  have h1 := congrArg (fun x => x ⊞ (⊝a)) h
  simpa [badd_assoc, badd_neg, badd_zero] using h1

theorem bcirc_left_cancel {a b c : B} (h : a ∘ᵇ b = a ∘ᵇ c) : b = c := by
  have h1 := congrArg (fun x => (a⁻¹ᵇ) ∘ᵇ x) h
  simpa [← bcirc_assoc, binv_circ, bzero_circ] using h1

theorem bcirc_right_cancel {a b c : B} (h : b ∘ᵇ a = c ∘ᵇ a) : b = c := by
  have h1 := congrArg (fun x => x ∘ᵇ (a⁻¹ᵇ)) h
  simpa [bcirc_assoc, bcirc_inv, bcirc_zero] using h1

theorem bneg_eq_of_add_eq_zero {a b : B} (h : a ⊞ b = bzero) : b = ⊝a :=
  badd_left_cancel (a := a) (by rw [h, badd_neg])

theorem bneg_zero : ⊝(bzero : B) = bzero :=
  (bneg_eq_of_add_eq_zero (bzero_add bzero)).symm

theorem bneg_neg (a : B) : ⊝(⊝a) = a :=
  (bneg_eq_of_add_eq_zero (bneg_add a)).symm

theorem bneg_add_rev (a b : B) : ⊝(a ⊞ b) = (⊝b) ⊞ (⊝a) := by
  apply Eq.symm
  apply bneg_eq_of_add_eq_zero
  calc
    (a ⊞ b) ⊞ ((⊝b) ⊞ (⊝a))
        = a ⊞ (b ⊞ ((⊝b) ⊞ (⊝a))) := badd_assoc _ _ _
    _   = a ⊞ ((b ⊞ (⊝b)) ⊞ (⊝a)) := by rw [← badd_assoc b (⊝b)]
    _   = a ⊞ (bzero ⊞ (⊝a)) := by rw [badd_neg]
    _   = a ⊞ (⊝a) := by rw [bzero_add]
    _   = bzero := badd_neg a

theorem bneg_add_cancel_left (a b : B) : (⊝a) ⊞ (a ⊞ b) = b := by
  rw [← badd_assoc, bneg_add, bzero_add]

theorem badd_neg_cancel_left (a b : B) : a ⊞ ((⊝a) ⊞ b) = b := by
  rw [← badd_assoc, badd_neg, bzero_add]

theorem badd_neg_cancel_right (a b : B) : (a ⊞ b) ⊞ (⊝b) = a := by
  rw [badd_assoc, badd_neg, badd_zero]

theorem bneg_add_cancel_right (a b : B) : (a ⊞ (⊝b)) ⊞ b = a := by
  rw [badd_assoc, bneg_add, badd_zero]

theorem binv_eq_of_circ_eq_zero {a b : B} (h : a ∘ᵇ b = bzero) : b = a⁻¹ᵇ :=
  bcirc_left_cancel (a := a) (by rw [h, bcirc_inv])

theorem binv_zero : (bzero : B)⁻¹ᵇ = bzero :=
  (binv_eq_of_circ_eq_zero (bzero_circ bzero)).symm

theorem binv_inv (a : B) : (a⁻¹ᵇ)⁻¹ᵇ = a :=
  (binv_eq_of_circ_eq_zero (binv_circ a)).symm

theorem binv_circ_rev (a b : B) : (a ∘ᵇ b)⁻¹ᵇ = (b⁻¹ᵇ) ∘ᵇ (a⁻¹ᵇ) := by
  apply Eq.symm
  apply binv_eq_of_circ_eq_zero
  calc
    (a ∘ᵇ b) ∘ᵇ ((b⁻¹ᵇ) ∘ᵇ (a⁻¹ᵇ))
        = a ∘ᵇ (b ∘ᵇ ((b⁻¹ᵇ) ∘ᵇ (a⁻¹ᵇ))) := bcirc_assoc _ _ _
    _   = a ∘ᵇ ((b ∘ᵇ (b⁻¹ᵇ)) ∘ᵇ (a⁻¹ᵇ)) := by rw [← bcirc_assoc b (b⁻¹ᵇ)]
    _   = a ∘ᵇ (bzero ∘ᵇ (a⁻¹ᵇ)) := by rw [bcirc_inv]
    _   = a ∘ᵇ (a⁻¹ᵇ) := by rw [bzero_circ]
    _   = bzero := bcirc_inv a

theorem binv_circ_cancel_left (a b : B) : (a⁻¹ᵇ) ∘ᵇ (a ∘ᵇ b) = b := by
  rw [← bcirc_assoc, binv_circ, bzero_circ]

theorem bcirc_inv_cancel_left (a b : B) : a ∘ᵇ ((a⁻¹ᵇ) ∘ᵇ b) = b := by
  rw [← bcirc_assoc, bcirc_inv, bzero_circ]

theorem bcirc_inv_cancel_right (a b : B) : (a ∘ᵇ b) ∘ᵇ (b⁻¹ᵇ) = a := by
  rw [bcirc_assoc, bcirc_inv, bcirc_zero]

theorem binv_circ_cancel_right (a b : B) : (a ∘ᵇ (b⁻¹ᵇ)) ∘ᵇ b = a := by
  rw [bcirc_assoc, binv_circ, bcirc_zero]

/-! ### Identities for `lam`, `mu`, and `star` in arbitrary two-sided skew braces -/

theorem add_lam (a b : B) : a ⊞ lam a b = a ∘ᵇ b := by
  unfold lam; exact badd_neg_cancel_left a (a ∘ᵇ b)

theorem mu_add_self (a b : B) : mu b a ⊞ b = a ∘ᵇ b := by
  unfold mu; exact bneg_add_cancel_right (a ∘ᵇ b) b

theorem lam_zero (b : B) : lam bzero b = b := by
  unfold lam; rw [bneg_zero, bzero_circ, bzero_add]

theorem lam_apply_zero (a : B) : lam a bzero = bzero := by
  unfold lam; rw [bcirc_zero, bneg_add]

theorem mu_zero (a : B) : mu bzero a = a := by
  unfold mu; rw [bcirc_zero, bneg_zero, badd_zero]

theorem mu_apply_zero (b : B) : mu b bzero = bzero := by
  unfold mu; rw [bzero_circ, badd_neg]

theorem lam_add (a b c : B) : lam a (b ⊞ c) = lam a b ⊞ lam a c := by
  unfold lam
  rw [TwoSidedSkewBrace.left_distrib]
  calc
    (⊝a) ⊞ (((a ∘ᵇ b) ⊞ (⊝a)) ⊞ (a ∘ᵇ c))
        = ((⊝a) ⊞ ((a ∘ᵇ b) ⊞ (⊝a))) ⊞ (a ∘ᵇ c) := (badd_assoc _ _ _).symm
    _   = (((⊝a) ⊞ (a ∘ᵇ b)) ⊞ (⊝a)) ⊞ (a ∘ᵇ c) := by rw [← badd_assoc (⊝a) (a ∘ᵇ b)]
    _   = ((⊝a) ⊞ (a ∘ᵇ b)) ⊞ ((⊝a) ⊞ (a ∘ᵇ c)) := badd_assoc _ _ _

theorem lam_neg (a b : B) : lam a (⊝b) = ⊝(lam a b) := by
  apply bneg_eq_of_add_eq_zero
  rw [← lam_add, badd_neg, lam_apply_zero]

theorem mu_add (c a b : B) : mu c (a ⊞ b) = mu c a ⊞ mu c b := by
  unfold mu
  rw [TwoSidedSkewBrace.right_distrib]
  calc
    (((a ∘ᵇ c) ⊞ (⊝c)) ⊞ (b ∘ᵇ c)) ⊞ (⊝c)
        = ((a ∘ᵇ c) ⊞ (⊝c)) ⊞ ((b ∘ᵇ c) ⊞ (⊝c)) := badd_assoc _ _ _

theorem mu_neg (c a : B) : mu c (⊝a) = ⊝(mu c a) := by
  apply bneg_eq_of_add_eq_zero
  rw [← mu_add, badd_neg, mu_apply_zero]

theorem lam_comp (a b c : B) : lam a (lam b c) = lam (a ∘ᵇ b) c := by
  apply badd_left_cancel (a := a ∘ᵇ b)
  calc
    (a ∘ᵇ b) ⊞ lam a (lam b c)
        = (a ⊞ lam a b) ⊞ lam a (lam b c) := by rw [add_lam]
    _   = a ⊞ (lam a b ⊞ lam a (lam b c)) := badd_assoc _ _ _
    _   = a ⊞ lam a (b ⊞ lam b c) := by rw [← lam_add]
    _   = a ⊞ lam a (b ∘ᵇ c) := by rw [add_lam b c]
    _   = a ∘ᵇ (b ∘ᵇ c) := add_lam _ _
    _   = (a ∘ᵇ b) ∘ᵇ c := (bcirc_assoc a b c).symm
    _   = (a ∘ᵇ b) ⊞ lam (a ∘ᵇ b) c := (add_lam _ _).symm

theorem lam_inv_left (a b : B) : lam (a⁻¹ᵇ) (lam a b) = b := by
  rw [lam_comp, binv_circ, lam_zero]

theorem lam_inv_right (a b : B) : lam a (lam (a⁻¹ᵇ) b) = b := by
  rw [lam_comp, bcirc_inv, lam_zero]

theorem mu_comp (b c a : B) : mu c (mu b a) = mu (b ∘ᵇ c) a := by
  apply badd_right_cancel (a := b ∘ᵇ c)
  calc
    mu c (mu b a) ⊞ (b ∘ᵇ c)
        = mu c (mu b a) ⊞ (mu c b ⊞ c) := by rw [mu_add_self]
    _   = (mu c (mu b a) ⊞ mu c b) ⊞ c := (badd_assoc _ _ _).symm
    _   = mu c (mu b a ⊞ b) ⊞ c := by rw [← mu_add]
    _   = mu c (a ∘ᵇ b) ⊞ c := by rw [mu_add_self a b]
    _   = (a ∘ᵇ b) ∘ᵇ c := mu_add_self _ _
    _   = a ∘ᵇ (b ∘ᵇ c) := bcirc_assoc a b c
    _   = mu (b ∘ᵇ c) a ⊞ (b ∘ᵇ c) := (mu_add_self _ _).symm

theorem mu_inv_left (b a : B) : mu (b⁻¹ᵇ) (mu b a) = a := by
  rw [mu_comp, bcirc_inv, mu_zero]

theorem mu_inv_right (b a : B) : mu b (mu (b⁻¹ᵇ) a) = a := by
  rw [mu_comp, binv_circ, mu_zero]

theorem star_eq_lam_sub (a b : B) : a ⋆ b = lam a b ⊞ (⊝b) := rfl

theorem star_eq_neg_add_mu (a b : B) : a ⋆ b = (⊝a) ⊞ mu b a := by
  unfold star mu; rw [badd_assoc]

theorem lam_eq_star_add (a b : B) : lam a b = (a ⋆ b) ⊞ b := by
  rw [star_eq_lam_sub, bneg_add_cancel_right]

theorem mu_eq_add_star (a b : B) : mu b a = a ⊞ (a ⋆ b) := by
  rw [star_eq_neg_add_mu, badd_neg_cancel_left]

theorem star_zero_left (b : B) : bzero ⋆ b = bzero := by
  rw [star_eq_lam_sub, lam_zero, badd_neg]

theorem star_zero_right (a : B) : a ⋆ bzero = bzero := by
  rw [star_eq_neg_add_mu, mu_zero, bneg_add]

/-- **Universal Conjugation-Commutator Identity**:
    In *every* two-sided skew brace `(B, ⊞, ∘ᵇ)`, the failure of `λ_a` and `μ_c` to commute
    is governed identically by additive conjugation by `a ⋆ c`:
      `λ_a(μ_c(b)) = (a ⋆ c) ⊞ μ_c(λ_a(b)) ⊞ (-(a ⋆ c))`. -/
theorem lam_mu_eq_conj (a b c : B) :
    lam a (mu c b) = ((a ⋆ c) ⊞ mu c (lam a b)) ⊞ (⊝(a ⋆ c)) := by
  have h1 : a ∘ᵇ (b ∘ᵇ c) = (a ⊞ lam a (mu c b)) ⊞ lam a c := by
    calc
      a ∘ᵇ (b ∘ᵇ c) = a ⊞ lam a (b ∘ᵇ c) := (add_lam _ _).symm
      _ = a ⊞ lam a (mu c b ⊞ c) := by rw [mu_add_self]
      _ = a ⊞ (lam a (mu c b) ⊞ lam a c) := by rw [lam_add]
      _ = (a ⊞ lam a (mu c b)) ⊞ lam a c := (badd_assoc _ _ _).symm
  have h2 : (a ∘ᵇ b) ∘ᵇ c = (mu c a ⊞ mu c (lam a b)) ⊞ c := by
    calc
      (a ∘ᵇ b) ∘ᵇ c = mu c (a ∘ᵇ b) ⊞ c := (mu_add_self _ _).symm
      _ = mu c (a ⊞ lam a b) ⊞ c := by rw [add_lam]
      _ = (mu c a ⊞ mu c (lam a b)) ⊞ c := by rw [mu_add]
  have hEq : (a ⊞ lam a (mu c b)) ⊞ lam a c = (mu c a ⊞ mu c (lam a b)) ⊞ c := by
    rw [← h1, ← h2, bcirc_assoc]
  -- Left-multiply by ⊝a and right-multiply by ⊝(lam a c)
  have h3 : ((⊝a) ⊞ ((a ⊞ lam a (mu c b)) ⊞ lam a c)) ⊞ (⊝(lam a c))
      = ((⊝a) ⊞ ((mu c a ⊞ mu c (lam a b)) ⊞ c)) ⊞ (⊝(lam a c)) :=
    congrArg (fun x => ((⊝a) ⊞ x) ⊞ (⊝(lam a c))) hEq
  have hL : ((⊝a) ⊞ ((a ⊞ lam a (mu c b)) ⊞ lam a c)) ⊞ (⊝(lam a c)) = lam a (mu c b) := by
    rw [badd_assoc (⊝a), badd_neg_cancel_right]
    rw [← badd_assoc, bneg_add, bzero_add]
  have hR : ((⊝a) ⊞ ((mu c a ⊞ mu c (lam a b)) ⊞ c)) ⊞ (⊝(lam a c))
      = ((a ⋆ c) ⊞ mu c (lam a b)) ⊞ (⊝(a ⋆ c)) := by
    have hneg_star : ⊝(a ⋆ c) = c ⊞ (⊝(lam a c)) := by
      rw [star_eq_lam_sub, bneg_add_rev, bneg_neg]
    calc
      ((⊝a) ⊞ ((mu c a ⊞ mu c (lam a b)) ⊞ c)) ⊞ (⊝(lam a c))
          = (((⊝a) ⊞ (mu c a ⊞ mu c (lam a b))) ⊞ c) ⊞ (⊝(lam a c)) := by
              rw [← badd_assoc (⊝a) (mu c a ⊞ mu c (lam a b)) c]
      _   = ((⊝a) ⊞ (mu c a ⊞ mu c (lam a b))) ⊞ (c ⊞ (⊝(lam a c))) := badd_assoc _ _ _
      _   = (((⊝a) ⊞ mu c a) ⊞ mu c (lam a b)) ⊞ (⊝(a ⋆ c)) := by
              rw [← badd_assoc (⊝a) (mu c a), ← hneg_star]
      _   = ((a ⋆ c) ⊞ mu c (lam a b)) ⊞ (⊝(a ⋆ c)) := by
              rw [← star_eq_neg_add_mu]
  rw [hL, hR] at h3
  exact h3

/-- **Equivalence (1) ↔ (2)**: In any two-sided skew brace, `λ_a` and `μ_c` commute
    for all `a, c` if and only if every star product `a ⋆ c` is central in `(B, ⊞)`. -/
theorem bicommuting_iff_star_central :
    (∀ a b c : B, lam a (mu c b) = mu c (lam a b)) ↔
    (∀ a c x : B, (a ⋆ c) ⊞ x = x ⊞ (a ⋆ c)) := by
  constructor
  · intro hcomm a c x
    let b := lam (a⁻¹ᵇ) (mu (c⁻¹ᵇ) x)
    have hbx : mu c (lam a b) = x := by
      simp only [b, lam_inv_right, mu_inv_right]
    have h1 := lam_mu_eq_conj a b c
    rw [hcomm a b c, hbx] at h1
    have h2 := congrArg (fun t => t ⊞ (a ⋆ c)) h1
    simpa [bneg_add_cancel_right] using h2.symm
  · intro hcent a b c
    rw [lam_mu_eq_conj, hcent a c (mu c (lam a b)), badd_neg_cancel_right]

end TwoSided

/-! ### Tetrahedral (Central / Bicommuting) Two-Sided Skew Braces -/

/-- A **Tetrahedral Skew Brace** is a two-sided skew brace whose star product lands
    in the additive center `Z(B, ⊞)` (equivalently, `λ_a ∘ μ_c = μ_c ∘ λ_a` for all `a, c`). -/
class TetrahedralSkewBrace (B : Type u) extends TwoSidedSkewBrace B where
  star_central : ∀ a b x : B, (a ⋆ b) ⊞ x = x ⊞ (a ⋆ b)

section Tetrahedral

variable {B : Type u} [TetrahedralSkewBrace B]

theorem star_central (a b x : B) : (a ⋆ b) ⊞ x = x ⊞ (a ⋆ b) :=
  TetrahedralSkewBrace.star_central a b x

theorem lam_mu_comm (a c b : B) : lam a (mu c b) = mu c (lam a b) :=
  (bicommuting_iff_star_central.mpr star_central) a b c

theorem neg_star_central (a b x : B) : (⊝(a ⋆ b)) ⊞ x = x ⊞ (⊝(a ⋆ b)) := by
  apply badd_left_cancel (a := a ⋆ b)
  calc
    (a ⋆ b) ⊞ ((⊝(a ⋆ b)) ⊞ x) = x := badd_neg_cancel_left _ _
    _ = x ⊞ bzero := (badd_zero x).symm
    _ = x ⊞ ((a ⋆ b) ⊞ (⊝(a ⋆ b))) := by rw [badd_neg]
    _ = (x ⊞ (a ⋆ b)) ⊞ (⊝(a ⋆ b)) := (badd_assoc _ _ _).symm
    _ = ((a ⋆ b) ⊞ x) ⊞ (⊝(a ⋆ b)) := by rw [star_central]
    _ = (a ⋆ b) ⊞ (x ⊞ (⊝(a ⋆ b))) := badd_assoc _ _ _

/-- In a tetrahedral skew brace, `a ∘ᵇ b = (a ⊞ b) ⊞ (a ⋆ b)`. -/
theorem circ_eq_add_star (a b : B) : a ∘ᵇ b = (a ⊞ b) ⊞ (a ⋆ b) := by
  calc
    a ∘ᵇ b = a ⊞ lam a b := (add_lam a b).symm
    _ = a ⊞ ((a ⋆ b) ⊞ b) := by rw [lam_eq_star_add]
    _ = a ⊞ (b ⊞ (a ⋆ b)) := by rw [star_central]
    _ = (a ⊞ b) ⊞ (a ⋆ b) := (badd_assoc _ _ _).symm

theorem circ_eq_star_add (a b : B) : a ∘ᵇ b = (a ⋆ b) ⊞ (a ⊞ b) := by
  rw [circ_eq_add_star, star_central]

theorem lam_eq_add_star (a b : B) : lam a b = b ⊞ (a ⋆ b) := by
  rw [lam_eq_star_add, star_central]

theorem mu_eq_star_add (a b : B) : mu b a = (a ⋆ b) ⊞ a := by
  rw [mu_eq_add_star, star_central]

/-- Right additivity of `⋆`. -/
theorem star_add_right (a b c : B) : a ⋆ (b ⊞ c) = (a ⋆ b) ⊞ (a ⋆ c) := by
  apply badd_right_cancel (a := b ⊞ c)
  calc
    (a ⋆ (b ⊞ c)) ⊞ (b ⊞ c)
        = lam a (b ⊞ c) := (lam_eq_star_add _ _).symm
    _   = lam a b ⊞ lam a c := lam_add a b c
    _   = ((a ⋆ b) ⊞ b) ⊞ ((a ⋆ c) ⊞ c) := by rw [lam_eq_star_add, lam_eq_star_add]
    _   = (a ⋆ b) ⊞ (b ⊞ ((a ⋆ c) ⊞ c)) := badd_assoc _ _ _
    _   = (a ⋆ b) ⊞ ((b ⊞ (a ⋆ c)) ⊞ c) := by rw [← badd_assoc b (a ⋆ c) c]
    _   = (a ⋆ b) ⊞ (((a ⋆ c) ⊞ b) ⊞ c) := by rw [← star_central a c b]
    _   = (a ⋆ b) ⊞ ((a ⋆ c) ⊞ (b ⊞ c)) := by rw [badd_assoc (a ⋆ c) b c]
    _   = ((a ⋆ b) ⊞ (a ⋆ c)) ⊞ (b ⊞ c) := (badd_assoc _ _ _).symm

/-- Left additivity of `⋆`. -/
theorem star_add_left (a b c : B) : (a ⊞ b) ⋆ c = (a ⋆ c) ⊞ (b ⋆ c) := by
  apply badd_left_cancel (a := a ⊞ b)
  calc
    (a ⊞ b) ⊞ ((a ⊞ b) ⋆ c)
        = mu c (a ⊞ b) := (mu_eq_add_star _ _).symm
    _   = mu c a ⊞ mu c b := mu_add c a b
    _   = (a ⊞ (a ⋆ c)) ⊞ (b ⊞ (b ⋆ c)) := by rw [mu_eq_add_star, mu_eq_add_star]
    _   = a ⊞ ((a ⋆ c) ⊞ (b ⊞ (b ⋆ c))) := badd_assoc _ _ _
    _   = a ⊞ (((a ⋆ c) ⊞ b) ⊞ (b ⋆ c)) := by rw [← badd_assoc (a ⋆ c) b]
    _   = a ⊞ ((b ⊞ (a ⋆ c)) ⊞ (b ⋆ c)) := by rw [star_central a c b]
    _   = a ⊞ (b ⊞ ((a ⋆ c) ⊞ (b ⋆ c))) := by rw [badd_assoc b (a ⋆ c)]
    _   = (a ⊞ b) ⊞ ((a ⋆ c) ⊞ (b ⋆ c)) := (badd_assoc _ _ _).symm

theorem star_neg_right (a b : B) : a ⋆ (⊝b) = ⊝(a ⋆ b) := by
  apply bneg_eq_of_add_eq_zero
  rw [← star_add_right, badd_neg, star_zero_right]

theorem star_neg_left (a b : B) : (⊝a) ⋆ b = ⊝(a ⋆ b) := by
  apply bneg_eq_of_add_eq_zero
  rw [← star_add_left, badd_neg, star_zero_left]

/-- **Associativity of `⋆`** in every tetrahedral skew brace. -/
theorem star_assoc (a b c : B) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  have h1 : lam a (mu c b) = ((a ⋆ (b ⋆ c)) ⊞ (b ⋆ c)) ⊞ ((a ⋆ b) ⊞ b) := by
    calc
      lam a (mu c b) = lam a ((b ⋆ c) ⊞ b) := by rw [mu_eq_star_add]
      _ = lam a (b ⋆ c) ⊞ lam a b := lam_add _ _ _
      _ = ((a ⋆ (b ⋆ c)) ⊞ (b ⋆ c)) ⊞ ((a ⋆ b) ⊞ b) := by rw [lam_eq_star_add, lam_eq_star_add]
  have h2 : mu c (lam a b) = (((a ⋆ b) ⋆ c) ⊞ (a ⋆ b)) ⊞ ((b ⋆ c) ⊞ b) := by
    calc
      mu c (lam a b) = mu c ((a ⋆ b) ⊞ b) := by rw [lam_eq_star_add]
      _ = mu c (a ⋆ b) ⊞ mu c b := mu_add _ _ _
      _ = (((a ⋆ b) ⋆ c) ⊞ (a ⋆ b)) ⊞ ((b ⋆ c) ⊞ b) := by rw [mu_eq_star_add, mu_eq_star_add]
  have hEq : ((a ⋆ (b ⋆ c)) ⊞ (b ⋆ c)) ⊞ ((a ⋆ b) ⊞ b)
      = (((a ⋆ b) ⋆ c) ⊞ (a ⋆ b)) ⊞ ((b ⋆ c) ⊞ b) := by
    rw [← h1, ← h2, lam_mu_comm]
  -- Move (a ⋆ b) and (b ⋆ c) to the right using centrality, then cancel
  have hL : ((a ⋆ (b ⋆ c)) ⊞ (b ⋆ c)) ⊞ ((a ⋆ b) ⊞ b)
      = (a ⋆ (b ⋆ c)) ⊞ (((b ⋆ c) ⊞ (a ⋆ b)) ⊞ b) := by
    rw [badd_assoc, ← badd_assoc (b ⋆ c) (a ⋆ b) b]
  have hR : (((a ⋆ b) ⋆ c) ⊞ (a ⋆ b)) ⊞ ((b ⋆ c) ⊞ b)
      = ((a ⋆ b) ⋆ c) ⊞ (((b ⋆ c) ⊞ (a ⋆ b)) ⊞ b) := by
    rw [badd_assoc, ← badd_assoc (a ⋆ b) (b ⋆ c) b, star_central a b (b ⋆ c)]
  rw [hL, hR] at hEq
  exact (badd_right_cancel hEq).symm

/-- Action compatibility between `lam`, `mu`, and `⋆`. -/
theorem lam_star (a b c : B) : lam a (b ⋆ c) = (lam a b) ⋆ c := by
  rw [lam_eq_star_add a (b ⋆ c), lam_eq_star_add a b, star_add_left, star_assoc]

theorem mu_star (c a b : B) : mu c (a ⋆ b) = a ⋆ (mu c b) := by
  rw [mu_eq_star_add (a ⋆ b) c, mu_eq_star_add b c, star_add_right, star_assoc]

theorem star_mu_eq_star_lam (a b c : B) : (mu b a) ⋆ c = a ⋆ (lam b c) := by
  rw [mu_eq_star_add a b, star_add_left, lam_eq_star_add b c, star_add_right, star_assoc]

/-! ### Universal Commutator-Annihilation and Conjugation-Invariance Theorems -/

/-- Every additive commutator annihilates `B` on the right under `⋆`. -/
theorem star_comm_right (a x y : B) : a ⋆ bcomm x y = bzero := by
  unfold bcomm
  rw [star_add_right, star_add_right, star_add_right, star_neg_right, star_neg_right]
  calc
    (((⊝(a ⋆ x)) ⊞ (⊝(a ⋆ y))) ⊞ (a ⋆ x)) ⊞ (a ⋆ y)
        = ((⊝(a ⋆ x)) ⊞ ((⊝(a ⋆ y)) ⊞ (a ⋆ x))) ⊞ (a ⋆ y) := by rw [badd_assoc (⊝(a ⋆ x))]
    _   = ((⊝(a ⋆ x)) ⊞ ((a ⋆ x) ⊞ (⊝(a ⋆ y)))) ⊞ (a ⋆ y) := by rw [neg_star_central a y (a ⋆ x)]
    _   = (((⊝(a ⋆ x)) ⊞ (a ⋆ x)) ⊞ (⊝(a ⋆ y))) ⊞ (a ⋆ y) := by rw [← badd_assoc (⊝(a ⋆ x))]
    _   = (bzero ⊞ (⊝(a ⋆ y))) ⊞ (a ⋆ y) := by rw [bneg_add]
    _   = (⊝(a ⋆ y)) ⊞ (a ⋆ y) := by rw [bzero_add]
    _   = bzero := bneg_add _

/-- Every additive commutator annihilates `B` on the left under `⋆`. -/
theorem star_comm_left (x y a : B) : bcomm x y ⋆ a = bzero := by
  unfold bcomm
  rw [star_add_left, star_add_left, star_add_left, star_neg_left, star_neg_left]
  calc
    (((⊝(x ⋆ a)) ⊞ (⊝(y ⋆ a))) ⊞ (x ⋆ a)) ⊞ (y ⋆ a)
        = ((⊝(x ⋆ a)) ⊞ ((⊝(y ⋆ a)) ⊞ (x ⋆ a))) ⊞ (y ⋆ a) := by rw [badd_assoc (⊝(x ⋆ a))]
    _   = ((⊝(x ⋆ a)) ⊞ ((x ⋆ a) ⊞ (⊝(y ⋆ a)))) ⊞ (y ⋆ a) := by rw [neg_star_central y a (x ⋆ a)]
    _   = (((⊝(x ⋆ a)) ⊞ (x ⋆ a)) ⊞ (⊝(y ⋆ a))) ⊞ (y ⋆ a) := by rw [← badd_assoc (⊝(x ⋆ a))]
    _   = (bzero ⊞ (⊝(y ⋆ a))) ⊞ (y ⋆ a) := by rw [bneg_add]
    _   = (⊝(y ⋆ a)) ⊞ (y ⋆ a) := by rw [bzero_add]
    _   = bzero := bneg_add _

theorem lam_comm_idx (x y a : B) : lam (bcomm x y) a = a := by
  rw [lam_eq_star_add, star_comm_left, bzero_add]

theorem mu_comm_idx (x y a : B) : mu (bcomm x y) a = a := by
  rw [mu_eq_star_add, star_comm_right, bzero_add]

theorem lam_apply_comm (a x y : B) : lam a (bcomm x y) = bcomm x y := by
  rw [lam_eq_star_add, star_comm_right, bzero_add]

theorem mu_apply_comm (a x y : B) : mu a (bcomm x y) = bcomm x y := by
  rw [mu_eq_star_add, star_comm_left, bzero_add]

theorem bconj_eq_add_comm (g x : B) : bconj g x = x ⊞ bcomm x g := by
  unfold bconj bcomm
  calc
    ((⊝g) ⊞ x) ⊞ g = bzero ⊞ (((⊝g) ⊞ x) ⊞ g) := (bzero_add _).symm
    _ = (x ⊞ (⊝x)) ⊞ (((⊝g) ⊞ x) ⊞ g) := by rw [badd_neg]
    _ = x ⊞ ((⊝x) ⊞ (((⊝g) ⊞ x) ⊞ g)) := badd_assoc _ _ _
    _ = x ⊞ ((((⊝x) ⊞ (⊝g)) ⊞ x) ⊞ g) := by
          rw [← badd_assoc (⊝x) ((⊝g) ⊞ x) g, ← badd_assoc (⊝x) (⊝g) x]

theorem star_conj_left (g x y : B) : bconj g x ⋆ y = x ⋆ y := by
  rw [bconj_eq_add_comm, star_add_left, star_comm_left, badd_zero]

theorem star_conj_right (g x y : B) : x ⋆ bconj g y = x ⋆ y := by
  rw [bconj_eq_add_comm, star_add_right, star_comm_right, badd_zero]

theorem lam_conj_idx (g x y : B) : lam (bconj g x) y = lam x y := by
  rw [lam_eq_star_add, star_conj_left, ← lam_eq_star_add]

theorem mu_conj_idx (g x y : B) : mu (bconj g x) y = mu x y := by
  rw [mu_eq_star_add, star_conj_right, ← mu_eq_star_add]

theorem lam_apply_conj (a g x : B) : lam a (bconj g x) = bconj g (lam a x) := by
  rw [bconj_eq_add_comm, lam_add, lam_apply_comm, lam_eq_star_add]
  unfold bconj
  calc
    ((a ⋆ x) ⊞ x) ⊞ bcomm x g
        = (a ⋆ x) ⊞ (x ⊞ bcomm x g) := badd_assoc _ _ _
    _   = (a ⋆ x) ⊞ (((⊝g) ⊞ x) ⊞ g) := by rw [← bconj_eq_add_comm]; rfl
    _   = (((⊝g) ⊞ (a ⋆ x)) ⊞ x) ⊞ g := by
            rw [← badd_assoc (a ⋆ x), ← badd_assoc (a ⋆ x), star_central a x (⊝g)]
    _   = ((⊝g) ⊞ ((a ⋆ x) ⊞ x)) ⊞ g := by rw [badd_assoc (⊝g)]

theorem mu_apply_conj (a g x : B) : mu a (bconj g x) = bconj g (mu a x) := by
  rw [bconj_eq_add_comm, mu_add, mu_apply_comm, mu_eq_star_add]
  unfold bconj
  calc
    ((x ⋆ a) ⊞ x) ⊞ bcomm x g
        = (x ⋆ a) ⊞ (x ⊞ bcomm x g) := badd_assoc _ _ _
    _   = (x ⋆ a) ⊞ (((⊝g) ⊞ x) ⊞ g) := by rw [← bconj_eq_add_comm]; rfl
    _   = (((⊝g) ⊞ (x ⋆ a)) ⊞ x) ⊞ g := by
            rw [← badd_assoc (x ⋆ a), ← badd_assoc (x ⋆ a), star_central x a (⊝g)]
    _   = ((⊝g) ⊞ ((x ⋆ a) ⊞ x)) ⊞ g := by rw [badd_assoc (⊝g)]

/-- Conjugating by `x ⊞ z` when `z` is central equals conjugating by `x`. -/
theorem bconj_add_central {g z : B} (hz : ∀ t : B, z ⊞ t = t ⊞ z) (x : B) :
    bconj (g ⊞ z) x = bconj g x := by
  unfold bconj
  rw [bneg_add_rev]
  have hnz : ∀ t : B, (⊝z) ⊞ t = t ⊞ (⊝z) := by
    intro t
    apply badd_left_cancel (a := z)
    rw [badd_neg_cancel_left, ← badd_assoc, hz t, badd_assoc, badd_neg, badd_zero]
  calc
    (((⊝z) ⊞ (⊝g)) ⊞ x) ⊞ (g ⊞ z)
        = ((⊝z) ⊞ ((⊝g) ⊞ x)) ⊞ (g ⊞ z) := by rw [badd_assoc (⊝z) (⊝g) x]
    _   = (((⊝z) ⊞ ((⊝g) ⊞ x)) ⊞ g) ⊞ z := (badd_assoc _ _ _).symm
    _   = ((⊝z) ⊞ (((⊝g) ⊞ x) ⊞ g)) ⊞ z := by rw [badd_assoc (⊝z) ((⊝g) ⊞ x) g]
    _   = ((((⊝g) ⊞ x) ⊞ g) ⊞ (⊝z)) ⊞ z := by rw [hnz]
    _   = ((⊝g) ⊞ x) ⊞ g := bneg_add_cancel_right _ _

/-- Conjugating by `μ_z⁻¹(λ_y(x))` equals conjugating by `x`. -/
theorem bconj_lam_mu_inv (x y z w : B) :
    bconj (mu (z⁻¹ᵇ) (lam y x)) w = bconj x w := by
  have h1 : mu (z⁻¹ᵇ) (lam y x) = x ⊞ ((y ⋆ x) ⊞ (lam y x ⋆ (z⁻¹ᵇ))) := by
    rw [mu_eq_add_star, lam_eq_add_star, badd_assoc]
  rw [h1]
  apply bconj_add_central
  intro t
  calc
    ((y ⋆ x) ⊞ (lam y x ⋆ (z⁻¹ᵇ))) ⊞ t
        = (y ⋆ x) ⊞ ((lam y x ⋆ (z⁻¹ᵇ)) ⊞ t) := badd_assoc _ _ _
    _   = (y ⋆ x) ⊞ (t ⊞ (lam y x ⋆ (z⁻¹ᵇ))) := by rw [star_central (lam y x) (z⁻¹ᵇ) t]
    _   = ((y ⋆ x) ⊞ t) ⊞ (lam y x ⋆ (z⁻¹ᵇ)) := (badd_assoc _ _ _).symm
    _   = (t ⊞ (y ⋆ x)) ⊞ (lam y x ⋆ (z⁻¹ᵇ)) := by rw [star_central y x t]
    _   = t ⊞ ((y ⋆ x) ⊞ (lam y x ⋆ (z⁻¹ᵇ))) := badd_assoc _ _ _

/-- `bconj` composition law. -/
theorem bconj_comp (g h x : B) : bconj g (bconj h x) = bconj (h ⊞ g) x := by
  unfold bconj
  rw [bneg_add_rev]
  simp only [badd_assoc]

theorem bconj_neg_left (g x : B) : bconj (⊝g) (bconj g x) = x := by
  rw [bconj_comp, badd_neg]
  unfold bconj
  rw [bneg_zero, bzero_add, badd_zero]

theorem bconj_neg_right (g x : B) : bconj g (bconj (⊝g) x) = x := by
  rw [bconj_comp, bneg_add]
  unfold bconj
  rw [bneg_zero, bzero_add, badd_zero]

/-- Helpful identity relating `a⁻¹ᵇ` and `⊝a` up to a central star term. -/
theorem inv_circ_eq_neg_sub_star (a : B) : a⁻¹ᵇ = (⊝a) ⊞ (⊝((a⁻¹ᵇ) ⋆ a)) := by
  apply badd_right_cancel (a := a ⊞ ((a⁻¹ᵇ) ⋆ a))
  calc
    (a⁻¹ᵇ) ⊞ (a ⊞ ((a⁻¹ᵇ) ⋆ a))
        = ((a⁻¹ᵇ) ⊞ a) ⊞ ((a⁻¹ᵇ) ⋆ a) := (badd_assoc _ _ _).symm
    _   = (a⁻¹ᵇ) ∘ᵇ a := (circ_eq_add_star _ _).symm
    _   = bzero := binv_circ a
    _   = (⊝a) ⊞ a := (bneg_add a).symm
    _   = (⊝a) ⊞ (bzero ⊞ a) := by rw [bzero_add]
    _   = (⊝a) ⊞ (((⊝((a⁻¹ᵇ) ⋆ a)) ⊞ ((a⁻¹ᵇ) ⋆ a)) ⊞ a) := by rw [bneg_add]
    _   = ((⊝a) ⊞ (⊝((a⁻¹ᵇ) ⋆ a))) ⊞ (((a⁻¹ᵇ) ⋆ a) ⊞ a) := by
            rw [badd_assoc (⊝a), badd_assoc (⊝((a⁻¹ᵇ) ⋆ a))]
    _   = ((⊝a) ⊞ (⊝((a⁻¹ᵇ) ⋆ a))) ⊞ (a ⊞ ((a⁻¹ᵇ) ⋆ a)) := by rw [star_central]

end Tetrahedral

/-! ### Morphisms of Two-Sided / Tetrahedral Skew Braces -/

/-- A morphism of two-sided skew braces preserves both group operations `⊞` and `∘ᵇ`. -/
structure SkewBraceHom (A : Type u) (B : Type v) [TwoSidedSkewBrace A] [TwoSidedSkewBrace B] where
  toFun : A → B
  map_add : ∀ x y : A, toFun (x ⊞ y) = toFun x ⊞ toFun y
  map_circ : ∀ x y : A, toFun (x ∘ᵇ y) = toFun x ∘ᵇ toFun y

namespace SkewBraceHom

variable {A : Type u} {B : Type v} {C : Type w}
  [TwoSidedSkewBrace A] [TwoSidedSkewBrace B] [TwoSidedSkewBrace C]

theorem ext {f g : SkewBraceHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

def id (A : Type u) [TwoSidedSkewBrace A] : SkewBraceHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_circ := fun _ _ => rfl

def comp (g : SkewBraceHom B C) (f : SkewBraceHom A B) : SkewBraceHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by dsimp only; rw [f.map_add, g.map_add]
  map_circ := fun x y => by dsimp only; rw [f.map_circ, g.map_circ]

theorem map_zero (f : SkewBraceHom A B) : f.toFun bzero = bzero := by
  apply badd_left_cancel (a := f.toFun bzero)
  rw [← f.map_add, bzero_add, badd_zero]

theorem map_neg (f : SkewBraceHom A B) (x : A) : f.toFun (⊝x) = ⊝(f.toFun x) := by
  apply bneg_eq_of_add_eq_zero
  rw [← f.map_add, badd_neg, f.map_zero]

theorem map_inv (f : SkewBraceHom A B) (x : A) : f.toFun (x⁻¹ᵇ) = (f.toFun x)⁻¹ᵇ := by
  apply binv_eq_of_circ_eq_zero
  rw [← f.map_circ, bcirc_inv, f.map_zero]

theorem map_lam (f : SkewBraceHom A B) (a b : A) :
    f.toFun (lam a b) = lam (f.toFun a) (f.toFun b) := by
  unfold lam; rw [f.map_add, f.map_neg, f.map_circ]

theorem map_mu (f : SkewBraceHom A B) (b a : A) :
    f.toFun (mu b a) = mu (f.toFun b) (f.toFun a) := by
  unfold mu; rw [f.map_add, f.map_circ, f.map_neg]

theorem map_star (f : SkewBraceHom A B) (a b : A) :
    f.toFun (a ⋆ b) = f.toFun a ⋆ f.toFun b := by
  unfold star; rw [f.map_add, f.map_add, f.map_neg, f.map_circ, f.map_neg]

end SkewBraceHom

/-! ### Opposite-Brace Duality `Opp B` -/

/-- The opposite two-sided skew brace `Opp B = (B, ⊞^op, ∘ᵇ^op)` reverses both operations.
    Under `Opp`, `λ` and `μ` swap roles and `Φ` swaps with `Ψ`. -/
structure Opp (B : Type u) where
  unOpp : B

instance instOppTwoSided {B : Type u} [TwoSidedSkewBrace B] : TwoSidedSkewBrace (Opp B) where
  badd := fun x y => ⟨y.unOpp ⊞ x.unOpp⟩
  bzero := ⟨bzero⟩
  bneg := fun x => ⟨⊝x.unOpp⟩
  bcirc := fun x y => ⟨y.unOpp ∘ᵇ x.unOpp⟩
  binv := fun x => ⟨x.unOpp⁻¹ᵇ⟩
  add_assoc := fun a b c => by cases a; cases b; cases c; simp [badd_assoc]
  zero_add := fun a => by cases a; simp [badd_zero]
  add_zero := fun a => by cases a; simp [bzero_add]
  neg_add := fun a => by cases a; simp [badd_neg]
  add_neg := fun a => by cases a; simp [bneg_add]
  circ_assoc := fun a b c => by cases a; cases b; cases c; simp [bcirc_assoc]
  zero_circ := fun a => by cases a; simp [bcirc_zero]
  circ_zero := fun a => by cases a; simp [bzero_circ]
  inv_circ := fun a => by cases a; simp [bcirc_inv]
  circ_inv := fun a => by cases a; simp [binv_circ]
  left_distrib := fun a b c => by
    cases a with | mk a =>
    cases b with | mk b =>
    cases c with | mk c =>
    simp only [Opp.mk.injEq]
    calc
      (c ⊞ b) ∘ᵇ a = ((c ∘ᵇ a) ⊞ (⊝a)) ⊞ (b ∘ᵇ a) := TwoSidedSkewBrace.right_distrib c b a
      _ = (c ∘ᵇ a) ⊞ ((⊝a) ⊞ (b ∘ᵇ a)) := badd_assoc _ _ _
  right_distrib := fun a b c => by
    cases a with | mk a =>
    cases b with | mk b =>
    cases c with | mk c =>
    simp only [Opp.mk.injEq]
    calc
      c ∘ᵇ (b ⊞ a) = ((c ∘ᵇ b) ⊞ (⊝c)) ⊞ (c ∘ᵇ a) := TwoSidedSkewBrace.left_distrib c b a
      _ = (c ∘ᵇ b) ⊞ ((⊝c) ⊞ (c ∘ᵇ a)) := badd_assoc _ _ _

theorem opp_lam {B : Type u} [TwoSidedSkewBrace B] (a b : B) :
    lam (⟨a⟩ : Opp B) ⟨b⟩ = ⟨mu a b⟩ := rfl

theorem opp_mu {B : Type u} [TwoSidedSkewBrace B] (b a : B) :
    mu (⟨b⟩ : Opp B) ⟨a⟩ = ⟨lam b a⟩ := rfl

theorem opp_star {B : Type u} [TwoSidedSkewBrace B] (a b : B) :
    ((⟨a⟩ : Opp B) ⋆ ⟨b⟩) = ⟨b ⋆ a⟩ := by
  change Opp.mk ((⊝b) ⊞ ((b ∘ᵇ a) ⊞ (⊝a))) = Opp.mk (((⊝b) ⊞ (b ∘ᵇ a)) ⊞ (⊝a))
  exact congrArg Opp.mk (badd_assoc (⊝b) (b ∘ᵇ a) (⊝a)).symm

instance instOppTetrahedral {B : Type u} [TetrahedralSkewBrace B] :
    TetrahedralSkewBrace (Opp B) where
  star_central := fun a b x => by
    cases a with | mk a =>
    cases b with | mk b =>
    cases x with | mk x =>
    rw [opp_star]
    exact congrArg Opp.mk (star_central b a x).symm

end TetrahedralSkewBraces
