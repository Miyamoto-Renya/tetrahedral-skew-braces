import TetrahedralSkewBraces.Braces.Basic
import TetrahedralSkewBraces.Braces.UpperTriangularTower
import TetrahedralSkewBraces.Braces.TetrahedronMap

/-!
  TetrahedralSkewBraces/TwoStepFamily.lean

  The Commuting ℤ²-Family Θ_{k,m} = Φ^k ∘ Ψ^m of Fully Three-Way Mixing,
  Bijective, Non-Degenerate Solutions to Zamolodchikov's Tetrahedron Equation
  on 2-Step Nilpotent Tetrahedral Skew Braces.

  Main theorems proved universally (for all B : Type u, all k m : Int):
  1. Exact additive-defect closed forms for Φ and Ψ on any TwoStepTetrahedralSkewBrace B.
  2. Exact commutation Φ ∘ Ψ = Ψ ∘ Φ.
  3. Exact ℤ² group law Θ_{k₂,m₂} ∘ Θ_{k₁,m₁} = Θ_{k₁+k₂, m₁+m₂} and equality with
     actual integer iterates Φ^k ∘ Ψ^m.
  4. Bijectivity and full 3-coordinate non-degeneracy of Θ_{k,m} for all k, m : Int.
  5. Universal Zamolodchikov Tetrahedron Equation for Θ_{k,m} for ALL (k, m) ∈ ℤ².
-/

namespace TetrahedralSkewBraces

universe u

/-- A **2-Step Nilpotent Tetrahedral Skew Brace** is a tetrahedral skew brace in which
    both the additive commutator subgroup `[B, B]_+` is central (additive nilpotency class ≤ 2)
    and triple star products vanish (`(a ⋆ b) ⋆ c = 0`, star nilpotency class ≤ 2). -/
class TwoStepTetrahedralSkewBrace (B : Type u) extends TetrahedralSkewBrace B where
  comm_central : ∀ a b x : B, bcomm a b ⊞ x = x ⊞ bcomm a b
  star_triple_zero : ∀ a b c : B, (a ⋆ b) ⋆ c = bzero

section TwoStep

variable {B : Type u} [TwoStepTetrahedralSkewBrace B]

/-- An element `d ∈ B` is *dead* (annihilator-central) if it is central in `(B, ⊞)` and
    annihilates `B` on both sides under `⋆`. -/
structure IsDead (d : B) : Prop where
  central : IsCentral d
  star_left : ∀ a : B, d ⋆ a = bzero
  star_right : ∀ a : B, a ⋆ d = bzero

theorem isDead_zero : IsDead (bzero : B) where
  central := isCentral_zero
  star_left := star_zero_left
  star_right := star_zero_right

theorem isDead_add {d₁ d₂ : B} (h1 : IsDead d₁) (h2 : IsDead d₂) : IsDead (d₁ ⊞ d₂) where
  central := isCentral_add h1.central h2.central
  star_left := fun a => by rw [star_add_left, h1.star_left, h2.star_left, bzero_add]
  star_right := fun a => by rw [star_add_right, h1.star_right, h2.star_right, bzero_add]

theorem isDead_neg {d : B} (h : IsDead d) : IsDead (⊝d) where
  central := isCentral_neg h.central
  star_left := fun a => by rw [star_neg_left, h.star_left, bneg_zero]
  star_right := fun a => by rw [star_neg_right, h.star_right, bneg_zero]

theorem isDead_star (a b : B) : IsDead (a ⋆ b) where
  central := isCentral_star a b
  star_left := fun c => TwoStepTetrahedralSkewBrace.star_triple_zero a b c
  star_right := fun c => by rw [← star_assoc]; exact TwoStepTetrahedralSkewBrace.star_triple_zero c a b

theorem isDead_bcomm (a b : B) : IsDead (bcomm a b) where
  central := fun x => TwoStepTetrahedralSkewBrace.comm_central a b x
  star_left := fun c => star_comm_left a b c
  star_right := fun c => star_comm_right c a b

/-- Dead elements are invisible to both `⋆` and `bcomm`. -/
theorem star_add_dead_left (a b : B) {d : B} (hd : IsDead d) : (a ⊞ d) ⋆ b = a ⋆ b := by
  rw [star_add_left, hd.star_left, badd_zero]

theorem star_add_dead_right (a b : B) {d : B} (hd : IsDead d) : a ⋆ (b ⊞ d) = a ⋆ b := by
  rw [star_add_right, hd.star_right, badd_zero]

theorem bcomm_add_dead_left (a b : B) {d : B} (hd : IsDead d) : bcomm (a ⊞ d) b = bcomm a b := by
  unfold bcomm
  have hnd : IsCentral (⊝d) := isCentral_neg hd.central
  rw [bneg_add_rev]
  calc
    ((((⊝d) ⊞ (⊝a)) ⊞ (⊝b)) ⊞ (a ⊞ d)) ⊞ b
        = ((⊝d) ⊞ ((((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ d)) ⊞ b := by
            rw [badd_assoc (⊝d) (⊝a) (⊝b), badd_assoc (⊝d) ((⊝a) ⊞ (⊝b)) (a ⊞ d),
                ← badd_assoc ((⊝a) ⊞ (⊝b)) a d]
    _   = ((((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ ((⊝d) ⊞ d)) ⊞ b := by
            rw [← badd_assoc (⊝d) (((⊝a) ⊞ (⊝b)) ⊞ a) d,
                hnd (((⊝a) ⊞ (⊝b)) ⊞ a), badd_assoc (((⊝a) ⊞ (⊝b)) ⊞ a) (⊝d) d]
    _   = (((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ b := by rw [bneg_add, badd_zero]

theorem bcomm_add_dead_right (a b : B) {d : B} (hd : IsDead d) : bcomm a (b ⊞ d) = bcomm a b := by
  unfold bcomm
  have hnd : IsCentral (⊝d) := isCentral_neg hd.central
  rw [bneg_add_rev]
  calc
    (((⊝a) ⊞ ((⊝d) ⊞ (⊝b))) ⊞ a) ⊞ (b ⊞ d)
        = ((((⊝a) ⊞ (⊝d)) ⊞ (⊝b)) ⊞ a) ⊞ (b ⊞ d) := by rw [← badd_assoc (⊝a) (⊝d) (⊝b)]
    _   = ((((⊝d) ⊞ (⊝a)) ⊞ (⊝b)) ⊞ a) ⊞ (b ⊞ d) := by rw [hnd (⊝a)]
    _   = ((⊝d) ⊞ (((⊝a) ⊞ (⊝b)) ⊞ a)) ⊞ (b ⊞ d) := by
            rw [badd_assoc (⊝d) (⊝a) (⊝b), badd_assoc (⊝d)]
    _   = (⊝d) ⊞ ((((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ (b ⊞ d)) := badd_assoc _ _ _
    _   = (⊝d) ⊞ (((((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ b) ⊞ d) := by rw [← badd_assoc (((⊝a) ⊞ (⊝b)) ⊞ a) b d]
    _   = (((((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ b) ⊞ (⊝d)) ⊞ d := by
            rw [← badd_assoc (⊝d), hnd ((((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ b)]
    _   = (((⊝a) ⊞ (⊝b)) ⊞ a) ⊞ b := bneg_add_cancel_right _ _

theorem bcomm_neg_right_add_dead (a b : B) {d : B} (hd : IsDead d) :
    bcomm a (⊝(b ⊞ d)) = bcomm a (⊝b) := by
  rw [bneg_add_rev, isCentral_neg hd.central (⊝b)]
  exact bcomm_add_dead_right a (⊝b) (isDead_neg hd)

/-! ### Integer scalar multiplication `zsmul` on `(B, ⊞)` -/

def nsmul : Nat → B → B
  | 0, _ => bzero
  | n + 1, a => nsmul n a ⊞ a

def zsmul : Int → B → B
  | Int.ofNat n, a => nsmul n a
  | Int.negSucc n, a => ⊝(nsmul (n + 1) a)

theorem isDead_nsmul {d : B} (hd : IsDead d) (n : Nat) : IsDead (nsmul n d) := by
  induction n with
  | zero => exact isDead_zero
  | succ n ih => exact isDead_add ih hd

theorem isDead_zsmul {d : B} (hd : IsDead d) (k : Int) : IsDead (zsmul k d) := by
  cases k with
  | ofNat n => exact isDead_nsmul hd n
  | negSucc n => exact isDead_neg (isDead_nsmul hd (n + 1))

theorem nsmul_zero_elem (n : Nat) : nsmul n (bzero : B) = bzero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsmul, ih, bzero_add]

theorem zsmul_zero_elem (k : Int) : zsmul k (bzero : B) = bzero := by
  cases k with
  | ofNat n => exact nsmul_zero_elem n
  | negSucc n => simp only [zsmul, nsmul_zero_elem, bneg_zero]

theorem nsmul_add_left (a : B) (m n : Nat) :
    nsmul (m + n) a = nsmul m a ⊞ nsmul n a := by
  induction n with
  | zero => simp [nsmul, badd_zero]
  | succ n ih =>
    rw [Nat.add_succ, nsmul, nsmul, ih, badd_assoc]

theorem nsmul_succ_comm (a : B) (n : Nat) : a ⊞ nsmul n a = nsmul n a ⊞ a := by
  induction n with
  | zero => rw [nsmul, badd_zero, bzero_add]
  | succ n ih => rw [nsmul, ← badd_assoc, ih, badd_assoc]

theorem nsmul_add_right {a b : B} (_ha : IsCentral a) (hb : IsCentral b) (n : Nat) :
    nsmul n (a ⊞ b) = nsmul n a ⊞ nsmul n b := by
  induction n with
  | zero => simp [nsmul, bzero_add]
  | succ n ih =>
    have hnb : IsCentral (nsmul n b) := by
      clear ih
      induction n with
      | zero => exact isCentral_zero
      | succ k ihk => exact isCentral_add ihk hb
    simp only [nsmul, ih]
    calc
      (nsmul n a ⊞ nsmul n b) ⊞ (a ⊞ b)
          = nsmul n a ⊞ (nsmul n b ⊞ (a ⊞ b)) := badd_assoc _ _ _
      _   = nsmul n a ⊞ ((nsmul n b ⊞ a) ⊞ b) := by rw [← badd_assoc (nsmul n b)]
      _   = nsmul n a ⊞ ((a ⊞ nsmul n b) ⊞ b) := by rw [hnb a]
      _   = nsmul n a ⊞ (a ⊞ (nsmul n b ⊞ b)) := by rw [badd_assoc a]
      _   = (nsmul n a ⊞ a) ⊞ (nsmul n b ⊞ b) := (badd_assoc _ _ _).symm

theorem nsmul_neg (a : B) (n : Nat) : nsmul n (⊝a) = ⊝(nsmul n a) := by
  induction n with
  | zero => simp [nsmul, bneg_zero]
  | succ n ih =>
    simp only [nsmul, ih, bneg_add_rev]
    -- Show ⊝nsmul n a ⊞ ⊝a = ⊝a ⊞ ⊝nsmul n a
    rw [← bneg_add_rev, nsmul_succ_comm, bneg_add_rev]

theorem zsmul_neg_idx (a : B) (k : Int) : zsmul (-k) a = ⊝(zsmul k a) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [zsmul, nsmul, bneg_zero]
    | succ n => rfl
  | negSucc n =>
    change nsmul (n + 1) a = ⊝(⊝(nsmul (n + 1) a))
    exact (bneg_neg _).symm

theorem zsmul_add_right {a b : B} (ha : IsCentral a) (hb : IsCentral b) (k : Int) :
    zsmul k (a ⊞ b) = zsmul k a ⊞ zsmul k b := by
  cases k with
  | ofNat n => exact nsmul_add_right ha hb n
  | negSucc n =>
    simp only [zsmul, nsmul_add_right ha hb (n + 1), bneg_add_rev]
    have hnb : IsCentral (⊝(nsmul (n + 1) b)) := by
      apply isCentral_neg
      induction (n + 1) with
      | zero => exact isCentral_zero
      | succ m ihm => exact isCentral_add ihm hb
    exact hnb _

private theorem neg_nsmul_add_nsmul (a : B) (m n : Nat) :
    (⊝(nsmul m a)) ⊞ nsmul n a = zsmul ((n : Int) - (m : Int)) a := by
  by_cases h : m ≤ n
  · obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    subst hd
    have hi : ((m + d : Nat) : Int) - (m : Int) = (d : Int) := by omega
    rw [hi, nsmul_add_left, bneg_add_cancel_left]; rfl
  · obtain ⟨d, hd⟩ : ∃ d, m = n + (d + 1) := ⟨m - n - 1, by omega⟩
    subst hd
    have hi : (n : Int) - ((n + (d + 1) : Nat) : Int) = Int.negSucc d := by omega
    rw [hi, zsmul, nsmul_add_left, bneg_add_rev]
    calc
      ((⊝(nsmul (d + 1) a)) ⊞ (⊝(nsmul n a))) ⊞ nsmul n a
          = (⊝(nsmul (d + 1) a)) ⊞ ((⊝(nsmul n a)) ⊞ nsmul n a) := badd_assoc _ _ _
      _   = ⊝(nsmul (d + 1) a) := by rw [bneg_add, badd_zero]

private theorem nsmul_add_neg_nsmul (a : B) (m n : Nat) :
    nsmul m a ⊞ (⊝(nsmul n a)) = zsmul ((m : Int) - (n : Int)) a := by
  have hcomm : nsmul m a ⊞ (⊝(nsmul n a)) = (⊝(nsmul n a)) ⊞ nsmul m a := by
    apply badd_left_cancel (a := nsmul n a)
    rw [badd_neg_cancel_left]
    calc
      nsmul n a ⊞ (nsmul m a ⊞ (⊝(nsmul n a)))
          = (nsmul n a ⊞ nsmul m a) ⊞ (⊝(nsmul n a)) := (badd_assoc _ _ _).symm
      _   = nsmul (n + m) a ⊞ (⊝(nsmul n a)) := by rw [← nsmul_add_left]
      _   = nsmul (m + n) a ⊞ (⊝(nsmul n a)) := by rw [Nat.add_comm]
      _   = (nsmul m a ⊞ nsmul n a) ⊞ (⊝(nsmul n a)) := by rw [nsmul_add_left]
      _   = nsmul m a := badd_neg_cancel_right _ _
  rw [hcomm, neg_nsmul_add_nsmul]

theorem zsmul_add_left (a : B) (k l : Int) :
    zsmul (k + l) a = zsmul k a ⊞ zsmul l a := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      exact nsmul_add_left a m n
    | negSucc n =>
      have hi : (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by omega
      change zsmul ((m : Int) + Int.negSucc n) a = _
      rw [hi, ← nsmul_add_neg_nsmul]; rfl
  | negSucc m =>
    cases l with
    | ofNat n =>
      have hi : Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by omega
      change zsmul (Int.negSucc m + (n : Int)) a = _
      rw [hi, ← neg_nsmul_add_nsmul]; rfl
    | negSucc n =>
      have hi : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [hi]
      change ⊝(nsmul (m + n + 2) a) = (⊝(nsmul (m + 1) a)) ⊞ (⊝(nsmul (n + 1) a))
      have h1 : m + n + 2 = (n + 1) + (m + 1) := by omega
      rw [h1, nsmul_add_left, bneg_add_rev]

theorem zsmul_zero (a : B) : zsmul 0 a = bzero := rfl
theorem zsmul_one (a : B) : zsmul 1 a = a := by simp [zsmul, nsmul, bzero_add]
theorem zsmul_neg_one (a : B) : zsmul (-1) a = ⊝a := by
  change ⊝(bzero ⊞ a) = ⊝a; rw [bzero_add]

/-! ### Exact Closed Forms of `Φ` and `Ψ` on 2-Step Tetrahedral Skew Braces -/

/-- Exact additive defect of `Φ` in slots 1 and 2. -/
def dPhi1 (x y z : B) : B := (y ⋆ x) ⊞ (⊝(x ⋆ z))
def dPhi2 (x y z : B) : B := bcomm y x ⊞ ((x ⋆ z) ⊞ (⊝(x ⋆ y)))

/-- Exact additive defect of `Ψ` in slots 2 and 3. -/
def dPsi2 (x y z : B) : B := bcomm y (⊝z) ⊞ ((x ⋆ z) ⊞ (⊝(y ⋆ z)))
def dPsi3 (x y z : B) : B := (z ⋆ y) ⊞ (⊝(x ⋆ z))

theorem isDead_dPhi1 (x y z : B) : IsDead (dPhi1 x y z) :=
  isDead_add (isDead_star y x) (isDead_neg (isDead_star x z))

theorem isDead_dPhi2 (x y z : B) : IsDead (dPhi2 x y z) :=
  isDead_add (isDead_bcomm y x) (isDead_add (isDead_star x z) (isDead_neg (isDead_star x y)))

theorem isDead_dPsi2 (x y z : B) : IsDead (dPsi2 x y z) :=
  isDead_add (isDead_bcomm y (⊝z)) (isDead_add (isDead_star x z) (isDead_neg (isDead_star y z)))

theorem isDead_dPsi3 (x y z : B) : IsDead (dPsi3 x y z) :=
  isDead_add (isDead_star z y) (isDead_neg (isDead_star x z))

theorem dPhi1_add_dead (x y z : B) {d1 d2 d3 : B}
    (h1 : IsDead d1) (h2 : IsDead d2) (h3 : IsDead d3) :
    dPhi1 (x ⊞ d1) (y ⊞ d2) (z ⊞ d3) = dPhi1 x y z := by
  unfold dPhi1
  rw [star_add_dead_left _ _ h2, star_add_dead_right _ _ h1,
      star_add_dead_left _ _ h1, star_add_dead_right _ _ h3]

theorem dPhi2_add_dead (x y z : B) {d1 d2 d3 : B}
    (h1 : IsDead d1) (h2 : IsDead d2) (h3 : IsDead d3) :
    dPhi2 (x ⊞ d1) (y ⊞ d2) (z ⊞ d3) = dPhi2 x y z := by
  unfold dPhi2
  rw [bcomm_add_dead_left _ _ h2, bcomm_add_dead_right _ _ h1,
      star_add_dead_left _ _ h1, star_add_dead_right _ _ h3,
      star_add_dead_left _ _ h1, star_add_dead_right _ _ h2]

theorem dPsi2_add_dead (x y z : B) {d1 d2 d3 : B}
    (h1 : IsDead d1) (h2 : IsDead d2) (h3 : IsDead d3) :
    dPsi2 (x ⊞ d1) (y ⊞ d2) (z ⊞ d3) = dPsi2 x y z := by
  unfold dPsi2
  rw [bcomm_add_dead_left _ _ h2, bcomm_neg_right_add_dead _ _ h3,
      star_add_dead_left _ _ h1, star_add_dead_right _ _ h3,
      star_add_dead_left _ _ h2, star_add_dead_right _ _ h3]

theorem dPsi3_add_dead (x y z : B) {d1 d2 d3 : B}
    (h1 : IsDead d1) (h2 : IsDead d2) (h3 : IsDead d3) :
    dPsi3 (x ⊞ d1) (y ⊞ d2) (z ⊞ d3) = dPsi3 x y z := by
  unfold dPsi3
  rw [star_add_dead_left _ _ h3, star_add_dead_right _ _ h2,
      star_add_dead_left _ _ h1, star_add_dead_right _ _ h3]

/-- In a 2-step tetrahedral skew brace, `a⁻¹ᵇ = ⊝a ⊞ (a ⋆ a)`. -/
theorem inv_circ_twoStep (a : B) : a⁻¹ᵇ = (⊝a) ⊞ (a ⋆ a) := by
  symm
  apply binv_eq_of_circ_eq_zero
  have hst : a ⋆ ((⊝a) ⊞ (a ⋆ a)) = ⊝(a ⋆ a) := by
    rw [star_add_dead_right a (⊝a) (isDead_star a a), star_neg_right]
  rw [circ_eq_add_star, hst]
  calc
    (a ⊞ ((⊝a) ⊞ (a ⋆ a))) ⊞ (⊝(a ⋆ a))
        = (a ⊞ (⊝a)) ⊞ ((a ⋆ a) ⊞ (⊝(a ⋆ a))) := by
            rw [← badd_assoc a (⊝a) (a ⋆ a), badd_assoc (a ⊞ (⊝a)) (a ⋆ a) (⊝(a ⋆ a))]
    _   = bzero := by rw [badd_neg, badd_neg, bzero_add]

theorem mu_inv_twoStep (z a : B) : mu (z⁻¹ᵇ) a = a ⊞ (⊝(a ⋆ z)) := by
  rw [mu_eq_add_star, inv_circ_twoStep, star_add_dead_right a (⊝z) (isDead_star z z), star_neg_right]

theorem lam_inv_twoStep (x a : B) : lam (x⁻¹ᵇ) a = a ⊞ (⊝(x ⋆ a)) := by
  rw [lam_eq_add_star, inv_circ_twoStep, star_add_dead_left (⊝x) a (isDead_star x x), star_neg_left]

/-- **Theorem (Closed Form of `Φ` on 2-Step Tetrahedral Skew Braces)**:
    `Φ(x, y, z) = (x ⊞ dPhi1(x,y,z), y ⊞ dPhi2(x,y,z), z)`. -/
theorem Phi_twoStep (x y z : B) :
    Phi (x, y, z) = (x ⊞ dPhi1 x y z, y ⊞ dPhi2 x y z, z) := by
  have hu : mu (z⁻¹ᵇ) (lam y x) = x ⊞ dPhi1 x y z := by
    rw [mu_inv_twoStep, lam_eq_add_star, star_add_dead_left x z (isDead_star y x), badd_assoc]
    rfl
  have hv : (mu (z⁻¹ᵇ) (lam y x))⁻¹ᵇ ∘ᵇ (y ∘ᵇ x) = y ⊞ dPhi2 x y z := by
    rw [hu]
    let d := dPhi1 x y z
    have hd : IsDead d := isDead_dPhi1 x y z
    have huinv : (x ⊞ d)⁻¹ᵇ = ((⊝x) ⊞ (⊝d)) ⊞ (x ⋆ x) := by
      rw [inv_circ_twoStep, bneg_add_rev, isCentral_neg hd.central (⊝x),
          star_add_dead_left x (x ⊞ d) hd, star_add_dead_right x x hd]
    have hst : (x ⊞ d)⁻¹ᵇ ⋆ (y ∘ᵇ x) = (⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x)) := by
      rw [huinv, circ_eq_add_star]
      rw [star_add_dead_left _ _ (isDead_star x x),
          star_add_dead_left _ _ (isDead_neg hd),
          star_add_dead_right _ _ (isDead_star y x),
          star_neg_left, star_add_right, bneg_add_rev,
          isCentral_neg (isCentral_star x x) (⊝(x ⋆ y))]
    rw [circ_eq_add_star, hst, huinv, circ_eq_add_star y x]
    have hnd : IsCentral (⊝d) := isCentral_neg hd.central
    have hxx : IsCentral (x ⋆ x) := isCentral_star x x
    have hyx : IsCentral (y ⋆ x) := isCentral_star y x
    have hnxy : IsCentral (⊝(x ⋆ y)) := isCentral_neg (isCentral_star x y)
    have hnxx : IsCentral (⊝(x ⋆ x)) := isCentral_neg (isCentral_star x x)
    -- Pull all central pieces to the right of (⊝x ⊞ y ⊞ x) and cancel!
    have hpull : ((((⊝x) ⊞ (⊝d)) ⊞ (x ⋆ x)) ⊞ ((y ⊞ x) ⊞ (y ⋆ x))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x)))
        = bconj x y ⊞ (((⊝d) ⊞ (y ⋆ x)) ⊞ (⊝(x ⋆ y))) := by
      have hc1 : IsCentral ((⊝d) ⊞ (x ⋆ x)) := isCentral_add hnd hxx
      calc
        ((((⊝x) ⊞ (⊝d)) ⊞ (x ⋆ x)) ⊞ ((y ⊞ x) ⊞ (y ⋆ x))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x)))
            = (((⊝x) ⊞ ((⊝d) ⊞ (x ⋆ x))) ⊞ ((y ⊞ x) ⊞ (y ⋆ x))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x))) := by
                rw [badd_assoc (⊝x) (⊝d) (x ⋆ x)]
        _   = ((⊝x) ⊞ (((⊝d) ⊞ (x ⋆ x)) ⊞ ((y ⊞ x) ⊞ (y ⋆ x)))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x))) := by
                rw [badd_assoc (⊝x)]
        _   = ((⊝x) ⊞ (((y ⊞ x) ⊞ (y ⋆ x)) ⊞ ((⊝d) ⊞ (x ⋆ x)))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x))) := by
                rw [hc1 ((y ⊞ x) ⊞ (y ⋆ x))]
        _   = ((((⊝x) ⊞ (y ⊞ x)) ⊞ (y ⋆ x)) ⊞ ((⊝d) ⊞ (x ⋆ x))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x))) := by
                rw [← badd_assoc (⊝x) ((y ⊞ x) ⊞ (y ⋆ x)), ← badd_assoc (⊝x) (y ⊞ x) (y ⋆ x)]
        _   = (((⊝x) ⊞ (y ⊞ x)) ⊞ ((y ⋆ x) ⊞ ((⊝d) ⊞ (x ⋆ x)))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x))) := by
                rw [badd_assoc ((⊝x) ⊞ (y ⊞ x)) (y ⋆ x)]
        _   = ((⊝x) ⊞ (y ⊞ x)) ⊞ (((y ⋆ x) ⊞ ((⊝d) ⊞ (x ⋆ x))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x)))) :=
                badd_assoc _ _ _
        _   = bconj x y ⊞ (((⊝d) ⊞ (y ⋆ x)) ⊞ (⊝(x ⋆ y))) := by
                have hL : (⊝x) ⊞ (y ⊞ x) = bconj x y := (badd_assoc (⊝x) y x).symm
                rw [hL]
                congr 1
                calc
                  ((y ⋆ x) ⊞ ((⊝d) ⊞ (x ⋆ x))) ⊞ ((⊝(x ⋆ y)) ⊞ (⊝(x ⋆ x)))
                      = (((y ⋆ x) ⊞ (⊝d)) ⊞ (x ⋆ x)) ⊞ ((⊝(x ⋆ x)) ⊞ (⊝(x ⋆ y))) := by
                          rw [← badd_assoc (y ⋆ x) (⊝d) (x ⋆ x), hnxy (⊝(x ⋆ x))]
                  _   = ((y ⋆ x) ⊞ (⊝d)) ⊞ (((x ⋆ x) ⊞ (⊝(x ⋆ x))) ⊞ (⊝(x ⋆ y))) := by
                          rw [badd_assoc ((y ⋆ x) ⊞ (⊝d)) (x ⋆ x), ← badd_assoc (x ⋆ x) (⊝(x ⋆ x))]
                  _   = ((⊝d) ⊞ (y ⋆ x)) ⊞ (⊝(x ⋆ y)) := by
                          rw [badd_neg, bzero_add, hyx (⊝d)]
    rw [hpull, bconj_eq_add_comm, badd_assoc]
    congr 1
    -- Simplify (((⊝d) ⊞ (y ⋆ x)) ⊞ (⊝(x ⋆ y))) = (x ⋆ z) ⊞ (⊝(x ⋆ y))
    have hsimp : (⊝d) ⊞ (y ⋆ x) = x ⋆ z := by
      dsimp only [d, dPhi1]
      rw [bneg_add_rev, bneg_neg, badd_assoc, bneg_add, badd_zero]
    rw [hsimp]; rfl
  simp only [Phi, hu]
  exact Prod.ext rfl (Prod.ext (by simpa only [hu] using hv) rfl)

/-- **Theorem (Closed Form of `Ψ` on 2-Step Tetrahedral Skew Braces)**:
    `Ψ(x, y, z) = (x, y ⊞ dPsi2(x,y,z), z ⊞ dPsi3(x,y,z))`. -/
theorem Psi_twoStep (x y z : B) :
    Psi (x, y, z) = (x, y ⊞ dPsi2 x y z, z ⊞ dPsi3 x y z) := by
  have hw : lam (x⁻¹ᵇ) (mu y z) = z ⊞ dPsi3 x y z := by
    rw [lam_inv_twoStep, mu_eq_add_star, star_add_dead_right x z (isDead_star z y), badd_assoc]
    rfl
  have hv : (z ∘ᵇ y) ∘ᵇ (lam (x⁻¹ᵇ) (mu y z))⁻¹ᵇ = y ⊞ dPsi2 x y z := by
    rw [hw]
    let d := dPsi3 x y z
    have hd : IsDead d := isDead_dPsi3 x y z
    have hwinv : (z ⊞ d)⁻¹ᵇ = ((⊝z) ⊞ (⊝d)) ⊞ (z ⋆ z) := by
      rw [inv_circ_twoStep, bneg_add_rev, isCentral_neg hd.central (⊝z),
          star_add_dead_left z (z ⊞ d) hd, star_add_dead_right z z hd]
    have hst : (z ∘ᵇ y) ⋆ (z ⊞ d)⁻¹ᵇ = (⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z)) := by
      rw [hwinv, circ_eq_add_star]
      rw [star_add_dead_right _ _ (isDead_star z z),
          star_add_dead_right _ _ (isDead_neg hd),
          star_add_dead_left _ _ (isDead_star z y),
          star_neg_right, star_add_left, bneg_add_rev,
          isCentral_neg (isCentral_star y z) (⊝(z ⋆ z))]
    rw [circ_eq_add_star, hst, hwinv, circ_eq_add_star z y]
    have hnd : IsCentral (⊝d) := isCentral_neg hd.central
    have hzz : IsCentral (z ⋆ z) := isCentral_star z z
    have hzy : IsCentral (z ⋆ y) := isCentral_star z y
    have hnyz : IsCentral (⊝(y ⋆ z)) := isCentral_neg (isCentral_star y z)
    have hpull : (((z ⊞ y) ⊞ (z ⋆ y)) ⊞ (((⊝z) ⊞ (⊝d)) ⊞ (z ⋆ z))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z)))
        = bconj (⊝z) y ⊞ (((⊝d) ⊞ (z ⋆ y)) ⊞ (⊝(y ⋆ z))) := by
      calc
        (((z ⊞ y) ⊞ (z ⋆ y)) ⊞ (((⊝z) ⊞ (⊝d)) ⊞ (z ⋆ z))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z)))
            = (((z ⊞ y) ⊞ (z ⋆ y)) ⊞ ((⊝z) ⊞ ((⊝d) ⊞ (z ⋆ z)))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z))) := by
                rw [badd_assoc (⊝z) (⊝d) (z ⋆ z)]
        _   = ((((z ⊞ y) ⊞ (z ⋆ y)) ⊞ (⊝z)) ⊞ ((⊝d) ⊞ (z ⋆ z))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z))) := by
                rw [← badd_assoc ((z ⊞ y) ⊞ (z ⋆ y)) (⊝z)]
        _   = ((((z ⊞ y) ⊞ (⊝z)) ⊞ (z ⋆ y)) ⊞ ((⊝d) ⊞ (z ⋆ z))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z))) := by
                rw [badd_assoc (z ⊞ y) (z ⋆ y) (⊝z), hzy (⊝z), ← badd_assoc (z ⊞ y) (⊝z) (z ⋆ y)]
        _   = ((z ⊞ y) ⊞ (⊝z)) ⊞ (((z ⋆ y) ⊞ ((⊝d) ⊞ (z ⋆ z))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z)))) := by
                rw [badd_assoc ((z ⊞ y) ⊞ (⊝z)) (z ⋆ y), badd_assoc ((z ⊞ y) ⊞ (⊝z))]
        _   = bconj (⊝z) y ⊞ (((⊝d) ⊞ (z ⋆ y)) ⊞ (⊝(y ⋆ z))) := by
                have hL : (z ⊞ y) ⊞ (⊝z) = bconj (⊝z) y := by unfold bconj; rw [bneg_neg]
                rw [hL]
                congr 1
                calc
                  ((z ⋆ y) ⊞ ((⊝d) ⊞ (z ⋆ z))) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z)))
                      = (((z ⋆ y) ⊞ (⊝d)) ⊞ (z ⋆ z)) ⊞ ((⊝(z ⋆ z)) ⊞ (⊝(y ⋆ z))) := by
                          rw [← badd_assoc (z ⋆ y) (⊝d) (z ⋆ z)]
                  _   = ((z ⋆ y) ⊞ (⊝d)) ⊞ (((z ⋆ z) ⊞ (⊝(z ⋆ z))) ⊞ (⊝(y ⋆ z))) := by
                          rw [badd_assoc ((z ⋆ y) ⊞ (⊝d)) (z ⋆ z), ← badd_assoc (z ⋆ z) (⊝(z ⋆ z))]
                  _   = ((⊝d) ⊞ (z ⋆ y)) ⊞ (⊝(y ⋆ z)) := by
                          rw [badd_neg, bzero_add, hzy (⊝d)]
    rw [hpull, bconj_eq_add_comm, badd_assoc]
    congr 1
    have hsimp : (⊝d) ⊞ (z ⋆ y) = x ⋆ z := by
      dsimp only [d, dPsi3]
      rw [bneg_add_rev, bneg_neg, badd_assoc, bneg_add, badd_zero]
    rw [hsimp]; rfl
  simp only [Psi, hw]
  exact Prod.ext rfl (Prod.ext (by simpa only [hw] using hv) rfl)

/-- **Exact Commutation Theorem**: `Φ` and `Ψ` commute on every 2-step tetrahedral skew brace. -/
theorem Phi_Psi_comm (t : B × B × B) : Phi (Psi t) = Psi (Phi t) := by
  rcases t with ⟨x, y, z⟩
  rw [Psi_twoStep, Phi_twoStep, Phi_twoStep, Psi_twoStep]
  have h1 : dPhi1 x (y ⊞ dPsi2 x y z) (z ⊞ dPsi3 x y z) = dPhi1 x y z := by
    have := dPhi1_add_dead x y z isDead_zero (isDead_dPsi2 x y z) (isDead_dPsi3 x y z)
    simpa only [badd_zero] using this
  have h2 : dPhi2 x (y ⊞ dPsi2 x y z) (z ⊞ dPsi3 x y z) = dPhi2 x y z := by
    have := dPhi2_add_dead x y z isDead_zero (isDead_dPsi2 x y z) (isDead_dPsi3 x y z)
    simpa only [badd_zero] using this
  have h3 : dPsi2 (x ⊞ dPhi1 x y z) (y ⊞ dPhi2 x y z) z = dPsi2 x y z := by
    have := dPsi2_add_dead x y z (isDead_dPhi1 x y z) (isDead_dPhi2 x y z) isDead_zero
    simpa only [badd_zero] using this
  have h4 : dPsi3 (x ⊞ dPhi1 x y z) (y ⊞ dPhi2 x y z) z = dPsi3 x y z := by
    have := dPsi3_add_dead x y z (isDead_dPhi1 x y z) (isDead_dPhi2 x y z) isDead_zero
    simpa only [badd_zero] using this
  rw [h1, h2, h3, h4]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rw [badd_assoc, badd_assoc, (isDead_dPsi2 x y z).central (dPhi2 x y z)]

/-! ### The Commuting `ℤ²`-Family `Θ_{k,m} = Φ^k ∘ Ψ^m` -/

/-- Closed-form two-parameter family `Θ_{k,m} : B³ → B³` for all `(k, m) ∈ ℤ²`. -/
def Theta (k m : Int) (t : B × B × B) : B × B × B :=
  let x := t.1; let y := t.2.1; let z := t.2.2
  (x ⊞ zsmul k (dPhi1 x y z),
   y ⊞ (zsmul k (dPhi2 x y z) ⊞ zsmul m (dPsi2 x y z)),
   z ⊞ zsmul m (dPsi3 x y z))

/-- **Exact `ℤ²` Group Action Law**: `Θ_{k₂,m₂} ∘ Θ_{k₁,m₁} = Θ_{k₁+k₂, m₁+m₂}`. -/
theorem Theta_comp (k₁ m₁ k₂ m₂ : Int) (t : B × B × B) :
    Theta k₂ m₂ (Theta k₁ m₁ t) = Theta (k₁ + k₂) (m₁ + m₂) t := by
  rcases t with ⟨x, y, z⟩
  simp only [Theta]
  have hd1 : IsDead (zsmul k₁ (dPhi1 x y z)) := isDead_zsmul (isDead_dPhi1 x y z) k₁
  have hd2 : IsDead (zsmul k₁ (dPhi2 x y z) ⊞ zsmul m₁ (dPsi2 x y z)) :=
    isDead_add (isDead_zsmul (isDead_dPhi2 x y z) k₁) (isDead_zsmul (isDead_dPsi2 x y z) m₁)
  have hd3 : IsDead (zsmul m₁ (dPsi3 x y z)) := isDead_zsmul (isDead_dPsi3 x y z) m₁
  rw [dPhi1_add_dead x y z hd1 hd2 hd3,
      dPhi2_add_dead x y z hd1 hd2 hd3,
      dPsi2_add_dead x y z hd1 hd2 hd3,
      dPsi3_add_dead x y z hd1 hd2 hd3]
  apply Prod.ext
  · dsimp only
    rw [badd_assoc, ← zsmul_add_left]
  · apply Prod.ext
    · dsimp only
      rw [badd_assoc, zsmul_add_left (dPhi2 x y z) k₁ k₂, zsmul_add_left (dPsi2 x y z) m₁ m₂]
      congr 1
      have hcm : IsCentral (zsmul m₁ (dPsi2 x y z)) := (isDead_zsmul (isDead_dPsi2 x y z) m₁).central
      calc
        (zsmul k₁ (dPhi2 x y z) ⊞ zsmul m₁ (dPsi2 x y z)) ⊞
          (zsmul k₂ (dPhi2 x y z) ⊞ zsmul m₂ (dPsi2 x y z))
            = zsmul k₁ (dPhi2 x y z) ⊞
                (zsmul m₁ (dPsi2 x y z) ⊞ (zsmul k₂ (dPhi2 x y z) ⊞ zsmul m₂ (dPsi2 x y z))) :=
                badd_assoc _ _ _
        _   = zsmul k₁ (dPhi2 x y z) ⊞
                ((zsmul m₁ (dPsi2 x y z) ⊞ zsmul k₂ (dPhi2 x y z)) ⊞ zsmul m₂ (dPsi2 x y z)) := by
                rw [← badd_assoc (zsmul m₁ (dPsi2 x y z))]
        _   = zsmul k₁ (dPhi2 x y z) ⊞
                ((zsmul k₂ (dPhi2 x y z) ⊞ zsmul m₁ (dPsi2 x y z)) ⊞ zsmul m₂ (dPsi2 x y z)) := by
                rw [hcm (zsmul k₂ (dPhi2 x y z))]
        _   = (zsmul k₁ (dPhi2 x y z) ⊞ zsmul k₂ (dPhi2 x y z)) ⊞
                (zsmul m₁ (dPsi2 x y z) ⊞ zsmul m₂ (dPsi2 x y z)) := by
                rw [badd_assoc (zsmul k₂ (dPhi2 x y z)), ← badd_assoc (zsmul k₁ (dPhi2 x y z))]
    · dsimp only
      rw [badd_assoc, ← zsmul_add_left]

theorem Theta_zero (t : B × B × B) : Theta 0 0 t = t := by
  rcases t with ⟨x, y, z⟩
  simp [Theta, zsmul_zero, badd_zero]

theorem Theta_one_zero (t : B × B × B) : Theta 1 0 t = Phi t := by
  rcases t with ⟨x, y, z⟩
  rw [Phi_twoStep]
  simp [Theta, zsmul_one, zsmul_zero, badd_zero]

theorem Theta_zero_one (t : B × B × B) : Theta 0 1 t = Psi t := by
  rcases t with ⟨x, y, z⟩
  rw [Psi_twoStep]
  simp [Theta, zsmul_one, zsmul_zero, bzero_add, badd_zero]

theorem Theta_neg_one_zero (t : B × B × B) : Theta (-1) 0 t = PhiInv t := by
  have h : Phi (Theta (-1) 0 t) = t := by
    rw [← Theta_one_zero, Theta_comp]
    have h0 : (-1 : Int) + 1 = 0 := rfl
    have h0' : (0 : Int) + 0 = 0 := rfl
    rw [h0, h0', Theta_zero]
  rw [← PhiInv_Phi (Theta (-1) 0 t), h]

theorem Theta_zero_neg_one (t : B × B × B) : Theta 0 (-1) t = PsiInv t := by
  have h : Psi (Theta 0 (-1) t) = t := by
    rw [← Theta_zero_one, Theta_comp]
    have h0 : (-1 : Int) + 1 = 0 := rfl
    have h0' : (0 : Int) + 0 = 0 := rfl
    rw [h0', h0, Theta_zero]
  rw [← PsiInv_Psi (Theta 0 (-1) t), h]

/-- Integer iteration of an invertible map `(f, finv)`. -/
def iterNat {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterNat f n x)

def iterZ {α : Type u} (f finv : α → α) : Int → α → α
  | Int.ofNat n, x => iterNat f n x
  | Int.negSucc n, x => iterNat finv (n + 1) x

/-- **Exact Identification `Θ_{k,m} = Φ^k ∘ Ψ^m`** for all `(k, m) ∈ ℤ²`. -/
theorem Theta_eq_iter (k m : Int) (t : B × B × B) :
    Theta k m t = iterZ Phi PhiInv k (iterZ Psi PsiInv m t) := by
  have hPhi : ∀ a : Int, ∀ s : B × B × B, Theta a 0 s = iterZ Phi PhiInv a s := by
    intro a s
    cases a with
    | ofNat n =>
      induction n with
      | zero => exact Theta_zero s
      | succ n ih =>
        dsimp only [iterZ] at ih ⊢
        change Theta (Int.ofNat n + 1) 0 s = Phi (iterNat Phi n s)
        rw [← Theta_one_zero, ← ih, Theta_comp]
        rfl
    | negSucc n =>
      induction n with
      | zero => exact Theta_neg_one_zero s
      | succ n ih =>
        dsimp only [iterZ] at ih ⊢
        change Theta (Int.negSucc n + (-1)) 0 s = PhiInv (iterNat PhiInv (n + 1) s)
        rw [← Theta_neg_one_zero, ← ih, Theta_comp]
        rfl
  have hPsi : ∀ b : Int, ∀ s : B × B × B, Theta 0 b s = iterZ Psi PsiInv b s := by
    intro b s
    cases b with
    | ofNat n =>
      induction n with
      | zero => exact Theta_zero s
      | succ n ih =>
        dsimp only [iterZ] at ih ⊢
        change Theta 0 (Int.ofNat n + 1) s = Psi (iterNat Psi n s)
        rw [← Theta_zero_one, ← ih, Theta_comp]
        rfl
    | negSucc n =>
      induction n with
      | zero => exact Theta_zero_neg_one s
      | succ n ih =>
        dsimp only [iterZ] at ih ⊢
        change Theta 0 (Int.negSucc n + (-1)) s = PsiInv (iterNat PsiInv (n + 1) s)
        rw [← Theta_zero_neg_one, ← ih, Theta_comp]
        rfl
  rw [← hPsi m t, ← hPhi k (Theta 0 m t), Theta_comp, Int.zero_add, Int.add_zero]

/-- Bijectivity of `Θ_{k,m}` for all `(k, m) ∈ ℤ²`. -/
theorem Theta_bijective (k m : Int) : Bijective (Theta (B := B) k m) := by
  refine ⟨fun a b h => ?_, fun b => ⟨Theta (-k) (-m) b, ?_⟩⟩
  · have h1 := congrArg (Theta (-k) (-m)) h
    rw [Theta_comp, Theta_comp, Int.add_right_neg, Int.add_right_neg, Theta_zero, Theta_zero] at h1
    exact h1
  · rw [Theta_comp, Int.add_left_neg, Int.add_left_neg, Theta_zero]

/-- Full 3-coordinate non-degeneracy of `Θ_{k,m}` for ALL `(k, m) ∈ ℤ²`. -/
theorem Theta_nondegenerate (k m : Int) : NonDegenerate3 (Theta (B := B) k m) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Coordinate 1: x ↦ x ⊞ zsmul k (dPhi1 x y z), inverse u ↦ u ⊞ zsmul (-k) (dPhi1 u y z)
    intro y z
    have hinvL : ∀ x, (x ⊞ zsmul k (dPhi1 x y z)) ⊞ zsmul (-k) (dPhi1 (x ⊞ zsmul k (dPhi1 x y z)) y z) = x := by
      intro x
      have h1 := dPhi1_add_dead x y z (isDead_zsmul (isDead_dPhi1 x y z) k) isDead_zero isDead_zero
      simp only [badd_zero] at h1
      rw [h1, badd_assoc, ← zsmul_add_left, Int.add_right_neg, zsmul_zero, badd_zero]
    have hinvR : ∀ u, (u ⊞ zsmul (-k) (dPhi1 u y z)) ⊞ zsmul k (dPhi1 (u ⊞ zsmul (-k) (dPhi1 u y z)) y z) = u := by
      intro u
      have h1 := dPhi1_add_dead u y z (isDead_zsmul (isDead_dPhi1 u y z) (-k)) isDead_zero isDead_zero
      simp only [badd_zero] at h1
      rw [h1, badd_assoc, ← zsmul_add_left, Int.add_left_neg, zsmul_zero, badd_zero]
    exact ⟨fun x₁ x₂ h => by
             dsimp only [Theta] at h
             rw [← hinvL x₁, ← hinvL x₂, h],
           fun u => ⟨u ⊞ zsmul (-k) (dPhi1 u y z), hinvR u⟩⟩
  · -- Coordinate 2: y ↦ y ⊞ (zsmul k (dPhi2 x y z) ⊞ zsmul m (dPsi2 x y z))
    intro x z
    let shift (y : B) : B := zsmul k (dPhi2 x y z) ⊞ zsmul m (dPsi2 x y z)
    have hshift_dead : ∀ y, IsDead (shift y) := fun y =>
      isDead_add (isDead_zsmul (isDead_dPhi2 x y z) k) (isDead_zsmul (isDead_dPsi2 x y z) m)
    have hshift_inv : ∀ y d, IsDead d → shift (y ⊞ d) = shift y := by
      intro y d hd
      dsimp only [shift]
      have h1 := dPhi2_add_dead x y z isDead_zero hd isDead_zero
      have h2 := dPsi2_add_dead x y z isDead_zero hd isDead_zero
      simp only [badd_zero] at h1 h2
      rw [h1, h2]
    exact ⟨fun y₁ y₂ h => by
             dsimp only [Theta] at h
             have hL : (y₁ ⊞ shift y₁) ⊞ (⊝(shift (y₁ ⊞ shift y₁))) = y₁ := by
               rw [hshift_inv y₁ _ (hshift_dead y₁), badd_neg_cancel_right]
             have hR : (y₂ ⊞ shift y₂) ⊞ (⊝(shift (y₂ ⊞ shift y₂))) = y₂ := by
               rw [hshift_inv y₂ _ (hshift_dead y₂), badd_neg_cancel_right]
             rw [← hL, ← hR, h],
           fun v => ⟨v ⊞ (⊝(shift v)), by
             dsimp only [Theta]
             change (v ⊞ (⊝(shift v))) ⊞ shift (v ⊞ (⊝(shift v))) = v
             rw [hshift_inv v _ (isDead_neg (hshift_dead v)), bneg_add_cancel_right]⟩⟩
  · -- Coordinate 3: z ↦ z ⊞ zsmul m (dPsi3 x y z)
    intro x y
    have hinvL : ∀ z, (z ⊞ zsmul m (dPsi3 x y z)) ⊞ zsmul (-m) (dPsi3 x y (z ⊞ zsmul m (dPsi3 x y z))) = z := by
      intro z
      have h1 := dPsi3_add_dead x y z isDead_zero isDead_zero (isDead_zsmul (isDead_dPsi3 x y z) m)
      simp only [badd_zero] at h1
      rw [h1, badd_assoc, ← zsmul_add_left, Int.add_right_neg, zsmul_zero, badd_zero]
    have hinvR : ∀ w, (w ⊞ zsmul (-m) (dPsi3 x y w)) ⊞ zsmul m (dPsi3 x y (w ⊞ zsmul (-m) (dPsi3 x y w))) = w := by
      intro w
      have h1 := dPsi3_add_dead x y w isDead_zero isDead_zero (isDead_zsmul (isDead_dPsi3 x y w) (-m))
      simp only [badd_zero] at h1
      rw [h1, badd_assoc, ← zsmul_add_left, Int.add_left_neg, zsmul_zero, badd_zero]
    exact ⟨fun z₁ z₂ h => by
             dsimp only [Theta] at h
             rw [← hinvL z₁, ← hinvL z₂, h],
           fun w => ⟨w ⊞ zsmul (-m) (dPsi3 x y w), hinvR w⟩⟩

/-! ### Proof of Zamolodchikov's Tetrahedron Equation for `Θ_{k,m}` for ALL `(k, m) ∈ ℤ²` -/

/-- State6 shift helper: add dead defects componentwise. -/
private def s6Add (s d : State6 B) : State6 B :=
  ⟨s.x1 ⊞ d.x1, s.x2 ⊞ d.x2, s.x3 ⊞ d.x3, s.x4 ⊞ d.x4, s.x5 ⊞ d.x5, s.x6 ⊞ d.x6⟩

private def s6Zsmul (k : Int) (d : State6 B) : State6 B :=
  ⟨zsmul k d.x1, zsmul k d.x2, zsmul k d.x3, zsmul k d.x4, zsmul k d.x5, zsmul k d.x6⟩

private structure S6Dead (d : State6 B) : Prop where
  d1 : IsDead d.x1
  d2 : IsDead d.x2
  d3 : IsDead d.x3
  d4 : IsDead d.x4
  d5 : IsDead d.x5
  d6 : IsDead d.x6

private def dPhi123 (s : State6 B) : State6 B :=
  ⟨dPhi1 s.x1 s.x2 s.x3, dPhi2 s.x1 s.x2 s.x3, bzero, bzero, bzero, bzero⟩
private def dPhi145 (s : State6 B) : State6 B :=
  ⟨dPhi1 s.x1 s.x4 s.x5, bzero, bzero, dPhi2 s.x1 s.x4 s.x5, bzero, bzero⟩
private def dPhi246 (s : State6 B) : State6 B :=
  ⟨bzero, dPhi1 s.x2 s.x4 s.x6, bzero, dPhi2 s.x2 s.x4 s.x6, bzero, bzero⟩
private def dPhi356 (s : State6 B) : State6 B :=
  ⟨bzero, bzero, dPhi1 s.x3 s.x5 s.x6, bzero, dPhi2 s.x3 s.x5 s.x6, bzero⟩

private def dPsi123 (s : State6 B) : State6 B :=
  ⟨bzero, dPsi2 s.x1 s.x2 s.x3, dPsi3 s.x1 s.x2 s.x3, bzero, bzero, bzero⟩
private def dPsi145 (s : State6 B) : State6 B :=
  ⟨bzero, bzero, bzero, dPsi2 s.x1 s.x4 s.x5, dPsi3 s.x1 s.x4 s.x5, bzero⟩
private def dPsi246 (s : State6 B) : State6 B :=
  ⟨bzero, bzero, bzero, dPsi2 s.x2 s.x4 s.x6, bzero, dPsi3 s.x2 s.x4 s.x6⟩
private def dPsi356 (s : State6 B) : State6 B :=
  ⟨bzero, bzero, bzero, bzero, dPsi2 s.x3 s.x5 s.x6, dPsi3 s.x3 s.x5 s.x6⟩

private theorem s6Add_assoc (a b c : State6 B) :
    s6Add (s6Add a b) c = s6Add a (s6Add b c) :=
  State6.ext (badd_assoc _ _ _) (badd_assoc _ _ _) (badd_assoc _ _ _)
             (badd_assoc _ _ _) (badd_assoc _ _ _) (badd_assoc _ _ _)

private theorem s6Add_comm_dead {a b : State6 B} (ha : S6Dead a) :
    s6Add a b = s6Add b a :=
  State6.ext (ha.d1.central _) (ha.d2.central _) (ha.d3.central _)
             (ha.d4.central _) (ha.d5.central _) (ha.d6.central _)

private theorem s6Dead_add {a b : State6 B} (ha : S6Dead a) (hb : S6Dead b) :
    S6Dead (s6Add a b) :=
  ⟨isDead_add ha.d1 hb.d1, isDead_add ha.d2 hb.d2, isDead_add ha.d3 hb.d3,
   isDead_add ha.d4 hb.d4, isDead_add ha.d5 hb.d5, isDead_add ha.d6 hb.d6⟩

private theorem s6Dead_zsmul {a : State6 B} (ha : S6Dead a) (k : Int) :
    S6Dead (s6Zsmul k a) :=
  ⟨isDead_zsmul ha.d1 k, isDead_zsmul ha.d2 k, isDead_zsmul ha.d3 k,
   isDead_zsmul ha.d4 k, isDead_zsmul ha.d5 k, isDead_zsmul ha.d6 k⟩

private theorem s6Zsmul_add {a b : State6 B} (ha : S6Dead a) (hb : S6Dead b) (k : Int) :
    s6Zsmul k (s6Add a b) = s6Add (s6Zsmul k a) (s6Zsmul k b) :=
  State6.ext (zsmul_add_right ha.d1.central hb.d1.central k)
             (zsmul_add_right ha.d2.central hb.d2.central k)
             (zsmul_add_right ha.d3.central hb.d3.central k)
             (zsmul_add_right ha.d4.central hb.d4.central k)
             (zsmul_add_right ha.d5.central hb.d5.central k)
             (zsmul_add_right ha.d6.central hb.d6.central k)

private theorem s6Dead_dPhi123 (s : State6 B) : S6Dead (dPhi123 s) :=
  ⟨isDead_dPhi1 _ _ _, isDead_dPhi2 _ _ _, isDead_zero, isDead_zero, isDead_zero, isDead_zero⟩
private theorem s6Dead_dPhi145 (s : State6 B) : S6Dead (dPhi145 s) :=
  ⟨isDead_dPhi1 _ _ _, isDead_zero, isDead_zero, isDead_dPhi2 _ _ _, isDead_zero, isDead_zero⟩
private theorem s6Dead_dPhi246 (s : State6 B) : S6Dead (dPhi246 s) :=
  ⟨isDead_zero, isDead_dPhi1 _ _ _, isDead_zero, isDead_dPhi2 _ _ _, isDead_zero, isDead_zero⟩
private theorem s6Dead_dPhi356 (s : State6 B) : S6Dead (dPhi356 s) :=
  ⟨isDead_zero, isDead_zero, isDead_dPhi1 _ _ _, isDead_zero, isDead_dPhi2 _ _ _, isDead_zero⟩

private theorem s6Dead_dPsi123 (s : State6 B) : S6Dead (dPsi123 s) :=
  ⟨isDead_zero, isDead_dPsi2 _ _ _, isDead_dPsi3 _ _ _, isDead_zero, isDead_zero, isDead_zero⟩
private theorem s6Dead_dPsi145 (s : State6 B) : S6Dead (dPsi145 s) :=
  ⟨isDead_zero, isDead_zero, isDead_zero, isDead_dPsi2 _ _ _, isDead_dPsi3 _ _ _, isDead_zero⟩
private theorem s6Dead_dPsi246 (s : State6 B) : S6Dead (dPsi246 s) :=
  ⟨isDead_zero, isDead_zero, isDead_zero, isDead_dPsi2 _ _ _, isDead_zero, isDead_dPsi3 _ _ _⟩
private theorem s6Dead_dPsi356 (s : State6 B) : S6Dead (dPsi356 s) :=
  ⟨isDead_zero, isDead_zero, isDead_zero, isDead_zero, isDead_dPsi2 _ _ _, isDead_dPsi3 _ _ _⟩

private theorem apply123_Theta_shift (k m : Int) (s d : State6 B) (hd : S6Dead d) :
    apply123 (Theta k m) (s6Add s d) =
    s6Add (s6Add s d) (s6Add (s6Zsmul k (dPhi123 s)) (s6Zsmul m (dPsi123 s))) := by
  apply State6.ext <;>
    simp only [apply123, Theta, s6Add, s6Zsmul, dPhi123, dPsi123,
      dPhi1_add_dead _ _ _ hd.d1 hd.d2 hd.d3,
      dPhi2_add_dead _ _ _ hd.d1 hd.d2 hd.d3,
      dPsi2_add_dead _ _ _ hd.d1 hd.d2 hd.d3,
      dPsi3_add_dead _ _ _ hd.d1 hd.d2 hd.d3,
      zsmul_zero_elem, bzero_add, badd_zero]

private theorem apply145_Theta_shift (k m : Int) (s d : State6 B) (hd : S6Dead d) :
    apply145 (Theta k m) (s6Add s d) =
    s6Add (s6Add s d) (s6Add (s6Zsmul k (dPhi145 s)) (s6Zsmul m (dPsi145 s))) := by
  apply State6.ext <;>
    simp only [apply145, Theta, s6Add, s6Zsmul, dPhi145, dPsi145,
      dPhi1_add_dead _ _ _ hd.d1 hd.d4 hd.d5,
      dPhi2_add_dead _ _ _ hd.d1 hd.d4 hd.d5,
      dPsi2_add_dead _ _ _ hd.d1 hd.d4 hd.d5,
      dPsi3_add_dead _ _ _ hd.d1 hd.d4 hd.d5,
      zsmul_zero_elem, bzero_add, badd_zero]

private theorem apply246_Theta_shift (k m : Int) (s d : State6 B) (hd : S6Dead d) :
    apply246 (Theta k m) (s6Add s d) =
    s6Add (s6Add s d) (s6Add (s6Zsmul k (dPhi246 s)) (s6Zsmul m (dPsi246 s))) := by
  apply State6.ext <;>
    simp only [apply246, Theta, s6Add, s6Zsmul, dPhi246, dPsi246,
      dPhi1_add_dead _ _ _ hd.d2 hd.d4 hd.d6,
      dPhi2_add_dead _ _ _ hd.d2 hd.d4 hd.d6,
      dPsi2_add_dead _ _ _ hd.d2 hd.d4 hd.d6,
      dPsi3_add_dead _ _ _ hd.d2 hd.d4 hd.d6,
      zsmul_zero_elem, bzero_add, badd_zero]

private theorem apply356_Theta_shift (k m : Int) (s d : State6 B) (hd : S6Dead d) :
    apply356 (Theta k m) (s6Add s d) =
    s6Add (s6Add s d) (s6Add (s6Zsmul k (dPhi356 s)) (s6Zsmul m (dPsi356 s))) := by
  apply State6.ext <;>
    simp only [apply356, Theta, s6Add, s6Zsmul, dPhi356, dPsi356,
      dPhi1_add_dead _ _ _ hd.d3 hd.d5 hd.d6,
      dPhi2_add_dead _ _ _ hd.d3 hd.d5 hd.d6,
      dPsi2_add_dead _ _ _ hd.d3 hd.d5 hd.d6,
      dPsi3_add_dead _ _ _ hd.d3 hd.d5 hd.d6,
      zsmul_zero_elem, bzero_add, badd_zero]

/-- **MAIN THEOREM 3 (Universal `ℤ²`-Family Tetrahedron Theorem)**:
    On *every* 2-step nilpotent tetrahedral skew brace `B`, the commuting 2-parameter family
    `Θ_{k,m} = Φ^k ∘ Ψ^m` satisfies Zamolodchikov's Tetrahedron Equation for ALL `k, m : Int`. -/
theorem Theta_satisfies_TE (k m : Int) : SatisfiesTetrahedronEq (Theta (B := B) k m) := by
  intro s
  let z6 : State6 B := ⟨bzero, bzero, bzero, bzero, bzero, bzero⟩
  have hz6_dead : S6Dead z6 := ⟨isDead_zero, isDead_zero, isDead_zero, isDead_zero, isDead_zero, isDead_zero⟩
  have hs0 : s = s6Add s z6 := by
    cases s; simp [s6Add, z6, badd_zero]
  let A1 := s6Add (s6Zsmul k (dPhi123 s)) (s6Zsmul m (dPsi123 s))
  let A2 := s6Add (s6Zsmul k (dPhi145 s)) (s6Zsmul m (dPsi145 s))
  let A3 := s6Add (s6Zsmul k (dPhi246 s)) (s6Zsmul m (dPsi246 s))
  let A4 := s6Add (s6Zsmul k (dPhi356 s)) (s6Zsmul m (dPsi356 s))
  have hA1 : S6Dead A1 := s6Dead_add (s6Dead_zsmul (s6Dead_dPhi123 s) k) (s6Dead_zsmul (s6Dead_dPsi123 s) m)
  have hA2 : S6Dead A2 := s6Dead_add (s6Dead_zsmul (s6Dead_dPhi145 s) k) (s6Dead_zsmul (s6Dead_dPsi145 s) m)
  have hA3 : S6Dead A3 := s6Dead_add (s6Dead_zsmul (s6Dead_dPhi246 s) k) (s6Dead_zsmul (s6Dead_dPsi246 s) m)
  have hA4 : S6Dead A4 := s6Dead_add (s6Dead_zsmul (s6Dead_dPhi356 s) k) (s6Dead_zsmul (s6Dead_dPsi356 s) m)
  have hLHS :
      apply356 (Theta k m) (apply246 (Theta k m) (apply145 (Theta k m) (apply123 (Theta k m) s))) =
      s6Add s (s6Add (s6Add (s6Add A1 A2) A3) A4) := by
    have h1 : apply123 (Theta k m) s = s6Add s A1 := by
      calc
        apply123 (Theta k m) s = apply123 (Theta k m) (s6Add s z6) := by rw [← hs0]
        _ = s6Add (s6Add s z6) A1 := apply123_Theta_shift k m s z6 hz6_dead
        _ = s6Add s A1 := by rw [← hs0]
    rw [h1,
        apply145_Theta_shift k m s A1 hA1, s6Add_assoc s A1 A2,
        apply246_Theta_shift k m s (s6Add A1 A2) (s6Dead_add hA1 hA2), s6Add_assoc s (s6Add A1 A2) A3,
        apply356_Theta_shift k m s (s6Add (s6Add A1 A2) A3) (s6Dead_add (s6Dead_add hA1 hA2) hA3),
        s6Add_assoc]
  have hRHS :
      apply123 (Theta k m) (apply145 (Theta k m) (apply246 (Theta k m) (apply356 (Theta k m) s))) =
      s6Add s (s6Add (s6Add (s6Add A4 A3) A2) A1) := by
    have h1 : apply356 (Theta k m) s = s6Add s A4 := by
      calc
        apply356 (Theta k m) s = apply356 (Theta k m) (s6Add s z6) := by rw [← hs0]
        _ = s6Add (s6Add s z6) A4 := apply356_Theta_shift k m s z6 hz6_dead
        _ = s6Add s A4 := by rw [← hs0]
    rw [h1,
        apply246_Theta_shift k m s A4 hA4, s6Add_assoc s A4 A3,
        apply145_Theta_shift k m s (s6Add A4 A3) (s6Dead_add hA4 hA3), s6Add_assoc s (s6Add A4 A3) A2,
        apply123_Theta_shift k m s (s6Add (s6Add A4 A3) A2) (s6Dead_add (s6Dead_add hA4 hA3) hA2),
        s6Add_assoc]
  rw [hLHS, hRHS]
  congr 1
  -- All four dead shifts A1, A2, A3, A4 commute pairwise!
  calc
    s6Add (s6Add (s6Add A1 A2) A3) A4
        = s6Add A4 (s6Add (s6Add A1 A2) A3) := s6Add_comm_dead (s6Dead_add (s6Dead_add hA1 hA2) hA3)
    _   = s6Add A4 (s6Add A3 (s6Add A1 A2)) := by rw [s6Add_comm_dead (s6Dead_add hA1 hA2)]
    _   = s6Add (s6Add A4 A3) (s6Add A2 A1) := by rw [← s6Add_assoc, s6Add_comm_dead hA1]
    _   = s6Add (s6Add (s6Add A4 A3) A2) A1 := (s6Add_assoc _ _ _).symm

end TwoStep
end TetrahedralSkewBraces
