import TetrahedralSkewBraces.SpinorNOF.SuperAlgebra

/-!
  TetrahedralSkewBraces/HigherSpinorNOF.lean

  Universal Higher-Order `k`-Party NOF Communication Complexity, Constructive Pure-`Int`
  Gowers-`U^k` Hypercube Norm Theory, and 4D Spinor Braid / Sweep Lifting Theorems
  for ALL `k : Nat` and ALL `n : Nat`, in PURE Lean 4.16.0 core
  (no Mathlib, zero sorry, zero custom axioms, zero Classical.choice, zero native_decide).

  Core universal theorems proved for arbitrary `k : Nat`, `M : Nat`, `n : Nat`:
  1. **Universal `k`-Party NOF Factorizability Equivalence (`nofk_factorizable_iff_DK_zero`)**:
     Constructively proves (via explicit Möbius-telescoping `nofkFactor`, ZERO Classical.choice!)
     that for ALL `k ≥ 1`, a Boolean `k`-tensor `φ : (Fin k → Fin M) → Bool` is `k`-party
     NOF-factorizable (`φ v = ⊕_j F_j(v)` with `F_j` ignoring coordinate `j`) if and only if
     its `k`-body discrete derivative vanishes identically (`∀ a b, DK k φ a b = false`).
  2. **Universal Degree-2 Collapse Theorem (`pairSum_DK_zero`)**:
     For ALL `k ≥ 3`, any XOR-combination of functions each depending on at most 2 coordinates
     satisfies `DK k ≡ false` and is `k`-party NOF-factorizable (NOF-`k` rank 1).
     (This immediately forces solvable `Q₄ ⊂ A₄` to collapse for ALL `k ≥ 3`!)
  3. **Universal Constructive Pure-`Int` `k`-Party Cauchy–Schwarz–Gowers-`U^k` Inequality
     (`nofk_cylinder_cauchy_schwarz_gowers`)**:
     For ALL `k ≥ 1`, ALL `M`, ALL `Φ : (Fin k → Fin M) → Int`, and ANY `k`-party NOF cylinder `F`:
       `S(k, Φ, F)^(2^k) ≤ (M^k)^(2^k - 2) * cubeNormSumK k M Φ`.
  4. **Universal Strict Gowers-`U^k` Decay from a Single `D_k ≠ 0` Witness
     (`DK_nonzero_implies_cubeNormSumK_lt`)**:
     For ALL `k ≥ 1`, any single witness `DK k φ a b = true` forces:
       `cubeNormSumK k M (sgnBool ∘ φ) + 2 ≤ (M^k)^2`.
  5. **Universal Tensor Multiplicativity & Exponential `k`-Party NOF Lower Bound
     (`cubeNormSumK_tensor`, `cubeNormSumK_tensorPow`, `nofk_decomp_exp_lower_bound`)**:
     For ALL `k ≥ 1`, ALL `M n R : Nat`, and EVERY `k`-party NOF cylinder decomposition `D`
     of `Φ^{⊗ n}`:
       `((M^k)^2)^n ≤ (nofkWeight D)^(2^k) * (cubeNormSumK k M Φ)^n`.
  6. **Universal `∀ k ≥ 2` 4D Braid Self-Similar Swap Lifting Theorem
     (`braid_swap_quadruple_DK_universal`)** & **Universal `∀ k ≥ 2` 4D Spinor Sweep
     Braid-Relation Lifting Theorem (`sweep_braid_relation_DK_universal`)**:
     Lifts a single 4-element self-similar swap gadget (`conj x0 y0 = x1`,
     `conj x0 y1 = conj x1 y0`, `conj x1 y1 = x0`) or order-3 involution braid relation
     (`g² = h² = 1, ghg = hgh`) to `DK k = true` and an unconditional exponential `k`-party
     NOF lower bound for EVERY SINGLE `k ≥ 2` and EVERY `n : Nat`!
-/

namespace TetrahedralSkewBraces
namespace HigherSpinorNOF

open SpinorSuperAlgebra

/-! ## Part 0: Constructive Index & Vector Primitives (Zero `Classical.choice`) -/

/-- `k`-tuple of indices in `Fin M`. -/
abbrev FinVec (k M : Nat) := Fin k → Fin M

/-- Prepend head `a : Fin M` to a `k`-vector `v : FinVec k M`. -/
def vecCons {k M : Nat} (a : Fin M) (v : FinVec k M) : FinVec (k + 1) M
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Head coordinate `v 0` of a `(k + 1)`-vector. -/
def vecHead {k M : Nat} (v : FinVec (k + 1) M) : Fin M :=
  v ⟨0, Nat.zero_lt_succ k⟩

/-- Tail coordinates `(v 1, ..., v k)` of a `(k + 1)`-vector. -/
def vecTail {k M : Nat} (v : FinVec (k + 1) M) : FinVec k M :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem vecHead_cons {k M : Nat} (a : Fin M) (v : FinVec k M) :
    vecHead (vecCons a v) = a := rfl

theorem vecTail_cons {k M : Nat} (a : Fin M) (v : FinVec k M) :
    vecTail (vecCons a v) = v := rfl

theorem vecCons_head_tail {k M : Nat} (v : FinVec (k + 1) M) :
    vecCons (vecHead v) (vecTail v) = v := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Generic `vecCons`/`vecHead`/`vecTail` on an arbitrary type `α`. -/
def gCons {α : Type u} {k : Nat} (a : α) (v : Fin k → α) : Fin (k + 1) → α
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def gHead {α : Type u} {k : Nat} (v : Fin (k + 1) → α) : α :=
  v ⟨0, Nat.zero_lt_succ k⟩

def gTail {α : Type u} {k : Nat} (v : Fin (k + 1) → α) : Fin k → α :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem gCons_head_tail {α : Type u} {k : Nat} (v : Fin (k + 1) → α) :
    gCons (gHead v) (gTail v) = v := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Constructive `k / n < m` from `k < m * n` (ZERO `Classical.choice`). -/
private theorem nat_lt_of_mul_lt_mul_right' {a b n : Nat} (h : a * n < b * n) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => absurd h (Nat.not_lt_of_le (Nat.mul_le_mul_right n hge))

private theorem nat_div_lt_of_lt_mul' {k m n : Nat} (h : k < m * n) : k / n < m := by
  have h1 : n * (k / n) ≤ k := Nat.le.intro (Nat.div_add_mod k n)
  have h2 : (k / n) * n < m * n :=
    Nat.lt_of_le_of_lt (Nat.mul_comm n (k / n) ▸ h1) h
  exact nat_lt_of_mul_lt_mul_right' h2

/-- Product bijection projections for `Fin (M1 * M2)` on `FinVec`. -/
def vecFst {k M1 M2 : Nat} (v : FinVec k (M1 * M2)) : FinVec k M1 :=
  fun j => finFst (v j)

def vecSnd {k M1 M2 : Nat} (v : FinVec k (M1 * M2)) : FinVec k M2 :=
  fun j => finSnd (v j)

theorem vecFst_cons {k M1 M2 : Nat} (x : Fin (M1 * M2)) (v : FinVec k (M1 * M2)) :
    vecFst (vecCons x v) = vecCons (finFst x) (vecFst v) := by
  funext ⟨i, hi⟩; cases i <;> rfl

theorem vecSnd_cons {k M1 M2 : Nat} (x : Fin (M1 * M2)) (v : FinVec k (M1 * M2)) :
    vecSnd (vecCons x v) = vecCons (finSnd x) (vecSnd v) := by
  funext ⟨i, hi⟩; cases i <;> rfl

/-- `xorFin` splits at the first coordinate `0`. -/
theorem xorFin_cons {n : Nat} (f : Fin (n + 1) → Bool) :
    xorFin f = xor (f ⟨0, Nat.zero_lt_succ n⟩)
                   (xorFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  have haux : ∀ (m : Nat) (g : Nat → Bool),
      xorRange g (m + 1) = xor (g 0) (xorRange (fun i => g (i + 1)) m) := by
    intro m g
    induction m with
    | zero =>
      simp only [xorRange, Bool.false_xor, Bool.xor_false]
    | succ r ih =>
      change xor (xorRange g (r + 1)) (g (r + 1)) =
             xor (g 0) (xor (xorRange (fun i => g (i + 1)) r) (g (r + 1)))
      rw [ih]
      cases g 0 <;> cases xorRange (fun i => g (i + 1)) r <;> cases g (r + 1) <;> rfl
  unfold xorFin
  rw [haux n]
  simp only [Nat.zero_lt_succ, dite_true]
  congr 1
  apply xorRange_congr
  intro i hi
  rw [dif_pos (Nat.succ_lt_succ hi), dif_pos hi]

/-- `Int` product over `Fin k`. -/
def prodFin : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * prodFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prodFin_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    prodFin f = prodFin g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, h]

theorem prodFin_mul {k : Nat} (f g : Fin k → Int) :
    prodFin (fun i => f i * g i) = prodFin f * prodFin g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
           (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    have h4 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc, ← Int.mul_assoc]
    exact h4 _ _ _ _

/-! ## Part 1: Universal `k`-Body Discrete Derivative `DK` & `k`-Party NOF Factorizability -/

/-- Universal `k`-body discrete derivative `D_k φ (a, b) = ⊕_{ε ∈ {0,1}^k} φ(c(ε))`
    over `𝔽₂`, defined recursively on `k : Nat` for ANY type `α`. -/
def DK {α : Type u} : (k : Nat) → ((Fin k → α) → Bool) → (Fin k → α) → (Fin k → α) → Bool
  | 0, φ, _, _ => φ Fin.elim0
  | k + 1, φ, a, b =>
      xor (DK k (fun v => φ (gCons (gHead a) v)) (gTail a) (gTail b))
          (DK k (fun v => φ (gCons (gHead b) v)) (gTail a) (gTail b))

theorem DK_congr {α : Type u} : ∀ (k : Nat) {φ ψ : (Fin k → α) → Bool}
    (_ : ∀ v, φ v = ψ v) (a b : Fin k → α), DK k φ a b = DK k ψ a b
  | 0, _, _, h, _, _ => h Fin.elim0
  | k + 1, _, _, h, a, b => by
    simp only [DK]
    rw [DK_congr k (fun v => h (gCons (gHead a) v)),
        DK_congr k (fun v => h (gCons (gHead b) v))]

theorem DK_false {α : Type u} : ∀ (k : Nat) (a b : Fin k → α),
    DK k (fun _ => false) a b = false
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [DK, DK_false k]; rfl

theorem DK_xor {α : Type u} : ∀ (k : Nat) (φ ψ : (Fin k → α) → Bool) (a b : Fin k → α),
    DK k (fun v => xor (φ v) (ψ v)) a b = xor (DK k φ a b) (DK k ψ a b)
  | 0, _, _, _, _ => rfl
  | k + 1, φ, ψ, a, b => by
    simp only [DK]
    rw [DK_xor k (fun v => φ (gCons (gHead a) v)) (fun v => ψ (gCons (gHead a) v)),
        DK_xor k (fun v => φ (gCons (gHead b) v)) (fun v => ψ (gCons (gHead b) v))]
    exact xor_assoc4 _ _ _ _

theorem DK_xorFin {α : Type u} (k : Nat) :
    ∀ (m : Nat) (F : Fin m → (Fin k → α) → Bool) (a b : Fin k → α),
      DK k (fun v => xorFin (fun j : Fin m => F j v)) a b =
      xorFin (fun j : Fin m => DK k (F j) a b)
  | 0, _, a, b => DK_false k a b
  | m + 1, F, a, b => by
    have hfun : (fun v => xorFin (fun j : Fin (m + 1) => F j v)) =
        (fun v => xor (F ⟨0, Nat.zero_lt_succ m⟩ v)
                      (xorFin (fun j : Fin m => F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ v))) := by
      funext v; exact xorFin_cons (fun j => F j v)
    rw [hfun, DK_xor, DK_xorFin k m (fun j => F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
    exact (xorFin_cons (fun j => DK k (F j) a b)).symm

/-- Predicate: `f : (Fin k → α) → β` does not depend on coordinate `j : Fin k`. -/
def IgnoresCoord {α : Type u} {β : Type v} {k : Nat} (j : Fin k) (f : (Fin k → α) → β) : Prop :=
  ∀ v w : Fin k → α, (∀ i : Fin k, i ≠ j → v i = w i) → f v = f w

/-- Any function ignoring ANY coordinate `j : Fin k` is annihilated by `DK k`. -/
theorem DK_eq_false_of_ignores {α : Type u} :
    ∀ {k : Nat} (j : Fin k) {f : (Fin k → α) → Bool},
      IgnoresCoord j f → ∀ a b : Fin k → α, DK k f a b = false
  | 0, j, _, _, _, _ => Fin.elim0 j
  | k + 1, ⟨0, _⟩, f, hign, a, b => by
    simp only [DK]
    have hslice : ∀ v : Fin k → α, f (gCons (gHead a) v) = f (gCons (gHead b) v) := by
      intro v
      apply hign
      intro ⟨i, hi⟩ hne
      cases i with
      | zero => exact absurd rfl hne
      | succ r => rfl
    rw [DK_congr k hslice]
    exact xor_self_cancel _
  | k + 1, ⟨j + 1, hj⟩, f, hign, a, b => by
    simp only [DK]
    have hj' : j < k := Nat.lt_of_succ_lt_succ hj
    have hignA : IgnoresCoord ⟨j, hj'⟩ (fun v => f (gCons (gHead a) v)) := by
      intro v w hvw
      apply hign
      intro ⟨i, hi⟩ hne
      cases i with
      | zero => rfl
      | succ r =>
        exact hvw ⟨r, Nat.lt_of_succ_lt_succ hi⟩ (fun heq => hne (Fin.ext (congrArg (· + 1) (congrArg Fin.val heq))))
    have hignB : IgnoresCoord ⟨j, hj'⟩ (fun v => f (gCons (gHead b) v)) := by
      intro v w hvw
      apply hign
      intro ⟨i, hi⟩ hne
      cases i with
      | zero => rfl
      | succ r =>
        exact hvw ⟨r, Nat.lt_of_succ_lt_succ hi⟩ (fun heq => hne (Fin.ext (congrArg (· + 1) (congrArg Fin.val heq))))
    rw [DK_eq_false_of_ignores ⟨j, hj'⟩ hignA, DK_eq_false_of_ignores ⟨j, hj'⟩ hignB]
    rfl

/-- `k`-party NOF factorizability of a Boolean `k`-tensor `φ : (Fin k → α) → Bool`:
    `φ(v) = ⊕_{j : Fin k} F_j(v)` where player `j`'s function `F_j` ignores coordinate `j`. -/
def IsNOFkFactorizable {α : Type u} {k : Nat} (φ : (Fin k → α) → Bool) : Prop :=
  ∃ F : (j : Fin k) → (Fin k → α) → Bool,
    (∀ j : Fin k, IgnoresCoord j (F j)) ∧
    (∀ v : Fin k → α, φ v = xorFin (fun j : Fin k => F j v))

/-- Constructive explicit Möbius-telescoping `k`-party NOF factors (ZERO `Classical.choice`!). -/
def nofkFactor {α : Type u} (z0 : α) :
    (m : Nat) → ((Fin (m + 1) → α) → Bool) → (j : Fin (m + 1)) → (Fin (m + 1) → α) → Bool
  | 0, φ, _, _ => φ (fun _ => z0)
  | _ + 1, φ, ⟨0, _⟩, v => φ (gCons z0 (gTail v))
  | m + 1, φ, ⟨j + 1, hj⟩, v =>
      nofkFactor z0 m (fun w => xor (φ (gCons (gHead v) w)) (φ (gCons z0 w)))
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (gTail v)

theorem nofkFactor_ignores {α : Type u} (z0 : α) :
    ∀ (m : Nat) (φ : (Fin (m + 1) → α) → Bool) (j : Fin (m + 1)),
      IgnoresCoord j (nofkFactor z0 m φ j)
  | 0, _, _, _, _, _ => rfl
  | m + 1, φ, ⟨0, _⟩, v, w, hvw => by
    simp only [nofkFactor]
    have ht : gTail v = gTail w := by
      funext i
      exact hvw ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h))
    rw [ht]
  | m + 1, φ, ⟨j + 1, hj⟩, v, w, hvw => by
    simp only [nofkFactor]
    have hhd : gHead v = gHead w :=
      hvw ⟨0, Nat.zero_lt_succ (m + 1)⟩ (fun h => Nat.succ_ne_zero j (congrArg Fin.val h).symm)
    rw [hhd]
    apply nofkFactor_ignores z0 m _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    intro i hne
    exact hvw ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

theorem nofkFactor_spec {α : Type u} (z0 : α) :
    ∀ (m : Nat) (φ : (Fin (m + 1) → α) → Bool),
      (∀ a b : Fin (m + 1) → α, DK (m + 1) φ a b = false) →
      ∀ v : Fin (m + 1) → α, φ v = xorFin (fun j : Fin (m + 1) => nofkFactor z0 m φ j v)
  | 0, φ, hD, v => by
    have h1 := hD v (fun _ => z0)
    simp only [DK] at h1
    have hv : gCons (gHead v) Fin.elim0 = v := by
      funext ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ r => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero r)
    have hz : gCons (gHead (fun _ : Fin 1 => z0)) Fin.elim0 = (fun _ => z0) := by
      funext ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ r => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero r)
    rw [hv, hz] at h1
    change φ v = xor false (φ (fun _ => z0))
    rw [Bool.false_xor]
    cases hφv : φ v <;> cases hφz : φ (fun _ => z0) <;> simp_all
  | m + 1, φ, hD, v => by
    rw [xorFin_cons]
    have hψD : ∀ a' b' : Fin (m + 1) → α,
        DK (m + 1) (fun w => xor (φ (gCons (gHead v) w)) (φ (gCons z0 w))) a' b' = false := by
      intro a' b'
      rw [DK_xor]
      exact hD (gCons (gHead v) a') (gCons z0 b')
    have ih := nofkFactor_spec z0 m (fun w => xor (φ (gCons (gHead v) w)) (φ (gCons z0 w))) hψD (gTail v)
    rw [gCons_head_tail] at ih
    simp only [nofkFactor]
    rw [← ih]
    cases φ v <;> cases φ (gCons z0 (gTail v)) <;> rfl

/-- **THEOREM 1 (Universal `∀ k ≥ 1` `k`-Party NOF Factorizability Equivalence)**:
    For ANY `m : Nat` (`k = m + 1 ≥ 1`), ANY inhabited domain `(α, z0)`, and ANY Boolean
    `k`-tensor `φ : (Fin (m + 1) → α) → Bool`:
      `IsNOFkFactorizable φ ↔ ∀ a b, DK (m + 1) φ a b = false`. -/
theorem nofk_factorizable_iff_DK_zero {α : Type u} (z0 : α) (m : Nat)
    (φ : (Fin (m + 1) → α) → Bool) :
    IsNOFkFactorizable φ ↔ (∀ a b : Fin (m + 1) → α, DK (m + 1) φ a b = false) := by
  constructor
  · rintro ⟨F, hign, hfac⟩ a b
    have hfun : φ = (fun v => xorFin (fun j : Fin (m + 1) => F j v)) := funext hfac
    rw [hfun, DK_xorFin]
    have hall : (fun j : Fin (m + 1) => DK (m + 1) (F j) a b) = (fun _ => false) := by
      funext j; exact DK_eq_false_of_ignores j (hign j) a b
    rw [hall]; exact xorFin_false
  · intro hD
    exact ⟨nofkFactor z0 m φ, nofkFactor_ignores z0 m φ, nofkFactor_spec z0 m φ hD⟩

/-- **THEOREM 2 (Universal `∀ k ≥ 3` Collapse of Any Function Depending on `≤ 2` Coordinates)**:
    For ANY `k ≥ 3` and ANY function `f : (Fin k → α) → Bool` depending only on two
    coordinates `p, q : Fin k`, there exists a third coordinate `r` ignored by `f`, hence
    `DK k f ≡ false`. Consequently ANY XOR of 2-coordinate functions collapses to
    `k`-party NOF rank 1 (`IsNOFkFactorizable`) for EVERY `k ≥ 3`! -/
theorem exists_third_coord {k : Nat} (hk : 3 ≤ k) (p q : Fin k) :
    ∃ r : Fin k, r ≠ p ∧ r ≠ q := by
  have h0 : 0 < k := Nat.lt_of_lt_of_le (by omega) hk
  have h1 : 1 < k := Nat.lt_of_lt_of_le (by omega) hk
  have h2 : 2 < k := Nat.lt_of_lt_of_le (by omega) hk
  cases (inferInstance : Decidable (p.val = 0)) with
  | isTrue hp0 =>
    cases (inferInstance : Decidable (q.val = 1)) with
    | isTrue hq1 =>
      exact ⟨⟨2, h2⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                       fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    | isFalse hq1 =>
      exact ⟨⟨1, h1⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                       fun h => hq1 (congrArg Fin.val h).symm⟩
  | isFalse hp0 =>
    cases (inferInstance : Decidable (q.val = 0)) with
    | isTrue hq0 =>
      cases (inferInstance : Decidable (p.val = 1)) with
      | isTrue hp1 =>
        exact ⟨⟨2, h2⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                         fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      | isFalse hp1 =>
        exact ⟨⟨1, h1⟩, fun h => hp1 (congrArg Fin.val h).symm,
                         fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    | isFalse hq0 =>
      exact ⟨⟨0, h0⟩, fun h => hp0 (congrArg Fin.val h).symm,
                       fun h => hq0 (congrArg Fin.val h).symm⟩

theorem DK_eq_false_of_two_coords {α : Type u} {k : Nat} (hk : 3 ≤ k)
    (p q : Fin k) (f : (Fin k → α) → Bool)
    (hdep : ∀ v w : Fin k → α, v p = w p → v q = w q → f v = f w)
    (a b : Fin k → α) : DK k f a b = false := by
  obtain ⟨r, hrp, hrq⟩ := exists_third_coord hk p q
  exact DK_eq_false_of_ignores r (fun v w hvw => hdep v w (hvw p hrp.symm) (hvw q hrq.symm)) a b

theorem DK_eq_false_of_one_coord {α : Type u} {k : Nat} (hk : 2 ≤ k)
    (p : Fin k) (f : (Fin k → α) → Bool)
    (hdep : ∀ v w : Fin k → α, v p = w p → f v = f w)
    (a b : Fin k → α) : DK k f a b = false := by
  have h0 : 0 < k := Nat.lt_of_lt_of_le (by omega) hk
  have h1 : 1 < k := Nat.lt_of_lt_of_le (by omega) hk
  cases (inferInstance : Decidable (p.val = 0)) with
  | isTrue hp0 =>
    exact DK_eq_false_of_ignores ⟨1, h1⟩
      (fun v w hvw => hdep v w (hvw p (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))) a b
  | isFalse hp0 =>
    exact DK_eq_false_of_ignores ⟨0, h0⟩
      (fun v w hvw => hdep v w (hvw p (fun h => hp0 (congrArg Fin.val h)))) a b

/-! ## Part 2: Universal Constructive Pure-`Int` Gowers-`U^k` Norm & `k`-Party BNS Inequality -/

/-- Exact summation of `f : FinVec k M → Int` over all `M^k` vectors in `(Fin M)^k`. -/
def sumFinVec : (k M : Nat) → (FinVec k M → Int) → Int
  | 0, _, f => f Fin.elim0
  | k + 1, M, f => sumFin (fun x : Fin M => sumFinVec k M (fun v => f (vecCons x v)))

theorem sumFinVec_congr : ∀ (k M : Nat) {f g : FinVec k M → Int},
    (∀ v, f v = g v) → sumFinVec k M f = sumFinVec k M g
  | 0, _, _, _, h => h Fin.elim0
  | k + 1, M, _, _, h =>
    sumFin_congr (fun x => sumFinVec_congr k M (fun v => h (vecCons x v)))

theorem sumFinVec_const : ∀ (k M : Nat) (c : Int),
    sumFinVec k M (fun _ => c) = intPow (M : Int) k * c
  | 0, _, c => by simp [sumFinVec, intPow]
  | k + 1, M, c => by
    simp only [sumFinVec]
    have h1 : sumFin (fun _ : Fin M => sumFinVec k M (fun _ => c)) =
        sumFin (fun _ : Fin M => intPow (M : Int) k * c) :=
      sumFin_congr (fun _ => sumFinVec_const k M c)
    rw [h1, sumFin_const]
    change (M : Int) * (intPow (M : Int) k * c) = (intPow (M : Int) k * (M : Int)) * c
    rw [Int.mul_comm (intPow (M : Int) k) (M : Int), Int.mul_assoc]

theorem sumFinVec_add : ∀ (k M : Nat) (f g : FinVec k M → Int),
    sumFinVec k M (fun v => f v + g v) = sumFinVec k M f + sumFinVec k M g
  | 0, _, _, _ => rfl
  | k + 1, M, f, g => by
    simp only [sumFinVec]
    rw [sumFin_congr (fun x => sumFinVec_add k M (fun v => f (vecCons x v)) (fun v => g (vecCons x v))),
        sumFin_add]

theorem sumFinVec_mul_left : ∀ (k M : Nat) (c : Int) (f : FinVec k M → Int),
    sumFinVec k M (fun v => c * f v) = c * sumFinVec k M f
  | 0, _, _, _ => rfl
  | k + 1, M, c, f => by
    simp only [sumFinVec]
    rw [sumFin_congr (fun x => sumFinVec_mul_left k M c (fun v => f (vecCons x v))),
        sumFin_mul_left]

theorem sumFinVec_mul_right : ∀ (k M : Nat) (f : FinVec k M → Int) (c : Int),
    sumFinVec k M (fun v => f v * c) = sumFinVec k M f * c
  | 0, _, _, _ => rfl
  | k + 1, M, f, c => by
    simp only [sumFinVec]
    rw [sumFin_congr (fun x => sumFinVec_mul_right k M (fun v => f (vecCons x v)) c),
        sumFin_mul_right]

theorem sumFinVec_swap_fin : ∀ (k M N : Nat) (f : Fin N → FinVec k M → Int),
    sumFin (fun i : Fin N => sumFinVec k M (fun v => f i v)) =
    sumFinVec k M (fun v => sumFin (fun i : Fin N => f i v))
  | 0, _, _, _ => rfl
  | k + 1, M, N, f => by
    simp only [sumFinVec]
    rw [sumFin_swap]
    exact sumFin_congr (fun x => sumFinVec_swap_fin k M N (fun i v => f i (vecCons x v)))

theorem sumFinVec_nonneg : ∀ (k M : Nat) {f : FinVec k M → Int},
    (∀ v, 0 ≤ f v) → 0 ≤ sumFinVec k M f
  | 0, _, _, h => h Fin.elim0
  | k + 1, M, _, h => sumFin_nonneg (fun x => sumFinVec_nonneg k M (fun v => h (vecCons x v)))

theorem sumFinVec_le_sumFinVec : ∀ (k M : Nat) {f g : FinVec k M → Int},
    (∀ v, f v ≤ g v) → sumFinVec k M f ≤ sumFinVec k M g
  | 0, _, _, _, h => h Fin.elim0
  | k + 1, M, _, _, h =>
    sumFin_le_sumFin (fun x => sumFinVec_le_sumFinVec k M (fun v => h (vecCons x v)))

/-- Multiplicative slice product `Δ_{a,b} Φ(v) = Φ(a :: v) * Φ(b :: v)` for Gowers-`U^k`. -/
def sliceProd {k M : Nat} (Φ : FinVec (k + 1) M → Int) (a b : Fin M) (v : FinVec k M) : Int :=
  Φ (vecCons a v) * Φ (vecCons b v)

/-- Exact integer Gowers-`U^k` hypercube sum (`‖Φ‖_{U^k}^{2^k}` normalized without division!),
    defined recursively for ALL `k : Nat`:
    - `cubeNormSumK 0 M Φ = Φ Fin.elim0`
    - `cubeNormSumK (k+1) M Φ = ∑_{a, b : Fin M} cubeNormSumK k M (sliceProd Φ a b)`. -/
def cubeNormSumK : (k M : Nat) → (FinVec k M → Int) → Int
  | 0, _, Φ => Φ Fin.elim0
  | k + 1, M, Φ =>
      sumFin (fun a : Fin M => sumFin (fun b : Fin M => cubeNormSumK k M (sliceProd Φ a b)))

theorem cubeNormSumK_congr : ∀ (k M : Nat) {Φ Ψ : FinVec k M → Int},
    (∀ v, Φ v = Ψ v) → cubeNormSumK k M Φ = cubeNormSumK k M Ψ
  | 0, _, _, _, h => h Fin.elim0
  | k + 1, M, _, _, h =>
    sumFin_congr (fun a => sumFin_congr (fun b =>
      cubeNormSumK_congr k M (fun v => by simp only [sliceProd, h])))

theorem cubeNormSumK_one (M : Nat) (Φ : FinVec 1 M → Int) :
    cubeNormSumK 1 M Φ = sumFin (fun x : Fin M => Φ (vecCons x Fin.elim0)) *
                         sumFin (fun x : Fin M => Φ (vecCons x Fin.elim0)) := by
  simp only [cubeNormSumK, sliceProd]
  exact (sumFin_sq_expand (fun x : Fin M => Φ (vecCons x Fin.elim0))).symm

theorem cubeNormSumK_nonneg : ∀ (m M : Nat) (Φ : FinVec (m + 1) M → Int),
    0 ≤ cubeNormSumK (m + 1) M Φ
  | 0, M, Φ => by
    rw [cubeNormSumK_one]
    exact sq_nonneg _
  | m + 1, M, Φ =>
    sumFin_nonneg (fun a => sumFin_nonneg (fun b => cubeNormSumK_nonneg m M (sliceProd Φ a b)))

/-- Exact identity connecting `cubeNormSumK` of a sign tensor `(-1)^{φ(v)}` to the
    `2k`-fold sum of `(-1)^{DK k φ a b}` over all `a, b ∈ (Fin M)^k`! -/
theorem cubeNormSumK_bool_eq_DK :
    ∀ (k M : Nat) (φ : FinVec k M → Bool),
      cubeNormSumK k M (fun v => sgnBool (φ v)) =
      sumFinVec k M (fun a => sumFinVec k M (fun b => sgnBool (DK k φ a b)))
  | 0, _, φ => rfl
  | k + 1, M, φ => by
    simp only [cubeNormSumK, sumFinVec]
    apply sumFin_congr; intro a0
    rw [← sumFinVec_swap_fin k M M (fun b0 a' => sumFinVec k M (fun b' => sgnBool (DK (k + 1) φ (vecCons a0 a') (vecCons b0 b'))))]
    apply sumFin_congr; intro b0
    have hslice : sliceProd (fun v => sgnBool (φ v)) a0 b0 =
        (fun v => sgnBool (xor (φ (vecCons a0 v)) (φ (vecCons b0 v)))) := by
      funext v; simp only [sliceProd, sgnBool_xor]
    rw [hslice, cubeNormSumK_bool_eq_DK k M]
    apply sumFinVec_congr; intro a'
    apply sumFinVec_congr; intro b'
    simp only [DK, gHead, gTail, vecCons]
    rw [DK_xor]
    congr 1

/-- Point-difference upper bound on `sumFinVec`: if `f v ≤ 1` everywhere and `f v0 = -1` at
    one point `v0`, then `sumFinVec k M f + 2 ≤ M^k`! -/
private theorem sumFinVec_le_of_neg_one_witness :
    ∀ (k M : Nat) (f : FinVec k M → Int) (_ : ∀ v, f v ≤ 1) (v0 : FinVec k M) (_ : f v0 = -1),
      sumFinVec k M f + 2 ≤ intPow (M : Int) k
  | 0, _, f, _, v0, hv0 => by
    have h0 : v0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [h0] at hv0
    simp only [sumFinVec, intPow, hv0]; omega
  | k + 1, M, f, hle, v0, hv0 => by
    simp only [sumFinVec]
    let x0 := vecHead v0
    let t0 := vecTail v0
    have hvt : vecCons x0 t0 = v0 := vecCons_head_tail v0
    have hslice0 : sumFinVec k M (fun v => f (vecCons x0 v)) + 2 ≤ intPow (M : Int) k :=
      sumFinVec_le_of_neg_one_witness k M (fun v => f (vecCons x0 v))
        (fun v => hle _) t0 (by dsimp only; rw [hvt]; exact hv0)
    have hsliceAll : ∀ x : Fin M, sumFinVec k M (fun v => f (vecCons x v)) ≤ intPow (M : Int) k := by
      intro x
      have h1 := sumFinVec_le_sumFinVec k M (f := fun v => f (vecCons x v)) (g := fun _ => 1) (fun v => hle _)
      rw [sumFinVec_const, Int.mul_one] at h1
      exact h1
    have hstep : ∀ (n : Nat) (g : Fin n → Int) (B : Int),
        (∀ i, g i ≤ B) → ∀ p : Fin n, g p + 2 ≤ B → sumFin g + 2 ≤ (n : Int) * B := by
      intro n
      induction n with
      | zero => intro _ _ _ p _; exact Fin.elim0 p
      | succ r ih =>
        intro g B hall p hp
        simp only [sumFin]
        cases (inferInstance : Decidable (p.val = r)) with
        | isTrue hpr =>
          have hpeq : p = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hpr
          rw [hpeq] at hp
          have hrest : sumFin (fun i : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ (r : Int) * B := by
            have := sumFin_le_sumFin (f := fun i : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g := fun _ => B) (fun i => hall _)
            rw [sumFin_const] at this; exact this
          have hcast : ((r + 1 : Nat) : Int) * B = (r : Int) * B + B := by
            change ((r : Int) + 1) * B = _; rw [Int.add_mul, Int.one_mul]
          rw [hcast]; omega
        | isFalse hpr =>
          have hplt : p.val < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hpr
          have hrec := ih (fun i : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) B
            (fun i => hall _) ⟨p.val, hplt⟩ hp
          have hlast := hall ⟨r, Nat.lt_succ_self r⟩
          have hcast : ((r + 1 : Nat) : Int) * B = (r : Int) * B + B := by
            change ((r : Int) + 1) * B = _; rw [Int.add_mul, Int.one_mul]
          rw [hcast]; omega
    have hfin := hstep M (fun x => sumFinVec k M (fun v => f (vecCons x v))) (intPow (M : Int) k)
      hsliceAll x0 hslice0
    have hmul : (M : Int) * intPow (M : Int) k = intPow (M : Int) (k + 1) := by
      change (M : Int) * intPow (M : Int) k = intPow (M : Int) k * (M : Int)
      exact Int.mul_comm _ _
    rw [hmul] at hfin
    exact hfin

/-- **THEOREM 3 (Universal `∀ k` Strict Gowers-`U^k` Decay from a Single `D_k = true` Witness)**:
    For ANY `k M : Nat` and ANY Boolean `k`-tensor `φ : FinVec k M → Bool`, if there exist
    `a0, b0 : FinVec k M` with `DK k φ a0 b0 = true`, then
      `cubeNormSumK k M (sgnBool ∘ φ) + 2 ≤ (M^k)^2`. -/
theorem DK_nonzero_implies_cubeNormSumK_lt {k M : Nat} (φ : FinVec k M → Bool)
    {a0 b0 : FinVec k M} (hw : DK k φ a0 b0 = true) :
    cubeNormSumK k M (fun v => sgnBool (φ v)) + 2 ≤ intPow (intPow (M : Int) k) 2 := by
  rw [cubeNormSumK_bool_eq_DK]
  have hsgn_le : ∀ b : Bool, sgnBool b ≤ 1 := by intro b; cases b <;> decide
  have hall : ∀ a : FinVec k M,
      sumFinVec k M (fun b => sgnBool (DK k φ a b)) ≤ intPow (M : Int) k := by
    intro a
    have h1 := sumFinVec_le_sumFinVec k M (f := fun b => sgnBool (DK k φ a b)) (g := fun _ => 1)
      (fun b => hsgn_le _)
    rw [sumFinVec_const, Int.mul_one] at h1
    exact h1
  have ha0 : sumFinVec k M (fun b => sgnBool (DK k φ a0 b)) + 2 ≤ intPow (M : Int) k :=
    sumFinVec_le_of_neg_one_witness k M (fun b => sgnBool (DK k φ a0 b))
      (fun b => hsgn_le _) b0 (by dsimp only; rw [hw]; rfl)
  -- Generalize sumFinVec upper bound with arbitrary per-entry cap `B`
  have houter : ∀ (j : Nat) (g : FinVec j M → Int) (B : Int),
      (∀ v, g v ≤ B) → ∀ v0 : FinVec j M, g v0 + 2 ≤ B →
      sumFinVec j M g + 2 ≤ intPow (M : Int) j * B := by
    intro j
    induction j with
    | zero =>
      intro g B _ v0 hv0
      have h0 : v0 = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [h0] at hv0
      simp only [sumFinVec, intPow, Int.one_mul]; exact hv0
    | succ r ih =>
      intro g B hB v0 hv0
      simp only [sumFinVec]
      let x0 := vecHead v0
      let t0 := vecTail v0
      have hvt : vecCons x0 t0 = v0 := vecCons_head_tail v0
      have hrec0 : sumFinVec r M (fun v => g (vecCons x0 v)) + 2 ≤ intPow (M : Int) r * B :=
        ih (fun v => g (vecCons x0 v)) B (fun v => hB _) t0 (by dsimp only; rw [hvt]; exact hv0)
      have hrecAll : ∀ x : Fin M, sumFinVec r M (fun v => g (vecCons x v)) ≤ intPow (M : Int) r * B := by
        intro x
        have h1 := sumFinVec_le_sumFinVec r M (f := fun v => g (vecCons x v)) (g := fun _ => B) (fun v => hB _)
        rw [sumFinVec_const] at h1; exact h1
      have hstep : ∀ (n : Nat) (u : Fin n → Int) (C : Int),
          (∀ i, u i ≤ C) → ∀ p : Fin n, u p + 2 ≤ C → sumFin u + 2 ≤ (n : Int) * C := by
        intro n
        induction n with
        | zero => intro _ _ _ p _; exact Fin.elim0 p
        | succ q ihq =>
          intro u C hC p hp
          simp only [sumFin]
          cases (inferInstance : Decidable (p.val = q)) with
          | isTrue hpq =>
            have hpeq : p = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext hpq
            rw [hpeq] at hp
            have hrest : sumFin (fun i : Fin q => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ (q : Int) * C := by
              have := sumFin_le_sumFin (f := fun i : Fin q => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g := fun _ => C) (fun i => hC _)
              rw [sumFin_const] at this; exact this
            have hcast : ((q + 1 : Nat) : Int) * C = (q : Int) * C + C := by
              change ((q : Int) + 1) * C = _; rw [Int.add_mul, Int.one_mul]
            rw [hcast]; omega
          | isFalse hpq =>
            have hplt : p.val < q := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hpq
            have hrec := ihq (fun i : Fin q => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) C
              (fun i => hC _) ⟨p.val, hplt⟩ hp
            have hlast := hC ⟨q, Nat.lt_succ_self q⟩
            have hcast : ((q + 1 : Nat) : Int) * C = (q : Int) * C + C := by
              change ((q : Int) + 1) * C = _; rw [Int.add_mul, Int.one_mul]
            rw [hcast]; omega
      have hfin := hstep M (fun x => sumFinVec r M (fun v => g (vecCons x v)))
        (intPow (M : Int) r * B) hrecAll x0 hrec0
      have hassoc : (M : Int) * (intPow (M : Int) r * B) = intPow (M : Int) (r + 1) * B := by
        change (M : Int) * (intPow (M : Int) r * B) = (intPow (M : Int) r * (M : Int)) * B
        rw [Int.mul_comm (intPow (M : Int) r) (M : Int), Int.mul_assoc]
      rw [hassoc] at hfin
      exact hfin
  have hfinal := houter k (fun a => sumFinVec k M (fun b => sgnBool (DK k φ a b)))
    (intPow (M : Int) k) hall a0 ha0
  have hsq : intPow (M : Int) k * intPow (M : Int) k = intPow (intPow (M : Int) k) 2 := by
    simp [intPow]
  rw [hsq] at hfinal
  exact hfinal

/-- Auxiliary power identities for `intPow` and `2^d`. -/
private theorem two_pow_pos : ∀ d : Nat, 1 ≤ 2 ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by rw [Nat.pow_succ]; have := two_pow_pos d; omega

theorem intPow_mul_exp (x : Int) (a : Nat) : ∀ b : Nat, intPow (intPow x a) b = intPow x (a * b)
  | 0 => by simp [intPow]
  | b + 1 => by
    change intPow (intPow x a) b * intPow x a = intPow x (a * (b + 1))
    rw [intPow_mul_exp x a b, ← intPow_add, Nat.mul_succ]

theorem intPow_two_pow_nonneg (x : Int) : ∀ d : Nat, d ≥ 1 → 0 ≤ intPow x (2 ^ d)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    change 0 ≤ (1 * x) * x
    rw [Int.one_mul]; exact sq_nonneg x
  | d + 2, _ => by
    have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by
      rw [Nat.pow_succ]; omega
    rw [hpow, intPow_add]
    exact sq_nonneg _

theorem intPow_sq (x : Int) : intPow x 2 = x * x := by
  simp [intPow]

/-- Cauchy–Schwarz over `FinVec k M`: `(∑_v a v * b v)² ≤ (∑_v (a v)²) * (∑_v (b v)²)`. -/
theorem cauchy_schwarz_finVec :
    ∀ (k M : Nat) (a b : FinVec k M → Int),
      sumFinVec k M (fun v => a v * b v) * sumFinVec k M (fun v => a v * b v) ≤
      sumFinVec k M (fun v => a v * a v) * sumFinVec k M (fun v => b v * b v)
  | 0, _, a, b => by
    simp only [sumFinVec]
    have h : (a Fin.elim0 * b Fin.elim0) * (a Fin.elim0 * b Fin.elim0) =
             (a Fin.elim0 * a Fin.elim0) * (b Fin.elim0 * b Fin.elim0) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (b Fin.elim0) (a Fin.elim0), Int.mul_comm (b Fin.elim0) (a Fin.elim0),
          Int.mul_assoc, ← Int.mul_assoc]
    rw [h]; exact Int.le_refl _
  | k + 1, M, a, b => by
    -- Direct Lagrange identity over `FinVec (k + 1) M`!
    -- Even cleaner: apply `cauchy_schwarz_fin` on the outer `Fin M` and IH on the inner `FinVec k M`!
    have h0 : 0 ≤ sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w =>
        (a v * b w - a w * b v) * (a v * b w - a w * b v))) :=
      sumFinVec_nonneg (k + 1) M (fun _ => sumFinVec_nonneg (k + 1) M (fun _ => sq_nonneg _))
    have hpt : ∀ v w : FinVec (k + 1) M,
        (a v * b w - a w * b v) * (a v * b w - a w * b v) =
        ((a v * a v) * (b w * b w) + (a w * a w) * (b v * b v)) +
        (-(2 * ((a v * b v) * (a w * b w)))) := by
      intro v w
      have h1 : (a v * b w - a w * b v) * (a v * b w - a w * b v) =
          (a v * b w) * (a v * b w) - (a v * b w) * (a w * b v) -
          (a w * b v) * (a v * b w) + (a w * b v) * (a w * b v) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h2 : (a v * b w) * (a v * b w) = (a v * a v) * (b w * b w) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (b w) (a v), Int.mul_comm (b w) (a v), Int.mul_assoc, ← Int.mul_assoc]
      have h3 : (a w * b v) * (a w * b v) = (a w * a w) * (b v * b v) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (b v) (a w), Int.mul_comm (b v) (a w), Int.mul_assoc, ← Int.mul_assoc]
      have h4 : (a v * b w) * (a w * b v) = (a v * b v) * (a w * b w) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (b w) (a w), Int.mul_comm (b w) (a w), Int.mul_assoc,
            Int.mul_comm (b w) (b v), ← Int.mul_assoc (a w), Int.mul_comm (a w) (b v),
            Int.mul_assoc (b v), ← Int.mul_assoc]
      have h5 : (a w * b v) * (a v * b w) = (a v * b v) * (a w * b w) := by
        rw [Int.mul_comm (a w * b v) (a v * b w)]; exact h4
      rw [h1, h2, h3, h4, h5]; omega
    have hsum1 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => (a v * a v) * (b w * b w))) =
        sumFinVec (k + 1) M (fun v => a v * a v) * sumFinVec (k + 1) M (fun w => b w * b w) := by
      have h1 : ∀ v, sumFinVec (k + 1) M (fun w => (a v * a v) * (b w * b w)) =
          (a v * a v) * sumFinVec (k + 1) M (fun w => b w * b w) :=
        fun v => sumFinVec_mul_left (k + 1) M _ _
      rw [sumFinVec_congr (k + 1) M h1, sumFinVec_mul_right]
    have hsum2 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => (a w * a w) * (b v * b v))) =
        sumFinVec (k + 1) M (fun v => a v * a v) * sumFinVec (k + 1) M (fun w => b w * b w) := by
      have h1 : ∀ v, sumFinVec (k + 1) M (fun w => (a w * a w) * (b v * b v)) =
          sumFinVec (k + 1) M (fun w => a w * a w) * (b v * b v) :=
        fun v => sumFinVec_mul_right (k + 1) M _ _
      rw [sumFinVec_congr (k + 1) M h1, sumFinVec_mul_left]
    have hsum3 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => -(2 * ((a v * b v) * (a w * b w))))) =
        -(2 * (sumFinVec (k + 1) M (fun v => a v * b v) * sumFinVec (k + 1) M (fun w => a w * b w))) := by
      have hneg : ∀ v w, -(2 * ((a v * b v) * (a w * b w))) = (-2) * ((a v * b v) * (a w * b w)) := by
        intro v w; omega
      have h1 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => -(2 * ((a v * b v) * (a w * b w))))) =
          (-2) * sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => (a v * b v) * (a w * b w))) := by
        rw [← sumFinVec_mul_left]
        apply sumFinVec_congr; intro v
        rw [← sumFinVec_mul_left]
        apply sumFinVec_congr; intro w
        exact hneg v w
      have h2 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => (a v * b v) * (a w * b w))) =
          sumFinVec (k + 1) M (fun v => a v * b v) * sumFinVec (k + 1) M (fun w => a w * b w) := by
        have hp : ∀ v, sumFinVec (k + 1) M (fun w => (a v * b v) * (a w * b w)) =
            (a v * b v) * sumFinVec (k + 1) M (fun w => a w * b w) :=
          fun v => sumFinVec_mul_left (k + 1) M _ _
        rw [sumFinVec_congr (k + 1) M hp, sumFinVec_mul_right]
      rw [h1, h2]; omega
    have hexp : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w =>
        (a v * b w - a w * b v) * (a v * b w - a w * b v))) =
        2 * (sumFinVec (k + 1) M (fun v => a v * a v) * sumFinVec (k + 1) M (fun w => b w * b w) -
             sumFinVec (k + 1) M (fun v => a v * b v) * sumFinVec (k + 1) M (fun w => a w * b w)) := by
      have h1 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w =>
          (a v * b w - a w * b v) * (a v * b w - a w * b v))) =
          sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w =>
            ((a v * a v) * (b w * b w) + (a w * a w) * (b v * b v)) +
            (-(2 * ((a v * b v) * (a w * b w)))))) :=
        sumFinVec_congr (k + 1) M (fun v => sumFinVec_congr (k + 1) M (fun w => hpt v w))
      rw [h1]
      have h2 : sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w =>
          ((a v * a v) * (b w * b w) + (a w * a w) * (b v * b v)) +
          (-(2 * ((a v * b v) * (a w * b w)))))) =
          (sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => (a v * a v) * (b w * b w))) +
           sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => (a w * a w) * (b v * b v)))) +
          sumFinVec (k + 1) M (fun v => sumFinVec (k + 1) M (fun w => -(2 * ((a v * b v) * (a w * b w))))) := by
        rw [← sumFinVec_add, ← sumFinVec_add]
        apply sumFinVec_congr; intro v
        rw [← sumFinVec_add, ← sumFinVec_add]
      rw [h2, hsum1, hsum2, hsum3]; omega
    rw [hexp] at h0; omega

/-- Iterated Cauchy–Schwarz (`2^d`-th power mean inequality) on `Fin N`:
    `(∑_i f i)^{2^d} ≤ N^{2^d - 1} * ∑_i (f i)^{2^d}` for ALL `d : Nat`! -/
theorem pow2_sumFin_le (N : Nat) :
    ∀ (d : Nat) (f : Fin N → Int),
      intPow (sumFin f) (2 ^ d) ≤ intPow (N : Int) (2 ^ d - 1) * sumFin (fun i => intPow (f i) (2 ^ d))
  | 0, f => by
    simp only [Nat.pow_zero, Nat.sub_self, intPow, Int.one_mul]
    exact Int.le_refl _
  | d + 1, f => by
    have hcs : sumFin f * sumFin f ≤ (N : Int) * sumFin (fun i => f i * f i) := by
      have h := cauchy_schwarz_fin (fun _ : Fin N => (1 : Int)) f
      have h1 : sumFin (fun _ : Fin N => (1 : Int) * (1 : Int)) = (N : Int) := by
        simpa using sumFin_const (n := N) (1 : Int)
      have h2 : sumFin (fun i : Fin N => (1 : Int) * f i) = sumFin f :=
        sumFin_congr (fun _ => Int.one_mul _)
      rw [h1, h2] at h; exact h
    have hpow := intPow_le_intPow (sq_nonneg _) hcs (2 ^ d)
    have hL : intPow (sumFin f * sumFin f) (2 ^ d) = intPow (sumFin f) (2 ^ (d + 1)) := by
      rw [← intPow_sq, intPow_mul_exp, Nat.pow_succ, Nat.mul_comm]
    rw [hL, intPow_mul] at hpow
    have ih := pow2_sumFin_le N d (fun i => f i * f i)
    have hR : sumFin (fun i => intPow (f i * f i) (2 ^ d)) =
        sumFin (fun i => intPow (f i) (2 ^ (d + 1))) :=
      sumFin_congr (fun i => by rw [← intPow_sq, intPow_mul_exp, Nat.pow_succ, Nat.mul_comm])
    rw [hR] at ih
    have hNnn : 0 ≤ intPow (N : Int) (2 ^ d) := intPow_nonneg (Int.ofNat_nonneg N) _
    have hcomb := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left ih hNnn)
    rw [← Int.mul_assoc, ← intPow_add] at hcomb
    have hexp : 2 ^ d + (2 ^ d - 1) = 2 ^ (d + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ d := two_pow_pos d
      rw [Nat.pow_succ]; omega
    rw [hexp] at hcomb
    exact hcomb

/-- Iterated Cauchy–Schwarz (`2^d`-th power mean inequality) on `Fin M × Fin M`. -/
theorem pow2_sumFin2_le (M : Nat) (d : Nat) (f : Fin M → Fin M → Int) :
    intPow (sumFin (fun a : Fin M => sumFin (fun b : Fin M => f a b))) (2 ^ d) ≤
    intPow ((M : Int) * (M : Int)) (2 ^ d - 1) *
    sumFin (fun a : Fin M => sumFin (fun b : Fin M => intPow (f a b) (2 ^ d))) := by
  have h1 := pow2_sumFin_le (M * M) d (fun k : Fin (M * M) => f (finFst k) (finSnd k))
  rw [← sumFin2_eq_sumFinProd f, ← sumFin2_eq_sumFinProd (fun a b => intPow (f a b) (2 ^ d))] at h1
  have hcast : ((M * M : Nat) : Int) = (M : Int) * (M : Int) := Int.natCast_mul M M
  rw [hcast] at h1
  exact h1

/-- Correlation sum `S(k, Φ, F) = ∑_{v ∈ (Fin M)^k} Φ(v) * ∏_{j : Fin k} F_j(v)`. -/
def nofkCorr (k M : Nat) (Φ : FinVec k M → Int) (F : (j : Fin k) → FinVec k M → Int) : Int :=
  sumFinVec k M (fun v => Φ v * prodFin (fun j : Fin k => F j v))

/-- **THEOREM 4 (Universal `∀ k ≥ 1` Constructive BNS–Cauchy–Schwarz–Gowers-`U^k` Inequality)**:
    For EVERY `m : Nat` (`k = m + 1 ≥ 1`), EVERY `M : Nat`, EVERY `Φ : FinVec (m + 1) M → Int`,
    and EVERY `(m + 1)`-party NOF cylinder `F` (where `F j v ^ 2 ≤ 1` and `F j` ignores coord `j`):
      `(nofkCorr (m + 1) M Φ F)^(2^(m + 1)) ≤ (M^(m + 1))^(2^(m + 1) - 2) * cubeNormSumK (m + 1) M Φ`! -/
theorem nofk_cylinder_cauchy_schwarz_gowers :
    ∀ (m M : Nat) (Φ : FinVec (m + 1) M → Int) (F : (j : Fin (m + 1)) → FinVec (m + 1) M → Int),
      (∀ j v, F j v * F j v ≤ 1) →
      (∀ j, IgnoresCoord j (F j)) →
      intPow (nofkCorr (m + 1) M Φ F) (2 ^ (m + 1)) ≤
      intPow (intPow (M : Int) (m + 1)) (2 ^ (m + 1) - 2) * cubeNormSumK (m + 1) M Φ
  | 0, M, Φ, F, hbd, hign => by
    -- Base case `k = 1`: `F 0` is constant `c` with `c^2 ≤ 1`.
    cases M with
    | zero =>
      simp only [nofkCorr, sumFinVec, sumFin, cubeNormSumK, intPow, Int.zero_mul, Int.mul_zero]
      exact Int.le_refl 0
    | succ M' =>
      let z0 : Fin (M' + 1) := ⟨0, Nat.zero_lt_succ M'⟩
      let c : Int := F ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => z0)
      have hc : ∀ v : FinVec 1 (M' + 1), F ⟨0, Nat.zero_lt_succ 0⟩ v = c := by
        intro v
        apply hign ⟨0, Nat.zero_lt_succ 0⟩
        intro ⟨i, hi⟩ hne
        cases i with
        | zero => exact absurd rfl hne
        | succ r => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero r)
      have hcorr : nofkCorr 1 (M' + 1) Φ F = c * sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0)) := by
        unfold nofkCorr
        simp only [sumFinVec, prodFin, Int.mul_one]
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro x
        rw [hc, Int.mul_comm]
      rw [hcorr, cubeNormSumK_one]
      have h21 : 2 ^ 1 = 2 := rfl
      have hsub : 2 ^ 1 - 2 = 0 := rfl
      rw [h21, hsub, intPow, Int.one_mul, intPow_sq]
      have hmul : (c * sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0))) *
                  (c * sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0))) =
                  (c * c) * (sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0)) *
                             sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0))) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (sumFin _) c, Int.mul_comm (sumFin _) c, Int.mul_assoc, ← Int.mul_assoc]
      rw [hmul]
      have hc2 : c * c ≤ 1 := hbd ⟨0, Nat.zero_lt_succ 0⟩ (fun _ => z0)
      have hS2 : 0 ≤ sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0)) *
                     sumFin (fun x : Fin (M' + 1) => Φ (vecCons x Fin.elim0)) := sq_nonneg _
      have := Int.mul_le_mul_of_nonneg_right hc2 hS2
      simpa [Int.one_mul] using this
  | m + 1, M, Φ, F, hbd, hign => by
    cases M with
    | zero =>
      simp only [nofkCorr, sumFinVec, sumFin, cubeNormSumK]
      have hL : intPow 0 (2 ^ (m + 2)) = 0 := by
        have hpos : 2 ^ (m + 2) = (2 ^ (m + 2) - 1) + 1 := by
          have : 1 ≤ 2 ^ (m + 2) := two_pow_pos (m + 2)
          omega
        rw [hpos]; simp [intPow]
      rw [hL, Int.mul_zero]; exact Int.le_refl 0
    | succ M' =>
      let N := M' + 1
      let z0 : Fin N := ⟨0, Nat.zero_lt_succ M'⟩
      let G : FinVec (m + 1) N → Int := fun w => F ⟨0, Nat.zero_lt_succ (m + 1)⟩ (vecCons z0 w)
      have hF0 : ∀ (x : Fin N) (w : FinVec (m + 1) N),
          F ⟨0, Nat.zero_lt_succ (m + 1)⟩ (vecCons x w) = G w := by
        intro x w
        apply hign ⟨0, Nat.zero_lt_succ (m + 1)⟩
        intro ⟨i, hi⟩ hne
        cases i with
        | zero => exact absurd rfl hne
        | succ r => rfl
      -- Rewrite `nofkCorr` with `w` on the outside and `x` on the inside
      let inner : FinVec (m + 1) N → Int := fun w =>
        sumFin (fun x : Fin N => Φ (vecCons x w) *
          prodFin (fun j : Fin (m + 1) => F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons x w)))
      have hS_eq : nofkCorr (m + 2) N Φ F = sumFinVec (m + 1) N (fun w => G w * inner w) := by
        unfold nofkCorr
        change sumFin (fun x : Fin N => sumFinVec (m + 1) N (fun w =>
            Φ (vecCons x w) * prodFin (fun j : Fin (m + 2) => F j (vecCons x w)))) = _
        rw [sumFinVec_swap_fin (m + 1) N N]
        apply sumFinVec_congr; intro w
        dsimp only [inner]
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro x
        simp only [prodFin]
        rw [hF0 x w]
        rw [← Int.mul_assoc, Int.mul_comm (Φ (vecCons x w)) (G w), Int.mul_assoc]
      -- Step 1: Cauchy–Schwarz over `w ∈ FinVec (m + 1) N` using `G(w)^2 ≤ 1`
      have hCS1 : nofkCorr (m + 2) N Φ F * nofkCorr (m + 2) N Φ F ≤
          intPow (N : Int) (m + 1) * sumFinVec (m + 1) N (fun w => inner w * inner w) := by
        rw [hS_eq]
        have hcs := cauchy_schwarz_finVec (m + 1) N G inner
        have hGsum : sumFinVec (m + 1) N (fun w => G w * G w) ≤ intPow (N : Int) (m + 1) := by
          have h1 := sumFinVec_le_sumFinVec (m + 1) N (f := fun w => G w * G w) (g := fun _ => 1)
            (fun w => hbd ⟨0, Nat.zero_lt_succ (m + 1)⟩ (vecCons z0 w))
          rw [sumFinVec_const, Int.mul_one] at h1; exact h1
        exact Int.le_trans hcs
          (Int.mul_le_mul_of_nonneg_right hGsum (sumFinVec_nonneg (m + 1) N (fun _ => sq_nonneg _)))
      -- Expand `∑_w (inner w)^2 = ∑_{a, b : Fin N} nofkCorr (m + 1) N (sliceProd Φ a b) (sliceF a b)`
      let sliceF (a b : Fin N) (j : Fin (m + 1)) (w : FinVec (m + 1) N) : Int :=
        F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w) *
        F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w)
      have hexpand : sumFinVec (m + 1) N (fun w => inner w * inner w) =
          sumFin (fun a : Fin N => sumFin (fun b : Fin N => nofkCorr (m + 1) N (sliceProd Φ a b) (sliceF a b))) := by
        have hpt : ∀ w : FinVec (m + 1) N,
            inner w * inner w = sumFin (fun a : Fin N => sumFin (fun b : Fin N =>
              sliceProd Φ a b w * prodFin (fun j : Fin (m + 1) => sliceF a b j w))) := by
          intro w
          dsimp only [inner]
          rw [sumFin_sq_expand]
          apply sumFin_congr; intro a
          apply sumFin_congr; intro b
          dsimp only [sliceProd, sliceF]
          rw [prodFin_mul]
          rw [Int.mul_assoc, ← Int.mul_assoc (prodFin _) (Φ (vecCons b w)),
              Int.mul_comm (prodFin _) (Φ (vecCons b w)), Int.mul_assoc, ← Int.mul_assoc]
        rw [sumFinVec_congr (m + 1) N hpt]
        rw [← sumFinVec_swap_fin (m + 1) N N]
        apply sumFin_congr; intro a
        rw [← sumFinVec_swap_fin (m + 1) N N]
        rfl
      rw [hexpand] at hCS1
      -- Step 2: Raise both sides to the `2^(m + 1)`-th power and apply `pow2_sumFin2_le` + IH!
      have hpow1 := intPow_le_intPow (sq_nonneg _) hCS1 (2 ^ (m + 1))
      have hL : intPow (nofkCorr (m + 2) N Φ F * nofkCorr (m + 2) N Φ F) (2 ^ (m + 1)) =
          intPow (nofkCorr (m + 2) N Φ F) (2 ^ (m + 2)) := by
        rw [← intPow_sq, intPow_mul_exp, Nat.mul_comm 2, ← Nat.pow_succ]
      rw [hL, intPow_mul] at hpow1
      have hP2 := pow2_sumFin2_le N (m + 1) (fun a b => nofkCorr (m + 1) N (sliceProd Φ a b) (sliceF a b))
      -- Verify sliceF satisfies both NOF cylinder hypotheses for every `a, b : Fin N`
      have hIH_pt : ∀ a b : Fin N,
          intPow (nofkCorr (m + 1) N (sliceProd Φ a b) (sliceF a b)) (2 ^ (m + 1)) ≤
          intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1) - 2) * cubeNormSumK (m + 1) N (sliceProd Φ a b) := by
        intro a b
        apply nofk_cylinder_cauchy_schwarz_gowers m N (sliceProd Φ a b) (sliceF a b)
        · intro j w
          dsimp only [sliceF]
          have ha := hbd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w)
          have hb := hbd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w)
          have hsq : (F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w) *
                      F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w)) *
                     (F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w) *
                      F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w)) =
                     (F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w) *
                      F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w)) *
                     (F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w) *
                      F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (F _ (vecCons b w)) (F _ (vecCons a w)),
                Int.mul_comm (F _ (vecCons b w)) (F _ (vecCons a w)), Int.mul_assoc, ← Int.mul_assoc]
          rw [hsq]
          have h1 := Int.mul_le_mul_of_nonneg_right ha (sq_nonneg (F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w)))
          rw [Int.one_mul] at h1
          exact Int.le_trans h1 hb
        · intro j w1 w2 hw
          dsimp only [sliceF]
          have ha : F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w1) =
                    F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons a w2) := by
            apply hign ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            intro ⟨i, hi⟩ hne
            cases i with
            | zero => rfl
            | succ r => exact hw ⟨r, Nat.lt_of_succ_lt_succ hi⟩ (fun h => hne (Fin.ext (congrArg (· + 1) (congrArg Fin.val h))))
          have hb : F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w1) =
                    F ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (vecCons b w2) := by
            apply hign ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            intro ⟨i, hi⟩ hne
            cases i with
            | zero => rfl
            | succ r => exact hw ⟨r, Nat.lt_of_succ_lt_succ hi⟩ (fun h => hne (Fin.ext (congrArg (· + 1) (congrArg Fin.val h))))
          rw [ha, hb]
      have hsumIH : sumFin (fun a : Fin N => sumFin (fun b : Fin N =>
            intPow (nofkCorr (m + 1) N (sliceProd Φ a b) (sliceF a b)) (2 ^ (m + 1)))) ≤
          intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1) - 2) * cubeNormSumK (m + 2) N Φ := by
        have h1 := sumFin_le_sumFin (fun a : Fin N => sumFin_le_sumFin (fun b : Fin N => hIH_pt a b))
        have h2 : sumFin (fun a : Fin N => sumFin (fun b : Fin N =>
              intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1) - 2) * cubeNormSumK (m + 1) N (sliceProd Φ a b))) =
            intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1) - 2) * cubeNormSumK (m + 2) N Φ := by
          simp only [cubeNormSumK]
          rw [sumFin_congr (fun a => sumFin_mul_left _ _), sumFin_mul_left]
        rw [h2] at h1; exact h1
      -- Combine exponents of `N`!
      have hN1nn : 0 ≤ intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1)) :=
        intPow_nonneg (intPow_nonneg (Int.ofNat_nonneg N) _) _
      have hN2nn : 0 ≤ intPow ((N : Int) * (N : Int)) (2 ^ (m + 1) - 1) :=
        intPow_nonneg (Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg N)) _
      have hcomb := Int.le_trans hpow1
        (Int.mul_le_mul_of_nonneg_left
          (Int.le_trans hP2 (Int.mul_le_mul_of_nonneg_left hsumIH hN2nn)) hN1nn)
      -- Simplify the scalar coefficient:
      -- `N^((m+1) * 2^(m+1)) * N^(2 * (2^(m+1) - 1)) * N^((m+1) * (2^(m+1) - 2))`
      -- `= N^((m+2) * (2^(m+2) - 2))`!
      have hcoeff :
          intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1)) *
          (intPow ((N : Int) * (N : Int)) (2 ^ (m + 1) - 1) *
           (intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1) - 2) * cubeNormSumK (m + 2) N Φ)) =
          intPow (intPow (N : Int) (m + 2)) (2 ^ (m + 2) - 2) * cubeNormSumK (m + 2) N Φ := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (intPow (intPow (N : Int) (m + 1)) (2 ^ (m + 1)))]
        congr 1
        rw [intPow_mul_exp, ← intPow_sq, intPow_mul_exp, intPow_mul_exp, intPow_mul_exp]
        rw [← intPow_add, ← intPow_add]
        congr 1
        have hge2 : 2 ≤ 2 ^ (m + 1) := by
          have : 1 ≤ 2 ^ m := two_pow_pos m
          rw [Nat.pow_succ]; omega
        have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        -- Algebraic identity: `(m+1)*P + 2*(P-1) + (m+1)*(P-2) = (m+2)*(2*P - 2)` where `P = 2^(m+1) ≥ 2`
        generalize hP : 2 ^ (m + 1) = P at hge2 hpow2 ⊢
        rw [hpow2]
        have h1 : (m + 1) * (P - 2) + 2 * (m + 1) = (m + 1) * P := by
          rw [Nat.mul_comm 2 (m + 1), ← Nat.mul_add]
          exact congrArg ((m + 1) * ·) (by omega)
        have h2 : 2 * (P - 1) + 2 = 2 * P := by omega
        have h3 : (m + 2) * (2 * P - 2) + 2 * (m + 2) = (m + 2) * (2 * P) := by
          rw [Nat.mul_comm 2 (m + 2), ← Nat.mul_add]
          exact congrArg ((m + 2) * ·) (by omega)
        -- Both sides + 2*(m+2) equal `(m+2) * (2*P)`!
        have hsumL : ((m + 1) * P + (2 * (P - 1) + (m + 1) * (P - 2))) + (2 * (m + 1) + 2) =
            (m + 2) * (2 * P) := by
          have ha : ((m + 1) * P + (2 * (P - 1) + (m + 1) * (P - 2))) + (2 * (m + 1) + 2) =
              (m + 1) * P + (2 * (P - 1) + 2) + ((m + 1) * (P - 2) + 2 * (m + 1)) := by omega
          rw [ha, h1, h2]
          have hb : (m + 1) * P + 2 * P + (m + 1) * P = (2 * (m + 1) + 2) * P := by
            rw [Nat.add_mul (2 * (m + 1)) 2 P, Nat.two_mul (m + 1), Nat.add_mul (m + 1) (m + 1) P]; omega
          rw [hb]
          have hc : (2 * (m + 1) + 2) * P = (m + 2) * (2 * P) := by
            rw [← Nat.mul_assoc]; congr 1; omega
          exact hc
        have heq_add : (m + 1) * P + (2 * (P - 1) + (m + 1) * (P - 2)) + 2 * (m + 2) =
            (m + 2) * (2 * P - 2) + 2 * (m + 2) := by
          rw [h3]; have : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
          rw [this]; exact hsumL
        omega
      rw [hcoeff] at hcomb
      exact hcomb

/-! ## Part 3: Universal Tensor Product Multiplicativity & Exponential `k`-Party NOF Lower Bound -/

/-- Tensor product `(Φ₁ ⊗ Φ₂)(v) = Φ₁(vecFst v) * Φ₂(vecSnd v)` on `FinVec k (M1 * M2)`. -/
def tensorK {k M1 M2 : Nat} (Φ1 : FinVec k M1 → Int) (Φ2 : FinVec k M2 → Int) :
    FinVec k (M1 * M2) → Int :=
  fun v => Φ1 (vecFst v) * Φ2 (vecSnd v)

/-- **THEOREM 5 (Universal `∀ k` Multiplicativity of Gowers-`U^k` Hypercube Norm)**:
    `cubeNormSumK k (M1 * M2) (tensorK Φ1 Φ2) = cubeNormSumK k M1 Φ1 * cubeNormSumK k M2 Φ2`. -/
theorem cubeNormSumK_tensor :
    ∀ (k M1 M2 : Nat) (Φ1 : FinVec k M1 → Int) (Φ2 : FinVec k M2 → Int),
      cubeNormSumK k (M1 * M2) (tensorK Φ1 Φ2) =
      cubeNormSumK k M1 Φ1 * cubeNormSumK k M2 Φ2
  | 0, M1, M2, Φ1, Φ2 => by
    simp only [cubeNormSumK, tensorK]
    have h1 : vecFst (k := 0) (M1 := M1) (M2 := M2) Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    have h2 : vecSnd (k := 0) (M1 := M1) (M2 := M2) Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [h1, h2]
  | k + 1, M1, M2, Φ1, Φ2 => by
    simp only [cubeNormSumK]
    have hslice : ∀ a b : Fin (M1 * M2),
        sliceProd (tensorK Φ1 Φ2) a b =
        tensorK (sliceProd Φ1 (finFst a) (finFst b)) (sliceProd Φ2 (finSnd a) (finSnd b)) := by
      intro a b; funext v
      simp only [sliceProd, tensorK, vecFst_cons, vecSnd_cons]
      rw [Int.mul_assoc, ← Int.mul_assoc (Φ2 _) (Φ1 _), Int.mul_comm (Φ2 _) (Φ1 _),
          Int.mul_assoc, ← Int.mul_assoc]
    have hstep : ∀ a b : Fin (M1 * M2),
        cubeNormSumK k (M1 * M2) (sliceProd (tensorK Φ1 Φ2) a b) =
        cubeNormSumK k M1 (sliceProd Φ1 (finFst a) (finFst b)) *
        cubeNormSumK k M2 (sliceProd Φ2 (finSnd a) (finSnd b)) := by
      intro a b; rw [hslice a b]; exact cubeNormSumK_tensor k M1 M2 _ _
    rw [sumFin_congr (fun a => sumFin_congr (fun b => hstep a b))]
    rw [sumFinProd_eq_sumFin2 (fun a1 a2 => sumFin (fun b : Fin (M1 * M2) =>
        cubeNormSumK k M1 (sliceProd Φ1 a1 (finFst b)) *
        cubeNormSumK k M2 (sliceProd Φ2 a2 (finSnd b))))]
    have hinner : ∀ (a1 : Fin M1) (a2 : Fin M2),
        sumFin (fun b : Fin (M1 * M2) =>
          cubeNormSumK k M1 (sliceProd Φ1 a1 (finFst b)) *
          cubeNormSumK k M2 (sliceProd Φ2 a2 (finSnd b))) =
        sumFin (fun b1 : Fin M1 => cubeNormSumK k M1 (sliceProd Φ1 a1 b1)) *
        sumFin (fun b2 : Fin M2 => cubeNormSumK k M2 (sliceProd Φ2 a2 b2)) := by
      intro a1 a2
      rw [sumFinProd_eq_sumFin2 (fun b1 b2 =>
          cubeNormSumK k M1 (sliceProd Φ1 a1 b1) * cubeNormSumK k M2 (sliceProd Φ2 a2 b2))]
      rw [sumFin_congr (fun b1 => sumFin_mul_left _ _), sumFin_mul_right]
    rw [sumFin_congr (fun a1 => sumFin_congr (fun a2 => hinner a1 a2))]
    rw [sumFin_congr (fun a1 => sumFin_mul_left _ _), sumFin_mul_right]

/-- `n`-fold tensor power `Φ^{⊗ n}` on `FinVec k (M ^ n)`. -/
def tensorPowK {k M : Nat} (Φ : FinVec k M → Int) : (n : Nat) → FinVec k (M ^ n) → Int
  | 0, _ => 1
  | n + 1, v => tensorK (tensorPowK Φ n) Φ (fun j => ⟨(v j).val, (Nat.pow_succ M n) ▸ (v j).isLt⟩)

theorem cubeNormSumK_tensorPow {k M : Nat} (Φ : FinVec k M → Int) :
    ∀ n : Nat, cubeNormSumK k (M ^ n) (tensorPowK Φ n) = intPow (cubeNormSumK k M Φ) n
  | 0 => by
    have h1 : ∀ j : Nat, cubeNormSumK j 1 (fun _ => (1 : Int)) = 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ r ih =>
        simp only [cubeNormSumK, sliceProd, Int.one_mul, sumFin, Int.zero_add]
        exact ih
    exact h1 k
  | n + 1 => by
    have hcast : ∀ (A B : Nat) (h : A = B) (f : FinVec k B → Int),
        cubeNormSumK k A (fun v => f (fun j => ⟨(v j).val, h ▸ (v j).isLt⟩)) = cubeNormSumK k B f := by
      intro A B h f; subst h; rfl
    change cubeNormSumK k (M ^ (n + 1)) (fun v => tensorK (tensorPowK Φ n) Φ (fun j => ⟨(v j).val, (Nat.pow_succ M n) ▸ (v j).isLt⟩)) = _
    rw [hcast (M ^ (n + 1)) (M ^ n * M) (Nat.pow_succ M n) (tensorK (tensorPowK Φ n) Φ)]
    rw [cubeNormSumK_tensor, cubeNormSumK_tensorPow Φ n]; rfl

theorem tensorPowK_sq_one {k M : Nat} {Φ : FinVec k M → Int}
    (hsq : ∀ v, Φ v * Φ v = 1) :
    ∀ (n : Nat) (v : FinVec k (M ^ n)), tensorPowK Φ n v * tensorPowK Φ n v = 1
  | 0, _ => rfl
  | n + 1, v => by
    simp only [tensorPowK, tensorK]
    let v' : FinVec k (M ^ n * M) := fun j => ⟨(v j).val, (Nat.pow_succ M n) ▸ (v j).isLt⟩
    have h1 := tensorPowK_sq_one hsq n (vecFst v')
    have h2 := hsq (vecSnd v')
    change (tensorPowK Φ n (vecFst v') * Φ (vecSnd v')) * (tensorPowK Φ n (vecFst v') * Φ (vecSnd v')) = 1
    rw [Int.mul_assoc, ← Int.mul_assoc (Φ _) (tensorPowK Φ n _),
        Int.mul_comm (Φ _) (tensorPowK Φ n _), Int.mul_assoc, ← Int.mul_assoc, h1, h2]; rfl

/-- Exact `k`-party NOF cylinder decomposition of a `k`-tensor `T : FinVec k N → Int`
    as a weighted sum of `R` bounded `k`-party NOF cylinders. -/
structure NOFkDecomp (k N : Nat) (T : FinVec k N → Int) (R : Nat) where
  coeff : Fin R → Int
  F     : Fin R → (j : Fin k) → FinVec k N → Int
  hbd   : ∀ r j v, F r j v * F r j v ≤ 1
  hign  : ∀ r j, IgnoresCoord j (F r j)
  hrep  : ∀ v, T v = sumFin (fun r : Fin R => coeff r * prodFin (fun j : Fin k => F r j v))

/-- Total L1 cylinder weight `W(D) = ∑_r |coeff r|` of a `k`-party NOF decomposition `D`. -/
def nofkWeight {k N R : Nat} {T : FinVec k N → Int} (D : NOFkDecomp k N T R) : Int :=
  sumFin (fun r : Fin R => Int.ofNat (D.coeff r).natAbs)

private theorem int_le_natAbs_mul' (a b : Int) :
    a * b ≤ Int.ofNat a.natAbs * Int.ofNat b.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.le_refl _
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg m) (Int.le_of_lt (Int.negSucc_lt_zero n))
      exact Int.le_trans h1 (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (Int.negSucc_lt_zero m)) (Int.ofNat_nonneg n)
      exact Int.le_trans h1 (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
    | negSucc n =>
      have h1 : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      have h2 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [h1, h2, Int.neg_mul_neg]
      exact Int.le_refl _

private theorem intPow_natAbs_even (x : Int) (p : Nat) :
    intPow (Int.ofNat x.natAbs) (2 * p) = intPow x (2 * p) := by
  rw [← intPow_mul_exp, ← intPow_mul_exp]
  congr 1
  simp only [intPow, Int.one_mul]
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    change Int.ofNat (n + 1) * Int.ofNat (n + 1) = (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1)))
    rw [Int.neg_mul_neg]

/-- **THEOREM 6 (Universal `∀ k ≥ 1, ∀ n : Nat` Exponential `k`-Party NOF Lower Bound)**:
    For EVERY `m : Nat` (`k = m + 1 ≥ 1`), EVERY `M : Nat`, EVERY sign tensor
    `Φ : FinVec (m + 1) M → Int` (`Φ(v)² = 1`), EVERY `n R : Nat`, and EVERY `(m + 1)`-party
    NOF cylinder decomposition `D` of `Φ^{⊗ n}`:
      `((M^(m+1))^2)^n ≤ (nofkWeight D)^(2^(m+1)) * (cubeNormSumK (m+1) M Φ)^n`! -/
theorem nofk_decomp_exp_lower_bound {m M : Nat} {Φ : FinVec (m + 1) M → Int}
    (hsq : ∀ v, Φ v * Φ v = 1) (n R : Nat)
    (D : NOFkDecomp (m + 1) (M ^ n) (tensorPowK Φ n) R) :
    intPow (intPow (intPow (M : Int) (m + 1)) 2) n ≤
    intPow (nofkWeight D) (2 ^ (m + 1)) * intPow (cubeNormSumK (m + 1) M Φ) n := by
  let N := M ^ n
  let T := tensorPowK Φ n
  let k := m + 1
  have hTT : sumFinVec k N (fun v => T v * T v) = intPow (N : Int) k := by
    have h1 := sumFinVec_congr k N (fun v => tensorPowK_sq_one hsq n v)
    rw [h1, sumFinVec_const, Int.mul_one]
  let Sr (r : Fin R) : Int := nofkCorr k N T (D.F r)
  have hTT_decomp : intPow (N : Int) k = sumFin (fun r : Fin R => D.coeff r * Sr r) := by
    rw [← hTT]
    have hrep1 : sumFinVec k N (fun v => T v * T v) =
        sumFinVec k N (fun v => sumFin (fun r : Fin R =>
          D.coeff r * (T v * prodFin (fun j : Fin k => D.F r j v)))) := by
      apply sumFinVec_congr; intro v
      calc T v * T v
          = T v * sumFin (fun r : Fin R => D.coeff r * prodFin (fun j : Fin k => D.F r j v)) :=
              congrArg (T v * ·) (D.hrep v)
        _ = sumFin (fun r : Fin R => T v * (D.coeff r * prodFin (fun j : Fin k => D.F r j v))) :=
              (sumFin_mul_left (T v) _).symm
        _ = sumFin (fun r : Fin R => D.coeff r * (T v * prodFin (fun j : Fin k => D.F r j v))) :=
              sumFin_congr (fun r => by rw [← Int.mul_assoc, Int.mul_comm (T v) (D.coeff r), Int.mul_assoc])
    rw [hrep1, ← sumFinVec_swap_fin k N R]
    apply sumFin_congr; intro r
    exact sumFinVec_mul_left k N (D.coeff r) _
  let B : Int := intPow (intPow (N : Int) k) (2 ^ k - 2) * cubeNormSumK k N T
  have hSr_bd : ∀ r : Fin R, intPow (Int.ofNat (Sr r).natAbs) (2 ^ k) ≤ B := by
    intro r
    have heven : 2 ^ k = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [heven, intPow_natAbs_even, ← heven]
    exact nofk_cylinder_cauchy_schwarz_gowers m N T (D.F r) (D.hbd r) (D.hign r)
  -- Constructive finite maximum of non-negative values `|Sr r|` (ZERO `Classical.choice`!)
  have hmax : ∀ (q : Nat) (v : Fin q → Int), (∀ i, 0 ≤ v i) →
      ∃ M0 : Int, 0 ≤ M0 ∧ (∀ i, v i ≤ M0) ∧ (q = 0 → M0 = 0) ∧ (0 < q → ∃ i0, v i0 = M0) := by
    intro q
    induction q with
    | zero =>
      intro v _; exact ⟨0, Int.le_refl 0, fun i => Fin.elim0 i, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ r ih =>
      intro v hv
      obtain ⟨M1, hM1nn, hM1le, hM1z, hM1ex⟩ :=
        ih (fun i : Fin r => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hv _)
      let last := v ⟨r, Nat.lt_succ_self r⟩
      cases (inferInstance : Decidable (M1 ≤ last)) with
      | isTrue hle =>
        refine ⟨last, hv _, ?_, fun h => absurd h (Nat.succ_ne_zero r), fun _ => ⟨⟨r, Nat.lt_succ_self r⟩, rfl⟩⟩
        intro i
        cases (inferInstance : Decidable (i.val = r)) with
        | isTrue hir =>
          have hi : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hir
          rw [hi]; exact Int.le_refl _
        | isFalse hir => exact Int.le_trans (hM1le ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hir⟩) hle
      | isFalse hle =>
        refine ⟨M1, hM1nn, ?_, fun h => absurd h (Nat.succ_ne_zero r), ?_⟩
        · intro i
          cases (inferInstance : Decidable (i.val = r)) with
          | isTrue hir =>
            have hi : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hir
            rw [hi]; exact Int.le_of_lt (Int.lt_of_not_ge hle)
          | isFalse hir => exact hM1le ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hir⟩
        · intro _
          cases r with
          | zero => exact absurd ((hM1z rfl) ▸ hv ⟨0, Nat.succ_pos 0⟩) hle
          | succ r' =>
            obtain ⟨i0, hi0⟩ := hM1ex (Nat.succ_pos r')
            exact ⟨⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩, hi0⟩
  obtain ⟨Smax, _, hSmax_le, hSmax_z, hSmax_ex⟩ :=
    hmax R (fun r => Int.ofNat (Sr r).natAbs) (fun r => Int.ofNat_nonneg _)
  have hNk_le : intPow (N : Int) k ≤ nofkWeight D * Smax := by
    rw [hTT_decomp]
    have h1 := sumFin_le_sumFin (f := fun r => D.coeff r * Sr r)
      (g := fun r => Int.ofNat (D.coeff r).natAbs * Smax) (fun r =>
        Int.le_trans (int_le_natAbs_mul' (D.coeff r) (Sr r))
          (Int.mul_le_mul_of_nonneg_left (hSmax_le r) (Int.ofNat_nonneg _)))
    rw [sumFin_mul_right] at h1; exact h1
  have hNk_nn : 0 ≤ intPow (N : Int) k := intPow_nonneg (Int.ofNat_nonneg N) k
  have hpow_le : intPow (intPow (N : Int) k) (2 ^ k) ≤
      intPow (nofkWeight D) (2 ^ k) * intPow Smax (2 ^ k) := by
    rw [← intPow_mul]
    exact intPow_le_intPow hNk_nn hNk_le (2 ^ k)
  have hSmax_pow_le : intPow Smax (2 ^ k) ≤ B := by
    cases R with
    | zero =>
      rw [hSmax_z rfl]
      have hz0 : intPow 0 (2 ^ k) = 0 := by
        have hpos : 2 ^ k = (2 ^ k - 1) + 1 := by
          have : 1 ≤ 2 ^ k := two_pow_pos k
          omega
        rw [hpos]; simp [intPow]
      rw [hz0]
      exact Int.mul_nonneg (intPow_nonneg hNk_nn _) (cubeNormSumK_nonneg m N T)
    | succ R' =>
      obtain ⟨r0, hr0⟩ := hSmax_ex (Nat.succ_pos R')
      rw [← hr0]; exact hSr_bd r0
  have hW_nn : 0 ≤ intPow (nofkWeight D) (2 ^ k) :=
    intPow_nonneg (sumFin_nonneg (fun _ => Int.ofNat_nonneg _)) _
  have hbound : intPow (intPow (N : Int) k) (2 ^ k) ≤ intPow (nofkWeight D) (2 ^ k) * B :=
    Int.le_trans hpow_le (Int.mul_le_mul_of_nonneg_left hSmax_pow_le hW_nn)
  have hNk_eq : intPow (N : Int) k = intPow (intPow (M : Int) k) n := by
    have hpow : ∀ (a : Nat) (e : Nat), ((a ^ e : Nat) : Int) = intPow (a : Int) e := by
      intro a e; induction e with
      | zero => rfl
      | succ r ih => rw [Nat.pow_succ, Int.natCast_mul, ih]; rfl
    change intPow ((M ^ n : Nat) : Int) k = _
    rw [hpow M n, intPow_mul_exp, intPow_mul_exp, Nat.mul_comm]
  have hTnorm : cubeNormSumK k N T = intPow (cubeNormSumK k M Φ) n := cubeNormSumK_tensorPow Φ n
  cases (inferInstance : Decidable (intPow (N : Int) k = 0)) with
  | isTrue hzero =>
    have hLHS0 : intPow (intPow (intPow (M : Int) k) 2) n = 0 := by
      rw [intPow_mul_exp, Nat.mul_comm 2 n, ← intPow_mul_exp, ← hNk_eq, hzero]
      simp [intPow]
    rw [hLHS0]
    exact Int.mul_nonneg hW_nn (intPow_nonneg (cubeNormSumK_nonneg m M Φ) n)
  | isFalse hzero =>
    have hpos : 0 < intPow (N : Int) k := by omega
    have hpos_pre : 0 < intPow (intPow (N : Int) k) (2 ^ k - 2) := by
      have hp : ∀ (x : Int) (e : Nat), 0 < x → 0 < intPow x e := by
        intro x e hx; induction e with
        | zero => exact Int.zero_lt_one
        | succ r ih => exact Int.mul_pos ih hx
      exact hp _ _ hpos
    have hsplit : intPow (intPow (N : Int) k) (2 ^ k) =
        intPow (intPow (N : Int) k) (2 ^ k - 2) * intPow (intPow (N : Int) k) 2 := by
      rw [← intPow_add]
      congr 1
      have hge2 : 2 ≤ 2 ^ k := by
        have : 1 ≤ 2 ^ m := two_pow_pos m
        change 2 ≤ 2 ^ (m + 1); rw [Nat.pow_succ]; omega
      omega
    have hBsplit : intPow (nofkWeight D) (2 ^ k) * B =
        intPow (intPow (N : Int) k) (2 ^ k - 2) *
        (intPow (nofkWeight D) (2 ^ k) * intPow (cubeNormSumK k M Φ) n) := by
      dsimp only [B]
      rw [hTnorm, ← Int.mul_assoc, Int.mul_comm (intPow (nofkWeight D) (2 ^ k)), Int.mul_assoc]
    rw [hsplit, hBsplit] at hbound
    have hcancel : intPow (intPow (N : Int) k) 2 ≤
        intPow (nofkWeight D) (2 ^ k) * intPow (cubeNormSumK k M Φ) n := by
      cases (inferInstance : Decidable (intPow (intPow (N : Int) k) 2 ≤
          intPow (nofkWeight D) (2 ^ k) * intPow (cubeNormSumK k M Φ) n)) with
      | isTrue hle => exact hle
      | isFalse hle =>
        have hgt := Int.lt_of_not_ge hle
        have hlt := Int.mul_lt_mul_of_pos_left hgt hpos_pre
        exact absurd hbound (Int.not_le_of_gt hlt)
    rw [hNk_eq, intPow_mul_exp, Nat.mul_comm n 2, ← intPow_mul_exp] at hcancel
    exact hcancel

/-! ## Part 4: Universal `∀ k ≥ 2` 4D Braid Self-Similar Swap & Spinor Sweep Lifting Theorems -/

/-- `(n)`-step iterated-conjugation 4D braid phase starting from strand label `s : α`. -/
def braidFrom {α : Type u} (c : α → α → α) (om : α → α → Bool) :
    (n : Nat) → α → (Fin n → α) → Bool
  | 0, _, _ => false
  | n + 1, s, v => xor (om s (gHead v)) (braidFrom c om n (c s (gHead v)) (gTail v))

/-- Genuine `(k - 1)`-triple-point 4D iterated-conjugation braid phase on `k = m + 2` strands:
    `braidPhaseK c om m (x₀, x₁, ..., x_{m+1}) = om(x₀, x₁) ⊕ om(c(x₀, x₁), x₂) ⊕ ...` -/
def braidPhaseK {α : Type u} (c : α → α → α) (om : α → α → Bool) (m : Nat)
    (v : Fin (m + 2) → α) : Bool :=
  braidFrom c om (m + 1) (gHead v) (gTail v)

/-- A **4D Braid Self-Similar Swap Quadruple** `(x0, x1, y0, y1)` in `(α, c)`:
    `c x0 y0 = x1`, `c x0 y1 = c x1 y0` (exact diagonal cancellation in `𝔽₂`!),
    and `c x1 y1 = x0` (exact swap back to `{x0, x1}`!). -/
structure BraidSwapQuadruple {α : Type u} (c : α → α → α) where
  x0 : α
  x1 : α
  y0 : α
  y1 : α
  h00 : c x0 y0 = x1
  hdiag : c x0 y1 = c x1 y0
  h11 : c x1 y1 = x0

/-- Constant-tail witness vectors `(x0, y0, ..., y0, w0)` and `(x1, y1, ..., y1, w1)` of length `m + 2`. -/
def swapVecTail {α : Type u} (y w : α) : (m : Nat) → Fin (m + 1) → α
  | 0 => fun _ => w
  | m + 1 => gCons y (swapVecTail y w m)

/-- **THEOREM 7 (Universal `∀ k ≥ 2` 4D Braid Self-Similar Swap Lifting Theorem)**:
    In ANY quandle/group `(α, c, om)`, a single 4-element `BraidSwapQuadruple` `(x0, x1, y0, y1)`
    plus a single detector pair `(w0, w1)` with
      `om x0 w0 ⊕ om x0 w1 ⊕ om x1 w0 ⊕ om x1 w1 = true`
    induces `DK (m + 2) (braidPhaseK c om m) = true` — and hence `¬ IsNOFkFactorizable` —
    for **EVERY SINGLE `m : Nat`** (i.e. ALL `k = m + 2 ≥ 2` simultaneously)! -/
theorem braid_swap_quadruple_DK_universal {α : Type u} {c : α → α → α} {om : α → α → Bool}
    (Q : BraidSwapQuadruple c) (w0 w1 : α)
    (hdet : xor (xor (om Q.x0 w0) (om Q.x0 w1)) (xor (om Q.x1 w0) (om Q.x1 w1)) = true) :
    ∀ m : Nat,
      DK (m + 2) (braidPhaseK c om m)
        (gCons Q.x0 (swapVecTail Q.y0 w0 m))
        (gCons Q.x1 (swapVecTail Q.y1 w1 m)) = true := by
  intro m
  -- Prove the lifted statement on `braidFrom c om (m + 1)` by pure induction on `m`!
  have hmain : ∀ m : Nat,
      xor (DK (m + 1) (braidFrom c om (m + 1) Q.x0) (swapVecTail Q.y0 w0 m) (swapVecTail Q.y1 w1 m))
          (DK (m + 1) (braidFrom c om (m + 1) Q.x1) (swapVecTail Q.y0 w0 m) (swapVecTail Q.y1 w1 m)) = true := by
    intro m
    induction m with
    | zero =>
      simp only [DK, braidFrom, swapVecTail, gHead, gTail, Bool.xor_false]
      exact hdet
    | succ r ih =>
      -- Unfold outer `DK (r + 2)` on `Q.y0` and `Q.y1`
      have hunfold : ∀ s : α,
          DK (r + 2) (braidFrom c om (r + 2) s)
            (gCons Q.y0 (swapVecTail Q.y0 w0 r))
            (gCons Q.y1 (swapVecTail Q.y1 w1 r)) =
          xor (DK (r + 1) (braidFrom c om (r + 1) (c s Q.y0)) (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r))
              (DK (r + 1) (braidFrom c om (r + 1) (c s Q.y1)) (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r)) := by
        intro s
        change xor (DK (r + 1) (fun v => braidFrom c om (r + 2) s (gCons Q.y0 v)) (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r))
                   (DK (r + 1) (fun v => braidFrom c om (r + 2) s (gCons Q.y1 v)) (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r)) = _
        have hconst : ∀ (y : α),
            DK (r + 1) (fun v => braidFrom c om (r + 2) s (gCons y v))
              (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r) =
            DK (r + 1) (braidFrom c om (r + 1) (c s y))
              (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r) := by
          intro y
          have hfn : (fun v => braidFrom c om (r + 2) s (gCons y v)) =
              (fun v => xor (om s y) (braidFrom c om (r + 1) (c s y) v)) := by
            funext v; rfl
          rw [hfn, DK_xor]
          have h0 : DK (r + 1) (fun _ => om s y) (swapVecTail Q.y0 w0 r) (swapVecTail Q.y1 w1 r) = false :=
            DK_eq_false_of_ignores ⟨0, Nat.zero_lt_succ r⟩ (fun _ _ _ => rfl) _ _
          rw [h0, Bool.false_xor]
        rw [hconst Q.y0, hconst Q.y1]
      change xor (DK (r + 2) (braidFrom c om (r + 2) Q.x0) (gCons Q.y0 (swapVecTail Q.y0 w0 r)) (gCons Q.y1 (swapVecTail Q.y1 w1 r)))
                 (DK (r + 2) (braidFrom c om (r + 2) Q.x1) (gCons Q.y0 (swapVecTail Q.y0 w0 r)) (gCons Q.y1 (swapVecTail Q.y1 w1 r))) = true
      rw [hunfold Q.x0, hunfold Q.x1, Q.h00, Q.hdiag, Q.h11]
      -- Now `(D(x1) ⊕ D(diag)) ⊕ (D(diag) ⊕ D(x0)) = D(x0) ⊕ D(x1)`!
      have hcancel : ∀ a b d : Bool, xor (xor a d) (xor d b) = xor b a := by
        intro a b d; cases a <;> cases b <;> cases d <;> rfl
      rw [hcancel]
      exact ih
  simpa only [DK, braidPhaseK, gHead, gTail] using hmain m

/-- Corollary: `BraidSwapQuadruple` immediately yields `¬ IsNOFkFactorizable` for ALL `k = m + 2 ≥ 2`! -/
theorem braid_swap_quadruple_not_nofk {α : Type u} {c : α → α → α} {om : α → α → Bool}
    (Q : BraidSwapQuadruple c) (w0 w1 : α)
    (hdet : xor (xor (om Q.x0 w0) (om Q.x0 w1)) (xor (om Q.x1 w0) (om Q.x1 w1)) = true)
    (m : Nat) : ¬ IsNOFkFactorizable (braidPhaseK c om m) := by
  intro hfac
  have hD := (nofk_factorizable_iff_DK_zero Q.x0 (m + 1) (braidPhaseK c om m)).1 hfac
  have hw := braid_swap_quadruple_DK_universal Q w0 w1 hdet m
  rw [hD] at hw; cases hw

/-! ## Part 5: Universal `∀ k ≥ 2` 4D Spinor Sweep Movie & Braid-Relation Lifting Theorem -/

/-- Group product `v 0 * v 1 * ... * v (n - 1)` in a `SpinorExtension G`. -/
def grpProd {G : Type u} [SpinorExtension G] : (n : Nat) → (Fin n → G) → G
  | 0, _ => SpinorExtension.one
  | n + 1, v => SpinorExtension.mul (gHead v) (grpProd n (gTail v))

/-- Sequential right-to-left 4D spinor sweep weight on `n` acting strands over target `x`:
    `ω(g₀, x) ⊕ ω(g₁, conj g₀ x) ⊕ ...` -/
def sweepFrom {G : Type u} [SpinorExtension G] : (n : Nat) → G → (Fin n → G) → Bool
  | 0, _, _ => false
  | n + 1, x, v => xor (SpinorExtension.om (gHead v) x)
                       (sweepFrom n (conj (gHead v) x) (gTail v))

/-- Exact cocycle collapse identity for ALL `n : Nat`:
    the accumulated `(n)`-triple-point 4D spinor sweep weight equals `om (g₀ * g₁ * ... * g_{n-1}) x`! -/
theorem sweepFrom_eq_om_grpProd {G : Type u} [SpinorExtension G] :
    ∀ (n : Nat) (x : G) (v : Fin n → G),
      sweepFrom n x v = SpinorExtension.om (grpProd n v) x
  | 0, x, _ => (SpinorExtension.om_one_left x).symm
  | n + 1, x, v => by
    simp only [sweepFrom, grpProd]
    rw [sweepFrom_eq_om_grpProd n (conj (gHead v) x) (gTail v)]
    exact (SpinorExtension.om_mul_left (gHead v) (grpProd n (gTail v)) x).symm

/-- Genuine `(k - 1)`-triple-point 4D spinor sweep phase on `k = m + 2` strands:
    strand 0 is swept sequentially under strands `1, ..., m + 1`. -/
def sweepPhaseK {G : Type u} [SpinorExtension G] (m : Nat) (v : Fin (m + 2) → G) : Bool :=
  sweepFrom (m + 1) (gHead v) (gTail v)

/-- Constant vector `fun _ => g`. -/
def constVec {α : Type u} (n : Nat) (g : α) : Fin n → α := fun _ => g

/-- **THEOREM 8 (Universal `∀ k ≥ 2` 4D Spinor Sweep Braid-Relation Lifting Theorem)**:
    In ANY `SpinorExtension G`, if two involutions `g, h : G` (`g² = h² = 1`) satisfy the
    order-3 braid relation `g * h * g = h * g * h` (`⟨g, h⟩ ≅ S₃ ≤ G`), then in `𝔽₂[G]`
    `(g + h)³ = g + h` (exact period-2 idempotence!). Therefore, if a detector pair `(a1, b1)`
    satisfies both the odd-step (`g, h`) and even-step (`gh, hg`) 2-body derivative tests,
    then for **EVERY SINGLE `m : Nat`** (`k = m + 2 ≥ 2`):
      `DK (m + 2) (sweepPhaseK m) (gCons a1 (constVec (m + 1) g)) (gCons b1 (constVec (m + 1) h)) = true`! -/
theorem sweep_braid_relation_DK_universal {G : Type u} [SpinorExtension G]
    (g h a1 b1 : G)
    (hg2 : SpinorExtension.mul g g = SpinorExtension.one)
    (hh2 : SpinorExtension.mul h h = SpinorExtension.one)
    (hbr : SpinorExtension.mul (SpinorExtension.mul g h) g =
           SpinorExtension.mul (SpinorExtension.mul h g) h)
    (hodd : xor (xor (SpinorExtension.om g a1) (SpinorExtension.om g b1))
                (xor (SpinorExtension.om h a1) (SpinorExtension.om h b1)) = true)
    (heven : xor (xor (SpinorExtension.om (SpinorExtension.mul g h) a1)
                      (SpinorExtension.om (SpinorExtension.mul g h) b1))
                 (xor (SpinorExtension.om (SpinorExtension.mul h g) a1)
                      (SpinorExtension.om (SpinorExtension.mul h g) b1)) = true) :
    ∀ m : Nat,
      DK (m + 2) (sweepPhaseK (G := G) m)
        (gCons a1 (constVec (m + 1) g))
        (gCons b1 (constVec (m + 1) h)) = true := by
  let ψ (u : G) : Bool := xor (SpinorExtension.om u a1) (SpinorExtension.om u b1)
  -- Key period-2 identity for `DK n (fun v => ψ (p * grpProd n v)) (const g) (const h)`!
  have hstep2 : ∀ (n : Nat) (p : G),
      DK (n + 2) (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) v)))
        (constVec (n + 2) g) (constVec (n + 2) h) =
      xor (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g h)) (grpProd n v)))
            (constVec n g) (constVec n h))
          (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h g)) (grpProd n v)))
            (constVec n g) (constVec n h)) := by
    intro n p
    have h4 : DK (n + 2) (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) v)))
        (constVec (n + 2) g) (constVec (n + 2) h) =
        xor (xor (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g g)) (grpProd n v))) (constVec n g) (constVec n h))
                 (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g h)) (grpProd n v))) (constVec n g) (constVec n h)))
            (xor (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h g)) (grpProd n v))) (constVec n g) (constVec n h))
                 (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h h)) (grpProd n v))) (constVec n g) (constVec n h))) := by
      have hre : ∀ (u1 u2 : G),
          (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) (gCons u1 (gCons u2 v))))) =
          (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul u1 u2)) (grpProd n v))) := by
        intro u1 u2; funext v
        change ψ (SpinorExtension.mul p (SpinorExtension.mul u1 (SpinorExtension.mul u2 (grpProd n v)))) = _
        rw [← SpinorExtension.mul_assoc, ← SpinorExtension.mul_assoc, SpinorExtension.mul_assoc p u1 u2]
      change xor (xor (DK n (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) (gCons g (gCons g v))))) (constVec n g) (constVec n h))
                      (DK n (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) (gCons g (gCons h v))))) (constVec n g) (constVec n h)))
                 (xor (DK n (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) (gCons h (gCons g v))))) (constVec n g) (constVec n h))
                      (DK n (fun v => ψ (SpinorExtension.mul p (grpProd (n + 2) (gCons h (gCons h v))))) (constVec n g) (constVec n h))) = _
      rw [hre g g, hre g h, hre h g, hre h h]
    rw [h4, hg2, hh2]
    -- `(D(p) ⊕ D(pgh)) ⊕ (D(phg) ⊕ D(p)) = D(pgh) ⊕ D(phg)`!
    have hc : ∀ a b d : Bool, xor (xor d a) (xor b d) = xor a b := by
      intro a b d; cases a <;> cases b <;> cases d <;> rfl
    exact hc _ _ _
  have hper : ∀ (n : Nat) (p : G),
      DK (n + 3) (fun v => ψ (SpinorExtension.mul p (grpProd (n + 3) v)))
        (constVec (n + 3) g) (constVec (n + 3) h) =
      DK (n + 1) (fun v => ψ (SpinorExtension.mul p (grpProd (n + 1) v)))
        (constVec (n + 1) g) (constVec (n + 1) h) := by
    intro n p
    rw [hstep2 (n + 1) p]
    have hre : ∀ (q u : G),
        (fun v => ψ (SpinorExtension.mul q (grpProd (n + 1) (gCons u v)))) =
        (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul q u) (grpProd n v))) := by
      intro q u; funext v
      change ψ (SpinorExtension.mul q (SpinorExtension.mul u (grpProd n v))) = _
      rw [← SpinorExtension.mul_assoc]
    change xor (xor (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g h)) (grpProd (n + 1) (gCons g v)))) (constVec n g) (constVec n h))
                    (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g h)) (grpProd (n + 1) (gCons h v)))) (constVec n g) (constVec n h)))
               (xor (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h g)) (grpProd (n + 1) (gCons g v)))) (constVec n g) (constVec n h))
                    (DK n (fun v => ψ (SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h g)) (grpProd (n + 1) (gCons h v)))) (constVec n g) (constVec n h))) =
           xor (DK n (fun v => ψ (SpinorExtension.mul p (grpProd (n + 1) (gCons g v)))) (constVec n g) (constVec n h))
               (DK n (fun v => ψ (SpinorExtension.mul p (grpProd (n + 1) (gCons h v)))) (constVec n g) (constVec n h))
    rw [hre _ g, hre _ h, hre _ g, hre _ h, hre _ g, hre _ h]
    have ha1 : SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g h)) g =
               SpinorExtension.mul p (SpinorExtension.mul (SpinorExtension.mul g h) g) :=
      SpinorExtension.mul_assoc _ _ _
    have ha2 : SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h g)) h =
               SpinorExtension.mul p (SpinorExtension.mul (SpinorExtension.mul h g) h) :=
      SpinorExtension.mul_assoc _ _ _
    have hb1 : SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul g h)) h =
               SpinorExtension.mul p g := by
      rw [SpinorExtension.mul_assoc, SpinorExtension.mul_assoc, hh2, SpinorExtension.mul_one]
    have hb2 : SpinorExtension.mul (SpinorExtension.mul p (SpinorExtension.mul h g)) g =
               SpinorExtension.mul p h := by
      rw [SpinorExtension.mul_assoc, SpinorExtension.mul_assoc, hg2, SpinorExtension.mul_one]
    rw [ha1, ha2, hbr, hb1, hb2]
    have hc : ∀ a b d : Bool, xor (xor d a) (xor b d) = xor a b := by
      intro a b d; cases a <;> cases b <;> cases d <;> rfl
    exact hc _ _ _
  have hall_n : ∀ n : Nat,
      DK (n + 1) (fun v => ψ (SpinorExtension.mul SpinorExtension.one (grpProd (n + 1) v)))
        (constVec (n + 1) g) (constVec (n + 1) h) = true := by
    intro n
    have hind : ∀ t : Nat,
        DK (2 * t + 1) (fun v => ψ (SpinorExtension.mul SpinorExtension.one (grpProd (2 * t + 1) v)))
          (constVec (2 * t + 1) g) (constVec (2 * t + 1) h) = true ∧
        DK (2 * t + 2) (fun v => ψ (SpinorExtension.mul SpinorExtension.one (grpProd (2 * t + 2) v)))
          (constVec (2 * t + 2) g) (constVec (2 * t + 2) h) = true := by
      intro t
      induction t with
      | zero =>
        constructor
        · simp only [DK, constVec, gHead, gTail, grpProd, SpinorExtension.one_mul, SpinorExtension.mul_one]
          exact hodd
        · rw [hstep2 0 SpinorExtension.one]
          simp only [DK, constVec, grpProd, SpinorExtension.one_mul, SpinorExtension.mul_one]
          exact heven
      | succ r ih =>
        constructor
        · have h1 : 2 * (r + 1) + 1 = (2 * r) + 3 := by omega
          simpa only [h1] using (hper (2 * r) SpinorExtension.one).trans ih.1
        · have h1 : 2 * (r + 1) + 2 = (2 * r + 1) + 3 := by omega
          simpa only [h1] using (hper (2 * r + 1) SpinorExtension.one).trans ih.2
    have hmod : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
      have hdm := Nat.div_add_mod n 2
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      cases hrem : n % 2 with
      | zero => left; rw [hrem, Nat.add_zero] at hdm; exact hdm.symm
      | succ r =>
        cases r with
        | zero => right; rw [hrem] at hdm; exact hdm.symm
        | succ s => rw [hrem] at hlt; exact absurd hlt (by omega)
    cases hmod with
    | inl he => rw [he]; exact (hind (n / 2)).1
    | inr ho =>
      have h1 : n + 1 = 2 * (n / 2) + 2 := by omega
      rw [h1]; exact (hind (n / 2)).2
  intro m
  have hrew : DK (m + 2) (sweepPhaseK (G := G) m)
      (gCons a1 (constVec (m + 1) g)) (gCons b1 (constVec (m + 1) h)) =
      DK (m + 1) (fun v => ψ (SpinorExtension.mul SpinorExtension.one (grpProd (m + 1) v)))
        (constVec (m + 1) g) (constVec (m + 1) h) := by
    change xor (DK (m + 1) (fun v => sweepFrom (m + 1) a1 v) (constVec (m + 1) g) (constVec (m + 1) h))
               (DK (m + 1) (fun v => sweepFrom (m + 1) b1 v) (constVec (m + 1) g) (constVec (m + 1) h)) = _
    rw [← DK_xor]
    apply DK_congr (m + 1)
    intro v
    rw [sweepFrom_eq_om_grpProd, sweepFrom_eq_om_grpProd, SpinorExtension.one_mul]
  rw [hrew]
  exact hall_n m

/-- **THEOREM 9 (Universal `∀ k ≥ 3` Abelian Sweep Collapse)**:
    In ANY abelian `SpinorExtension G` where conjugation is trivial (`conj g x = x`),
    `om (g1 * g2) x = om g1 x ⊕ om g2 x`, so `sweepPhaseK m v = ⊕_{j=1}^{m+1} om (v j) (v 0)`
    is a sum of 2-coordinate functions, hence satisfies `DK (m + 3) ≡ false` and
    `IsNOFkFactorizable` for EVERY `k = m + 3 ≥ 3`! -/
theorem abelian_sweep_DK_zero {G : Type u} [SpinorExtension G]
    (hcomm : ∀ g x : G, conj g x = x) (m : Nat) :
    (∀ a b : Fin (m + 3) → G, DK (m + 3) (sweepPhaseK (G := G) (m + 1)) a b = false) ∧
    IsNOFkFactorizable (sweepPhaseK (G := G) (m + 1)) := by
  have hsweep_sum : ∀ (n : Nat) (x : G) (v : Fin n → G),
      sweepFrom n x v = xorFin (fun j : Fin n => SpinorExtension.om (v j) x) := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro x v
      simp only [sweepFrom]
      rw [hcomm, ih x (gTail v), xorFin_cons]
      rfl
  have hDK : ∀ a b : Fin (m + 3) → G, DK (m + 3) (sweepPhaseK (G := G) (m + 1)) a b = false := by
    intro a b
    have hfun : sweepPhaseK (G := G) (m + 1) =
        (fun v => xorFin (fun j : Fin (m + 2) => SpinorExtension.om (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (v ⟨0, Nat.zero_lt_succ (m + 2)⟩))) := by
      funext v
      simp only [sweepPhaseK]
      rw [hsweep_sum]
      rfl
    rw [hfun, DK_xorFin]
    have hall : (fun j : Fin (m + 2) =>
        DK (m + 3) (fun v => SpinorExtension.om (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (v ⟨0, Nat.zero_lt_succ (m + 2)⟩)) a b) =
        (fun _ => false) := by
      funext j
      exact DK_eq_false_of_two_coords (by omega)
        ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨0, Nat.zero_lt_succ (m + 2)⟩ _
        (fun v w h1 h2 => by rw [h1, h2]) a b
    rw [hall]; exact xorFin_false
  exact ⟨hDK, (nofk_factorizable_iff_DK_zero SpinorExtension.one (m + 2) _).2 hDK⟩

end HigherSpinorNOF
end TetrahedralSkewBraces
