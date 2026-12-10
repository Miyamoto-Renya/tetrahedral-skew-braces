import TetrahedralSkewBraces.SpinorNOF.A5Witnesses
import TetrahedralSkewBraces.SpinorNOF.GaugeNOF

/-!
# Explicit $A_5 = \mathrm{PSL}(2, 5)$ All-$k$ Non-Cauchy–Schwarz Landmark Witnesses

This module instantiates the Non-Cauchy–Schwarz 4D Spinor-Gauge Punctured-Obstruction &
Parity-Locking theory (`SpinorGaugeNOF`) on the non-solvable alternating group
$A_5 = \mathrm{PSL}(2, 5)$ (via its non-split double cover $\mathrm{SL}(2, 5) \to A_5$).

## Six Kernel-Verified Landmarks (Zero Cauchy–Schwarz, Zero $1/2^k$ Loss, All $k \ge 2$)

1. **Landmark 1 (`a5_all_odd_k_gaugeNOFk_impossible_universal`)**:
   For EVERY odd $k = 2m + 3 \ge 3$, EVERY unobstructed Klein-4 tuple $t : \mathrm{Fin}\; k \to \mathrm{Fin}\; 3$
   (exact count $(3^k - 3)/4$), and EVERY rank $R \in \mathbb{N}$:
   the Reynolds 4D spinor state $\Psi_t \in \mathcal{A}_1^{\mathrm{spin}}(A_5, k)$ takes value
   $\Psi_t(v_t) = 4 \neq 0$, YET **NO unbounded mixed (bosonic + spinorial) `GaugeNOFkSum` of ANY size $R$**
   can represent $\Psi_t$.

2. **Landmark 2 (`a5_k2_gaugeNOFk_impossible`)**:
   At $k = 2$, using a pair of non-commuting involutions $(v_0, w) \in C_{15}^2$ (exploiting
   *weak* punctured obstruction where stabilizers need NOT fix the ignored coordinate),
   $\Psi_{(v_0, w)} \in \mathcal{A}_1^{\mathrm{spin}}(A_5, 2)$ satisfies $\Psi_{(v_0, w)}(v_0, w) = 1 \neq 0$,
   YET NO unbounded mixed `GaugeNOFkSum` of ANY size $R$ — nor ANY odd-parity non-linear `GaugeNOFDAG`
   of ANY size $N$ — can represent $\Psi_{(v_0, w)}$.

3. **Landmark 3 (`a5_all_even_k_pure_spinor_gaugeNOFk_impossible_universal`)**:
   For EVERY even $k = 2m + 2 \ge 2$, EVERY unobstructed Klein-4 tuple $t : \mathrm{Fin}\; k \to \mathrm{Fin}\; 3$
   (exact count $(3^k + 3)/4$), and EVERY rank $R \in \mathbb{N}$:
   even though even $k$ DOES admit purely spinorial gauge-covariant NOF cylinders
   (`gaugeNOFk_even_all_spinor_isSpinorial`), $\Psi_t(v_t) = 4 \neq 0$ while **EVERY** cylinder
   with $\ge 1$ spinorial player vanishes identically at $v_t$ — making pure-spinor Gauge-NOF
   representations of ANY size $R$ impossible.

4. **Landmark 4 (`a5_all_odd_k_nonlinear_dag_gaugeNOFk_impossible_universal`)**:
   For EVERY odd $k = 2m + 3 \ge 3$, EVERY unobstructed $t$, and EVERY DAG size $N \in \mathbb{N}$:
   even allowing **unrestricted non-linear Hadamard multiplication, repeated squaring, and full
   DAG lemma reuse (`GaugeNOFDAG`)** over arbitrary unbounded bosonic leaves and arbitrary unbounded
   spinorial `GaugeNOFkSum` leaves, NO odd-parity root of ANY size $N$ can represent $\Psi_t$.

5. **Landmark 5 (`a5_nonCS_exp_k_amplification_all_k`, `a5_nonCS_exp_2powk_half_defect_all_k`,
   `a5_nonCS_mixed_tradeoff_all_odd_k`)**:
   For **COMPLETELY ARBITRARY (NON-EQUIVARIANT!)** $k$-party NOF decompositions $D$:
   - For EVERY $k = m + 2 \ge 2$ (BOTH even and odd!), ANY scale $M$, defect $\delta$, and rank $R$:
     $$4 \cdot (2 M)^k \le W(D) \cdot \delta^k.$$
     At $M = 2, \delta = 2$ (allowing 50% gauge-symmetry violation on every player!),
     $4 \cdot 2^k \le W(D)$ for ALL $k \ge 2$ — **exponential growth in $+k$**, the exact opposite
     of the BNS $1/2^k$ exponent collapse!
   - For EVERY odd $k = 2m + 3 \ge 3$, ANY arbitrary partition into approximate-bosonic ($\delta_B$)
     and approximate-spinorial ($\delta_S$) cylinders satisfies
     $$8 \cdot 2^k \le 2^k \cdot W_B(D) \cdot \delta_B + 2 \cdot W_S(D) \cdot \delta_S^k.$$

6. **Landmark 6 (`abelian_vs_A5_nonCS_structural_separation`)**:
   On EVERY abelian `SpinorExtension` (trivial conjugation), the unobstructed + globally-anomaly-active
   locus is **identically empty** for ALL $k \ge 1$; on non-solvable $A_5$, it has exact cardinality
   $U(2m + 3) = (3^{2m+3} - 3)/4 > 0$ for EVERY odd $k = 2m + 3$, each giving $\Psi_t(v_t) = 4 \neq 0$
   and total unbounded Gauge-NOF & Non-Linear DAG impossibility.

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace A5NonCSWitnesses

open SpinorSuperAlgebra
open A5SpinorWitnesses
open HigherSpinorNOF
open SpinorGaugeNOF

/-! ## Part 1: Constructive `FiniteSpinorGroup A5` Instance (60 Elements, Zero `Classical.choice`) -/

/-- Index lookup in `allA5` returning the position of `g` (or `0` if absent). -/
def findIdxList : List A5 → A5 → Nat → Nat
  | [], _, _ => 0
  | x :: xs, g, acc => if x == g then acc else findIdxList xs g (acc + 1)

/-- Constructive enumeration `Fin 60 → A5` from `allA5`. -/
def a5Enum (i : Fin 60) : A5 :=
  allA5.get ⟨i.val, card_allA5.symm ▸ i.isLt⟩

/-- Constructive index map `A5 → Fin 60`. -/
def a5IdxNat (g : A5) : Nat := findIdxList allA5 g 0

private theorem findIdxList_lt (xs : List A5) (g : A5) (acc : Nat) (hmem : g ∈ xs) :
    findIdxList xs g acc < acc + xs.length := by
  induction xs generalizing acc with
  | nil => cases hmem
  | cons x rest ih =>
    unfold findIdxList
    cases heq : (x == g) with
    | true =>
      rw [if_pos rfl]
      simp only [List.length_cons]
      omega
    | false =>
      rw [if_neg Bool.false_ne_true]
      simp only [List.length_cons]
      cases hmem with
      | head =>
        have htr : (g == g) = true := beq_self_eq_true g
        rw [htr] at heq; exact False.elim (Bool.noConfusion heq)
      | tail _ htail =>
        have h1 := ih (acc + 1) htail
        omega

private theorem findIdxList_ge (xs : List A5) (g : A5) (acc : Nat) (hmem : g ∈ xs) :
    acc ≤ findIdxList xs g acc := by
  induction xs generalizing acc with
  | nil => cases hmem
  | cons x rest ih =>
    unfold findIdxList
    cases heq : (x == g) with
    | true =>
      rw [if_pos rfl]; exact Nat.le_refl acc
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases hmem with
      | head =>
        have htr : (g == g) = true := beq_self_eq_true g
        rw [htr] at heq; exact False.elim (Bool.noConfusion heq)
      | tail _ htail =>
        exact Nat.le_trans (Nat.le_succ acc) (ih (acc + 1) htail)

theorem a5IdxNat_lt (g : A5) : a5IdxNat g < 60 := by
  have h1 := findIdxList_lt allA5 g 0 (allA5_complete g)
  rw [card_allA5, Nat.zero_add] at h1
  exact h1

def a5Idx (g : A5) : Fin 60 := ⟨a5IdxNat g, a5IdxNat_lt g⟩

private theorem findIdxList_get (xs : List A5) (g : A5) (acc : Nat) (hmem : g ∈ xs) :
    xs.get ⟨findIdxList xs g acc - acc, by
      have h1 := findIdxList_lt xs g acc hmem
      have h2 := findIdxList_ge xs g acc hmem
      omega⟩ = g := by
  induction xs generalizing acc with
  | nil => cases hmem
  | cons x rest ih =>
    cases heq : (x == g) with
    | true =>
      have hxg : x = g := eq_of_beq heq
      have hf : findIdxList (x :: rest) g acc = acc := by
        unfold findIdxList; rw [heq, if_pos rfl]
      have hsub : findIdxList (x :: rest) g acc - acc = 0 := by rw [hf, Nat.sub_self]
      have hfin : (⟨findIdxList (x :: rest) g acc - acc, by
          have h1 := findIdxList_lt (x :: rest) g acc hmem
          have h2 := findIdxList_ge (x :: rest) g acc hmem
          omega⟩ : Fin (x :: rest).length) =
          ⟨0, Nat.zero_lt_succ rest.length⟩ := Fin.ext hsub
      rw [hfin]
      exact hxg
    | false =>
      have htail : g ∈ rest := by
        cases hmem with
        | head =>
          have htr : (g == g) = true := beq_self_eq_true g
          rw [htr] at heq; exact False.elim (Bool.noConfusion heq)
        | tail _ ht => exact ht
      have hf : findIdxList (x :: rest) g acc = findIdxList rest g (acc + 1) := by
        change (if (x == g) = true then acc else findIdxList rest g (acc + 1)) =
               findIdxList rest g (acc + 1)
        rw [heq, if_neg Bool.false_ne_true]
      have hge := findIdxList_ge rest g (acc + 1) htail
      have hsub : findIdxList (x :: rest) g acc - acc = (findIdxList rest g (acc + 1) - (acc + 1)) + 1 := by
        rw [hf]; omega
      have hfin : (⟨findIdxList (x :: rest) g acc - acc, by
          have h1 := findIdxList_lt (x :: rest) g acc hmem
          have h2 := findIdxList_ge (x :: rest) g acc hmem
          omega⟩ : Fin (x :: rest).length) =
          Fin.succ ⟨findIdxList rest g (acc + 1) - (acc + 1), by
            have h1 := findIdxList_lt rest g (acc + 1) htail; omega⟩ := Fin.ext hsub
      rw [hfin]
      exact ih (acc + 1) htail

theorem a5Enum_a5Idx (g : A5) : a5Enum (a5Idx g) = g := by
  unfold a5Enum a5Idx a5IdxNat
  have h := findIdxList_get allA5 g 0 (allA5_complete g)
  have heq : (⟨findIdxList allA5 g 0, card_allA5.symm ▸ a5IdxNat_lt g⟩ : Fin allA5.length) =
      ⟨findIdxList allA5 g 0 - 0, by
        have h1 := findIdxList_lt allA5 g 0 (allA5_complete g)
        have h2 := findIdxList_ge allA5 g 0 (allA5_complete g)
        omega⟩ := by
    apply Fin.ext; exact (Nat.sub_zero _).symm
  rw [heq]
  exact h

/-- Fast constructive check of `a5Idx (a5Enum i) = i` for all `i : Fin 60`. -/
private def checkIdxEnum (n : Nat) (hn : n ≤ 60) : Bool :=
  match n with
  | 0 => true
  | m + 1 =>
    (a5Idx (a5Enum ⟨m, hn⟩) == ⟨m, hn⟩) && checkIdxEnum m (Nat.le_of_lt hn)

private theorem checkIdxEnum_ok : checkIdxEnum 60 (Nat.le_refl 60) = true := rfl

private theorem checkIdxEnum_sound : ∀ (n : Nat) (hn : n ≤ 60),
    checkIdxEnum n hn = true → ∀ (i : Fin 60), i.val < n → a5Idx (a5Enum i) = i
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero _ hi)
  | m + 1, hn, hok, i, hi => by
    unfold checkIdxEnum at hok
    have hsplit := Bool.and_eq_true _ _ |>.mp hok
    cases (inferInstance : Decidable (i.val = m)) with
    | isTrue him =>
      have hieq : i = ⟨m, hn⟩ := Fin.ext him
      rw [hieq]
      exact eq_of_beq hsplit.1
    | isFalse him =>
      have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) him
      exact checkIdxEnum_sound m (Nat.le_of_lt hn) hsplit.2 i hlt

theorem a5Idx_a5Enum (i : Fin 60) : a5Idx (a5Enum i) = i :=
  checkIdxEnum_sound 60 (Nat.le_refl 60) checkIdxEnum_ok i i.isLt

instance : FiniteSpinorGroup A5 where
  card := 60
  enum := a5Enum
  idx := a5Idx
  enum_idx := a5Enum_a5Idx
  idx_enum := a5Idx_a5Enum
  decEq := inferInstance

/-! ## Part 2: Exact Klein-4 Centralizer, Punctured Obstruction & Global Anomaly on `A₅` -/

/-- Boolean membership test for `V₄ = {1, v₀, v₁, v₂} ⊂ A₅`. -/
def isInV4 (g : A5) : Bool :=
  (g == A5.one) || (g == v4Elts ⟨0, by omega⟩) ||
  (g == v4Elts ⟨1, by omega⟩) || (g == v4Elts ⟨2, by omega⟩)

/-- Fast kernel check that for every `a : Fin 3` and every `g ∈ A₅`,
    `conj g (v4Elts a) = v4Elts a ↔ isInV4 g = true` (i.e. `C_{A₅}(v_a) = V₄`). -/
private def checkCentralizerV4 (n : Nat) (hn : n ≤ 60) : Bool :=
  match n with
  | 0 => true
  | m + 1 =>
    let g := a5Enum ⟨m, hn⟩
    let iv := isInV4 g
    ((conj g (v4Elts ⟨0, by omega⟩) == v4Elts ⟨0, by omega⟩) == iv) &&
    ((conj g (v4Elts ⟨1, by omega⟩) == v4Elts ⟨1, by omega⟩) == iv) &&
    ((conj g (v4Elts ⟨2, by omega⟩) == v4Elts ⟨2, by omega⟩) == iv) &&
    checkCentralizerV4 m (Nat.le_of_lt hn)

private theorem checkCentralizerV4_ok : checkCentralizerV4 60 (Nat.le_refl 60) = true := rfl

private theorem checkCentralizerV4_sound : ∀ (n : Nat) (hn : n ≤ 60),
    checkCentralizerV4 n hn = true →
    ∀ (i : Fin 60), i.val < n → ∀ (a : Fin 3),
      (conj (a5Enum i) (v4Elts a) == v4Elts a) = isInV4 (a5Enum i)
  | 0, _, _, i, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | m + 1, hn, hok, i, hi, a => by
    unfold checkCentralizerV4 at hok
    have h1 := (Bool.and_eq_true _ _).mp hok
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    cases (inferInstance : Decidable (i.val = m)) with
    | isTrue him =>
      have hieq : i = ⟨m, hn⟩ := Fin.ext him
      rw [hieq]
      match a with
      | ⟨0, _⟩ => exact eq_of_beq h3.1
      | ⟨1, _⟩ => exact eq_of_beq h3.2
      | ⟨2, _⟩ => exact eq_of_beq h2.2
    | isFalse him =>
      have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) him
      exact checkCentralizerV4_sound m (Nat.le_of_lt hn) h1.2 i hlt a

theorem a5_centralizer_v4Elts_beq (g : A5) (a : Fin 3) :
    (conj g (v4Elts a) == v4Elts a) = isInV4 g := by
  have h := checkCentralizerV4_sound 60 (Nat.le_refl 60) checkCentralizerV4_ok (a5Idx g) (a5Idx g).isLt a
  rw [a5Enum_a5Idx] at h
  exact h

theorem a5_isInV4_iff (g : A5) :
    isInV4 g = true ↔
      (g = A5.one ∨ g = v4Elts ⟨0, by omega⟩ ∨ g = v4Elts ⟨1, by omega⟩ ∨ g = v4Elts ⟨2, by omega⟩) := by
  unfold isInV4
  constructor
  · intro h
    cases h1 : (g == A5.one) with
    | true => exact Or.inl (eq_of_beq h1)
    | false =>
      rw [h1, Bool.false_or] at h
      cases h2 : (g == v4Elts ⟨0, by omega⟩) with
      | true => exact Or.inr (Or.inl (eq_of_beq h2))
      | false =>
        rw [h2, Bool.false_or] at h
        cases h3 : (g == v4Elts ⟨1, by omega⟩) with
        | true => exact Or.inr (Or.inr (Or.inl (eq_of_beq h3)))
        | false =>
          rw [h3, Bool.false_or] at h
          exact Or.inr (Or.inr (Or.inr (eq_of_beq h)))
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Exact order of `V₄` counted via `sumFin` over `Fin 60`: `|V₄| = 4`. -/
private theorem sumFin_isInV4_eq_four :
    sumFin (n := 60) (fun i => if isInV4 (a5Enum i) then (1 : Int) else 0) = 4 := rfl

/-- Any nonempty tuple `v4Elts ∘ t` in `(V₄ \ {1})^{n+1}` is fixed by `g ∈ A₅` IFF `g ∈ V₄`. -/
theorem a5_v4_conjVec_fix_iff {n : Nat} (t : Fin (n + 1) → Fin 3) (g : A5) :
    conjVec g (fun j => v4Elts (t j)) = (fun j => v4Elts (t j)) ↔ isInV4 g = true := by
  constructor
  · intro hfix
    have h0 : conj g (v4Elts (t ⟨0, Nat.zero_lt_succ n⟩)) = v4Elts (t ⟨0, Nat.zero_lt_succ n⟩) :=
      congrFun hfix ⟨0, Nat.zero_lt_succ n⟩
    rw [← a5_centralizer_v4Elts_beq g (t ⟨0, Nat.zero_lt_succ n⟩), h0]
    exact beq_self_eq_true _
  · intro hiv
    funext j
    have hbeq : (conj g (v4Elts (t j)) == v4Elts (t j)) = true := by
      rw [a5_centralizer_v4Elts_beq, hiv]
    exact eq_of_beq hbeq

/-- Equal parities `(p₀ = p₁ = p₂)` on a nonempty tuple `t : Fin (n + 1) → Fin 3` implies
    `v4Elts ∘ t` is **unobstructed** (`¬ IsObstructedTuple`). -/
theorem a5_v4_equal_parity_unobstructed {n : Nat} (t : Fin (n + 1) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) :
    ¬ IsObstructedTuple (G := A5) (n + 1) (fun j => v4Elts (t j)) := by
  intro ⟨g, hfix, hom⟩
  have hiv := (a5_v4_conjVec_fix_iff t g).mp hfix
  rcases (a5_isInV4_iff g).mp hiv with rfl | rfl | rfl | rfl
  · have h1 : totalOm (G := A5) A5.one (fun j => v4Elts (t j)) = false := totalOm_one _
    rw [h1] at hom; exact Bool.noConfusion hom
  · have h1 := v4_totalOm_eq_xor_other t ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by decide) (by decide) (by decide)
    rw [h1, heq12] at hom
    cases hp : parityCount t ⟨2, by omega⟩ <;> rw [hp] at hom <;> exact Bool.noConfusion hom
  · have h1 := v4_totalOm_eq_xor_other t ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩
      (by decide) (by decide) (by decide)
    rw [h1, heq01, heq12] at hom
    cases hp : parityCount t ⟨2, by omega⟩ <;> rw [hp] at hom <;> exact Bool.noConfusion hom
  · have h1 := v4_totalOm_eq_xor_other t ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      (by decide) (by decide) (by decide)
    rw [h1, heq01] at hom
    cases hp : parityCount t ⟨1, by omega⟩ <;> rw [hp] at hom <;> exact Bool.noConfusion hom

/-- **Universal Centralizer Evaluation (`∀ k ≥ 1`)**:
    For EVERY nonempty unobstructed Klein-4 tuple `t : Fin (n + 1) → Fin 3`,
    the Reynolds 4D spinor state evaluates at `v4Elts ∘ t` to **`4 ≠ 0`**! -/
theorem a5_v4_orbit_state_eval_four {n : Nat} (t : Fin (n + 1) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) :
    spinorOrbitState (G := A5) (fun j => v4Elts (t j)) (fun j => v4Elts (t j)) = 4 := by
  rw [spinorOrbitState_self_eq_centralizer (a5_v4_equal_parity_unobstructed t heq01 heq12)]
  rw [← sumFin_isInV4_eq_four]
  apply sumFin_congr
  intro i
  cases hcond : finFunEqBool (conjVec (a5Enum i) (fun j => v4Elts (t j))) (fun j => v4Elts (t j)) with
  | true =>
    have hfix := (finFunEqBool_true_iff _ _).mp hcond
    have hiv := (a5_v4_conjVec_fix_iff t (a5Enum i)).mp hfix
    rw [hiv]
  | false =>
    cases hiv : isInV4 (a5Enum i) with
    | false => rfl
    | true =>
      have hfix := (a5_v4_conjVec_fix_iff t (a5Enum i)).mpr hiv
      have htr := (finFunEqBool_true_iff _ _).mpr hfix
      rw [hcond] at htr; exact False.elim (Bool.noConfusion htr)

/-- Cyclic shift on `Fin 3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`), providing explicit punctured stabilizers. -/
def nextFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

theorem nextFin3_ne (a : Fin 3) : nextFin3 a ≠ a := by
  revert a; decide

/-- Constructive punctured stabilizer witness for coordinate `j` of a Klein-4 tuple `t`. -/
def v4PuncturedWitness {k : Nat} (t : Fin k → Fin 3) (j : Fin k) : A5 :=
  v4Elts (nextFin3 (t j))

theorem v4PuncturedWitness_fix {k : Nat} (t : Fin k → Fin 3) (j i : Fin k) :
    conj (v4PuncturedWitness t j) (v4Elts (t i)) = v4Elts (t i) :=
  v4Elts_comm (nextFin3 (t j)) (t i)

/-- **Exact Puncture Parity-Flip Theorem (`∀ k ≥ 1`)**:
    For EVERY nonempty unobstructed Klein-4 tuple `t : Fin (n + 1) → Fin 3`,
    deleting ANY single coordinate `j` flips its parity into the `Q₈`-obstructed locus!
    Specifically, `v4PuncturedWitness t j` fixes ALL coordinates and satisfies
    `puncturedOm (v4PuncturedWitness t j) j (v4Elts ∘ t) = true`! -/
theorem v4PuncturedWitness_om {n : Nat} (t : Fin (n + 1) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩)
    (j : Fin (n + 1)) :
    puncturedOm (v4PuncturedWitness t j) j (fun i => v4Elts (t i)) = true := by
  have htot : totalOm (v4PuncturedWitness t j) (fun i => v4Elts (t i)) = false := by
    cases htot' : totalOm (v4PuncturedWitness t j) (fun i => v4Elts (t i)) with
    | false => rfl
    | true =>
      have hfix : conjVec (v4PuncturedWitness t j) (fun i => v4Elts (t i)) = (fun i => v4Elts (t i)) := by
        funext i; exact v4PuncturedWitness_fix t j i
      exact False.elim (a5_v4_equal_parity_unobstructed t heq01 heq12 ⟨v4PuncturedWitness t j, hfix, htot'⟩)
  have hsplit := totalOm_eq_xor_puncturedOm (v4PuncturedWitness t j) j (fun i => v4Elts (t i))
  have homj : SpinorExtension.om (v4PuncturedWitness t j) (v4Elts (t j)) = true := by
    unfold v4PuncturedWitness
    rw [v4Elts_om_ne]
    match t j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  rw [htot, homj] at hsplit
  cases hp : puncturedOm (v4PuncturedWitness t j) j (fun i => v4Elts (t i)) with
  | true => rfl
  | false => rw [hp] at hsplit; exact False.elim (Bool.noConfusion hsplit)

theorem a5_v4_unobstructed_allPuncturedObstructed {n : Nat} (t : Fin (n + 1) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) :
    IsAllPuncturedObstructed (G := A5) (n + 1) (fun j => v4Elts (t j)) := by
  intro j
  refine ⟨v4PuncturedWitness t j, fun i _ => v4PuncturedWitness_fix t j i,
          v4PuncturedWitness_om t heq01 heq12 j⟩

/-- Explicit order-3 element `hActA5 ∈ A₅` whose 4D spinor cocycle evaluates to `true`
    on ALL THREE involutions of `V₄ \ {1}` (`om hActA5 v_a = true` for all `a : Fin 3`)! -/
def hActA5 : A5 := mkA5 0 1 4 1

theorem hActA5_om_v4 (a : Fin 3) : SpinorExtension.om hActA5 (v4Elts a) = true := by
  revert a; decide

/-- **2-Line Universal Odd-`k` Global Anomaly Activity Theorem**:
    For EVERY odd `k = 2 * m + 1` and EVERY tuple `t : Fin (2 * m + 1) → Fin 3` in `V₄ \ {1}`,
    `totalOm hActA5 (v4Elts ∘ t) = true`! -/
theorem a5_v4_odd_totalOm_hActA5 (m : Nat) (t : Fin (2 * m + 1) → Fin 3) :
    totalOm hActA5 (fun j => v4Elts (t j)) = true := by
  unfold totalOm
  have hall : (fun j : Fin (2 * m + 1) => SpinorExtension.om hActA5 (v4Elts (t j))) = (fun _ => true) := by
    funext j; exact hActA5_om_v4 (t j)
  rw [hall]
  exact xorFin_const_odd m true

theorem a5_v4_odd_globallyAnomalyActive (m : Nat) (t : Fin (2 * m + 1) → Fin 3) :
    IsGloballyAnomalyActive (G := A5) (2 * m + 1) (fun j => v4Elts (t j)) :=
  ⟨hActA5, a5_v4_odd_totalOm_hActA5 m t⟩

/-! ### Explicit Universal Concrete Witness Tuples for ALL `k ≥ 2` -/

/-- Explicit unobstructed Klein-4 tuple of odd length `2 * m + 3 ≥ 3`: `(v₀, v₁, v₂, v₀, v₀, ...)`. -/
def v4OddTuple (m : Nat) : Fin (2 * m + 3) → Fin 3 :=
  fun j =>
    match j.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨2, by omega⟩
    | _ => ⟨0, by omega⟩

theorem v4OddTuple_parities (m : Nat) :
    parityCount (v4OddTuple m) ⟨0, by omega⟩ = true ∧
    parityCount (v4OddTuple m) ⟨1, by omega⟩ = true ∧
    parityCount (v4OddTuple m) ⟨2, by omega⟩ = true := by
  have haux : ∀ (a : Fin 3),
      parityCount (v4OddTuple m) a =
      xor (⟨0, by omega⟩ == a) (xor (⟨1, by omega⟩ == a) (xor (⟨2, by omega⟩ == a)
        (xorFin (L := 2 * m) (fun _ => (⟨0, by omega⟩ == a))))) := by
    intro a
    unfold parityCount
    rw [xorFin_cons, xorFin_cons, xorFin_cons]
    have htail : (fun i : Fin (2 * m) =>
        (v4OddTuple m ⟨i.val + 1 + 1 + 1, by omega⟩ == a)) = (fun _ => (⟨0, by omega⟩ == a)) := by
      funext i; rfl
    rw [htail]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [haux ⟨0, by omega⟩, xorFin_const_even]; rfl
  · rw [haux ⟨1, by omega⟩, xorFin_const_even]; rfl
  · rw [haux ⟨2, by omega⟩, xorFin_const_even]; rfl

/-- Explicit unobstructed Klein-4 tuple of even length `2 * m + 2 ≥ 2`: `(v₀, v₀, ..., v₀)`. -/
def v4EvenTuple (m : Nat) : Fin (2 * m + 2) → Fin 3 :=
  fun _ => ⟨0, by omega⟩

theorem v4EvenTuple_parities (m : Nat) :
    parityCount (v4EvenTuple m) ⟨0, by omega⟩ = false ∧
    parityCount (v4EvenTuple m) ⟨1, by omega⟩ = false ∧
    parityCount (v4EvenTuple m) ⟨2, by omega⟩ = false := by
  have h1 : ∀ a : Fin 3, parityCount (v4EvenTuple m) a = false := by
    intro a
    unfold parityCount v4EvenTuple
    exact xorFin_const_even (m + 1) (⟨0, by omega⟩ == a)
  exact ⟨h1 ⟨0, by omega⟩, h1 ⟨1, by omega⟩, h1 ⟨2, by omega⟩⟩

/-- Explicit unobstructed Klein-4 tuple for EVERY `k = m + 2 ≥ 2` (both even AND odd!). -/
def v4AnyKTuple : (m : Nat) → Fin (m + 2) → Fin 3
  | m =>
    if h : m % 2 = 0 then
      fun j => v4EvenTuple (m / 2) ⟨j.val, by omega⟩
    else
      fun j => v4OddTuple (m / 2) ⟨j.val, by omega⟩

private theorem xorFin_cast {a b : Nat} (h : a = b) (f : Fin b → Bool) :
    xorFin (L := a) (fun j => f ⟨j.val, h ▸ j.isLt⟩) = xorFin (L := b) f := by
  subst h; rfl

theorem v4AnyKTuple_equal_parities (m : Nat) :
    parityCount (v4AnyKTuple m) ⟨0, by omega⟩ = parityCount (v4AnyKTuple m) ⟨1, by omega⟩ ∧
    parityCount (v4AnyKTuple m) ⟨1, by omega⟩ = parityCount (v4AnyKTuple m) ⟨2, by omega⟩ := by
  unfold v4AnyKTuple
  cases (inferInstance : Decidable (m % 2 = 0)) with
  | isTrue hev =>
    rw [dif_pos hev]
    have hlen : m + 2 = 2 * (m / 2) + 2 := by omega
    have hpar : ∀ a : Fin 3,
        parityCount (fun j : Fin (m + 2) => v4EvenTuple (m / 2) ⟨j.val, by omega⟩) a =
        parityCount (v4EvenTuple (m / 2)) a := by
      intro a
      unfold parityCount
      exact xorFin_cast hlen (fun j => v4EvenTuple (m / 2) j == a)
    rw [hpar ⟨0, by omega⟩, hpar ⟨1, by omega⟩, hpar ⟨2, by omega⟩]
    rcases v4EvenTuple_parities (m / 2) with ⟨p0, p1, p2⟩
    rw [p0, p1, p2]; exact ⟨rfl, rfl⟩
  | isFalse hodd =>
    rw [dif_neg hodd]
    have hlen : m + 2 = 2 * (m / 2) + 3 := by omega
    have hpar : ∀ a : Fin 3,
        parityCount (fun j : Fin (m + 2) => v4OddTuple (m / 2) ⟨j.val, by omega⟩) a =
        parityCount (v4OddTuple (m / 2)) a := by
      intro a
      unfold parityCount
      exact xorFin_cast hlen (fun j => v4OddTuple (m / 2) j == a)
    rw [hpar ⟨0, by omega⟩, hpar ⟨1, by omega⟩, hpar ⟨2, by omega⟩]
    rcases v4OddTuple_parities (m / 2) with ⟨p0, p1, p2⟩
    rw [p0, p1, p2]; exact ⟨rfl, rfl⟩

/-! ### Explicit `k = 2` Non-Commuting Involution Pair Witness (Weak Punctured Obstruction!) -/

/-- Non-commuting involution `w ∈ C₁₅ \ V₄`. -/
def wC15 : A5 := mkA5 1 1 3 4

/-- Non-commuting involution pair `(v₀, w) ∈ C₁₅²`. -/
def k2NonCommPair : Fin 2 → A5
  | ⟨0, _⟩ => v4Elts ⟨0, by omega⟩
  | ⟨1, _⟩ => wC15

/-- Weak punctured stabilizer for player `0` (fixes `w`, does NOT fix `v₀`, with `om g0 w = true`). -/
def k2PuncG0 : A5 := mkA5 2 0 1 3

/-- Weak punctured stabilizer for player `1` (fixes `v₀`, does NOT fix `w`, with `om g1 v₀ = true`). -/
def k2PuncG1 : A5 := v4Elts ⟨1, by omega⟩

private def checkK2Stab (n : Nat) (hn : n ≤ 60) : Bool :=
  match n with
  | 0 => true
  | m + 1 =>
    let g := a5Enum ⟨m, hn⟩
    let fixes := (conj g (v4Elts ⟨0, by omega⟩) == v4Elts ⟨0, by omega⟩) &&
                 (conj g wC15 == wC15)
    (fixes == (g == A5.one)) && checkK2Stab m (Nat.le_of_lt hn)

private theorem checkK2Stab_ok : checkK2Stab 60 (Nat.le_refl 60) = true := rfl

private theorem checkK2Stab_sound : ∀ (n : Nat) (hn : n ≤ 60),
    checkK2Stab n hn = true →
    ∀ (i : Fin 60), i.val < n →
      ((conj (a5Enum i) (v4Elts ⟨0, by omega⟩) == v4Elts ⟨0, by omega⟩) &&
       (conj (a5Enum i) wC15 == wC15)) = (a5Enum i == A5.one)
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero _ hi)
  | m + 1, hn, hok, i, hi => by
    unfold checkK2Stab at hok
    have hsplit := (Bool.and_eq_true _ _).mp hok
    cases (inferInstance : Decidable (i.val = m)) with
    | isTrue him =>
      have hieq : i = ⟨m, hn⟩ := Fin.ext him
      rw [hieq]; exact eq_of_beq hsplit.1
    | isFalse him =>
      have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) him
      exact checkK2Stab_sound m (Nat.le_of_lt hn) hsplit.2 i hlt

theorem k2NonCommPair_fix_iff (g : A5) :
    conjVec g k2NonCommPair = k2NonCommPair ↔ g = A5.one := by
  constructor
  · intro hfix
    have h0 : conj g (v4Elts ⟨0, by omega⟩) = v4Elts ⟨0, by omega⟩ := congrFun hfix ⟨0, by omega⟩
    have h1 : conj g wC15 = wC15 := congrFun hfix ⟨1, by omega⟩
    have hchk := checkK2Stab_sound 60 (Nat.le_refl 60) checkK2Stab_ok (a5Idx g) (a5Idx g).isLt
    rw [a5Enum_a5Idx, h0, h1, beq_self_eq_true, beq_self_eq_true] at hchk
    exact eq_of_beq hchk.symm
  · intro hg
    rw [hg]; exact conjVec_one _

theorem k2NonCommPair_unobstructed : ¬ IsObstructedTuple (G := A5) 2 k2NonCommPair := by
  intro ⟨g, hfix, hom⟩
  have hg := (k2NonCommPair_fix_iff g).mp hfix
  rw [hg] at hom
  change totalOm (G := A5) SpinorExtension.one k2NonCommPair = true at hom
  rw [totalOm_one] at hom
  exact Bool.noConfusion hom

private theorem k2PuncG0_fixes_wC15 : conj k2PuncG0 wC15 = wC15 := by decide
private theorem k2PuncG1_fixes_v0 : conj k2PuncG1 (v4Elts ⟨0, by omega⟩) = v4Elts ⟨0, by omega⟩ := by decide
private theorem k2PuncG0_om : puncturedOm k2PuncG0 ⟨0, by omega⟩ k2NonCommPair = true := by decide
private theorem k2PuncG1_om : puncturedOm k2PuncG1 ⟨1, by omega⟩ k2NonCommPair = true := by decide

theorem k2NonCommPair_allPuncturedObstructed :
    IsAllPuncturedObstructed (G := A5) 2 k2NonCommPair := by
  intro j
  match j with
  | ⟨0, _⟩ =>
    refine ⟨k2PuncG0, ?_, k2PuncG0_om⟩
    intro i hi
    match i with
    | ⟨0, _⟩ => exact False.elim (hi rfl)
    | ⟨1, _⟩ => exact k2PuncG0_fixes_wC15
  | ⟨1, _⟩ =>
    refine ⟨k2PuncG1, ?_, k2PuncG1_om⟩
    intro i hi
    match i with
    | ⟨0, _⟩ => exact k2PuncG1_fixes_v0
    | ⟨1, _⟩ => exact False.elim (hi rfl)

theorem k2NonCommPair_globallyAnomalyActive :
    IsGloballyAnomalyActive (G := A5) 2 k2NonCommPair :=
  ⟨v4Elts ⟨0, by omega⟩, by decide⟩

private theorem sumFin_isOne_eq_one :
    sumFin (n := 60) (fun i => if a5Enum i == A5.one then (1 : Int) else 0) = 1 := rfl

theorem k2NonCommPair_orbit_state_eval_one :
    spinorOrbitState (G := A5) k2NonCommPair k2NonCommPair = 1 := by
  rw [spinorOrbitState_self_eq_centralizer k2NonCommPair_unobstructed]
  calc sumFin (n := 60) (fun i =>
        if finFunEqBool (conjVec (a5Enum i) k2NonCommPair) k2NonCommPair then (1 : Int) else 0)
      = sumFin (n := 60) (fun i => if a5Enum i == A5.one then (1 : Int) else 0) := by
        apply sumFin_congr
        intro i
        cases hcond : finFunEqBool (conjVec (a5Enum i) k2NonCommPair) k2NonCommPair with
        | true =>
          have hfix := (finFunEqBool_true_iff _ _).mp hcond
          have hg := (k2NonCommPair_fix_iff (a5Enum i)).mp hfix
          rw [hg, beq_self_eq_true]
        | false =>
          cases h1 : (a5Enum i == A5.one) with
          | false => rfl
          | true =>
            have hg := eq_of_beq h1
            have htr := (finFunEqBool_true_iff _ _).mpr ((k2NonCommPair_fix_iff (a5Enum i)).mpr hg)
            rw [hcond] at htr; exact False.elim (Bool.noConfusion htr)
    _ = 1 := sumFin_isOne_eq_one

/-! ## Part 3: Six Kernel-Verified Non-Cauchy–Schwarz Landmark Theorems on `A₅` -/

/-- **LANDMARK 1 (All-Odd-`k` Unbounded Mixed Gauge-NOF Impossibility, ZERO Cauchy–Schwarz)**:
    For EVERY odd `k = 2 * m + 3 ≥ 3`, EVERY unobstructed Klein-4 tuple `t : Fin (2 * m + 3) → Fin 3`
    (all `(3^k - 3)/4` of them!), and EVERY rank `R : Nat`:
    - `Ψ := spinorOrbitState (v4Elts ∘ t)` lies in `𝒜_1^spin(A₅, k)`,
    - `Ψ (v4Elts ∘ t) = 4 ≠ 0`,
    - YET **NO** unbounded mixed (bosonic + spinorial) `GaugeNOFkSum A5 (2 * m + 3) R` of ANY size `R`
      can represent `Ψ`! -/
theorem a5_all_odd_k_gaugeNOFk_impossible_universal (m R : Nat)
    (t : Fin (2 * m + 3) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) :
    let v := fun j : Fin (2 * m + 3) => v4Elts (t j)
    let Ψ := spinorOrbitState (G := A5) v
    IsSpinorial (2 * m + 3) Ψ ∧
    Ψ v = 4 ∧
    ¬ ∃ S : GaugeNOFkSum A5 (2 * m + 3) R, ∀ x, evalGaugeSum S x = Ψ x := by
  intro v Ψ
  have hspin : IsSpinorial (2 * m + 3) Ψ := spinorOrbitState_isSpinorial v
  have hval : Ψ v = 4 := a5_v4_orbit_state_eval_four t heq01 heq12
  have hobs : IsAllPuncturedObstructed (G := A5) (2 * m + 3) v :=
    a5_v4_unobstructed_allPuncturedObstructed t heq01 heq12
  have hact : IsGloballyAnomalyActive (G := A5) (2 * m + 3) v :=
    a5_v4_odd_globallyAnomalyActive (m + 1) t
  have hnz : Ψ v ≠ 0 := by rw [hval]; decide
  exact ⟨hspin, hval, gaugeNOFk_sum_impossible_universal hspin hobs hact hnz⟩

/-- Explicit concrete instantiation of Landmark 1 for EVERY odd `k = 2 * m + 3 ≥ 3`. -/
theorem a5_odd_k_explicit_gaugeNOFk_impossible (m R : Nat) :
    let v := fun j : Fin (2 * m + 3) => v4Elts (v4OddTuple m j)
    let Ψ := spinorOrbitState (G := A5) v
    IsSpinorial (2 * m + 3) Ψ ∧
    Ψ v = 4 ∧
    ¬ ∃ S : GaugeNOFkSum A5 (2 * m + 3) R, ∀ x, evalGaugeSum S x = Ψ x := by
  rcases v4OddTuple_parities m with ⟨p0, p1, p2⟩
  exact a5_all_odd_k_gaugeNOFk_impossible_universal m R (v4OddTuple m)
    (p0.trans p1.symm) (p1.trans p2.symm)

/-- **LANDMARK 2 (`k = 2` Unbounded Mixed Gauge-NOF & Non-Linear Proof-DAG Impossibility)**:
    Via the non-commuting involution pair `(v₀, w) ∈ C₁₅²`, even at `k = 2` (where even-`k`
    pure spinorial cylinders exist!), NO unbounded mixed `GaugeNOFkSum` of ANY size `R` —
    and NO odd-parity non-linear `GaugeNOFDAG` of ANY size `N` — can represent
    `Ψ := spinorOrbitState k2NonCommPair` (which satisfies `Ψ k2NonCommPair = 1 ≠ 0`)! -/
theorem a5_k2_gaugeNOFk_impossible (R N : Nat) :
    let Ψ := spinorOrbitState (G := A5) k2NonCommPair
    IsSpinorial 2 Ψ ∧
    Ψ k2NonCommPair = 1 ∧
    (¬ ∃ S : GaugeNOFkSum A5 2 R, ∀ x, evalGaugeSum S x = Ψ x) ∧
    (¬ ∃ (D : GaugeNOFDAG A5 2 N) (r : Fin N), D.parity r = true ∧ ∀ x, gaugeDagEval D r x = Ψ x) := by
  intro Ψ
  have hspin : IsSpinorial 2 Ψ := spinorOrbitState_isSpinorial k2NonCommPair
  have hval : Ψ k2NonCommPair = 1 := k2NonCommPair_orbit_state_eval_one
  have hnz : Ψ k2NonCommPair ≠ 0 := by rw [hval]; decide
  exact ⟨hspin, hval,
    gaugeNOFk_sum_impossible_universal hspin k2NonCommPair_allPuncturedObstructed
      k2NonCommPair_globallyAnomalyActive hnz,
    algDag_gaugeNOFk_impossibility k2NonCommPair_allPuncturedObstructed
      k2NonCommPair_globallyAnomalyActive hnz⟩

/-- **LANDMARK 3 (All-Even-`k` Pure-Spinor Gauge-NOF Impossibility, ZERO Cauchy–Schwarz)**:
    For EVERY even `k = 2 * m + 2 ≥ 2`, EVERY unobstructed Klein-4 tuple `t : Fin (2 * m + 2) → Fin 3`
    (all `(3^k + 3)/4` of them!), and EVERY rank `R : Nat`:
    `Ψ := spinorOrbitState (v4Elts ∘ t)` lies in `𝒜_1^spin(A₅, k)` with `Ψ (v4Elts ∘ t) = 4 ≠ 0`,
    YET NO unbounded `GaugeNOFkSum` of ANY size `R` whose cylinders each contain `≥ 1` spinorial
    player (in particular, ANY linear combination of purely spinorial even-`k` cylinders!) can
    represent `Ψ`! -/
theorem a5_all_even_k_pure_spinor_gaugeNOFk_impossible_universal (m R : Nat)
    (t : Fin (2 * m + 2) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) :
    let v := fun j : Fin (2 * m + 2) => v4Elts (t j)
    let Ψ := spinorOrbitState (G := A5) v
    IsSpinorial (2 * m + 2) Ψ ∧
    Ψ v = 4 ∧
    ¬ ∃ S : GaugeNOFkSum A5 (2 * m + 2) R,
        (∀ r : Fin R, ∃ j : Fin (2 * m + 2), (S.cyl r).charge j = true) ∧
        (∀ x, evalGaugeSum S x = Ψ x) := by
  intro v Ψ
  have hspin : IsSpinorial (2 * m + 2) Ψ := spinorOrbitState_isSpinorial v
  have hval : Ψ v = 4 := a5_v4_orbit_state_eval_four t heq01 heq12
  have hobs : IsAllPuncturedObstructed (G := A5) (2 * m + 2) v :=
    a5_v4_unobstructed_allPuncturedObstructed t heq01 heq12
  have hnz : Ψ v ≠ 0 := by rw [hval]; decide
  exact ⟨hspin, hval, gaugeNOFk_pure_spinor_sum_impossible_universal hobs hnz⟩

/-- **LANDMARK 4 (All-Odd-`k` Non-Linear Proof-DAG + Gauge-NOF Impossibility, Unrestricted Repeated Squaring)**:
    For EVERY odd `k = 2 * m + 3 ≥ 3`, EVERY unobstructed Klein-4 tuple `t`, and EVERY DAG size `N`:
    even allowing arbitrary non-linear Hadamard multiplication, repeated squaring, and DAG lemma reuse,
    NO odd-parity `GaugeNOFDAG` of ANY size `N` can represent `Ψ := spinorOrbitState (v4Elts ∘ t)`! -/
theorem a5_all_odd_k_nonlinear_dag_gaugeNOFk_impossible_universal (m N : Nat)
    (t : Fin (2 * m + 3) → Fin 3)
    (heq01 : parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩)
    (heq12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) :
    let v := fun j : Fin (2 * m + 3) => v4Elts (t j)
    let Ψ := spinorOrbitState (G := A5) v
    IsSpinorial (2 * m + 3) Ψ ∧
    Ψ v = 4 ∧
    ¬ ∃ (D : GaugeNOFDAG A5 (2 * m + 3) N) (r : Fin N),
        D.parity r = true ∧ (∀ x, gaugeDagEval D r x = Ψ x) := by
  intro v Ψ
  have hspin : IsSpinorial (2 * m + 3) Ψ := spinorOrbitState_isSpinorial v
  have hval : Ψ v = 4 := a5_v4_orbit_state_eval_four t heq01 heq12
  have hobs : IsAllPuncturedObstructed (G := A5) (2 * m + 3) v :=
    a5_v4_unobstructed_allPuncturedObstructed t heq01 heq12
  have hact : IsGloballyAnomalyActive (G := A5) (2 * m + 3) v :=
    a5_v4_odd_globallyAnomalyActive (m + 1) t
  have hnz : Ψ v ≠ 0 := by rw [hval]; decide
  exact ⟨hspin, hval, algDag_gaugeNOFk_impossibility hobs hact hnz⟩

/-- **LANDMARK 5A (Quantitative Non-Cauchy–Schwarz `+k`-Exponent Amplification for ALL `k ≥ 2`)**:
    For EVERY `k = m + 2 ≥ 2` (BOTH even and odd `k`!), EVERY scale `M`, defect `δ`, rank `R`,
    and EVERY **COMPLETELY ARBITRARY (NON-EQUIVARIANT!)** `k`-party NOF decomposition `D` of
    `M^k · Ψ_k` whose players have punctured spinor defect `≤ δ` at `v_k := v4Elts ∘ v4AnyKTuple m`:
    $$4 \cdot (2 M)^k \le W(D) \cdot \delta^k.$$
    ZERO Cauchy–Schwarz! ZERO `1/2^k` loss! The player count `k` sits in the **positive exponent**! -/
theorem a5_nonCS_exp_k_amplification_all_k (m M δ R : Nat)
    (D : GenNOFkDecomp A5 (m + 2) R (fun x =>
      (M ^ (m + 2) : Int) * spinorOrbitState (G := A5) (fun j => v4Elts (v4AnyKTuple m j)) x))
    (hdef : ∀ (r : Fin R) (j : Fin (m + 2)),
      puncturedSpinorDefect ((D.cyl r).F j) j (v4PuncturedWitness (v4AnyKTuple m) j)
        (fun i => v4Elts (v4AnyKTuple m i)) ≤ δ) :
    4 * (2 * M) ^ (m + 2) ≤ genDecompWeight D * δ ^ (m + 2) := by
  rcases v4AnyKTuple_equal_parities m with ⟨heq01, heq12⟩
  have hval := a5_v4_orbit_state_eval_four (v4AnyKTuple m) heq01 heq12
  have hbound := nonCS_scaled_spinor_defect_exp_k (G := A5) M D
    (v4PuncturedWitness (v4AnyKTuple m))
    (fun j i _ => v4PuncturedWitness_fix (v4AnyKTuple m) j i)
    (fun j => v4PuncturedWitness_om (v4AnyKTuple m) heq01 heq12 j)
    δ hdef
  rw [hval] at hbound
  change (2 * M) ^ (m + 2) * 4 ≤ genDecompWeight D * δ ^ (m + 2) at hbound
  rw [Nat.mul_comm] at hbound
  exact hbound

private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue hle => exact hle
  | isFalse hgt =>
    have hlt : b + 1 ≤ a := Nat.lt_of_not_le hgt
    have hmul : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Explicit concrete corollary of Landmark 5A at `M = 2, δ = 2` (allowing 50% gauge-symmetry
    violation on EVERY player — genuinely nonzero player values `±1` at `v_k`!):
    **`4 * 2 ^ k ≤ W(D)` FOR EVERY `k = m + 2 ≥ 2`!** -/
theorem a5_nonCS_exp_2powk_half_defect_all_k (m R : Nat)
    (D : GenNOFkDecomp A5 (m + 2) R (fun x =>
      ((2 : Int) ^ (m + 2)) * spinorOrbitState (G := A5) (fun j => v4Elts (v4AnyKTuple m j)) x))
    (hdef : ∀ (r : Fin R) (j : Fin (m + 2)),
      puncturedSpinorDefect ((D.cyl r).F j) j (v4PuncturedWitness (v4AnyKTuple m) j)
        (fun i => v4Elts (v4AnyKTuple m i)) ≤ 2) :
    4 * 2 ^ (m + 2) ≤ genDecompWeight D := by
  have h := a5_nonCS_exp_k_amplification_all_k m 2 2 R D hdef
  have h4 : (2 * 2) ^ (m + 2) = 2 ^ (m + 2) * 2 ^ (m + 2) := Nat.mul_pow 2 2 (m + 2)
  rw [h4, ← Nat.mul_assoc] at h
  have hpos : 0 < 2 ^ (m + 2) := by
    clear h h4 D hdef
    induction (m + 2) with
    | zero => exact Nat.zero_lt_one
    | succ t ih => rw [Nat.pow_succ]; omega
  exact nat_le_of_mul_le_mul_right h hpos

/-- **LANDMARK 5B (Quantitative Non-Cauchy–Schwarz Mixed Bosonic + Spinorial Tradeoff, ALL Odd `k ≥ 3`)**:
    For EVERY odd `k = 2 * m + 3 ≥ 3`, EVERY **COMPLETELY ARBITRARY (NON-EQUIVARIANT!)**
    `k`-party NOF decomposition `D` of `Ψ_k` partitioned arbitrarily via `isSpin : Fin R → Bool`
    into approximate-bosonic (`δB`) and approximate-spinorial (`δS`) cylinders:
    $$8 \cdot 2^k \le 2^k \cdot W_B(D) \cdot \delta_B + 2 \cdot W_S(D) \cdot \delta_S^k.$$ -/
theorem a5_nonCS_mixed_tradeoff_all_odd_k (m R δB δS : Nat)
    (D : GenNOFkDecomp A5 (2 * m + 3) R
      (spinorOrbitState (G := A5) (fun j => v4Elts (v4OddTuple m j))))
    (isSpin : Fin R → Bool)
    (hbos : ∀ r : Fin R, isSpin r = false →
      (evalGenCyl (D.cyl r) (fun j => v4Elts (v4OddTuple m j)) -
       evalGenCyl (D.cyl r) (conjVec hActA5 (fun j => v4Elts (v4OddTuple m j)))).natAbs ≤ δB)
    (hspinV : ∀ r : Fin R, isSpin r = true → ∀ j : Fin (2 * m + 3),
      puncturedSpinorDefect ((D.cyl r).F j) j (v4PuncturedWitness (v4OddTuple m) j)
        (fun i => v4Elts (v4OddTuple m i)) ≤ δS)
    (hspinHV : ∀ r : Fin R, isSpin r = true → ∀ j : Fin (2 * m + 3),
      puncturedSpinorDefect ((D.cyl r).F j) j (conj hActA5 (v4PuncturedWitness (v4OddTuple m) j))
        (conjVec hActA5 (fun i => v4Elts (v4OddTuple m i))) ≤ δS) :
    let WB := sumFinNat (fun r => if isSpin r then 0 else (D.coeff r).natAbs)
    let WS := sumFinNat (fun r => if isSpin r then (D.coeff r).natAbs else 0)
    8 * 2 ^ (2 * m + 3) ≤ 2 ^ (2 * m + 3) * WB * δB + 2 * WS * δS ^ (2 * m + 3) := by
  intro WB WS
  rcases v4OddTuple_parities m with ⟨p0, p1, p2⟩
  have heq01 := p0.trans p1.symm
  have heq12 := p1.trans p2.symm
  have hval := a5_v4_orbit_state_eval_four (v4OddTuple m) heq01 heq12
  have h := nonCS_mixed_bosonic_spinorial_tradeoff (G := A5)
    (spinorOrbitState_isSpinorial (fun j => v4Elts (v4OddTuple m j))) D
    (a5_v4_odd_totalOm_hActA5 (m + 1) (v4OddTuple m))
    (v4PuncturedWitness (v4OddTuple m))
    (fun j i _ => v4PuncturedWitness_fix (v4OddTuple m) j i)
    (fun j => v4PuncturedWitness_om (v4OddTuple m) heq01 heq12 j)
    isSpin δB δS hbos hspinV hspinHV
  dsimp only at h
  have hval4 : (spinorOrbitState (G := A5) (fun j => v4Elts (v4OddTuple m j))
      (fun j => v4Elts (v4OddTuple m j))).natAbs = 4 := by
    rw [hval]; rfl
  have hlhs : 8 * 2 ^ (2 * m + 3) =
      2 * (2 ^ (2 * m + 3) * (spinorOrbitState (G := A5) (fun j => v4Elts (v4OddTuple m j))
        (fun j => v4Elts (v4OddTuple m j))).natAbs) := by
    rw [hval4, Nat.mul_comm (2 ^ (2 * m + 3)) 4, ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.le_of_eq hlhs) h

/-- **LANDMARK 6 (Exact Abelian vs Non-Solvable `A₅` Non-Cauchy–Schwarz Structural Separation)**:
    - On **EVERY** abelian `SpinorExtension H` (trivial conjugation `∀ g x, conj g x = x`),
      the set of simultaneously unobstructed AND globally-anomaly-active tuples is
      **IDENTICALLY EMPTY** for ALL `k : Nat`!
    - On **non-solvable `A₅ = PSL(2, 5)`**, for EVERY odd `k = 2 * m + 3 ≥ 3`, the exact count
      of unobstructed Klein-4 tuples satisfies `4 * U(2m+3) = 3^(2m+3) - 3 > 0`, AND every one
      is simultaneously unobstructed (`Ψ(v) = 4 ≠ 0`), all-punctured-obstructed, and globally
      anomaly-active — yielding total impossibility for unbounded `GaugeNOFkSum`s AND non-linear
      `GaugeNOFDAG`s with unrestricted repeated squaring! -/
theorem abelian_vs_A5_nonCS_structural_separation :
    (∀ (H : Type) [SpinorExtension H], (∀ g x : H, conj g x = x) →
      ∀ (k : Nat) (st : Fin k → H),
        ¬ (¬ IsObstructedTuple k st ∧ IsGloballyAnomalyActive k st)) ∧
    (∀ m R N : Nat,
      4 * v4UnobstructedCount (2 * m + 3) = intPow 3 (2 * m + 3) - 3 ∧
      let v := fun j : Fin (2 * m + 3) => v4Elts (v4OddTuple m j)
      let Ψ := spinorOrbitState (G := A5) v
      ¬ IsObstructedTuple (G := A5) (2 * m + 3) v ∧
      IsAllPuncturedObstructed (G := A5) (2 * m + 3) v ∧
      IsGloballyAnomalyActive (G := A5) (2 * m + 3) v ∧
      Ψ v = 4 ∧
      (¬ ∃ S : GaugeNOFkSum A5 (2 * m + 3) R, ∀ x, evalGaugeSum S x = Ψ x) ∧
      (¬ ∃ (D : GaugeNOFDAG A5 (2 * m + 3) N) (r : Fin N),
          D.parity r = true ∧ ∀ x, gaugeDagEval D r x = Ψ x)) := by
  constructor
  · intro H _ hab k st ⟨hunob, hact⟩
    exact abelian_trivial_conj_no_unobstructed_globally_active hab hunob hact
  · intro m R N
    rcases v4OddTuple_parities m with ⟨p0, p1, p2⟩
    have heq01 := p0.trans p1.symm
    have heq12 := p1.trans p2.symm
    have hcnt := (a5_V4_obstructed_count_universal (2 * m + 3)).2
    have hneg : intPow (-1) (2 * m + 3) = -1 := by
      have hev : ∀ t : Nat, intPow (-1) (2 * t) = 1 := by
        intro t
        induction t with
        | zero => rfl
        | succ s ih =>
          change intPow (-1) (2 * s) * (-1) * (-1) = 1
          rw [ih]; rfl
      change intPow (-1) (2 * (m + 1)) * (-1) = -1
      rw [hev (m + 1)]; rfl
    rw [hneg] at hcnt
    have hcnt' : 4 * v4UnobstructedCount (2 * m + 3) = intPow 3 (2 * m + 3) - 3 := by omega
    have hland1 := a5_all_odd_k_gaugeNOFk_impossible_universal m R (v4OddTuple m) heq01 heq12
    have hland4 := a5_all_odd_k_nonlinear_dag_gaugeNOFk_impossible_universal m N (v4OddTuple m) heq01 heq12
    refine ⟨hcnt',
      a5_v4_equal_parity_unobstructed (v4OddTuple m) heq01 heq12,
      a5_v4_unobstructed_allPuncturedObstructed (v4OddTuple m) heq01 heq12,
      a5_v4_odd_globallyAnomalyActive (m + 1) (v4OddTuple m),
      hland1.2.1, hland1.2.2, hland4.2.2⟩

end A5NonCSWitnesses
end TetrahedralSkewBraces
