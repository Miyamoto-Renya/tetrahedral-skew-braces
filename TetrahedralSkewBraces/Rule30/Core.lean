/-!
# Shared Constructive Core Utilities for Rule 30 Aperiodicity & Arctic Theory

Zero-dependency constructive helpers shared across `Rule30.Aperiodicity` and `Rule30.Arctic`:
- Bounded constructive search (`findTrueUpto`, `findTrueUpto_none`, `findTrueUpto_some`, `findTrueUpto_some_min`)
- Exhaustive Boolean list quantifier soundness (`list_all_bool_spec`)
- Parity helper (`isOddNat`, `isOddNat_succ`)
- Period-8 phase clock (`nextPh8`, `nextPh8_val_mod`, `ph8OfNat`, `ph8OfNat_add8`, `ph8OfNat_eq_mod`, `ph8OfNat_succ_eq`)

Pure Lean 4.16.0 core: zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace Rule30Core

/-- Constructive bounded search returning the smallest `k ≤ n` with `f k = true`, if any. -/
def findTrueUpto (f : Nat → Bool) : Nat → Option Nat
  | 0 => if f 0 then some 0 else none
  | n + 1 =>
    match findTrueUpto f n with
    | some k => some k
    | none => if f (n + 1) then some (n + 1) else none

theorem findTrueUpto_none (f : Nat → Bool) :
    ∀ n : Nat, findTrueUpto f n = none → ∀ s ≤ n, f s = false
  | 0, h, s, hs => by
    have hs0 : s = 0 := by omega
    subst hs0
    unfold findTrueUpto at h
    cases hf : f 0 with
    | false => rfl
    | true => rw [hf, if_pos rfl] at h; exact False.elim (Option.noConfusion h)
  | n + 1, h, s, hs => by
    unfold findTrueUpto at h
    cases hrec : findTrueUpto f n with
    | some k => rw [hrec] at h; exact False.elim (Option.noConfusion h)
    | none =>
      rw [hrec] at h
      cases hf : f (n + 1) with
      | true => rw [hf, if_pos rfl] at h; exact False.elim (Option.noConfusion h)
      | false =>
        cases (inferInstance : Decidable (s = n + 1)) with
        | isTrue heq => rw [heq, hf]
        | isFalse hne => exact findTrueUpto_none f n hrec s (by omega)

theorem findTrueUpto_some_min (f : Nat → Bool) :
    ∀ (n k : Nat), findTrueUpto f n = some k → k ≤ n ∧ f k = true ∧ (∀ j : Nat, j < k → f j = false)
  | 0, k, h => by
    unfold findTrueUpto at h
    cases hf : f 0 with
    | false => rw [hf, if_neg Bool.false_ne_true] at h; exact False.elim (Option.noConfusion h)
    | true =>
      rw [hf, if_pos rfl] at h
      have hk : 0 = k := Option.some.inj h
      subst hk; exact ⟨Nat.le_refl 0, hf, fun j hj => False.elim (by omega)⟩
  | n + 1, k, h => by
    unfold findTrueUpto at h
    cases hrec : findTrueUpto f n with
    | some j =>
      rw [hrec] at h
      have hjk : j = k := Option.some.inj h
      subst hjk
      rcases findTrueUpto_some_min f n j hrec with ⟨hjle, hj, hmin⟩
      exact ⟨Nat.le_succ_of_le hjle, hj, hmin⟩
    | none =>
      rw [hrec] at h
      cases hf : f (n + 1) with
      | false => rw [hf, if_neg Bool.false_ne_true] at h; exact False.elim (Option.noConfusion h)
      | true =>
        rw [hf, if_pos rfl] at h
        have hk : n + 1 = k := Option.some.inj h
        subst hk
        exact ⟨Nat.le_refl _, hf, fun j hj => findTrueUpto_none f n hrec j (by omega)⟩

theorem findTrueUpto_some (f : Nat → Bool) (n k : Nat) (h : findTrueUpto f n = some k) :
    k ≤ n ∧ f k = true :=
  let ⟨h1, h2, _⟩ := findTrueUpto_some_min f n k h
  ⟨h1, h2⟩

/-- Soundness of universal quantification via `[false, true].all`. -/
theorem list_all_bool_spec (p : Bool → Bool) (h : ([false, true].all p) = true) (b : Bool) :
    p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b with
  | false => exact h.1
  | true => exact h.2

/-- Constructive odd-parity predicate on `Nat`. -/
def isOddNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOddNat n

theorem isOddNat_succ : ∀ n : Nat, isOddNat (n + 1) = !(isOddNat n)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => isOddNat_succ n

/-- Successor on `Fin 8` modulo 8. -/
def nextPh8 (ph : Fin 8) : Fin 8 :=
  match ph.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨7, by decide⟩
  | _ => ⟨0, by decide⟩

theorem nextPh8_val_mod (ph : Fin 8) : (nextPh8 ph).val = (ph.val + 1) % 8 := by
  revert ph; decide

/-- Period-8 phase clock `n ↦ n mod 8` as `Fin 8`. -/
def ph8OfNat : Nat → Fin 8
  | 0 => ⟨0, by decide⟩
  | n + 1 => nextPh8 (ph8OfNat n)

theorem ph8OfNat_succ_eq (n : Nat) : ph8OfNat (n + 1) = nextPh8 (ph8OfNat n) := rfl

theorem ph8OfNat_add8 (n : Nat) : ph8OfNat (n + 8) = ph8OfNat n := by
  have h8 : ∀ ph : Fin 8,
      (nextPh8 (nextPh8 (nextPh8 (nextPh8 (nextPh8 (nextPh8 (nextPh8 (nextPh8 ph)))))))).val = ph.val := by
    intro ph
    repeat rw [nextPh8_val_mod]
    have hlt := ph.isLt
    omega
  have heq : n + 8 = (((((((n + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by omega
  rw [heq, ph8OfNat_succ_eq, ph8OfNat_succ_eq, ph8OfNat_succ_eq, ph8OfNat_succ_eq,
      ph8OfNat_succ_eq, ph8OfNat_succ_eq, ph8OfNat_succ_eq, ph8OfNat_succ_eq]
  exact Fin.ext (h8 (ph8OfNat n))

theorem ph8OfNat_eq_mod (n : Nat) : ph8OfNat n = ⟨n % 8, Nat.mod_lt n (by decide)⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [ph8OfNat_succ_eq, ih]
    apply Fin.ext
    rw [nextPh8_val_mod]
    dsimp only
    omega

end Rule30Core
end TetrahedralSkewBraces
