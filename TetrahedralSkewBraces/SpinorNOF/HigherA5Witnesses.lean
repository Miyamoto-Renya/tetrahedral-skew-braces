import TetrahedralSkewBraces.SpinorNOF.HigherNOF
import TetrahedralSkewBraces.SpinorNOF.A5Witnesses

/-!
  TetrahedralSkewBraces/HigherA5Witnesses.lean

  Kernel-Verified Higher-Order (`k = 4` AND Universal `∀ k ≥ 2, ∀ n : Nat`)
  Solvable (`Q₄ ⊂ A₄`) vs Non-Solvable (`A₅ = PSL(2, 5)`) 4D Spinor NOF Phase Transitions,
  in PURE Lean 4.16.0 core (no Mathlib, zero sorry, zero custom axioms,
  zero Classical.choice, zero native_decide).

  Landmark Theorems Verified by the Lean 4.16.0 Kernel:
  1. **Universal `∀ k ≥ 3` Collapse of Solvable `Q₄ ⊂ A₄` (`q4BraidK_all_k_collapse`)**:
     We prove that `q4Conj` is `𝔽₂`-linear on `𝔽₂²` (`q4Bit0`, `q4Bit1`) and `q4Om` has exact
     `𝔽₂`-algebraic degree 2 (`u₀ ⊕ u₁ ⊕ v₀ ⊕ v₁ ⊕ u₀v₁ ⊕ u₁v₀`). Consequently, even though
     `q4Om` is a genuine non-coboundary quandle 2-cocycle (`q4Om_not_coboundary`), its
     `(k - 1)`-triple-point 4D braid `q4BraidK` collapses to `DK k ≡ false` and NOF-`k` rank 1
     (`IsNOFkFactorizable`) for EVERY SINGLE `k ≥ 3` (including `k = 4`: `q4Braid4_nof4_factorizable`)!
  2. **Explicit `k = 4` (`C₁₅⁴ ⊂ A₅⁴`) Gowers-`U⁴` / 4-Party NOF Exponential Lower Bound
     (`a5Braid4_exp_nof4_lower_bound`)**:
     For ALL `n R : Nat` and EVERY 4-party NOF cylinder decomposition `D` of `(a5BraidSignK 2)^{⊗ n}`:
       `2562890625^n ≤ (nofkWeight D)^16 * 2562890623^n`  (where `15⁸ = 2562890625`).
  3. **Universal `∀ k ≥ 2, ∀ n : Nat` `A₅` Iterated-Conjugation 4D Braid Exponential `k`-Party
     NOF Lower Bound (`a5BraidK_all_k_exp_nof_lower_bound`)**:
     Via the kernel-verified **4D Braid Self-Similar Swap Quadruple**
     `(x₀, x₁, y₀, y₁) = (c15Vec 0, c15Vec 2, c15Vec 4, c15Vec 13)` (icosahedral `D₅` core!)
     and detector `(w₀, w₁) = (c15Vec 0, c15Vec 5)` (jointly generating ALL 60 elements of `A₅`),
     for EVERY `m : Nat` (`k = m + 2 ≥ 2`) and EVERY `n R : Nat`, `D`:
       `¬ IsNOFkFactorizable (a5BraidK m)`,
       `cubeNormSumK (m + 2) 15 (a5BraidSignK m) + 2 ≤ (15^(m + 2))^2`,
       `((15^(m + 2))^2)^n ≤ (nofkWeight D)^(2^(m + 2)) * ((15^(m + 2))^2 - 2)^n`!
  4. **Universal `∀ k ≥ 2, ∀ n : Nat` `A₅` 4D Spinor Sweep Exponential `k`-Party NOF Lower Bound
     (`a5SweepK_all_k_exp_nof_lower_bound`)**:
     Via the order-3 involution braid relation `(g, h) = (c15Vec 0, c15Vec 7)` (`g² = h² = 1`,
     `ghg = hgh`) and detector `(a₁, b₁) = (c15Vec 0, c15Vec 11)`, the `(k - 1)`-triple-point
     4D spinor sweep `a5SweepK` satisfies the exact same unconditional exponential `k`-party NOF
     lower bound for EVERY `k ≥ 2` and EVERY `n : Nat`.
  5. **Grand Unified All-`k` Solvable vs Non-Solvable 4D NOF Phase Transition
     (`solvable_Q4_vs_nonsolvable_A5_all_k_phase_transition`)**.
-/

namespace TetrahedralSkewBraces
namespace HigherA5Witnesses

open SpinorSuperAlgebra
open HigherSpinorNOF
open A5SpinorWitnesses

/-! ## Part 1: Universal `∀ k ≥ 3` Collapse of Solvable `Q₄ ⊂ A₄` (`𝔽₂`-Linear + Degree-2 Proof) -/

/-- Exact 2-bit encoding `(q4Bit0, q4Bit1) : Fin 4 → Bool × Bool` (zero `%`, pure pattern matching). -/
def q4Bit0 (x : Fin 4) : Bool :=
  match x.val with
  | 0 => false | 1 => false | 2 => true | _ => true

def q4Bit1 (x : Fin 4) : Bool :=
  match x.val with
  | 0 => false | 1 => true | 2 => false | _ => true

/-- `q4Conj` is EXACTLY `𝔽₂`-linear in `(q4Bit0, q4Bit1)`! -/
theorem q4Conj_bit0 (x y : Fin 4) :
    q4Bit0 (q4Conj x y) = xor (xor (q4Bit0 x) (q4Bit1 x)) (q4Bit1 y) := by
  revert x y; decide

theorem q4Conj_bit1 (x y : Fin 4) :
    q4Bit1 (q4Conj x y) = xor (xor (q4Bit0 x) (q4Bit0 y)) (q4Bit1 y) := by
  revert x y; decide

/-- `q4Om` has EXACT `𝔽₂`-algebraic degree 2:
    `q4Om x y = x₀ ⊕ x₁ ⊕ y₀ ⊕ y₁ ⊕ (x₀ ∧ y₁) ⊕ (x₁ ∧ y₀)`! -/
theorem q4Om_eq_deg2 (x y : Fin 4) :
    q4Om x y =
      xor (xor (xor (q4Bit0 x) (q4Bit1 x)) (xor (q4Bit0 y) (q4Bit1 y)))
          (xor (q4Bit0 x && q4Bit1 y) (q4Bit1 x && q4Bit0 y)) := by
  revert x y; decide

/-- Predicate: `f : FinVec k 4 → Bool` is an `𝔽₂`-affine function of `(q4Bit0 (v j), q4Bit1 (v j))`. -/
def IsQ4Linear {k : Nat} (f : FinVec k 4 → Bool) : Prop :=
  ∃ (c : Bool) (w0 w1 : Fin k → Bool),
    ∀ v : FinVec k 4,
      f v = xor c (xorFin (fun j : Fin k => xor (w0 j && q4Bit0 (v j)) (w1 j && q4Bit1 (v j))))

private theorem isQ4Linear_xor {k : Nat} {f g : FinVec k 4 → Bool}
    (hf : IsQ4Linear f) (hg : IsQ4Linear g) : IsQ4Linear (fun v => xor (f v) (g v)) := by
  rcases hf with ⟨cf, w0f, w1f, hfeq⟩
  rcases hg with ⟨cg, w0g, w1g, hgeq⟩
  refine ⟨xor cf cg, fun j => xor (w0f j) (w0g j), fun j => xor (w1f j) (w1g j), ?_⟩
  intro v
  dsimp only
  rw [hfeq v, hgeq v, xor_assoc4, ← xorFin_xor]
  congr 1; congr 1; funext j
  cases w0f j <;> cases w0g j <;> cases w1f j <;> cases w1g j <;>
    cases q4Bit0 (v j) <;> cases q4Bit1 (v j) <;> rfl

private theorem xorFin_point {n : Nat} (q : Fin n) (val : Bool) :
    xorFin (fun j : Fin n => if j = q then val else false) = val := by
  have hdiff := xorRange_point_diff
    (f := fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) = q then val else false) else false)
    (g := fun _ => false) (n := n) (p := q.val) q.isLt (by
      intro i hi hne
      dsimp only
      rw [dif_pos hi, if_neg (fun heq => hne (congrArg Fin.val heq))])
  have h0 : xorRange (fun _ => false) n = false := by
    have := xorFin_false (L := n); unfold xorFin at this
    have heq : (fun i => if h : i < n then false else false) = (fun _ => false) := by
      funext i; cases (inferInstance : Decidable (i < n)) with
      | isTrue h => rw [dif_pos h] | isFalse h => rw [dif_neg h]
    rw [heq] at this; exact this
  dsimp only at hdiff
  rw [h0, Bool.xor_false, dif_pos q.isLt, if_pos rfl, Bool.xor_false] at hdiff
  exact hdiff

private theorem isQ4Linear_coord0 {k : Nat} (p : Fin k) :
    IsQ4Linear (fun v : FinVec k 4 => q4Bit0 (v p)) := by
  refine ⟨false, fun j => decide (j = p), fun _ => false, ?_⟩
  intro v
  dsimp only
  rw [Bool.false_xor]
  have h1 : ∀ j : Fin k, xor (decide (j = p) && q4Bit0 (v j)) (false && q4Bit1 (v j)) =
      if j = p then q4Bit0 (v p) else false := by
    intro j
    cases (inferInstance : Decidable (j = p)) with
    | isTrue hjp => subst hjp; simp
    | isFalse hjp => simp [hjp]
  have hfn : (fun j : Fin k => xor (decide (j = p) && q4Bit0 (v j)) (false && q4Bit1 (v j))) =
      (fun j : Fin k => if j = p then q4Bit0 (v p) else false) := funext h1
  rw [hfn]
  exact (xorFin_point p (q4Bit0 (v p))).symm

private theorem isQ4Linear_coord1 {k : Nat} (p : Fin k) :
    IsQ4Linear (fun v : FinVec k 4 => q4Bit1 (v p)) := by
  refine ⟨false, fun _ => false, fun j => decide (j = p), ?_⟩
  intro v
  dsimp only
  rw [Bool.false_xor]
  have h1 : ∀ j : Fin k, xor (false && q4Bit0 (v j)) (decide (j = p) && q4Bit1 (v j)) =
      if j = p then q4Bit1 (v p) else false := by
    intro j
    cases (inferInstance : Decidable (j = p)) with
    | isTrue hjp => subst hjp; simp
    | isFalse hjp => simp [hjp]
  have hfn : (fun j : Fin k => xor (false && q4Bit0 (v j)) (decide (j = p) && q4Bit1 (v j))) =
      (fun j : Fin k => if j = p then q4Bit1 (v p) else false) := funext h1
  rw [hfn]
  exact (xorFin_point p (q4Bit1 (v p))).symm

/-- Any `IsQ4Linear` function has `DK k f ≡ false` for ALL `k ≥ 2`! -/
private theorem isQ4Linear_DK_zero {k : Nat} (hk : 2 ≤ k) {f : FinVec k 4 → Bool}
    (hf : IsQ4Linear f) (a b : FinVec k 4) : DK k f a b = false := by
  rcases hf with ⟨c, w0, w1, hfeq⟩
  have hfun : f = (fun v => xor c (xorFin (fun j : Fin k => xor (w0 j && q4Bit0 (v j)) (w1 j && q4Bit1 (v j))))) :=
    funext hfeq
  rw [hfun, DK_xor, DK_xorFin]
  have hc : DK k (fun _ => c) a b = false :=
    DK_eq_false_of_ignores ⟨0, Nat.lt_of_lt_of_le (by omega) hk⟩ (fun _ _ _ => rfl) a b
  have hall : (fun j : Fin k => DK k (fun v => xor (w0 j && q4Bit0 (v j)) (w1 j && q4Bit1 (v j))) a b) =
      (fun _ => false) := by
    funext j
    exact DK_eq_false_of_one_coord hk j _ (fun v w h => by rw [h]) a b
  rw [hc, hall, xorFin_false]; rfl

/-- The AND of ANY `IsQ4Linear` function with ANY 1-coordinate function has `DK k ≡ false` for ALL `k ≥ 3`! -/
private theorem isQ4Linear_and_coord_DK_zero {k : Nat} (hk : 3 ≤ k) {f : FinVec k 4 → Bool}
    (hf : IsQ4Linear f) (p : Fin k) (g : Fin 4 → Bool) (a b : FinVec k 4) :
    DK k (fun v => f v && g (v p)) a b = false := by
  rcases hf with ⟨c, w0, w1, hfeq⟩
  have hdist_xorFin : ∀ (n : Nat) (h : Fin n → Bool) (u : Bool),
      (xorFin h && u) = xorFin (fun j : Fin n => h j && u) := by
    intro n
    induction n with
    | zero => intro _ u; simp [xorFin, xorRange]
    | succ r ih =>
      intro h u
      rw [xorFin_cons, xorFin_cons, ← ih (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) u]
      cases h ⟨0, Nat.zero_lt_succ r⟩ <;> cases xorFin (fun j : Fin r => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) <;> cases u <;> rfl
  have hfun : (fun v => f v && g (v p)) =
      (fun v => xor (c && g (v p))
                    (xorFin (fun j : Fin k => xor (w0 j && q4Bit0 (v j)) (w1 j && q4Bit1 (v j)) && g (v p)))) := by
    funext v
    rw [hfeq v, ← hdist_xorFin]
    cases c <;> cases xorFin (fun j : Fin k => xor (w0 j && q4Bit0 (v j)) (w1 j && q4Bit1 (v j))) <;>
      cases g (v p) <;> rfl
  rw [hfun, DK_xor, DK_xorFin]
  have hc : DK k (fun v => c && g (v p)) a b = false :=
    DK_eq_false_of_one_coord (Nat.le_trans (by omega) hk) p _ (fun v w h => by rw [h]) a b
  have hall : (fun j : Fin k => DK k (fun v => xor (w0 j && q4Bit0 (v j)) (w1 j && q4Bit1 (v j)) && g (v p)) a b) =
      (fun _ => false) := by
    funext j
    exact DK_eq_false_of_two_coords hk j p _ (fun v w h1 h2 => by rw [h1, h2]) a b
  rw [hc, hall, xorFin_false]; rfl

/-- The `(m + 1)`-triple-point 4D iterated-conjugation braid on solvable `Q₄ ⊂ A₄` (`k = m + 2`). -/
def q4BraidK (m : Nat) (v : FinVec (m + 2) 4) : Bool :=
  braidPhaseK q4Conj q4Om m v

/-- **LANDMARK THEOREM 1 (Universal `∀ k ≥ 3` Collapse of Solvable `Q₄ ⊂ A₄`)**:
    For EVERY `m : Nat` (`k = m + 3 ≥ 3`), the `(k - 1)`-triple-point 4D braid `q4BraidK (m + 1)`
    on solvable `Q₄` satisfies `DK (m + 3) ≡ false` AND `IsNOFkFactorizable` (NOF-`k` rank 1!),
    even though `q4Om` is a genuine non-coboundary quandle 2-cocycle (`q4Om_not_coboundary`)! -/
theorem q4BraidK_all_k_DK_zero :
    ∀ (m : Nat) (a b : FinVec (m + 3) 4), DK (m + 3) (q4BraidK (m + 1)) a b = false := by
  -- Prove for general `n`-step `braidFrom q4Conj q4Om n (s v) (proj v)` where `s : FinVec k 4 → Fin 4`
  -- has `IsQ4Linear` bits and `proj` pulls distinct coordinates of `v`!
  have hgen : ∀ {k : Nat} (hk : 3 ≤ k) (n : Nat)
      (s : FinVec k 4 → Fin 4) (_ : IsQ4Linear (fun v => q4Bit0 (s v))) (_ : IsQ4Linear (fun v => q4Bit1 (s v)))
      (idx : Fin n → Fin k) (a b : FinVec k 4),
      DK k (fun v => braidFrom q4Conj q4Om n (s v) (fun j => v (idx j))) a b = false := by
    intro k hk n
    induction n with
    | zero =>
      intro _ _ _ _ a b
      exact DK_false k a b
    | succ r ih =>
      intro s hs0 hs1 idx a b
      have hfun : (fun v => braidFrom q4Conj q4Om (r + 1) (s v) (fun j => v (idx j))) =
          (fun v => xor (q4Om (s v) (v (idx ⟨0, Nat.zero_lt_succ r⟩)))
                        (braidFrom q4Conj q4Om r (q4Conj (s v) (v (idx ⟨0, Nat.zero_lt_succ r⟩)))
                          (fun j => v (idx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))) := by
        funext v; rfl
      rw [hfun, DK_xor]
      let p0 := idx ⟨0, Nat.zero_lt_succ r⟩
      -- First term `q4Om (s v) (v p0)` has degree ≤ 2 in `(q4Bit0, q4Bit1)` ⇒ `DK k = false`!
      have hterm1 : DK k (fun v => q4Om (s v) (v p0)) a b = false := by
        have hdeg2 : (fun v => q4Om (s v) (v p0)) =
            (fun v => xor (xor (xor (q4Bit0 (s v)) (q4Bit1 (s v))) (xor (q4Bit0 (v p0)) (q4Bit1 (v p0))))
                          (xor (q4Bit0 (s v) && q4Bit1 (v p0)) (q4Bit1 (s v) && q4Bit0 (v p0)))) := by
          funext v; exact q4Om_eq_deg2 (s v) (v p0)
        rw [hdeg2, DK_xor, DK_xor, DK_xor, DK_xor, DK_xor]
        rw [isQ4Linear_DK_zero (Nat.le_trans (by omega) hk) hs0,
            isQ4Linear_DK_zero (Nat.le_trans (by omega) hk) hs1,
            isQ4Linear_DK_zero (Nat.le_trans (by omega) hk) (isQ4Linear_coord0 p0),
            isQ4Linear_DK_zero (Nat.le_trans (by omega) hk) (isQ4Linear_coord1 p0),
            isQ4Linear_and_coord_DK_zero hk hs0 p0 q4Bit1,
            isQ4Linear_and_coord_DK_zero hk hs1 p0 q4Bit0]
        rfl
      -- Next state `q4Conj (s v) (v p0)` is STILL `IsQ4Linear` in both bits!
      have hs0' : IsQ4Linear (fun v => q4Bit0 (q4Conj (s v) (v p0))) := by
        have heq : (fun v => q4Bit0 (q4Conj (s v) (v p0))) =
            (fun v => xor (xor (q4Bit0 (s v)) (q4Bit1 (s v))) (q4Bit1 (v p0))) := by
          funext v; exact q4Conj_bit0 (s v) (v p0)
        rw [heq]; exact isQ4Linear_xor (isQ4Linear_xor hs0 hs1) (isQ4Linear_coord1 p0)
      have hs1' : IsQ4Linear (fun v => q4Bit1 (q4Conj (s v) (v p0))) := by
        have heq : (fun v => q4Bit1 (q4Conj (s v) (v p0))) =
            (fun v => xor (xor (q4Bit0 (s v)) (q4Bit0 (v p0))) (q4Bit1 (v p0))) := by
          funext v; exact q4Conj_bit1 (s v) (v p0)
        rw [heq]; exact isQ4Linear_xor (isQ4Linear_xor hs0 (isQ4Linear_coord0 p0)) (isQ4Linear_coord1 p0)
      have hterm2 := ih (fun v => q4Conj (s v) (v p0)) hs0' hs1'
        (fun j => idx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) a b
      rw [hterm1, hterm2]; rfl
  intro m a b
  exact hgen (k := m + 3) (by omega) (m + 2)
    (fun v => v ⟨0, Nat.zero_lt_succ (m + 2)⟩)
    (isQ4Linear_coord0 ⟨0, Nat.zero_lt_succ (m + 2)⟩)
    (isQ4Linear_coord1 ⟨0, Nat.zero_lt_succ (m + 2)⟩)
    (fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) a b

theorem q4BraidK_all_k_collapse (m : Nat) :
    (∀ a b : FinVec (m + 3) 4, DK (m + 3) (q4BraidK (m + 1)) a b = false) ∧
    IsNOFkFactorizable (q4BraidK (m + 1)) :=
  ⟨q4BraidK_all_k_DK_zero m,
   (nofk_factorizable_iff_DK_zero (⟨0, by omega⟩ : Fin 4) (m + 2) (q4BraidK (m + 1))).2
     (q4BraidK_all_k_DK_zero m)⟩

/-- Explicit `k = 4` corollary for solvable `Q₄`: `D₄ ≡ false` and 4-party NOF rank 1! -/
theorem q4Braid4_nof4_factorizable : IsNOFkFactorizable (q4BraidK 2) :=
  (q4BraidK_all_k_collapse 1).2

theorem q4Braid4_D4_zero : ∀ a b : FinVec 4 4, DK 4 (q4BraidK 2) a b = false :=
  (q4BraidK_all_k_collapse 1).1

/-! ## Part 2: Non-Solvable `A₅` (`C₁₅^k`) 4D Braid Self-Similar Swap Quadruple & All-`k` Lower Bound -/

/-- Genuine `(k - 1)`-triple-point 4D iterated-conjugation braid phase on `C₁₅^k ⊂ A₅^k` (`k = m + 2`). -/
def a5BraidK (m : Nat) (v : FinVec (m + 2) 15) : Bool :=
  braidPhaseK (conj (G := A5)) (SpinorExtension.om (G := A5)) m (fun j => c15Vec (v j))

/-- Sign tensor `(-1)^{a5BraidK m v} ∈ {-1, +1}` on `C₁₅^(m + 2)`. -/
def a5BraidSignK (m : Nat) (v : FinVec (m + 2) 15) : Int :=
  sgnBool (a5BraidK m v)

/-- Kernel-verified **4D Braid Self-Similar Swap Quadruple** in `C₁₅ ⊂ A₅`!
    `x₀ = c15Vec 0`, `x₁ = c15Vec 2`, `y₀ = c15Vec 4`, `y₁ = c15Vec 13`:
    - `conj x₀ y₀ = x₁` (`c15Vec 2`)
    - `conj x₀ y₁ = conj x₁ y₀` (both `= c15Vec 9`, exact diagonal cancellation!)
    - `conj x₁ y₁ = x₀` (`c15Vec 0`)
    (Together with detector `(c15Vec 0, c15Vec 5)`, these elements generate ALL 60 elements of `A₅`!) -/
private theorem a5_swap_h00 :
    conj (c15Vec ⟨0, by omega⟩) (c15Vec ⟨4, by omega⟩) = c15Vec ⟨2, by omega⟩ := by
  apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; rfl

private theorem a5_swap_h01 :
    conj (c15Vec ⟨0, by omega⟩) (c15Vec ⟨13, by omega⟩) = c15Vec ⟨9, by omega⟩ := by
  apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; rfl

private theorem a5_swap_h10 :
    conj (c15Vec ⟨2, by omega⟩) (c15Vec ⟨4, by omega⟩) = c15Vec ⟨9, by omega⟩ := by
  apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; rfl

private theorem a5_swap_h11 :
    conj (c15Vec ⟨2, by omega⟩) (c15Vec ⟨13, by omega⟩) = c15Vec ⟨0, by omega⟩ := by
  apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; rfl

def a5SwapQuad : BraidSwapQuadruple (conj (G := A5)) where
  x0 := c15Vec ⟨0, by omega⟩
  x1 := c15Vec ⟨2, by omega⟩
  y0 := c15Vec ⟨4, by omega⟩
  y1 := c15Vec ⟨13, by omega⟩
  h00 := a5_swap_h00
  hdiag := a5_swap_h01.trans a5_swap_h10.symm
  h11 := a5_swap_h11

private theorem a5_swap_detector :
    xor (xor (SpinorExtension.om a5SwapQuad.x0 (c15Vec ⟨0, by omega⟩))
             (SpinorExtension.om a5SwapQuad.x0 (c15Vec ⟨5, by omega⟩)))
        (xor (SpinorExtension.om a5SwapQuad.x1 (c15Vec ⟨0, by omega⟩))
             (SpinorExtension.om a5SwapQuad.x1 (c15Vec ⟨5, by omega⟩))) = true := by
  dsimp only [a5SwapQuad]
  rw [om_eq_raw, om_eq_raw, om_eq_raw, om_eq_raw]
  rfl

/-- Pullback lemma: `DK k (φ ∘ map f) a b = DK k φ (f ∘ a) (f ∘ b)`. -/
private theorem DK_comp_vec {α : Type u} {β : Type v} (f : α → β) :
    ∀ (k : Nat) (φ : (Fin k → β) → Bool) (a b : Fin k → α),
      DK k (fun v => φ (fun j => f (v j))) a b = DK k φ (fun j => f (a j)) (fun j => f (b j))
  | 0, φ, _, _ => by
    simp only [DK]
    have h : (fun j : Fin 0 => f (Fin.elim0 j)) = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [h]
  | k + 1, φ, a, b => by
    simp only [DK]
    have hcons : ∀ (x : α) (v : Fin k → α),
        (fun j : Fin (k + 1) => f (gCons x v j)) = gCons (f x) (fun j => f (v j)) := by
      intro x v; funext ⟨i, hi⟩; cases i <;> rfl
    have h1 : (fun v => φ (fun j => f (gCons (gHead a) v j))) =
        (fun v => φ (gCons (f (gHead a)) (fun j => f (v j)))) := by
      funext v; rw [hcons]
    have h2 : (fun v => φ (fun j => f (gCons (gHead b) v j))) =
        (fun v => φ (gCons (f (gHead b)) (fun j => f (v j)))) := by
      funext v; rw [hcons]
    rw [h1, h2, DK_comp_vec f k (fun w => φ (gCons (f (gHead a)) w)),
        DK_comp_vec f k (fun w => φ (gCons (f (gHead b)) w))]
    rfl

/-- Helper: `c15Vec ∘ swapVecTail idxY idxW m = swapVecTail (c15Vec idxY) (c15Vec idxW) m`. -/
private theorem c15Vec_swapVecTail (idxY idxW : Fin 15) :
    ∀ m : Nat,
      (fun j : Fin (m + 1) => c15Vec (swapVecTail idxY idxW m j)) =
      swapVecTail (c15Vec idxY) (c15Vec idxW) m
  | 0 => rfl
  | m + 1 => by
    funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ r =>
      exact congrFun (c15Vec_swapVecTail idxY idxW m) ⟨r, Nat.lt_of_succ_lt_succ hi⟩

/-- **LANDMARK THEOREM 2 (Universal `∀ k ≥ 2` `D_k = true` & Strict Gowers-`U^k` Decay on `A₅`)**:
    For EVERY `m : Nat` (`k = m + 2 ≥ 2`):
    1. `DK (m + 2) (a5BraidK m) = true` at the explicit `C₁₅^(m+2)` witness,
    2. `¬ IsNOFkFactorizable (a5BraidK m)`,
    3. `cubeNormSumK (m + 2) 15 (a5BraidSignK m) + 2 ≤ (15^(m + 2))^2`,
    4. **UNCONDITIONAL EXPONENTIAL `k`-PARTY NOF LOWER BOUND FOR ALL `k ≥ 2` AND ALL `n : Nat`**:
       `((15^(m + 2))^2)^n ≤ (nofkWeight D)^(2^(m + 2)) * ((15^(m + 2))^2 - 2)^n`! -/
theorem a5BraidK_all_k_DK_witness (m : Nat) :
    DK (m + 2) (a5BraidK m)
      (gCons ⟨0, by omega⟩ (swapVecTail ⟨4, by omega⟩ ⟨0, by omega⟩ m))
      (gCons ⟨2, by omega⟩ (swapVecTail ⟨13, by omega⟩ ⟨5, by omega⟩ m)) = true := by
  unfold a5BraidK
  rw [DK_comp_vec c15Vec (m + 2)]
  have hcons0 : (fun j : Fin (m + 2) => c15Vec (gCons ⟨0, by omega⟩ (swapVecTail ⟨4, by omega⟩ ⟨0, by omega⟩ m) j)) =
      gCons a5SwapQuad.x0 (swapVecTail a5SwapQuad.y0 (c15Vec ⟨0, by omega⟩) m) := by
    funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ r => exact congrFun (c15Vec_swapVecTail ⟨4, by omega⟩ ⟨0, by omega⟩ m) ⟨r, Nat.lt_of_succ_lt_succ hi⟩
  have hcons1 : (fun j : Fin (m + 2) => c15Vec (gCons ⟨2, by omega⟩ (swapVecTail ⟨13, by omega⟩ ⟨5, by omega⟩ m) j)) =
      gCons a5SwapQuad.x1 (swapVecTail a5SwapQuad.y1 (c15Vec ⟨5, by omega⟩) m) := by
    funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ r => exact congrFun (c15Vec_swapVecTail ⟨13, by omega⟩ ⟨5, by omega⟩ m) ⟨r, Nat.lt_of_succ_lt_succ hi⟩
  rw [hcons0, hcons1]
  exact braid_swap_quadruple_DK_universal a5SwapQuad (c15Vec ⟨0, by omega⟩) (c15Vec ⟨5, by omega⟩) a5_swap_detector m

theorem a5BraidK_all_k_not_nofk (m : Nat) : ¬ IsNOFkFactorizable (a5BraidK m) := by
  intro hfac
  have hD := (nofk_factorizable_iff_DK_zero (⟨0, by omega⟩ : Fin 15) (m + 1) (a5BraidK m)).1 hfac
  have hw := a5BraidK_all_k_DK_witness m
  rw [hD] at hw; cases hw

theorem a5BraidK_all_k_cubeNormSum_lt (m : Nat) :
    cubeNormSumK (m + 2) 15 (a5BraidSignK m) + 2 ≤ intPow (intPow (15 : Int) (m + 2)) 2 :=
  DK_nonzero_implies_cubeNormSumK_lt (a5BraidK m) (a5BraidK_all_k_DK_witness m)

theorem a5BraidK_all_k_exp_nof_lower_bound (m n R : Nat)
    (D : NOFkDecomp (m + 2) (15 ^ n) (tensorPowK (a5BraidSignK m) n) R) :
    intPow (intPow (intPow (15 : Int) (m + 2)) 2) n ≤
    intPow (nofkWeight D) (2 ^ (m + 2)) *
    intPow (intPow (intPow (15 : Int) (m + 2)) 2 - 2) n := by
  have hbase := nofk_decomp_exp_lower_bound (m := m + 1) (M := 15) (Φ := a5BraidSignK m)
    (fun v => sgnBool_mul_self (a5BraidK m v)) n R D
  have hlt : cubeNormSumK (m + 2) 15 (a5BraidSignK m) ≤ intPow (intPow (15 : Int) (m + 2)) 2 - 2 := by
    have h := a5BraidK_all_k_cubeNormSum_lt m
    omega
  have hpow : intPow (cubeNormSumK (m + 2) 15 (a5BraidSignK m)) n ≤
      intPow (intPow (intPow (15 : Int) (m + 2)) 2 - 2) n :=
    intPow_le_intPow (cubeNormSumK_nonneg (m + 1) 15 (a5BraidSignK m)) hlt n
  have hWnn : 0 ≤ intPow (nofkWeight D) (2 ^ (m + 2)) :=
    intPow_nonneg (sumFin_nonneg (fun _ => Int.ofNat_nonneg _)) _
  exact Int.le_trans hbase (Int.mul_le_mul_of_nonneg_left hpow hWnn)

/-- **LANDMARK THEOREM 3 (Explicit `k = 4` Gowers-`U⁴` / 4-Party NOF Exponential Lower Bound)**:
    Explicit numerical instantiation at `k = 4` (`15⁸ = 2562890625`, `2⁴ = 16`):
    for EVERY `n R : Nat` and EVERY 4-party NOF cylinder decomposition `D` of `(a5BraidSignK 2)^{⊗ n}`:
      `2562890625^n ≤ (nofkWeight D)^16 * 2562890623^n`! -/
theorem a5Braid4_exp_nof4_lower_bound (n R : Nat)
    (D : NOFkDecomp 4 (15 ^ n) (tensorPowK (a5BraidSignK 2) n) R) :
    intPow (2562890625 : Int) n ≤ intPow (nofkWeight D) 16 * intPow (2562890623 : Int) n := by
  have h := a5BraidK_all_k_exp_nof_lower_bound 2 n R D
  have h1 : intPow (intPow (15 : Int) 4) 2 = 2562890625 := rfl
  have h2 : (2562890625 : Int) - 2 = 2562890623 := rfl
  have h3 : (2 : Nat) ^ 4 = 16 := rfl
  rw [h1, h2, h3] at h
  exact h

/-! ## Part 3: Universal `∀ k ≥ 2, ∀ n : Nat` `A₅` 4D Spinor Sweep Exponential `k`-Party NOF Lower Bound -/

/-- Genuine `(k - 1)`-triple-point 4D spinor sweep phase on `C₁₅^k ⊂ A₅^k` (`k = m + 2`). -/
def a5SweepK (m : Nat) (v : FinVec (m + 2) 15) : Bool :=
  sweepPhaseK (G := A5) m (fun j => c15Vec (v j))

def a5SweepSignK (m : Nat) (v : FinVec (m + 2) 15) : Int :=
  sgnBool (a5SweepK m v)

private theorem a5_mul_val_eq_raw (x y : A5) :
    (SpinorExtension.mul x y).val.val = rawCanon (Mat2F5.mul x.val.val y.val.val) := by
  change (A5.mul x y).val.val = _
  unfold A5.mul A5.canon rawCanon
  cases (inferInstance : Decidable ((SL25.mul x.val y.val).val.isCanon = true)) with
  | isTrue h =>
    rw [dif_pos h]
    have h' : (Mat2F5.mul x.val.val y.val.val).isCanon = true := h
    rw [if_pos h']; rfl
  | isFalse h =>
    have hf : (Mat2F5.mul x.val.val y.val.val).isCanon = false := by
      cases hc : (Mat2F5.mul x.val.val y.val.val).isCanon with
      | false => rfl
      | true => exact absurd hc h
    rw [dif_neg h]
    have hnt : ¬ ((Mat2F5.mul x.val.val y.val.val).isCanon = true) := by rw [hf]; decide
    rw [if_neg hnt]; rfl

private theorem a5_sweep_g2 :
    SpinorExtension.mul (c15Vec ⟨0, by omega⟩) (c15Vec ⟨0, by omega⟩) = SpinorExtension.one := by
  apply Subtype.ext; apply Subtype.ext; rw [a5_mul_val_eq_raw]; rfl

private theorem a5_sweep_h2 :
    SpinorExtension.mul (c15Vec ⟨7, by omega⟩) (c15Vec ⟨7, by omega⟩) = SpinorExtension.one := by
  apply Subtype.ext; apply Subtype.ext; rw [a5_mul_val_eq_raw]; rfl

private theorem a5_sweep_braid :
    SpinorExtension.mul (SpinorExtension.mul (c15Vec ⟨0, by omega⟩) (c15Vec ⟨7, by omega⟩)) (c15Vec ⟨0, by omega⟩) =
    SpinorExtension.mul (SpinorExtension.mul (c15Vec ⟨7, by omega⟩) (c15Vec ⟨0, by omega⟩)) (c15Vec ⟨7, by omega⟩) := by
  apply Subtype.ext; apply Subtype.ext
  rw [a5_mul_val_eq_raw, a5_mul_val_eq_raw, a5_mul_val_eq_raw, a5_mul_val_eq_raw]; rfl

private theorem a5_sweep_hodd :
    xor (xor (SpinorExtension.om (c15Vec ⟨0, by omega⟩) (c15Vec ⟨0, by omega⟩))
             (SpinorExtension.om (c15Vec ⟨0, by omega⟩) (c15Vec ⟨11, by omega⟩)))
        (xor (SpinorExtension.om (c15Vec ⟨7, by omega⟩) (c15Vec ⟨0, by omega⟩))
             (SpinorExtension.om (c15Vec ⟨7, by omega⟩) (c15Vec ⟨11, by omega⟩))) = true := by
  rw [om_eq_raw, om_eq_raw, om_eq_raw, om_eq_raw]; rfl

private theorem a5_sweep_heven :
    xor (xor (SpinorExtension.om (SpinorExtension.mul (c15Vec ⟨0, by omega⟩) (c15Vec ⟨7, by omega⟩)) (c15Vec ⟨0, by omega⟩))
             (SpinorExtension.om (SpinorExtension.mul (c15Vec ⟨0, by omega⟩) (c15Vec ⟨7, by omega⟩)) (c15Vec ⟨11, by omega⟩)))
        (xor (SpinorExtension.om (SpinorExtension.mul (c15Vec ⟨7, by omega⟩) (c15Vec ⟨0, by omega⟩)) (c15Vec ⟨0, by omega⟩))
             (SpinorExtension.om (SpinorExtension.mul (c15Vec ⟨7, by omega⟩) (c15Vec ⟨0, by omega⟩)) (c15Vec ⟨11, by omega⟩))) = true := by
  rw [om_eq_raw, om_eq_raw, om_eq_raw, om_eq_raw, a5_mul_val_eq_raw, a5_mul_val_eq_raw]; rfl

/-- **LANDMARK THEOREM 4 (Universal `∀ k ≥ 2, ∀ n : Nat` `A₅` 4D Spinor Sweep Exponential Lower Bound)**:
    For EVERY `m : Nat` (`k = m + 2 ≥ 2`), EVERY `n R : Nat`, and EVERY `D`:
    - `¬ IsNOFkFactorizable (a5SweepK m)`
    - `((15^(m + 2))^2)^n ≤ (nofkWeight D)^(2^(m + 2)) * ((15^(m + 2))^2 - 2)^n`! -/
theorem a5SweepK_all_k_DK_witness (m : Nat) :
    DK (m + 2) (a5SweepK m)
      (gCons ⟨0, by omega⟩ (constVec (m + 1) ⟨0, by omega⟩))
      (gCons ⟨11, by omega⟩ (constVec (m + 1) ⟨7, by omega⟩)) = true := by
  unfold a5SweepK
  rw [DK_comp_vec c15Vec (m + 2)]
  have hc0 : (fun j : Fin (m + 2) => c15Vec (gCons ⟨0, by omega⟩ (constVec (m + 1) ⟨0, by omega⟩) j)) =
      gCons (c15Vec ⟨0, by omega⟩) (constVec (m + 1) (c15Vec ⟨0, by omega⟩)) := by
    funext ⟨i, hi⟩; cases i <;> rfl
  have hc1 : (fun j : Fin (m + 2) => c15Vec (gCons ⟨11, by omega⟩ (constVec (m + 1) ⟨7, by omega⟩) j)) =
      gCons (c15Vec ⟨11, by omega⟩) (constVec (m + 1) (c15Vec ⟨7, by omega⟩)) := by
    funext ⟨i, hi⟩; cases i <;> rfl
  rw [hc0, hc1]
  exact sweep_braid_relation_DK_universal (G := A5)
    (c15Vec ⟨0, by omega⟩) (c15Vec ⟨7, by omega⟩) (c15Vec ⟨0, by omega⟩) (c15Vec ⟨11, by omega⟩)
    a5_sweep_g2 a5_sweep_h2 a5_sweep_braid a5_sweep_hodd a5_sweep_heven m

theorem a5SweepK_all_k_not_nofk (m : Nat) : ¬ IsNOFkFactorizable (a5SweepK m) := by
  intro hfac
  have hD := (nofk_factorizable_iff_DK_zero (⟨0, by omega⟩ : Fin 15) (m + 1) (a5SweepK m)).1 hfac
  have hw := a5SweepK_all_k_DK_witness m
  rw [hD] at hw; cases hw

theorem a5SweepK_all_k_exp_nof_lower_bound (m n R : Nat)
    (D : NOFkDecomp (m + 2) (15 ^ n) (tensorPowK (a5SweepSignK m) n) R) :
    intPow (intPow (intPow (15 : Int) (m + 2)) 2) n ≤
    intPow (nofkWeight D) (2 ^ (m + 2)) *
    intPow (intPow (intPow (15 : Int) (m + 2)) 2 - 2) n := by
  have hbase := nofk_decomp_exp_lower_bound (m := m + 1) (M := 15) (Φ := a5SweepSignK m)
    (fun v => sgnBool_mul_self (a5SweepK m v)) n R D
  have hlt : cubeNormSumK (m + 2) 15 (a5SweepSignK m) ≤ intPow (intPow (15 : Int) (m + 2)) 2 - 2 := by
    have h := DK_nonzero_implies_cubeNormSumK_lt (a5SweepK m) (a5SweepK_all_k_DK_witness m)
    change cubeNormSumK (m + 2) 15 (a5SweepSignK m) + 2 ≤ intPow (intPow (15 : Int) (m + 2)) 2 at h
    omega
  have hpow : intPow (cubeNormSumK (m + 2) 15 (a5SweepSignK m)) n ≤
      intPow (intPow (intPow (15 : Int) (m + 2)) 2 - 2) n :=
    intPow_le_intPow (cubeNormSumK_nonneg (m + 1) 15 (a5SweepSignK m)) hlt n
  have hWnn : 0 ≤ intPow (nofkWeight D) (2 ^ (m + 2)) :=
    intPow_nonneg (sumFin_nonneg (fun _ => Int.ofNat_nonneg _)) _
  exact Int.le_trans hbase (Int.mul_le_mul_of_nonneg_left hpow hWnn)

/-! ## Part 4: Grand Unified All-`k` Solvable (`Q₄`) vs Non-Solvable (`A₅`) 4D NOF Phase Transition -/

/-- **LANDMARK THEOREM 5 (Grand Unified `∀ k ≥ 3` Solvable `Q₄` vs Non-Solvable `A₅` Phase Transition)**:
    1. `q4Om` is a genuine non-coboundary quandle 2-cocycle (`q4Om_not_coboundary`),
    2. For EVERY `k = m + 3 ≥ 3`, solvable `Q₄ ⊂ A₄` collapses completely (`DK k ≡ false` and
       `IsNOFkFactorizable (q4BraidK (m + 1))`, NOF-`k` rank 1!),
    3. For EVERY `k = m + 2 ≥ 2`, non-solvable simple `A₅` breaks `k`-party NOF factorizability
       (`¬ IsNOFkFactorizable (a5BraidK m)` and `¬ IsNOFkFactorizable (a5SweepK m)`) AND forces
       unconditional exponential `k`-party NOF lower bounds for ALL `n : Nat`! -/
theorem solvable_Q4_vs_nonsolvable_A5_all_k_phase_transition :
    (∀ f : Fin 4 → Bool, ∃ x y : Fin 4, q4Om x y ≠ xor (f (q4Conj x y)) (f y)) ∧
    (∀ m : Nat, (∀ a b : FinVec (m + 3) 4, DK (m + 3) (q4BraidK (m + 1)) a b = false) ∧
                IsNOFkFactorizable (q4BraidK (m + 1))) ∧
    (∀ m : Nat, ¬ IsNOFkFactorizable (a5BraidK m)) ∧
    (∀ (m n R : Nat) (D : NOFkDecomp (m + 2) (15 ^ n) (tensorPowK (a5BraidSignK m) n) R),
      intPow (intPow (intPow (15 : Int) (m + 2)) 2) n ≤
      intPow (nofkWeight D) (2 ^ (m + 2)) *
      intPow (intPow (intPow (15 : Int) (m + 2)) 2 - 2) n) ∧
    (∀ (n R : Nat) (D : NOFkDecomp 4 (15 ^ n) (tensorPowK (a5BraidSignK 2) n) R),
      intPow (2562890625 : Int) n ≤ intPow (nofkWeight D) 16 * intPow (2562890623 : Int) n) :=
  ⟨q4Om_not_coboundary,
   q4BraidK_all_k_collapse,
   a5BraidK_all_k_not_nofk,
   a5BraidK_all_k_exp_nof_lower_bound,
   a5Braid4_exp_nof4_lower_bound⟩

end HigherA5Witnesses
end TetrahedralSkewBraces
