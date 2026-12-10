import TetrahedralSkewBraces.Rule30.Core
import TetrahedralSkewBraces.Rule30.Boundary
import TetrahedralSkewBraces.Rule30.Aperiodicity

/-!
# Rule 30 Period-2 (`01`) Frontier: Right-Half-Plane Collapse Laws,
# Arbitrary-Width Sparse (Dimitrov–Howe) & Bounded-Variation Elimination

This module establishes **four new kernel-verified landmarks** pushing directly into
the Period-2 (`010101...`) frontier of **Wolfram's Rule 30 Prize Problem 1**,
inspired by Dimitrov–Howe (2025) Hamming-weight slicing on Erdős Problem #406
and right-half-plane symbolic-dynamics collapse ($\Sigma_{\mathrm{right}}$):

1. **Landmark 1 — Right-Half-Plane Higher Forbidden-Word Laws (`rule30_period2_01001_exact_lock`,
   `rule30_period2_forbid_101001`, `rule30_period2_forbid_0100101`, `rule30_period2_forbid_010010001`,
   `rule30_period2_sigma_right_laws`)**:
   Strictly strengthening `Landmark 5B` (`no 11`, `no 00000`) for **ANY** Rule 30 spacetime
   (no left-boundedness required!):
   - Exact Width-4 Crystal Lock: whenever `u = (0, 1, 0, 0, 1)` occurs on column `x + 1` at even
     times, the four right-neighbor columns `(x + 1, x + 2, x + 3, x + 4)` are unconditionally
     locked to `(true, true, true, false)`.
   - Unconditional elimination of length-6 `101001`, length-7 `0100101`, and length-9 `010010001`
     from the right-neighbor even stream `u_m = C_{x+1}(T0 + 2m)`.
2. **Landmark 2 — Exact `evalZeroWall` Light-Cone Causality & $O(t)$ Incremental Diagonal Engine
   (`zwBit_congr_cone`, `zwBit_eq_evalZeroWall`, `pushDiagAux_ofFn`)**:
   Constructive light-cone determinism showing `evalZeroWall x init t (x - 1)` depends ONLY on
   initial sites `x - 1 - k` for `0 ≤ k ≤ t`, coupled to an $O(t)$-per-bit incremental diagonal
   verifier (zero `native_decide`).
3. **Landmark 3 — Dimitrov–Howe Style Universal Arbitrary-Width Hamming-Weight Elimination
   (`rule30_period2_no_sparse_weight_le_8`)**:
   For **EVERY** Rule 30 configuration `cfg : Int → Bool`, **EVERY** column `x : Int`,
   **EVERY** preperiod `T0 : Nat`, and **ARBITRARY** width `N ∈ ℕ` (no width bound at all!):
   if the left half-line `k ↦ evalCA rule30Local cfg T0 (x - 1 - k)` has Hamming weight `≤ 8`,
   then column `x` can NEVER repeat Period-2 `010101...` from `T0` onward.
4. **Landmark 4 — Universal Arbitrary-Width & Arbitrary-Weight Bounded-Variation Elimination
   (`rule30_period2_no_bounded_variation_le_10`)**:
   For **EVERY** Rule 30 configuration `cfg : Int → Bool`, **EVERY** column `x : Int`,
   **EVERY** preperiod `T0 : Nat`, with **ARBITRARY** width `N ∈ ℕ` AND **ARBITRARY** Hamming
   weight `w ∈ ℕ` (covering arbitrary block configurations `0^{g_1} 1^{L_1} ⋯ 0^{g_r} 1^{L_r} 0^∞`
   or `⋯ 1^∞`): if the left half-line has at most `10` bit-flips (`f (i + 1) ≠ f i`), then
   column `x` can NEVER repeat Period-2 `010101...` from `T0` onward.

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace Rule30Period2Frontier

open Rule30Core
open Rule30Boundary
open Rule30Aperiodicity

/-! ## Part 1: Right-Half-Plane Higher Forbidden-Word Laws (`101001`, `0100101`, `010010001`) -/

/-- One right-half-plane Rule 30 step with explicit left-wall bit `wall`. -/
def rightStepAux (wall : Bool) : List Bool → List Bool
  | [] => []
  | [_] => []
  | b :: c :: rest => rule30Local wall b c :: rightStepAux b (c :: rest)

/-- Two right-half-plane steps under Period-2 `01` wall (`wall = false`, then `wall = true`). -/
def rightTwoStep (row : List Bool) : List Bool :=
  rightStepAux true (rightStepAux false row)

private theorem rightStepAux_evalCA (cfg : Int → Bool) (t : Nat) :
    ∀ (k : Nat) (x : Int),
      rightStepAux (evalCA rule30Local cfg t x)
        (List.ofFn (fun i : Fin (k + 1) => evalCA rule30Local cfg t (x + 1 + (i.val : Int)))) =
      List.ofFn (fun i : Fin k => evalCA rule30Local cfg (t + 1) (x + 1 + (i.val : Int)))
  | 0, _ => rfl
  | k + 1, x => by
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, rightStepAux]
    congr 1
    · change rule30Local (evalCA rule30Local cfg t x)
                         (evalCA rule30Local cfg t (x + 1 + 0))
                         (evalCA rule30Local cfg t (x + 1 + (0 + 1 : Nat))) =
             rule30Local (evalCA rule30Local cfg t (x + 1 + 0 - 1))
                         (evalCA rule30Local cfg t (x + 1 + 0))
                         (evalCA rule30Local cfg t (x + 1 + 0 + 1))
      have e1 : x + 1 + (0 : Int) - 1 = x := by omega
      have e2 : x + 1 + (0 : Int) + 1 = x + 1 + ((0 + 1 : Nat) : Int) := by omega
      rw [e1, e2]
    · have ih := rightStepAux_evalCA cfg t k (x + 1)
      have h0 : x + 1 + ((0 : Nat) : Int) = x + 1 := by omega
      have hL : List.ofFn (fun i : Fin (k + 1) => evalCA rule30Local cfg t (x + 1 + ((i.val + 1 : Nat) : Int))) =
                List.ofFn (fun i : Fin (k + 1) => evalCA rule30Local cfg t (x + 1 + 1 + (i.val : Int))) := by
        congr 1; funext i; congr 1; omega
      have hR : List.ofFn (fun i : Fin k => evalCA rule30Local cfg (t + 1) (x + 1 + ((i.val + 1 : Nat) : Int))) =
                List.ofFn (fun i : Fin k => evalCA rule30Local cfg (t + 1) (x + 1 + 1 + (i.val : Int))) := by
        congr 1; funext i; congr 1; omega
      have hCons :
          evalCA rule30Local cfg t (x + 1 + ((0 + 1 : Nat) : Int)) ::
            List.ofFn (fun i : Fin k => evalCA rule30Local cfg t (x + 1 + ((i.val + 1 + 1 : Nat) : Int))) =
          List.ofFn (fun i : Fin (k + 1) => evalCA rule30Local cfg t (x + 1 + ((i.val + 1 : Nat) : Int))) := by
        rw [List.ofFn_succ]; rfl
      rw [h0, hCons, hL, hR]
      exact ih

/-- Exact two-step right-half-plane evolution lemma for any Period-2 `01` column `x`. -/
theorem evalCA_rightTwoStep (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (k m : Nat) :
    rightTwoStep
      (List.ofFn (fun i : Fin (k + 2) => evalCA rule30Local cfg (T0 + (m + m)) (x + 1 + (i.val : Int)))) =
    List.ofFn (fun i : Fin k => evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1 + (i.val : Int))) := by
  unfold rightTwoStep
  have h1 := rightStepAux_evalCA cfg (T0 + (m + m)) (k + 1) x
  rw [heven m] at h1
  rw [h1]
  have et1 : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
  have et2 : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
  have h2 := rightStepAux_evalCA cfg (T0 + (m + m + 1)) k x
  rw [hodd m, et2] at h2
  have h1' : List.ofFn (fun i : Fin (k + 1) => evalCA rule30Local cfg (T0 + (m + m) + 1) (x + 1 + (i.val : Int))) =
             List.ofFn (fun i : Fin (k + 1) => evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 1 + (i.val : Int))) := by
    rw [et1]
  rw [h1']
  exact h2

private def r4 (cfg : Int → Bool) (x : Int) (T0 m : Nat) : List Bool :=
  [evalCA rule30Local cfg (T0 + (m + m)) (x + 1),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 2),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 3),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 4)]

private theorem r4_step (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (m : Nat) :
    r4 cfg x T0 (m + 1) =
    rightTwoStep (r4 cfg x T0 m ++
      [evalCA rule30Local cfg (T0 + (m + m)) (x + 5),
       evalCA rule30Local cfg (T0 + (m + m)) (x + 6)]) := by
  have h := evalCA_rightTwoStep cfg x T0 heven hodd 4 m
  simpa [r4, List.ofFn_succ, Int.add_assoc] using h.symm

private def s01001_1 (r : List Bool) : Bool :=
  r == [true, false, false, false] || r == [true, false, false, true] ||
  r == [true, false, true, true]   || r == [true, true, true, false]

private def s01001_2 (r : List Bool) : Bool :=
  r == [false, false, false, false] || r == [false, false, false, true] ||
  r == [false, false, true, false]  || r == [false, false, true, true]  ||
  r == [false, true, false, true]   || r == [false, true, true, true]

private def s01001_3 (r : List Bool) : Bool :=
  r == [false, false, false, true] || r == [false, false, true, false] ||
  r == [false, false, true, true]  || r == [false, true, false, false] ||
  r == [false, true, false, true]

private theorem b01001_step1 (b2 b3 b4 b5 b6 : Bool) :
    let r := rightTwoStep [false, b2, b3, b4, b5, b6]
    r.head? = some true → s01001_1 r = true := by
  revert b2 b3 b4 b5 b6; decide

private theorem b01001_step2 (b1 b2 b3 b4 b5 b6 : Bool) :
    s01001_1 [b1, b2, b3, b4] = true →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6]
    r.head? = some false → s01001_2 r = true := by
  revert b1 b2 b3 b4 b5 b6; decide

private theorem b01001_step3 (b1 b2 b3 b4 b5 b6 : Bool) :
    s01001_2 [b1, b2, b3, b4] = true →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6]
    r.head? = some false → s01001_3 r = true := by
  revert b1 b2 b3 b4 b5 b6; decide

private theorem b01001_step4 (b1 b2 b3 b4 b5 b6 : Bool) :
    s01001_3 [b1, b2, b3, b4] = true →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6]
    r.head? = some true → r = [true, true, true, false] := by
  revert b1 b2 b3 b4 b5 b6; decide

private theorem b01001_step5 (b5 b6 : Bool) :
    let r := rightTwoStep [true, true, true, false, b5, b6]
    r.head? = some false →
    (r = [false, true, false, true] ∨ r = [false, true, true, true]) := by
  revert b5 b6; decide

private theorem b01001_step6_no1 (b1 b2 b3 b4 b5 b6 : Bool) :
    ([b1, b2, b3, b4] = [false, true, false, true] ∨
     [b1, b2, b3, b4] = [false, true, true, true]) →
    (rightTwoStep [b1, b2, b3, b4, b5, b6]).head? = some true → False := by
  revert b1 b2 b3 b4 b5 b6; decide

private theorem b01001_step6_0 (b1 b2 b3 b4 b5 b6 : Bool) :
    ([b1, b2, b3, b4] = [false, true, false, true] ∨
     [b1, b2, b3, b4] = [false, true, true, true]) →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6]
    r.head? = some false →
    (r = [false, false, false, true] ∨ r = [false, false, true, false] ∨ r = [false, false, true, true]) := by
  revert b1 b2 b3 b4 b5 b6; decide

private theorem b01001_step7_0 (b1 b2 b3 b4 b5 b6 : Bool) :
    ([b1, b2, b3, b4] = [false, false, false, true] ∨
     [b1, b2, b3, b4] = [false, false, true, false] ∨
     [b1, b2, b3, b4] = [false, false, true, true]) →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6]
    r.head? = some false →
    (r = [false, true, false, false] ∨ r = [false, true, false, true]) := by
  revert b1 b2 b3 b4 b5 b6; decide

private theorem b01001_step8_no1 (b1 b2 b3 b4 b5 b6 : Bool) :
    ([b1, b2, b3, b4] = [false, true, false, false] ∨
     [b1, b2, b3, b4] = [false, true, false, true]) →
    (rightTwoStep [b1, b2, b3, b4, b5, b6]).head? = some true → False := by
  revert b1 b2 b3 b4 b5 b6; decide

/-- **LANDMARK 1A (`01001` Exact 4-Column Crystal Lock)**:
    Whenever `u = (0, 1, 0, 0, 1)` appears on `x + 1` at even times under Period-2 `01` on `x`,
    columns `(x + 1, x + 2, x + 3, x + 4)` at time `T0 + 2*(m + 4)` are UNIQUELY locked to
    `(true, true, true, false)`. -/
theorem rule30_period2_01001_exact_lock (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (m : Nat)
    (hu0 : evalCA rule30Local cfg (T0 + (m + m)) (x + 1) = false)
    (hu1 : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = true)
    (hu2 : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) = false)
    (hu3 : evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 1) = false)
    (hu4 : evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 1) = true) :
    evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 1) = true ∧
    evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 2) = true ∧
    evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 3) = true ∧
    evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 4) = false := by
  have hs1 : s01001_1 (r4 cfg x T0 (m + 1)) = true := by
    have hr := r4_step cfg x T0 heven hodd m
    have hh : (r4 cfg x T0 (m + 1)).head? = some true := by simp [r4, hu1]
    rw [hr] at hh ⊢
    simp only [r4, hu0, List.cons_append, List.nil_append] at hh ⊢
    exact b01001_step1 _ _ _ _ _ hh
  have hs2 : s01001_2 (r4 cfg x T0 (m + 2)) = true := by
    have hr := r4_step cfg x T0 heven hodd (m + 1)
    have hh : (r4 cfg x T0 (m + 2)).head? = some false := by simp [r4, hu2]
    rw [hr] at hh ⊢
    simp only [r4, List.cons_append, List.nil_append] at hs1 hh ⊢
    exact b01001_step2 _ _ _ _ _ _ hs1 hh
  have hs3 : s01001_3 (r4 cfg x T0 (m + 3)) = true := by
    have hr := r4_step cfg x T0 heven hodd (m + 2)
    have hh : (r4 cfg x T0 (m + 3)).head? = some false := by simp [r4, hu3]
    rw [hr] at hh ⊢
    simp only [r4, List.cons_append, List.nil_append] at hs2 hh ⊢
    exact b01001_step3 _ _ _ _ _ _ hs2 hh
  have hs4 : r4 cfg x T0 (m + 4) = [true, true, true, false] := by
    have hr := r4_step cfg x T0 heven hodd (m + 3)
    have hh : (r4 cfg x T0 (m + 4)).head? = some true := by simp [r4, hu4]
    rw [hr] at hh ⊢
    simp only [r4, List.cons_append, List.nil_append] at hs3 hh ⊢
    exact b01001_step4 _ _ _ _ _ _ hs3 hh
  unfold r4 at hs4
  injection hs4 with h1 hs4'
  injection hs4' with h2 hs4''
  injection hs4'' with h3 hs4'''
  injection hs4''' with h4 _
  exact ⟨h1, h2, h3, h4⟩

/-- **LANDMARK 1B (Forbidden Word `0100101` — Length 7)**. -/
theorem rule30_period2_forbid_0100101 (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (m : Nat)
    (hu0 : evalCA rule30Local cfg (T0 + (m + m)) (x + 1) = false)
    (hu1 : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = true)
    (hu2 : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) = false)
    (hu3 : evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 1) = false)
    (hu4 : evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 1) = true)
    (hu5 : evalCA rule30Local cfg (T0 + ((m + 5) + (m + 5))) (x + 1) = false)
    (hu6 : evalCA rule30Local cfg (T0 + ((m + 6) + (m + 6))) (x + 1) = true) :
    False := by
  rcases rule30_period2_01001_exact_lock cfg x T0 heven hodd m hu0 hu1 hu2 hu3 hu4 with ⟨h1, h2, h3, h4⟩
  have hs5 : r4 cfg x T0 (m + 5) = [false, true, false, true] ∨
             r4 cfg x T0 (m + 5) = [false, true, true, true] := by
    have hr := r4_step cfg x T0 heven hodd (m + 4)
    have hh : (r4 cfg x T0 (m + 5)).head? = some false := by simp [r4, hu5]
    rw [hr] at hh ⊢
    simp only [r4, h1, h2, h3, h4, List.cons_append, List.nil_append] at hh ⊢
    exact b01001_step5 _ _ hh
  have hr6 := r4_step cfg x T0 heven hodd (m + 5)
  have hh6 : (r4 cfg x T0 (m + 6)).head? = some true := by simp [r4, hu6]
  rw [hr6] at hh6
  simp only [r4, List.cons_append, List.nil_append] at hs5 hh6
  exact b01001_step6_no1 _ _ _ _ _ _ hs5 hh6

/-- **LANDMARK 1C (Forbidden Word `010010001` — Length 9)**. -/
theorem rule30_period2_forbid_010010001 (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (m : Nat)
    (hu0 : evalCA rule30Local cfg (T0 + (m + m)) (x + 1) = false)
    (hu1 : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = true)
    (hu2 : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) = false)
    (hu3 : evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 1) = false)
    (hu4 : evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 1) = true)
    (hu5 : evalCA rule30Local cfg (T0 + ((m + 5) + (m + 5))) (x + 1) = false)
    (hu6 : evalCA rule30Local cfg (T0 + ((m + 6) + (m + 6))) (x + 1) = false)
    (hu7 : evalCA rule30Local cfg (T0 + ((m + 7) + (m + 7))) (x + 1) = false)
    (hu8 : evalCA rule30Local cfg (T0 + ((m + 8) + (m + 8))) (x + 1) = true) :
    False := by
  rcases rule30_period2_01001_exact_lock cfg x T0 heven hodd m hu0 hu1 hu2 hu3 hu4 with ⟨h1, h2, h3, h4⟩
  have hs5 : r4 cfg x T0 (m + 5) = [false, true, false, true] ∨
             r4 cfg x T0 (m + 5) = [false, true, true, true] := by
    have hr := r4_step cfg x T0 heven hodd (m + 4)
    have hh : (r4 cfg x T0 (m + 5)).head? = some false := by simp [r4, hu5]
    rw [hr] at hh ⊢
    simp only [r4, h1, h2, h3, h4, List.cons_append, List.nil_append] at hh ⊢
    exact b01001_step5 _ _ hh
  have hs6 : r4 cfg x T0 (m + 6) = [false, false, false, true] ∨
             r4 cfg x T0 (m + 6) = [false, false, true, false] ∨
             r4 cfg x T0 (m + 6) = [false, false, true, true] := by
    have hr := r4_step cfg x T0 heven hodd (m + 5)
    have hh : (r4 cfg x T0 (m + 6)).head? = some false := by simp [r4, hu6]
    rw [hr] at hh ⊢
    simp only [r4, List.cons_append, List.nil_append] at hs5 hh ⊢
    exact b01001_step6_0 _ _ _ _ _ _ hs5 hh
  have hs7 : r4 cfg x T0 (m + 7) = [false, true, false, false] ∨
             r4 cfg x T0 (m + 7) = [false, true, false, true] := by
    have hr := r4_step cfg x T0 heven hodd (m + 6)
    have hh : (r4 cfg x T0 (m + 7)).head? = some false := by simp [r4, hu7]
    rw [hr] at hh ⊢
    simp only [r4, List.cons_append, List.nil_append] at hs6 hh ⊢
    exact b01001_step7_0 _ _ _ _ _ _ hs6 hh
  have hr8 := r4_step cfg x T0 heven hodd (m + 7)
  have hh8 : (r4 cfg x T0 (m + 8)).head? = some true := by simp [r4, hu8]
  rw [hr8] at hh8
  simp only [r4, List.cons_append, List.nil_append] at hs7 hh8
  exact b01001_step8_no1 _ _ _ _ _ _ hs7 hh8

private def r5 (cfg : Int → Bool) (x : Int) (T0 m : Nat) : List Bool :=
  [evalCA rule30Local cfg (T0 + (m + m)) (x + 1),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 2),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 3),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 4),
   evalCA rule30Local cfg (T0 + (m + m)) (x + 5)]

private theorem r5_step (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (m : Nat) :
    r5 cfg x T0 (m + 1) =
    rightTwoStep (r5 cfg x T0 m ++
      [evalCA rule30Local cfg (T0 + (m + m)) (x + 6),
       evalCA rule30Local cfg (T0 + (m + m)) (x + 7)]) := by
  have h := evalCA_rightTwoStep cfg x T0 heven hodd 5 m
  simpa [r5, List.ofFn_succ, Int.add_assoc] using h.symm

private def s101001_1 (r : List Bool) : Bool :=
  r == [false, false, false, false, false] || r == [false, false, false, false, true] ||
  r == [false, false, false, true, false]  || r == [false, false, true, false, false] ||
  r == [false, false, true, false, true]   || r == [false, false, true, true, false]  ||
  r == [false, false, true, true, true]    || r == [false, true, false, false, false] ||
  r == [false, true, false, false, true]   || r == [false, true, false, true, true]   ||
  r == [false, true, true, true, false]    || r == [false, true, true, true, true]

private def s101001_2 (r : List Bool) : Bool :=
  r == [true, false, false, false, false] || r == [true, false, false, false, true] ||
  r == [true, false, false, true, true]   || r == [true, false, true, true, false]  ||
  r == [true, true, true, false, false]

private def s101001_3 (r : List Bool) : Bool :=
  r == [false, false, false, false, false] || r == [false, false, false, false, true] ||
  r == [false, false, false, true, false]  || r == [false, false, true, false, false] ||
  r == [false, false, true, false, true]   || r == [false, false, true, true, true]   ||
  r == [false, true, true, true, false]    || r == [false, true, true, true, true]

private def s101001_4 (r : List Bool) : Bool :=
  r == [false, false, true, false, false] || r == [false, false, true, false, true] ||
  r == [false, false, true, true, true]   || r == [false, true, false, false, false] ||
  r == [false, true, false, false, true]  || r == [false, true, false, true, false]  ||
  r == [false, true, false, true, true]

private theorem b101001_step1 (b2 b3 b4 b5 b6 b7 : Bool) :
    let r := rightTwoStep [true, b2, b3, b4, b5, b6, b7]
    r.head? = some false → s101001_1 r = true := by
  revert b2 b3 b4 b5 b6 b7; decide

private theorem b101001_step2 (b1 b2 b3 b4 b5 b6 b7 : Bool) :
    s101001_1 [b1, b2, b3, b4, b5] = true →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6, b7]
    r.head? = some true → s101001_2 r = true := by
  revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem b101001_step3 (b1 b2 b3 b4 b5 b6 b7 : Bool) :
    s101001_2 [b1, b2, b3, b4, b5] = true →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6, b7]
    r.head? = some false → s101001_3 r = true := by
  revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem b101001_step4 (b1 b2 b3 b4 b5 b6 b7 : Bool) :
    s101001_3 [b1, b2, b3, b4, b5] = true →
    let r := rightTwoStep [b1, b2, b3, b4, b5, b6, b7]
    r.head? = some false → s101001_4 r = true := by
  revert b1 b2 b3 b4 b5 b6 b7; decide

private theorem b101001_step5 (b1 b2 b3 b4 b5 b6 b7 : Bool) :
    s101001_4 [b1, b2, b3, b4, b5] = true →
    (rightTwoStep [b1, b2, b3, b4, b5, b6, b7]).head? = some true → False := by
  revert b1 b2 b3 b4 b5 b6 b7; decide

/-- **LANDMARK 1D (Forbidden Word `101001` — Length 6)**. -/
theorem rule30_period2_forbid_101001 (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true)
    (m : Nat)
    (hu0 : evalCA rule30Local cfg (T0 + (m + m)) (x + 1) = true)
    (hu1 : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = false)
    (hu2 : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) = true)
    (hu3 : evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 1) = false)
    (hu4 : evalCA rule30Local cfg (T0 + ((m + 4) + (m + 4))) (x + 1) = false)
    (hu5 : evalCA rule30Local cfg (T0 + ((m + 5) + (m + 5))) (x + 1) = true) :
    False := by
  have hs1 : s101001_1 (r5 cfg x T0 (m + 1)) = true := by
    have hr := r5_step cfg x T0 heven hodd m
    have hh : (r5 cfg x T0 (m + 1)).head? = some false := by simp [r5, hu1]
    rw [hr] at hh ⊢
    simp only [r5, hu0, List.cons_append, List.nil_append] at hh ⊢
    exact b101001_step1 _ _ _ _ _ _ hh
  have hs2 : s101001_2 (r5 cfg x T0 (m + 2)) = true := by
    have hr := r5_step cfg x T0 heven hodd (m + 1)
    have hh : (r5 cfg x T0 (m + 2)).head? = some true := by simp [r5, hu2]
    rw [hr] at hh ⊢
    simp only [r5, List.cons_append, List.nil_append] at hs1 hh ⊢
    exact b101001_step2 _ _ _ _ _ _ _ hs1 hh
  have hs3 : s101001_3 (r5 cfg x T0 (m + 3)) = true := by
    have hr := r5_step cfg x T0 heven hodd (m + 2)
    have hh : (r5 cfg x T0 (m + 3)).head? = some false := by simp [r5, hu3]
    rw [hr] at hh ⊢
    simp only [r5, List.cons_append, List.nil_append] at hs2 hh ⊢
    exact b101001_step3 _ _ _ _ _ _ _ hs2 hh
  have hs4 : s101001_4 (r5 cfg x T0 (m + 4)) = true := by
    have hr := r5_step cfg x T0 heven hodd (m + 3)
    have hh : (r5 cfg x T0 (m + 4)).head? = some false := by simp [r5, hu4]
    rw [hr] at hh ⊢
    simp only [r5, List.cons_append, List.nil_append] at hs3 hh ⊢
    exact b101001_step4 _ _ _ _ _ _ _ hs3 hh
  have hr5 := r5_step cfg x T0 heven hodd (m + 4)
  have hh5 : (r5 cfg x T0 (m + 5)).head? = some true := by simp [r5, hu5]
  rw [hr5] at hh5
  simp only [r5, List.cons_append, List.nil_append] at hs4 hh5
  exact b101001_step5 _ _ _ _ _ _ _ hs4 hh5

/-- **LANDMARK 1E (Combined `Σ_right` Five-Forbidden-Word Law & Gap-1/2 Isolation)**. -/
theorem rule30_period2_sigma_right_laws (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true) :
    let u : Nat → Bool := fun m => evalCA rule30Local cfg (T0 + (m + m)) (x + 1)
    (∀ m, ¬ (u m = true ∧ u (m + 1) = true)) ∧
    (∀ m, ¬ (u m = false ∧ u (m + 1) = false ∧ u (m + 2) = false ∧
             u (m + 3) = false ∧ u (m + 4) = false)) ∧
    (∀ m, ¬ (u m = true ∧ u (m + 1) = false ∧ u (m + 2) = true ∧
             u (m + 3) = false ∧ u (m + 4) = false ∧ u (m + 5) = true)) ∧
    (∀ m, ¬ (u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
             u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧ u (m + 6) = true)) ∧
    (∀ m, ¬ (u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
             u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧
             u (m + 6) = false ∧ u (m + 7) = false ∧ u (m + 8) = true)) := by
  have h5b := rule30_period2_golden_mean_and_runs cfg x T0 heven hodd
  refine ⟨h5b.1, h5b.2.1, ?_, ?_, ?_⟩
  · intro m ⟨h0, h1, h2, h3, h4, h5⟩
    exact rule30_period2_forbid_101001 cfg x T0 heven hodd m h0 h1 h2 h3 h4 h5
  · intro m ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact rule30_period2_forbid_0100101 cfg x T0 heven hodd m h0 h1 h2 h3 h4 h5 h6
  · intro m ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact rule30_period2_forbid_010010001 cfg x T0 heven hodd m h0 h1 h2 h3 h4 h5 h6 h7 h8

/-! ## Part 2: Exact `evalZeroWall` Light-Cone Causality & $O(t)$ Incremental Diagonal Engine (Landmark 2) -/

/-- Left half-line slice `k ↦ cfg (x - 1 - k)` indexed by `Nat`. -/
def zLeft (x : Int) (cfg : Int → Bool) (k : Nat) : Bool :=
  cfg (x - 1 - (k : Int))

/-- Exact `Nat`-indexed zero-wall Rule 30 evolution `zwBit f t k`. -/
def zwBit (f : Nat → Bool) : Nat → Nat → Bool
  | 0, k => f k
  | t + 1, k =>
    rule30Local (zwBit f t (k + 1)) (zwBit f t k) (if k = 0 then false else zwBit f t (k - 1))

/-- Exact equivalence between `zwBit` and `evalZeroWall` from `Rule30.Aperiodicity`. -/
theorem zwBit_eq_evalZeroWall (x : Int) (init : Int → Bool) :
    ∀ (t k : Nat), zwBit (zLeft x init) t k = evalZeroWall x init t (x - 1 - (k : Int))
  | 0, k => by
    unfold zwBit zLeft evalZeroWall
    have hlt : x - 1 - (k : Int) < x := by omega
    rw [if_pos hlt]
  | t + 1, k => by
    unfold zwBit evalZeroWall zeroWallStep
    have hlt : x - 1 - (k : Int) < x := by omega
    rw [if_pos hlt]
    rw [zwBit_eq_evalZeroWall x init t (k + 1), zwBit_eq_evalZeroWall x init t k]
    have eL : x - 1 - ((k + 1 : Nat) : Int) = x - 1 - (k : Int) - 1 := by omega
    rw [eL]
    cases k with
    | zero =>
      have hge : ¬ (x - 1 - ((0 : Nat) : Int) + 1 < x) := by omega
      rw [if_pos rfl, if_neg hge]
    | succ k' =>
      have hne : k' + 1 ≠ 0 := by omega
      have hlt1 : x - 1 - ((k' + 1 : Nat) : Int) + 1 < x := by omega
      have eR : x - 1 - ((k' + 1 : Nat) : Int) + 1 = x - 1 - (k' : Int) := by omega
      rw [if_neg hne, if_pos hlt1, eR]
      exact congrArg (rule30Local _ _) (zwBit_eq_evalZeroWall x init t k')

/-- **LANDMARK 2A (Exact Light-Cone Causality of `zwBit`)**:
    `zwBit f t k` depends ONLY on `f j` for `j ≤ k + t`. -/
theorem zwBit_congr_cone (f g : Nat → Bool) :
    ∀ (t k : Nat), (∀ j : Nat, j ≤ k + t → f j = g j) → zwBit f t k = zwBit g t k
  | 0, k, h => h k (by omega)
  | t + 1, k, h => by
    unfold zwBit
    rw [zwBit_congr_cone f g t (k + 1) (fun j hj => h j (by omega)),
        zwBit_congr_cone f g t k (fun j hj => h j (by omega))]
    cases k with
    | zero => rfl
    | succ k' =>
      have hne : k' + 1 ≠ 0 := by omega
      have hsub : k' + 1 - 1 = k' := by omega
      rw [if_neg hne, if_neg hne, hsub]
      rw [zwBit_congr_cone f g t k' (fun j hj => h j (by omega))]

theorem zwBit_boundary_congr (f g : Nat → Bool) (t : Nat)
    (h : ∀ j : Nat, j ≤ t → f j = g j) : zwBit f t 0 = zwBit g t 0 :=
  zwBit_congr_cone f g t 0 (fun j hj => h j (by omega))

/-- Period-2 `01` survival predicate on a left half-line `f : Nat → Bool`. -/
def IsPeriod2Survivor (f : Nat → Bool) : Prop :=
  let u : Nat → Bool := fun m => !(zwBit f (m + m) 0)
  (∀ m : Nat, zwBit f (m + m + 1) 0 = true) ∧
  (∀ m, ¬ (u m = true ∧ u (m + 1) = true)) ∧
  (∀ m, ¬ (u m = false ∧ u (m + 1) = false ∧ u (m + 2) = false ∧
           u (m + 3) = false ∧ u (m + 4) = false)) ∧
  (∀ m, ¬ (u m = true ∧ u (m + 1) = false ∧ u (m + 2) = true ∧
           u (m + 3) = false ∧ u (m + 4) = false ∧ u (m + 5) = true)) ∧
  (∀ m, ¬ (u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
           u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧ u (m + 6) = true)) ∧
  (∀ m, ¬ (u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
           u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧
           u (m + 6) = false ∧ u (m + 7) = false ∧ u (m + 8) = true))

theorem period2_implies_IsPeriod2Survivor (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true) :
    IsPeriod2Survivor (zLeft x (evalCA rule30Local cfg T0)) := by
  have hno11 : ∀ t : Nat, T0 ≤ t →
      ¬ (evalCA rule30Local cfg t x = true ∧ evalCA rule30Local cfg (t + 1) x = true) := by
    intro t ht ⟨ht1, ht2⟩
    let s := t - T0
    have hts : t = T0 + s := by omega
    rw [hts] at ht1 ht2
    have hpar : s = (s / 2) + (s / 2) ∨ s = (s / 2) + (s / 2) + 1 := by omega
    cases hpar with
    | inl he => rw [he, heven (s / 2)] at ht1; exact Bool.noConfusion ht1
    | inr ho =>
      have e : T0 + s + 1 = T0 + ((s / 2 + 1) + (s / 2 + 1)) := by omega
      rw [e, heven (s / 2 + 1)] at ht2; exact Bool.noConfusion ht2
  have hdec := rule30_no11_autonomous_zero_wall_decoupling cfg x T0 hno11
  have h6 := rule30_period2_six_column_linear_collapse cfg x T0 heven hodd
  have hsr := rule30_period2_sigma_right_laws cfg x T0 heven hodd
  have hzw0 : ∀ s : Nat, zwBit (zLeft x (evalCA rule30Local cfg T0)) s 0 =
      evalCA rule30Local cfg (T0 + s) (x - 1) := by
    intro s
    rw [zwBit_eq_evalZeroWall]
    have e0 : x - 1 - ((0 : Nat) : Int) = x - 1 := by omega
    rw [e0, ← hdec s (x - 1) (by omega)]
  have hu_eq : ∀ m : Nat, (!(zwBit (zLeft x (evalCA rule30Local cfg T0)) (m + m) 0)) =
      evalCA rule30Local cfg (T0 + (m + m)) (x + 1) := by
    intro m
    rw [hzw0 (m + m)]
    have hm1 := (h6 m).1
    dsimp only at hm1
    rw [hm1, Bool.not_not]
  dsimp only [IsPeriod2Survivor]
  dsimp only at hsr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rw [hzw0 (m + m + 1)]; exact (h6 m).2.1
  · intro m; simp only [hu_eq]; exact hsr.1 m
  · intro m; simp only [hu_eq]; exact hsr.2.1 m
  · intro m; simp only [hu_eq]; exact hsr.2.2.1 m
  · intro m; simp only [hu_eq]; exact hsr.2.2.2.1 m
  · intro m; simp only [hu_eq]; exact hsr.2.2.2.2 m

/-- Finite-time violation predicate: `f` violates `IsPeriod2Survivor` using only boundary steps `≤ T`. -/
def ViolatesBy (f : Nat → Bool) (T : Nat) : Prop :=
  let u : Nat → Bool := fun m => !(zwBit f (m + m) 0)
  (∃ m, m + m + 1 ≤ T ∧ zwBit f (m + m + 1) 0 = false) ∨
  (∃ m, (m + 1) + (m + 1) ≤ T ∧ u m = true ∧ u (m + 1) = true) ∨
  (∃ m, (m + 4) + (m + 4) ≤ T ∧ u m = false ∧ u (m + 1) = false ∧ u (m + 2) = false ∧
        u (m + 3) = false ∧ u (m + 4) = false) ∨
  (∃ m, (m + 5) + (m + 5) ≤ T ∧ u m = true ∧ u (m + 1) = false ∧ u (m + 2) = true ∧
        u (m + 3) = false ∧ u (m + 4) = false ∧ u (m + 5) = true) ∨
  (∃ m, (m + 6) + (m + 6) ≤ T ∧ u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
        u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧ u (m + 6) = true) ∨
  (∃ m, (m + 8) + (m + 8) ≤ T ∧ u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
        u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧
        u (m + 6) = false ∧ u (m + 7) = false ∧ u (m + 8) = true)

theorem violatesBy_mono {f : Nat → Bool} {T1 T2 : Nat} (hle : T1 ≤ T2) :
    ViolatesBy f T1 → ViolatesBy f T2 := by
  intro h
  rcases h with ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩
  · exact Or.inl ⟨m, by omega, h1⟩
  · exact Or.inr (Or.inl ⟨m, by omega, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, by omega, h1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, by omega, h1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, by omega, h1⟩))))

theorem violatesBy_not_survivor {f : Nat → Bool} {T : Nat} :
    ViolatesBy f T → ¬ IsPeriod2Survivor f := by
  intro hv hs
  rcases hs with ⟨hodd, h11, h05, h6, h7, h9⟩
  rcases hv with ⟨m, _, h⟩ | ⟨m, _, h⟩ | ⟨m, _, h⟩ | ⟨m, _, h⟩ | ⟨m, _, h⟩ | ⟨m, _, h⟩
  · rw [hodd m] at h; exact Bool.noConfusion h
  · exact h11 m h
  · exact h05 m h
  · exact h6 m h
  · exact h7 m h
  · exact h9 m h

theorem violatesBy_congr {f g : Nat → Bool} {T : Nat}
    (heq : ∀ j : Nat, j ≤ T → f j = g j) : ViolatesBy f T → ViolatesBy g T := by
  have hzw : ∀ t, t ≤ T → zwBit f t 0 = zwBit g t 0 := fun t ht =>
    zwBit_boundary_congr f g t (fun j hj => heq j (by omega))
  intro hv
  rcases hv with ⟨m, hm, h⟩ | ⟨m, hm, h0, h1⟩ | ⟨m, hm, h0, h1, h2, h3, h4⟩ |
                 ⟨m, hm, h0, h1, h2, h3, h4, h5⟩ | ⟨m, hm, h0, h1, h2, h3, h4, h5, h6⟩ |
                 ⟨m, hm, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl ⟨m, hm, by rw [← hzw _ hm]; exact h⟩
  · exact Or.inr (Or.inl ⟨m, hm,
      by dsimp only; rw [← hzw _ (by omega)]; exact h0,
      by dsimp only; rw [← hzw _ (by omega)]; exact h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, hm,
      by dsimp only; rw [← hzw _ (by omega)]; exact h0,
      by dsimp only; rw [← hzw _ (by omega)]; exact h1,
      by dsimp only; rw [← hzw _ (by omega)]; exact h2,
      by dsimp only; rw [← hzw _ (by omega)]; exact h3,
      by dsimp only; rw [← hzw _ (by omega)]; exact h4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm,
      by dsimp only; rw [← hzw _ (by omega)]; exact h0,
      by dsimp only; rw [← hzw _ (by omega)]; exact h1,
      by dsimp only; rw [← hzw _ (by omega)]; exact h2,
      by dsimp only; rw [← hzw _ (by omega)]; exact h3,
      by dsimp only; rw [← hzw _ (by omega)]; exact h4,
      by dsimp only; rw [← hzw _ (by omega)]; exact h5⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm,
      by dsimp only; rw [← hzw _ (by omega)]; exact h0,
      by dsimp only; rw [← hzw _ (by omega)]; exact h1,
      by dsimp only; rw [← hzw _ (by omega)]; exact h2,
      by dsimp only; rw [← hzw _ (by omega)]; exact h3,
      by dsimp only; rw [← hzw _ (by omega)]; exact h4,
      by dsimp only; rw [← hzw _ (by omega)]; exact h5,
      by dsimp only; rw [← hzw _ (by omega)]; exact h6⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm,
      by dsimp only; rw [← hzw _ (by omega)]; exact h0,
      by dsimp only; rw [← hzw _ (by omega)]; exact h1,
      by dsimp only; rw [← hzw _ (by omega)]; exact h2,
      by dsimp only; rw [← hzw _ (by omega)]; exact h3,
      by dsimp only; rw [← hzw _ (by omega)]; exact h4,
      by dsimp only; rw [← hzw _ (by omega)]; exact h5,
      by dsimp only; rw [← hzw _ (by omega)]; exact h6,
      by dsimp only; rw [← hzw _ (by omega)]; exact h7,
      by dsimp only; rw [← hzw _ (by omega)]; exact h8⟩))))

/-! ### $O(t)$ Incremental Diagonal Simulator & Soundness (Landmark 2B) -/

/-- Exact forbidden-word suffix detector on reversed `u`-history `[u_m, u_{m-1}, ...]`. -/
def isBadUHist : List Bool → Bool
  | true :: true :: _ => true
  | false :: false :: false :: false :: false :: _ => true
  | true :: false :: false :: true :: false :: true :: _ => true
  | true :: false :: true :: false :: false :: true :: false :: _ => true
  | true :: false :: false :: false :: true :: false :: false :: true :: false :: _ => true
  | _ => false

/-- $O(t)$ incremental diagonal push: given `newL = zwBit f 0 pos` and the two previous diagonals
    `curD` (length `pos`) and `prevD` (length `pos - 1`), computes `(nextD, zwBit f pos 0)`.
    Uses explicit `match` (never `.1`/`.2` projections on a `let`) so Lean's call-by-name kernel
    reducer evaluates each recursive call strictly ONCE (true $O(t)$!). -/
def pushDiagAux (newL : Bool) : List Bool → List Bool → List Bool × Bool
  | [], _ => ([newL], newL)
  | [m], _ =>
    let b := rule30Local newL m false
    ([newL, b], b)
  | m :: mrest, r :: rrest =>
    match pushDiagAux (rule30Local newL m r) mrest rrest with
    | (d, b) => (newL :: d, b)
  | m :: mrest, [] =>
    match pushDiagAux (rule30Local newL m false) mrest [] with
    | (d, b) => (newL :: d, b)

/-- **LANDMARK 2B (Exact $O(t)$ Incremental Diagonal Soundness)**. -/
theorem pushDiagAux_ofFn (f : Nat → Bool) :
    ∀ (L t : Nat),
      pushDiagAux (zwBit f t L)
        (List.ofFn (fun i : Fin L => zwBit f (t + i.val) (L - 1 - i.val)))
        (List.ofFn (fun i : Fin (L - 1) => zwBit f (t + i.val) (L - 2 - i.val))) =
      (List.ofFn (fun i : Fin (L + 1) => zwBit f (t + i.val) (L - i.val)),
       zwBit f (t + L) 0)
  | 0, t => by simp [pushDiagAux, List.ofFn_succ]
  | 1, t => by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
               Nat.add_zero, Nat.sub_self, Nat.sub_zero, pushDiagAux,
               Prod.mk.injEq, List.cons.injEq, true_and, and_true]
    exact ⟨rfl, rfl⟩
  | L + 2, t => by
    have hcur :
        List.ofFn (fun i : Fin (L + 2) => zwBit f (t + i.val) (L + 2 - 1 - i.val)) =
        zwBit f t (L + 1) ::
          (zwBit f (t + 1) L ::
            List.ofFn (fun i : Fin L => zwBit f (t + (i.val + 1 + 1)) (L - 1 - i.val))) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      · congr 1; congr 1; funext i; congr 1; omega
    have hprev :
        List.ofFn (fun i : Fin (L + 2 - 1) => zwBit f (t + i.val) (L + 2 - 2 - i.val)) =
        zwBit f t L ::
          List.ofFn (fun i : Fin L => zwBit f (t + (i.val + 1)) (L - 1 - i.val)) := by
      have e1 : L + 2 - 1 = L + 1 := by omega
      rw [e1, List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      · congr 1; funext i; congr 1; omega
    rw [hcur, hprev]
    unfold pushDiagAux
    have hstep : rule30Local (zwBit f t (L + 2)) (zwBit f t (L + 1)) (zwBit f t L) =
                 zwBit f (t + 1) (L + 1) := by
      change rule30Local (zwBit f t (L + 2)) (zwBit f t (L + 1)) (zwBit f t L) =
             rule30Local (zwBit f t (L + 1 + 1)) (zwBit f t (L + 1))
               (if L + 1 = 0 then false else zwBit f t (L + 1 - 1))
      have hne : L + 1 ≠ 0 := by omega
      rw [if_neg hne]; rfl
    rw [hstep]
    have hcur' :
        zwBit f (t + 1) L ::
          List.ofFn (fun i : Fin L => zwBit f (t + (i.val + 1 + 1)) (L - 1 - i.val)) =
        List.ofFn (fun i : Fin (L + 1) => zwBit f (t + 1 + i.val) (L + 1 - 1 - i.val)) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      congr 1; funext i
      have e1 : t + (i.val + 1 + 1) = t + 1 + (i.val + 1) := by omega
      have e2 : L - 1 - i.val = L + 1 - 1 - (i.val + 1) := by omega
      rw [e1, e2]
    have hprev' :
        List.ofFn (fun i : Fin L => zwBit f (t + (i.val + 1)) (L - 1 - i.val)) =
        List.ofFn (fun i : Fin (L + 1 - 1) => zwBit f (t + 1 + i.val) (L + 1 - 2 - i.val)) := by
      have e0 : L + 1 - 1 = L := by omega
      rw [e0]; congr 1; funext i
      have e1 : t + (i.val + 1) = t + 1 + i.val := by omega
      have e2 : L - 1 - i.val = L + 1 - 2 - i.val := by omega
      rw [e1, e2]
    dsimp only
    rw [hcur', hprev', pushDiagAux_ofFn f (L + 1) (t + 1)]
    dsimp only
    apply Prod.ext
    · rw [List.ofFn_succ (f := fun i : Fin (L + 2 + 1) => zwBit f (t + i.val) (L + 2 - i.val))]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.sub_zero]
      congr 1; congr 1; funext i
      have e1 : t + 1 + i.val = t + (i.val + 1) := by omega
      have e2 : L + 1 - i.val = L + 2 - (i.val + 1) := by omega
      rw [e1, e2]
    · have e : t + 1 + (L + 1) = t + (L + 2) := by omega
      rw [e]

private def diagOf (f : Nat → Bool) (pos : Nat) : List Bool :=
  List.ofFn (fun i : Fin pos => zwBit f i.val (pos - 1 - i.val))

private theorem pushDiag_step (f : Nat → Bool) (pos : Nat) :
    pushDiagAux (f pos) (diagOf f pos) (diagOf f (pos - 1)) =
    (diagOf f (pos + 1), zwBit f pos 0) := by
  have h := pushDiagAux_ofFn f pos 0
  simp only [Nat.zero_add] at h
  exact h

private def HistMatches (f : Nat → Bool) (m : Nat) (h : List Bool) : Prop :=
  ∀ (k : Nat) (b : Bool), h[k]? = some b → k < m ∧ (!(zwBit f ((m - 1 - k) + (m - 1 - k)) 0)) = b

private theorem histMatches_cons (f : Nat → Bool) (m : Nat) (h : List Bool)
    (hm : HistMatches f m h) :
    HistMatches f (m + 1) ((!(zwBit f (m + m) 0)) :: h) := by
  intro k b hk
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero] at hk
    have hb := Option.some.inj hk
    refine ⟨by omega, ?_⟩
    have e : m + 1 - 1 - 0 = m := by omega
    rw [e, hb]
  | succ k' =>
    simp only [List.getElem?_cons_succ] at hk
    rcases hm k' b hk with ⟨hlt, heq⟩
    refine ⟨by omega, ?_⟩
    have e : m + 1 - 1 - (k' + 1) = m - 1 - k' := by omega
    rw [e]; exact heq

private theorem histMatches_take (f : Nat → Bool) (m : Nat) (h : List Bool) (n : Nat)
    (hm : HistMatches f m h) : HistMatches f m (h.take n) := by
  intro k b hk
  rw [List.getElem?_take] at hk
  cases (inferInstance : Decidable (k < n)) with
  | isFalse hlt => rw [if_neg hlt] at hk; exact False.elim (Option.noConfusion hk)
  | isTrue hlt => rw [if_pos hlt] at hk; exact hm k b hk

private theorem isBadUHist_implies_violates (f : Nat → Bool) (m T : Nat) (h : List Bool)
    (hmT : m + m ≤ T)
    (hmatch : HistMatches f (m + 1) h)
    (hbad : isBadUHist h = true) :
    ViolatesBy f T := by
  have get_h : ∀ (k : Nat) (b : Bool), h[k]? = some b →
      k ≤ m ∧ (!(zwBit f ((m - k) + (m - k)) 0)) = b := by
    intro k b hk
    rcases hmatch k b hk with ⟨hlt, heq⟩
    have e : m + 1 - 1 - k = m - k := by omega
    rw [e] at heq
    exact ⟨by omega, heq⟩
  match h with
  | true :: true :: _ =>
    have h0 := get_h 0 true (by simp)
    have h1 := get_h 1 true (by simp)
    refine Or.inr (Or.inl ⟨m - 1, by omega, ?_, ?_⟩)
    · exact h1.2
    · have e : m - 1 + 1 = m - 0 := by omega
      dsimp only; rw [e]; exact h0.2
  | false :: false :: false :: false :: false :: _ =>
    have h0 := get_h 0 false (by simp)
    have h1 := get_h 1 false (by simp)
    have h2 := get_h 2 false (by simp)
    have h3 := get_h 3 false (by simp)
    have h4 := get_h 4 false (by simp)
    refine Or.inr (Or.inr (Or.inl ⟨m - 4, by omega, ?_, ?_, ?_, ?_, ?_⟩))
    · exact h4.2
    · have e : m - 4 + 1 = m - 3 := by omega
      dsimp only; rw [e]; exact h3.2
    · have e : m - 4 + 2 = m - 2 := by omega
      dsimp only; rw [e]; exact h2.2
    · have e : m - 4 + 3 = m - 1 := by omega
      dsimp only; rw [e]; exact h1.2
    · have e : m - 4 + 4 = m - 0 := by omega
      dsimp only; rw [e]; exact h0.2
  | true :: false :: false :: true :: false :: true :: _ =>
    have h0 := get_h 0 true (by simp)
    have h1 := get_h 1 false (by simp)
    have h2 := get_h 2 false (by simp)
    have h3 := get_h 3 true (by simp)
    have h4 := get_h 4 false (by simp)
    have h5 := get_h 5 true (by simp)
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m - 5, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
    · exact h5.2
    · have e : m - 5 + 1 = m - 4 := by omega
      dsimp only; rw [e]; exact h4.2
    · have e : m - 5 + 2 = m - 3 := by omega
      dsimp only; rw [e]; exact h3.2
    · have e : m - 5 + 3 = m - 2 := by omega
      dsimp only; rw [e]; exact h2.2
    · have e : m - 5 + 4 = m - 1 := by omega
      dsimp only; rw [e]; exact h1.2
    · have e : m - 5 + 5 = m - 0 := by omega
      dsimp only; rw [e]; exact h0.2
  | true :: false :: true :: false :: false :: true :: false :: _ =>
    have h0 := get_h 0 true (by simp)
    have h1 := get_h 1 false (by simp)
    have h2 := get_h 2 true (by simp)
    have h3 := get_h 3 false (by simp)
    have h4 := get_h 4 false (by simp)
    have h5 := get_h 5 true (by simp)
    have h6 := get_h 6 false (by simp)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m - 6, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))
    · exact h6.2
    · have e : m - 6 + 1 = m - 5 := by omega
      dsimp only; rw [e]; exact h5.2
    · have e : m - 6 + 2 = m - 4 := by omega
      dsimp only; rw [e]; exact h4.2
    · have e : m - 6 + 3 = m - 3 := by omega
      dsimp only; rw [e]; exact h3.2
    · have e : m - 6 + 4 = m - 2 := by omega
      dsimp only; rw [e]; exact h2.2
    · have e : m - 6 + 5 = m - 1 := by omega
      dsimp only; rw [e]; exact h1.2
    · have e : m - 6 + 6 = m - 0 := by omega
      dsimp only; rw [e]; exact h0.2
  | true :: false :: false :: false :: true :: false :: false :: true :: false :: _ =>
    have h0 := get_h 0 true (by simp)
    have h1 := get_h 1 false (by simp)
    have h2 := get_h 2 false (by simp)
    have h3 := get_h 3 false (by simp)
    have h4 := get_h 4 true (by simp)
    have h5 := get_h 5 false (by simp)
    have h6 := get_h 6 false (by simp)
    have h7 := get_h 7 true (by simp)
    have h8 := get_h 8 false (by simp)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m - 8, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))
    · exact h8.2
    · have e : m - 8 + 1 = m - 7 := by omega
      dsimp only; rw [e]; exact h7.2
    · have e : m - 8 + 2 = m - 6 := by omega
      dsimp only; rw [e]; exact h6.2
    · have e : m - 8 + 3 = m - 5 := by omega
      dsimp only; rw [e]; exact h5.2
    · have e : m - 8 + 4 = m - 4 := by omega
      dsimp only; rw [e]; exact h4.2
    · have e : m - 8 + 5 = m - 3 := by omega
      dsimp only; rw [e]; exact h3.2
    · have e : m - 8 + 6 = m - 2 := by omega
      dsimp only; rw [e]; exact h2.2
    · have e : m - 8 + 7 = m - 1 := by omega
      dsimp only; rw [e]; exact h1.2
    · have e : m - 8 + 8 = m - 0 := by omega
      dsimp only; rw [e]; exact h0.2

/-- Incremental constant-tail checker: extends `(prevD, curD)` with constant bit `c` from `pos` to `T`. -/
def checkConstTail (c : Bool) (T pos : Nat) (odd : Bool) (uHist : List Bool)
    (prevD curD : List Bool) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if pos > T then false
    else
      match pushDiagAux c curD prevD with
      | (nxtD, bnd) =>
        if odd then
          if !bnd then true
          else checkConstTail c T (pos + 1) false uHist curD nxtD fuel
        else
          let h := (!bnd) :: uHist
          if isBadUHist h then true
          else checkConstTail c T (pos + 1) true (h.take 8) curD nxtD fuel

/-- Parity + `u`-history state invariant at step `pos`. -/
private def StateOk (f : Nat → Bool) (pos : Nat) (odd : Bool) (uHist : List Bool) : Prop :=
  (odd = false → pos = (pos / 2) + (pos / 2) ∧ HistMatches f (pos / 2) uHist) ∧
  (odd = true  → pos = (pos / 2) + (pos / 2) + 1 ∧ HistMatches f (pos / 2 + 1) uHist)

private theorem stateOk_zero (f : Nat → Bool) : StateOk f 0 false [] := by
  refine ⟨fun _ => ⟨rfl, fun _ _ hk => by simp at hk⟩, fun h => Bool.noConfusion h⟩

private theorem stateOk_step_odd (f : Nat → Bool) (pos : Nat) (uHist : List Bool)
    (hok : StateOk f pos true uHist) :
    StateOk f (pos + 1) false uHist := by
  rcases hok.2 rfl with ⟨hpos, hm⟩
  refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
  have e : (pos + 1) / 2 = pos / 2 + 1 := by omega
  rw [e]
  exact ⟨by omega, hm⟩

private theorem stateOk_step_even (f : Nat → Bool) (pos : Nat) (uHist : List Bool)
    (hok : StateOk f pos false uHist) :
    StateOk f (pos + 1) true (((!(zwBit f pos 0)) :: uHist).take 8) := by
  rcases hok.1 rfl with ⟨hpos, hm⟩
  refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
  have e1 : (pos + 1) / 2 = pos / 2 := by omega
  have e2 : pos = (pos / 2) + (pos / 2) := hpos
  rw [e1]
  refine ⟨by omega, ?_⟩
  apply histMatches_take
  have hcons := histMatches_cons f (pos / 2) uHist hm
  rw [← e2] at hcons
  exact hcons

private theorem checkConstTail_sound (c : Bool) (T : Nat) :
    ∀ (fuel pos : Nat) (odd : Bool) (uHist : List Bool) (f : Nat → Bool),
      StateOk f pos odd uHist →
      (∀ k : Nat, pos ≤ k → f k = c) →
      checkConstTail c T pos odd uHist (diagOf f (pos - 1)) (diagOf f pos) fuel = true →
      ViolatesBy f T
  | 0, _, _, _, _, _, _, hchk => by simp [checkConstTail] at hchk
  | fuel + 1, pos, odd, uHist, f, hok, htail, hchk => by
    unfold checkConstTail at hchk
    cases (inferInstance : Decidable (pos > T)) with
    | isTrue hgt => rw [if_pos hgt] at hchk; exact Bool.noConfusion hchk
    | isFalse hgt =>
      rw [if_neg hgt] at hchk
      have hposle : pos ≤ T := by omega
      have hfc : c = f pos := (htail pos (Nat.le_refl pos)).symm
      have hstep : pushDiagAux c (diagOf f pos) (diagOf f (pos - 1)) =
                   (diagOf f (pos + 1), zwBit f pos 0) := by
        rw [hfc]; exact pushDiag_step f pos
      rw [hstep] at hchk
      dsimp only at hchk
      cases odd with
      | true =>
        rw [if_pos rfl] at hchk
        cases hb : zwBit f pos 0 with
        | false =>
          rcases hok.2 rfl with ⟨hpos, _⟩
          exact Or.inl ⟨pos / 2, by omega, by rw [← hpos]; exact hb⟩
        | true =>
          rw [hb] at hchk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hchk' : checkConstTail c T (pos + 1) false uHist
              (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
            rw [Nat.add_sub_cancel]; exact hchk
          exact checkConstTail_sound c T fuel (pos + 1) false uHist f
            (stateOk_step_odd f pos uHist hok) (fun k hk => htail k (by omega)) hchk'
      | false =>
        rw [if_neg Bool.false_ne_true] at hchk
        cases hbad : isBadUHist ((!(zwBit f pos 0)) :: uHist) with
        | true =>
          rcases hok.1 rfl with ⟨hpos, hm⟩
          have hcons := histMatches_cons f (pos / 2) uHist hm
          rw [← hpos] at hcons
          exact isBadUHist_implies_violates f (pos / 2) T ((!(zwBit f pos 0)) :: uHist)
            (by omega) hcons hbad
        | false =>
          rw [hbad, if_neg Bool.false_ne_true] at hchk
          have hchk' : checkConstTail c T (pos + 1) true (((!(zwBit f pos 0)) :: uHist).take 8)
              (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
            rw [Nat.add_sub_cancel]; exact hchk
          exact checkConstTail_sound c T fuel (pos + 1) true (((!(zwBit f pos 0)) :: uHist).take 8) f
            (stateOk_step_even f pos uHist hok) (fun k hk => htail k (by omega)) hchk'

/-! ## Part 3: Constructive Hamming-Weight & Bounded-Variation Light-Cone Induction -/

/-- Constructive Hamming-weight bound: `f : Nat → Bool` has at most `w` indices with `f k = true`. -/
inductive HasAtMostOnes : (Nat → Bool) → Nat → Prop
  | zero {f : Nat → Bool} : (∀ k : Nat, f k = false) → HasAtMostOnes f 0
  | addOne {f : Nat → Bool} {w : Nat} (a : Nat) :
      HasAtMostOnes (fun k => if k = a then false else f k) w →
      HasAtMostOnes f (w + 1)

theorem hasAtMostOnes_congr {f g : Nat → Bool} {w : Nat}
    (heq : ∀ k, f k = g k) (h : HasAtMostOnes f w) : HasAtMostOnes g w := by
  induction h generalizing g with
  | zero hf =>
    exact HasAtMostOnes.zero (fun k => by rw [← heq k]; exact hf k)
  | addOne a _ ih =>
    apply HasAtMostOnes.addOne a
    apply ih
    intro k; dsimp only
    cases (inferInstance : Decidable (k = a)) with
    | isTrue hka => rw [if_pos hka, if_pos hka]
    | isFalse hka => rw [if_neg hka, if_neg hka]; exact heq k

theorem hasAtMostOnes_mono_le {f g : Nat → Bool} {w : Nat}
    (hle : ∀ k, g k = true → f k = true) (h : HasAtMostOnes f w) : HasAtMostOnes g w := by
  induction h generalizing g with
  | zero hf =>
    apply HasAtMostOnes.zero
    intro k
    cases hgk : g k with
    | false => rfl
    | true =>
      have hft := hle k hgk
      rw [hf k] at hft; exact Bool.noConfusion hft
  | addOne a _ ih =>
    apply HasAtMostOnes.addOne a
    apply ih
    intro k hk; dsimp only at hk ⊢
    cases (inferInstance : Decidable (k = a)) with
    | isTrue hka => rw [if_pos hka] at hk; exact Bool.noConfusion hk
    | isFalse hka => rw [if_neg hka] at hk ⊢; exact hle k hk

theorem hasAtMostOnes_peel_true :
    ∀ {w : Nat} {f : Nat → Bool} (b : Nat),
      HasAtMostOnes f (w + 1) → f b = true →
      HasAtMostOnes (fun k => if k = b then false else f k) w := by
  intro w
  induction w with
  | zero =>
    intro f b hf hfb
    cases hf with
    | addOne a ha =>
      cases ha with
      | zero hzero =>
        apply HasAtMostOnes.zero
        intro k; dsimp only
        cases (inferInstance : Decidable (k = b)) with
        | isTrue hkb => rw [if_pos hkb]
        | isFalse hkb =>
          rw [if_neg hkb]
          have hba : b = a := by
            cases (inferInstance : Decidable (b = a)) with
            | isTrue h => exact h
            | isFalse h =>
              have hz := hzero b; dsimp only at hz
              rw [if_neg h, hfb] at hz; exact Bool.noConfusion hz
          have hka : k ≠ a := by omega
          have hz := hzero k; dsimp only at hz
          rw [if_neg hka] at hz; exact hz
  | succ w' ih =>
    intro f b hf hfb
    cases hf with
    | addOne a ha =>
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hba => subst hba; exact ha
      | isFalse hba =>
        apply HasAtMostOnes.addOne a
        have hfb' : (fun k => if k = a then false else f k) b = true := by
          dsimp only; rw [if_neg hba]; exact hfb
        have hpeel := ih b ha hfb'
        apply hasAtMostOnes_congr _ hpeel
        intro k; dsimp only
        cases (inferInstance : Decidable (k = a)) with
        | isTrue hka =>
          cases (inferInstance : Decidable (k = b)) with
          | isTrue hkb => rw [if_pos hkb, if_pos hka]
          | isFalse hkb => rw [if_neg hkb, if_pos hka, if_pos hka]
        | isFalse hka =>
          cases (inferInstance : Decidable (k = b)) with
          | isTrue hkb => rw [if_pos hkb, if_neg hka, if_pos hkb]
          | isFalse hkb => rw [if_neg hkb, if_neg hka, if_neg hka, if_neg hkb]

theorem hasAtMostOnes_split (B : Nat) :
    ∀ {w : Nat} {f : Nat → Bool},
      HasAtMostOnes f w →
      (∀ k : Nat, B < k → f k = false) ∨ (∃ a : Nat, B < a ∧ f a = true)
  | _, _, HasAtMostOnes.zero hzero => Or.inl (fun k _ => hzero k)
  | _, f, HasAtMostOnes.addOne a ha => by
    cases hasAtMostOnes_split B ha with
    | inr hex =>
      rcases hex with ⟨c, hBc, hfc⟩
      cases (inferInstance : Decidable (c = a)) with
      | isTrue hca => rw [if_pos hca] at hfc; exact Bool.noConfusion hfc
      | isFalse hca => rw [if_neg hca] at hfc; exact Or.inr ⟨c, hBc, hfc⟩
    | inl hall =>
      cases hfa : f a with
      | false =>
        left; intro k hk
        cases (inferInstance : Decidable (k = a)) with
        | isTrue hka => rw [hka, hfa]
        | isFalse hka =>
          have hz := hall k hk
          rw [if_neg hka] at hz; exact hz
      | true =>
        cases (inferInstance : Decidable (B < a)) with
        | isTrue hBa => exact Or.inr ⟨a, hBa, hfa⟩
        | isFalse hBa =>
          left; intro k hk
          have hka : k ≠ a := by omega
          have hz := hall k hk
          rw [if_neg hka] at hz; exact hz

/-! ### Landmark 3: Dimitrov–Howe Arbitrary-Width Hamming-Weight Elimination -/

/-- $O(t)$-per-step incremental branch-and-bound checker for Hamming weight `≤ wRem` on `[0 .. maxPos]`. -/
def checkWeightInc (wRem maxPos T pos : Nat) (odd : Bool) (uHist : List Bool)
    (prevD curD : List Bool) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if wRem == 0 || pos > maxPos then
      checkConstTail false T pos odd uHist prevD curD (T + 1 - pos)
    else
      (match pushDiagAux false curD prevD with
       | (nxtD, bnd) =>
         if odd then
           if !bnd then true
           else checkWeightInc wRem maxPos T (pos + 1) false uHist curD nxtD fuel
         else
           let h0 := (!bnd) :: uHist
           if isBadUHist h0 then true
           else checkWeightInc wRem maxPos T (pos + 1) true (h0.take 8) curD nxtD fuel) &&
      (match pushDiagAux true curD prevD with
       | (nxtD, bnd) =>
         if odd then
           if !bnd then true
           else checkWeightInc (wRem - 1) maxPos T (pos + 1) false uHist curD nxtD fuel
         else
           let h1 := (!bnd) :: uHist
           if isBadUHist h1 then true
           else checkWeightInc (wRem - 1) maxPos T (pos + 1) true (h1.take 8) curD nxtD fuel)

private theorem checkWeightInc_sound (maxPos T : Nat) (hMT : maxPos ≤ T) :
    ∀ (fuel wRem pos : Nat) (odd : Bool) (uHist : List Bool) (f : Nat → Bool),
      pos ≤ T + 1 →
      StateOk f pos odd uHist →
      (∀ k : Nat, maxPos < k → f k = false) →
      HasAtMostOnes (fun k => if k < pos then false else f k) wRem →
      checkWeightInc wRem maxPos T pos odd uHist (diagOf f (pos - 1)) (diagOf f pos) fuel = true →
      ViolatesBy f T
  | 0, _, _, _, _, _, _, _, _, _, hchk => by simp [checkWeightInc] at hchk
  | fuel + 1, wRem, pos, odd, uHist, f, hposT, hok, hsupp, hrem, hchk => by
    unfold checkWeightInc at hchk
    cases h2 : (wRem == 0 || decide (pos > maxPos)) with
    | true =>
      rw [h2, if_pos rfl] at hchk
      have htail : ∀ k : Nat, pos ≤ k → f k = false := by
        intro k hk
        cases h2' : (wRem == 0) with
        | true =>
          have hw0 : wRem = 0 := of_decide_eq_true h2'
          subst hw0
          cases hrem with
          | zero hz =>
            have hzk := hz k; dsimp only at hzk
            rw [if_neg (by omega)] at hzk; exact hzk
        | false =>
          rw [h2', Bool.false_or] at h2
          have hgt : pos > maxPos := of_decide_eq_true h2
          exact hsupp k (by omega)
      exact checkConstTail_sound false T (T + 1 - pos) pos odd uHist f hok htail hchk
    | false =>
      rw [h2, if_neg Bool.false_ne_true] at hchk
      have hwne : wRem ≠ 0 := by intro hw0; rw [hw0] at h2; simp at h2
      have hposle : pos ≤ maxPos := by
        have : decide (pos > maxPos) = false := by cases h2' : (wRem == 0) <;> simp_all
        have : ¬ (pos > maxPos) := of_decide_eq_false this
        omega
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hok0, hok1⟩
      dsimp only at hok0 hok1
      cases hfp : f pos with
      | false =>
        have hstep : pushDiagAux false (diagOf f pos) (diagOf f (pos - 1)) =
                     (diagOf f (pos + 1), zwBit f pos 0) := by
          rw [← hfp]; exact pushDiag_step f pos
        rw [hstep] at hok0
        dsimp only at hok0
        have hrem' : HasAtMostOnes (fun k => if k < pos + 1 then false else f k) wRem := by
          apply hasAtMostOnes_mono_le _ hrem
          intro k hk; dsimp only at hk ⊢
          cases (inferInstance : Decidable (k < pos + 1)) with
          | isTrue hlt => rw [if_pos hlt] at hk; exact Bool.noConfusion hk
          | isFalse hlt => rw [if_neg hlt] at hk; rw [if_neg (by omega)]; exact hk
        cases odd with
        | true =>
          rw [if_pos rfl] at hok0
          cases hb : zwBit f pos 0 with
          | false =>
            rcases hok.2 rfl with ⟨hpos, _⟩
            exact Or.inl ⟨pos / 2, by omega, by rw [← hpos]; exact hb⟩
          | true =>
            rw [hb] at hok0
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok0
            have hok0' : checkWeightInc wRem maxPos T (pos + 1) false uHist
                (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
              have ep : pos + 1 - 1 = pos := by omega
              rw [ep]; exact hok0
            exact checkWeightInc_sound maxPos T hMT fuel wRem (pos + 1) false uHist f
              (by omega) (stateOk_step_odd f pos uHist hok) hsupp hrem' hok0'
        | false =>
          rw [if_neg Bool.false_ne_true] at hok0
          cases hbad : isBadUHist ((!(zwBit f pos 0)) :: uHist) with
          | true =>
            rcases hok.1 rfl with ⟨hpos, hm⟩
            have hcons := histMatches_cons f (pos / 2) uHist hm
            rw [← hpos] at hcons
            exact isBadUHist_implies_violates f (pos / 2) T ((!(zwBit f pos 0)) :: uHist)
              (by omega) hcons hbad
          | false =>
            rw [hbad, if_neg Bool.false_ne_true] at hok0
            have hok0' : checkWeightInc wRem maxPos T (pos + 1) true
                (((!(zwBit f pos 0)) :: uHist).take 8)
                (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
              have ep : pos + 1 - 1 = pos := by omega
              rw [ep]; exact hok0
            exact checkWeightInc_sound maxPos T hMT fuel wRem (pos + 1) true
              (((!(zwBit f pos 0)) :: uHist).take 8) f
              (by omega) (stateOk_step_even f pos uHist hok) hsupp hrem' hok0'
      | true =>
        have hstep : pushDiagAux true (diagOf f pos) (diagOf f (pos - 1)) =
                     (diagOf f (pos + 1), zwBit f pos 0) := by
          rw [← hfp]; exact pushDiag_step f pos
        rw [hstep] at hok1
        dsimp only at hok1
        cases wRem with
        | zero => exact False.elim (hwne rfl)
        | succ w' =>
          have hft : (fun k => if k < pos then false else f k) pos = true := by
            dsimp only; rw [if_neg (by omega)]; exact hfp
          have hpeel := hasAtMostOnes_peel_true pos hrem hft
          have hrem' : HasAtMostOnes (fun k => if k < pos + 1 then false else f k) w' := by
            apply hasAtMostOnes_congr _ hpeel
            intro k; dsimp only
            cases (inferInstance : Decidable (k = pos)) with
            | isTrue hkp => rw [if_pos hkp, if_pos (by omega)]
            | isFalse hkp =>
              rw [if_neg hkp]
              cases (inferInstance : Decidable (k < pos)) with
              | isTrue hlt => rw [if_pos hlt, if_pos (by omega)]
              | isFalse hlt => rw [if_neg hlt, if_neg (by omega)]
          have ew : w' + 1 - 1 = w' := by omega
          rw [ew] at hok1
          cases odd with
          | true =>
            rw [if_pos rfl] at hok1
            cases hb : zwBit f pos 0 with
            | false =>
              rcases hok.2 rfl with ⟨hpos, _⟩
              exact Or.inl ⟨pos / 2, by omega, by rw [← hpos]; exact hb⟩
            | true =>
              rw [hb] at hok1
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
              have hok1' : checkWeightInc w' maxPos T (pos + 1) false uHist
                  (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
                have ep : pos + 1 - 1 = pos := by omega
                rw [ep]; exact hok1
              exact checkWeightInc_sound maxPos T hMT fuel w' (pos + 1) false uHist f
                (by omega) (stateOk_step_odd f pos uHist hok) hsupp hrem' hok1'
          | false =>
            rw [if_neg Bool.false_ne_true] at hok1
            cases hbad : isBadUHist ((!(zwBit f pos 0)) :: uHist) with
            | true =>
              rcases hok.1 rfl with ⟨hpos, hm⟩
              have hcons := histMatches_cons f (pos / 2) uHist hm
              rw [← hpos] at hcons
              exact isBadUHist_implies_violates f (pos / 2) T ((!(zwBit f pos 0)) :: uHist)
                (by omega) hcons hbad
            | false =>
              rw [hbad, if_neg Bool.false_ne_true] at hok1
              have hok1' : checkWeightInc w' maxPos T (pos + 1) true
                  (((!(zwBit f pos 0)) :: uHist).take 8)
                  (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
                have ep : pos + 1 - 1 = pos := by omega
                rw [ep]; exact hok1
              exact checkWeightInc_sound maxPos T hMT fuel w' (pos + 1) true
                (((!(zwBit f pos 0)) :: uHist).take 8) f
                (by omega) (stateOk_step_even f pos uHist hok) hsupp hrem' hok1'

/-- **Inductive Light-Cone Step for Hamming Weight (`w → w + 1`)**. -/
theorem weight_step_sound (w Tprev Tcur : Nat) (hT : Tprev ≤ Tcur)
    (hprev : ∀ f : Nat → Bool, HasAtMostOnes f w → ViolatesBy f Tprev)
    (hchk : checkWeightInc (w + 1) Tprev Tcur 0 false [] [] [] (Tprev + 2) = true) :
    ∀ f : Nat → Bool, HasAtMostOnes f (w + 1) → ViolatesBy f Tcur := by
  intro f hf
  cases hasAtMostOnes_split Tprev hf with
  | inl hsupp =>
    have hrem : HasAtMostOnes (fun k => if k < 0 then false else f k) (w + 1) := by
      apply hasAtMostOnes_congr _ hf
      intro k; dsimp only; rw [if_neg (by omega)]
    exact checkWeightInc_sound Tprev Tcur hT (Tprev + 2) (w + 1) 0 false [] f
      (by omega) (stateOk_zero f) hsupp hrem hchk
  | inr hex =>
    rcases hex with ⟨a, hTa, hfa⟩
    let g : Nat → Bool := fun k => if k = a then false else f k
    have hg : HasAtMostOnes g w := hasAtMostOnes_peel_true a hf hfa
    have hvg : ViolatesBy g Tprev := hprev g hg
    have hvf : ViolatesBy f Tprev := violatesBy_congr (fun j hj => by
      dsimp only [g]; rw [if_neg (by omega)]) hvg
    exact violatesBy_mono hT hvf

theorem weight0_dies_by_1 : ∀ f : Nat → Bool, HasAtMostOnes f 0 → ViolatesBy f 1 := by
  intro f hf
  cases hf with
  | zero hz =>
    refine Or.inl ⟨0, by omega, ?_⟩
    simp only [zwBit]
    rw [hz 1, hz 0]; rfl

theorem weight1_dies_by_7 : ∀ f : Nat → Bool, HasAtMostOnes f 1 → ViolatesBy f 7 :=
  weight_step_sound 0 1 7 (by omega) weight0_dies_by_1 rfl

theorem weight2_dies_by_16 : ∀ f : Nat → Bool, HasAtMostOnes f 2 → ViolatesBy f 16 :=
  weight_step_sound 1 7 16 (by omega) weight1_dies_by_7 rfl

theorem weight3_dies_by_21 : ∀ f : Nat → Bool, HasAtMostOnes f 3 → ViolatesBy f 21 :=
  weight_step_sound 2 16 21 (by omega) weight2_dies_by_16 rfl

set_option maxRecDepth 16384 in
theorem weight4_dies_by_28 : ∀ f : Nat → Bool, HasAtMostOnes f 4 → ViolatesBy f 28 :=
  weight_step_sound 3 21 28 (by omega) weight3_dies_by_21 rfl

set_option maxRecDepth 16384 in
theorem weight5_dies_by_35 : ∀ f : Nat → Bool, HasAtMostOnes f 5 → ViolatesBy f 35 :=
  weight_step_sound 4 28 35 (by omega) weight4_dies_by_28 rfl

set_option maxRecDepth 16384 in
theorem weight6_dies_by_43 : ∀ f : Nat → Bool, HasAtMostOnes f 6 → ViolatesBy f 43 :=
  weight_step_sound 5 35 43 (by omega) weight5_dies_by_35 rfl

set_option maxRecDepth 16384 in
theorem weight7_dies_by_49 : ∀ f : Nat → Bool, HasAtMostOnes f 7 → ViolatesBy f 49 :=
  weight_step_sound 6 43 49 (by omega) weight6_dies_by_43 rfl

set_option maxRecDepth 16384 in
theorem weight8_dies_by_56 : ∀ f : Nat → Bool, HasAtMostOnes f 8 → ViolatesBy f 56 :=
  weight_step_sound 7 49 56 (by omega) weight7_dies_by_49 rfl

/-- **LANDMARK 3 (Dimitrov–Howe Arbitrary-Width Hamming-Weight Period-2 `01` Elimination)**:
    For EVERY Rule 30 configuration `cfg : Int → Bool`, EVERY column `x : Int`, EVERY preperiod
    `T0 : Nat`, and **ARBITRARY width** (no width bound!), if the left half-line at `T0` has
    Hamming weight `≤ 8`, then column `x` can NEVER repeat Period-2 `01` from `T0` onward. -/
theorem rule30_period2_no_sparse_weight_le_8 (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (hw : HasAtMostOnes (zLeft x (evalCA rule30Local cfg T0)) 8)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true) :
    False :=
  violatesBy_not_survivor (weight8_dies_by_56 _ hw)
    (period2_implies_IsPeriod2Survivor cfg x T0 heven hodd)

/-! ### Landmark 4: Universal Arbitrary-Width & Arbitrary-Weight Bounded-Variation Elimination -/

/-- Bit-flip indicator: `true` iff `f (i + 1) ≠ f i`. -/
def isFlip (f : Nat → Bool) (i : Nat) : Bool :=
  f (i + 1) != f i

/-- Bounded-variation predicate: `f : Nat → Bool` has at most `k` bit-flips across all `i ∈ ℕ`
    (covering arbitrary block lengths and arbitrary gaps — arbitrary width AND arbitrary weight!). -/
def HasAtMostFlips (f : Nat → Bool) (k : Nat) : Prop :=
  HasAtMostOnes (isFlip f) k

/-- $O(t)$-per-step incremental branch-and-bound checker for bit-flip count `≤ kRem` on `[0 .. maxFlip]`. -/
def checkFlipsInc (kRem maxFlip T pos : Nat) (prevBit odd : Bool) (uHist : List Bool)
    (prevD curD : List Bool) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if kRem == 0 || pos > maxFlip + 1 then
      checkConstTail prevBit T pos odd uHist prevD curD (T + 1 - pos)
    else
      (match pushDiagAux prevBit curD prevD with
       | (nxtD, bnd) =>
         if odd then
           if !bnd then true
           else checkFlipsInc kRem maxFlip T (pos + 1) prevBit false uHist curD nxtD fuel
         else
           let hS := (!bnd) :: uHist
           if isBadUHist hS then true
           else checkFlipsInc kRem maxFlip T (pos + 1) prevBit true (hS.take 8) curD nxtD fuel) &&
      (let nb := !prevBit
       match pushDiagAux nb curD prevD with
       | (nxtD, bnd) =>
         if odd then
           if !bnd then true
           else checkFlipsInc (kRem - 1) maxFlip T (pos + 1) nb false uHist curD nxtD fuel
         else
           let hF := (!bnd) :: uHist
           if isBadUHist hF then true
           else checkFlipsInc (kRem - 1) maxFlip T (pos + 1) nb true (hF.take 8) curD nxtD fuel)

private theorem const_from_no_flips (f : Nat → Bool) (p : Nat)
    (hno : ∀ i : Nat, p ≤ i → isFlip f i = false) :
    ∀ k : Nat, p ≤ k → f k = f p := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hno (p + d) (by omega)
    unfold isFlip at hstep
    have heq : f (p + d + 1) = f (p + d) := by
      cases h1 : f (p + d + 1) <;> cases h2 : f (p + d) <;> simp_all
    rw [← Nat.add_assoc, heq, ih (by omega)]

private theorem checkFlipsInc_sound (maxFlip T : Nat) (hMT : maxFlip + 1 ≤ T) :
    ∀ (fuel kRem pos : Nat) (prevBit odd : Bool) (uHist : List Bool) (f : Nat → Bool),
      1 ≤ pos →
      pos ≤ T + 1 →
      prevBit = f (pos - 1) →
      StateOk f pos odd uHist →
      (∀ i : Nat, maxFlip < i → isFlip f i = false) →
      HasAtMostOnes (fun i => if i + 1 < pos then false else isFlip f i) kRem →
      checkFlipsInc kRem maxFlip T pos prevBit odd uHist (diagOf f (pos - 1)) (diagOf f pos) fuel = true →
      ViolatesBy f T
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hchk => by simp [checkFlipsInc] at hchk
  | fuel + 1, kRem, pos, prevBit, odd, uHist, f, hpos1, hposT, hprev, hok, hsupp, hrem, hchk => by
    unfold checkFlipsInc at hchk
    cases h2 : (kRem == 0 || decide (pos > maxFlip + 1)) with
    | true =>
      rw [h2, if_pos rfl] at hchk
      have hnoflips : ∀ i : Nat, pos - 1 ≤ i → isFlip f i = false := by
        intro i hi
        cases h2' : (kRem == 0) with
        | true =>
          have hk0 : kRem = 0 := of_decide_eq_true h2'
          subst hk0
          cases hrem with
          | zero hz =>
            have hzi := hz i; dsimp only at hzi
            rw [if_neg (by omega)] at hzi; exact hzi
        | false =>
          rw [h2', Bool.false_or] at h2
          have hgt : pos > maxFlip + 1 := of_decide_eq_true h2
          exact hsupp i (by omega)
      have htail : ∀ k : Nat, pos ≤ k → f k = prevBit := by
        intro k hk; rw [hprev]
        exact const_from_no_flips f (pos - 1) hnoflips k (by omega)
      exact checkConstTail_sound prevBit T (T + 1 - pos) pos odd uHist f hok htail hchk
    | false =>
      rw [h2, if_neg Bool.false_ne_true] at hchk
      have hkne : kRem ≠ 0 := by intro hk0; rw [hk0] at h2; simp at h2
      have hposle : pos ≤ maxFlip + 1 := by
        have : decide (pos > maxFlip + 1) = false := by cases h2' : (kRem == 0) <;> simp_all
        have : ¬ (pos > maxFlip + 1) := of_decide_eq_false this
        omega
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hokS, hokF⟩
      dsimp only at hokS hokF
      cases hfp : (f pos == prevBit) with
      | true =>
        have hfeq : prevBit = f pos := (of_decide_eq_true hfp).symm
        have hrem' : HasAtMostOnes (fun i => if i + 1 < pos + 1 then false else isFlip f i) kRem := by
          apply hasAtMostOnes_mono_le _ hrem
          intro i hi; dsimp only at hi ⊢
          cases (inferInstance : Decidable (i + 1 < pos + 1)) with
          | isTrue hlt => rw [if_pos hlt] at hi; exact Bool.noConfusion hi
          | isFalse hlt => rw [if_neg hlt] at hi; rw [if_neg (by omega)]; exact hi
        have hstep : pushDiagAux prevBit (diagOf f pos) (diagOf f (pos - 1)) =
                     (diagOf f (pos + 1), zwBit f pos 0) := by
          rw [hfeq]; exact pushDiag_step f pos
        rw [hstep] at hokS; dsimp only at hokS
        cases odd with
        | true =>
          rw [if_pos rfl] at hokS
          cases hb : zwBit f pos 0 with
          | false =>
            rcases hok.2 rfl with ⟨hpos, _⟩
            exact Or.inl ⟨pos / 2, by omega, by rw [← hpos]; exact hb⟩
          | true =>
            rw [hb] at hokS
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokS
            have hokS' : checkFlipsInc kRem maxFlip T (pos + 1) prevBit false uHist
                (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
              have ep : pos + 1 - 1 = pos := by omega
              rw [ep]; exact hokS
            exact checkFlipsInc_sound maxFlip T hMT fuel kRem (pos + 1) prevBit false uHist f
              (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hfeq)
              (stateOk_step_odd f pos uHist hok) hsupp hrem' hokS'
        | false =>
          rw [if_neg Bool.false_ne_true] at hokS
          cases hbad : isBadUHist ((!(zwBit f pos 0)) :: uHist) with
          | true =>
            rcases hok.1 rfl with ⟨hpos, hm⟩
            have hcons := histMatches_cons f (pos / 2) uHist hm
            rw [← hpos] at hcons
            exact isBadUHist_implies_violates f (pos / 2) T ((!(zwBit f pos 0)) :: uHist)
              (by omega) hcons hbad
          | false =>
            rw [hbad, if_neg Bool.false_ne_true] at hokS
            have hokS' : checkFlipsInc kRem maxFlip T (pos + 1) prevBit true
                (((!(zwBit f pos 0)) :: uHist).take 8)
                (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
              have ep : pos + 1 - 1 = pos := by omega
              rw [ep]; exact hokS
            exact checkFlipsInc_sound maxFlip T hMT fuel kRem (pos + 1) prevBit true
              (((!(zwBit f pos 0)) :: uHist).take 8) f
              (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hfeq)
              (stateOk_step_even f pos uHist hok) hsupp hrem' hokS'
      | false =>
        have hfne : (!prevBit) = f pos := by
          cases h1' : f pos <;> cases h2' : prevBit <;> simp_all
        have hstep : pushDiagAux (!prevBit) (diagOf f pos) (diagOf f (pos - 1)) =
                     (diagOf f (pos + 1), zwBit f pos 0) := by
          rw [hfne]; exact pushDiag_step f pos
        rw [hstep] at hokF; dsimp only at hokF
        cases kRem with
        | zero => exact False.elim (hkne rfl)
        | succ k' =>
          have hflipt : (fun i => if i + 1 < pos then false else isFlip f i) (pos - 1) = true := by
            dsimp only; rw [if_neg (by omega)]
            unfold isFlip
            have ep : pos - 1 + 1 = pos := by omega
            rw [ep, ← hfne, ← hprev]
            cases prevBit <;> rfl
          have hpeel := hasAtMostOnes_peel_true (pos - 1) hrem hflipt
          have hrem' : HasAtMostOnes (fun i => if i + 1 < pos + 1 then false else isFlip f i) k' := by
            apply hasAtMostOnes_congr _ hpeel
            intro i; dsimp only
            cases (inferInstance : Decidable (i = pos - 1)) with
            | isTrue hip => rw [if_pos hip, if_pos (by omega)]
            | isFalse hip =>
              rw [if_neg hip]
              cases (inferInstance : Decidable (i + 1 < pos)) with
              | isTrue hlt => rw [if_pos hlt, if_pos (by omega)]
              | isFalse hlt => rw [if_neg hlt, if_neg (by omega)]
          have ek : k' + 1 - 1 = k' := by omega
          rw [ek] at hokF
          cases odd with
          | true =>
            rw [if_pos rfl] at hokF
            cases hb : zwBit f pos 0 with
            | false =>
              rcases hok.2 rfl with ⟨hpos, _⟩
              exact Or.inl ⟨pos / 2, by omega, by rw [← hpos]; exact hb⟩
            | true =>
              rw [hb] at hokF
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokF
              have hokF' : checkFlipsInc k' maxFlip T (pos + 1) (!prevBit) false uHist
                  (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
                have ep : pos + 1 - 1 = pos := by omega
                rw [ep]; exact hokF
              exact checkFlipsInc_sound maxFlip T hMT fuel k' (pos + 1) (!prevBit) false uHist f
                (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hfne)
                (stateOk_step_odd f pos uHist hok) hsupp hrem' hokF'
          | false =>
            rw [if_neg Bool.false_ne_true] at hokF
            cases hbad : isBadUHist ((!(zwBit f pos 0)) :: uHist) with
            | true =>
              rcases hok.1 rfl with ⟨hpos, hm⟩
              have hcons := histMatches_cons f (pos / 2) uHist hm
              rw [← hpos] at hcons
              exact isBadUHist_implies_violates f (pos / 2) T ((!(zwBit f pos 0)) :: uHist)
                (by omega) hcons hbad
            | false =>
              rw [hbad, if_neg Bool.false_ne_true] at hokF
              have hokF' : checkFlipsInc k' maxFlip T (pos + 1) (!prevBit) true
                  (((!(zwBit f pos 0)) :: uHist).take 8)
                  (diagOf f (pos + 1 - 1)) (diagOf f (pos + 1)) fuel = true := by
                have ep : pos + 1 - 1 = pos := by omega
                rw [ep]; exact hokF
              exact checkFlipsInc_sound maxFlip T hMT fuel k' (pos + 1) (!prevBit) true
                (((!(zwBit f pos 0)) :: uHist).take 8) f
                (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hfne)
                (stateOk_step_even f pos uHist hok) hsupp hrem' hokF'

private def invertAfter (f : Nat → Bool) (a : Nat) (k : Nat) : Bool :=
  if k ≤ a then f k else !(f k)

private theorem isFlip_invertAfter (f : Nat → Bool) (a : Nat) (hfa : isFlip f a = true) :
    ∀ i : Nat, isFlip (invertAfter f a) i = (if i = a then false else isFlip f i) := by
  intro i
  unfold isFlip invertAfter
  cases (inferInstance : Decidable (i = a)) with
  | isTrue hia =>
    subst hia
    rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
    unfold isFlip at hfa
    cases h1 : f (i + 1) <;> cases h2 : f i <;> simp_all
  | isFalse hia =>
    rw [if_neg hia]
    cases (inferInstance : Decidable (i < a)) with
    | isTrue hlt => rw [if_pos (by omega), if_pos (by omega)]
    | isFalse hlt =>
      rw [if_neg (by omega), if_neg (by omega)]
      cases f (i + 1) <;> cases f i <;> rfl

/-- **Inductive Light-Cone Step for Bounded Variation (`k → k + 1` bit-flips)**. -/
theorem flips_step_sound (k Tprev Tcur : Nat) (hT : Tprev + 1 ≤ Tcur)
    (hprev : ∀ f : Nat → Bool, HasAtMostFlips f k → ViolatesBy f Tprev)
    (hchk : checkFlipsInc (k + 1) Tprev Tcur 1 false true [true] [] [false] (Tprev + 3) = true ∧
            checkFlipsInc (k + 1) Tprev Tcur 1 true true [false] [] [true] (Tprev + 3) = true) :
    ∀ f : Nat → Bool, HasAtMostFlips f (k + 1) → ViolatesBy f Tcur := by
  intro f hf
  cases hasAtMostOnes_split Tprev hf with
  | inl hsupp =>
    have hrem : HasAtMostOnes (fun i => if i + 1 < 1 then false else isFlip f i) (k + 1) := by
      apply hasAtMostOnes_congr _ hf
      intro i; dsimp only; rw [if_neg (by omega)]
    have hok1 := stateOk_step_even f 0 [] (stateOk_zero f)
    cases hf0 : f 0 with
    | false =>
      have hd1 : diagOf f 1 = [false] := by simp [diagOf, List.ofFn_succ, zwBit, hf0]
      have hd0 : diagOf f 0 = [] := rfl
      have hok' : StateOk f 1 true [true] := by
        simpa [zwBit, hf0] using hok1
      have hchk1 : checkFlipsInc (k + 1) Tprev Tcur 1 false true [true] (diagOf f 0) (diagOf f 1) (Tprev + 3) = true := by
        rw [hd0, hd1]; exact hchk.1
      exact checkFlipsInc_sound Tprev Tcur hT (Tprev + 3) (k + 1) 1 false true [true] f
        (by omega) (by omega) (by simp [hf0]) hok' hsupp hrem hchk1
    | true =>
      have hd1 : diagOf f 1 = [true] := by simp [diagOf, List.ofFn_succ, zwBit, hf0]
      have hd0 : diagOf f 0 = [] := rfl
      have hok' : StateOk f 1 true [false] := by
        simpa [zwBit, hf0] using hok1
      have hchk2 : checkFlipsInc (k + 1) Tprev Tcur 1 true true [false] (diagOf f 0) (diagOf f 1) (Tprev + 3) = true := by
        rw [hd0, hd1]; exact hchk.2
      exact checkFlipsInc_sound Tprev Tcur hT (Tprev + 3) (k + 1) 1 true true [false] f
        (by omega) (by omega) (by simp [hf0]) hok' hsupp hrem hchk2
  | inr hex =>
    rcases hex with ⟨a, hTa, hfa⟩
    let g := invertAfter f a
    have hg_peel := hasAtMostOnes_peel_true a hf hfa
    have hg : HasAtMostFlips g k :=
      hasAtMostOnes_congr (fun i => (isFlip_invertAfter f a hfa i).symm) hg_peel
    have hvg : ViolatesBy g Tprev := hprev g hg
    have hvf : ViolatesBy f Tprev := violatesBy_congr (fun j hj => by
      dsimp only [g, invertAfter]; rw [if_pos (by omega)]) hvg
    exact violatesBy_mono (by omega) hvf

theorem flips0_dies_by_1 : ∀ f : Nat → Bool, HasAtMostFlips f 0 → ViolatesBy f 1 := by
  intro f hf
  cases hf with
  | zero hz =>
    have hc : ∀ k, f k = f 0 := fun k => const_from_no_flips f 0 (fun i _ => hz i) k (by omega)
    refine Or.inl ⟨0, by omega, ?_⟩
    simp only [zwBit]
    rw [hc 1, hc 0]
    cases f 0 <;> rfl

theorem flips1_dies_by_7 : ∀ f : Nat → Bool, HasAtMostFlips f 1 → ViolatesBy f 7 :=
  flips_step_sound 0 1 7 (by omega) flips0_dies_by_1 ⟨rfl, rfl⟩

theorem flips2_dies_by_8 : ∀ f : Nat → Bool, HasAtMostFlips f 2 → ViolatesBy f 8 :=
  flips_step_sound 1 7 8 (by omega) flips1_dies_by_7 ⟨rfl, rfl⟩

theorem flips3_dies_by_16 : ∀ f : Nat → Bool, HasAtMostFlips f 3 → ViolatesBy f 16 :=
  flips_step_sound 2 8 16 (by omega) flips2_dies_by_8 ⟨rfl, rfl⟩

theorem flips4_dies_by_19 : ∀ f : Nat → Bool, HasAtMostFlips f 4 → ViolatesBy f 19 :=
  flips_step_sound 3 16 19 (by omega) flips3_dies_by_16 ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
theorem flips5_dies_by_21 : ∀ f : Nat → Bool, HasAtMostFlips f 5 → ViolatesBy f 21 :=
  flips_step_sound 4 19 21 (by omega) flips4_dies_by_19 ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
theorem flips6_dies_by_25 : ∀ f : Nat → Bool, HasAtMostFlips f 6 → ViolatesBy f 25 :=
  flips_step_sound 5 21 25 (by omega) flips5_dies_by_21 ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
theorem flips7_dies_by_36 : ∀ f : Nat → Bool, HasAtMostFlips f 7 → ViolatesBy f 36 :=
  flips_step_sound 6 25 36 (by omega) flips6_dies_by_25 ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
theorem flips8_dies_by_42 : ∀ f : Nat → Bool, HasAtMostFlips f 8 → ViolatesBy f 42 :=
  flips_step_sound 7 36 42 (by omega) flips7_dies_by_36 ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
theorem flips9_dies_by_43 : ∀ f : Nat → Bool, HasAtMostFlips f 9 → ViolatesBy f 43 :=
  flips_step_sound 8 42 43 (by omega) flips8_dies_by_42 ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
theorem flips10_dies_by_47 : ∀ f : Nat → Bool, HasAtMostFlips f 10 → ViolatesBy f 47 :=
  flips_step_sound 9 43 47 (by omega) flips9_dies_by_43 ⟨rfl, rfl⟩

/-- **LANDMARK 4 (Universal Arbitrary-Width & Arbitrary-Weight Bounded-Variation Period-2 `01` Elimination)**:
    For EVERY Rule 30 configuration `cfg : Int → Bool`, EVERY column `x : Int`, EVERY preperiod
    `T0 : Nat`, with **ARBITRARY width `N ∈ ℕ` AND ARBITRARY Hamming weight `w ∈ ℕ`**:
    if the left half-line at `T0` has at most `10` bit-flips (covering up to 5 blocks of `1`s of
    ARBITRARY lengths `L_1..L_5 ∈ ℕ` and ARBITRARY gaps `g_1..g_5 ∈ ℕ`), then column `x` can
    NEVER repeat Period-2 `01` from `T0` onward. -/
theorem rule30_period2_no_bounded_variation_le_10 (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (hf : HasAtMostFlips (zLeft x (evalCA rule30Local cfg T0)) 10)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true) :
    False :=
  violatesBy_not_survivor (flips10_dies_by_47 _ hf)
    (period2_implies_IsPeriod2Survivor cfg x T0 heven hodd)

/-! ## Part 4: Direct Wolfram Single-`1` Rule 30 Corollaries -/

theorem singleOne_rule30_period2_sigma_right_laws (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, r30 (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, r30 (T0 + (m + m + 1)) x = true) :
    let u : Nat → Bool := fun m => r30 (T0 + (m + m)) (x + 1)
    (∀ m, ¬ (u m = true ∧ u (m + 1) = true)) ∧
    (∀ m, ¬ (u m = false ∧ u (m + 1) = false ∧ u (m + 2) = false ∧
             u (m + 3) = false ∧ u (m + 4) = false)) ∧
    (∀ m, ¬ (u m = true ∧ u (m + 1) = false ∧ u (m + 2) = true ∧
             u (m + 3) = false ∧ u (m + 4) = false ∧ u (m + 5) = true)) ∧
    (∀ m, ¬ (u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
             u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧ u (m + 6) = true)) ∧
    (∀ m, ¬ (u m = false ∧ u (m + 1) = true ∧ u (m + 2) = false ∧
             u (m + 3) = false ∧ u (m + 4) = true ∧ u (m + 5) = false ∧
             u (m + 6) = false ∧ u (m + 7) = false ∧ u (m + 8) = true)) :=
  rule30_period2_sigma_right_laws singleOneCfg x T0 heven hodd

theorem singleOne_rule30_period2_no_sparse_weight_le_8 (x : Int) (T0 : Nat)
    (hw : HasAtMostOnes (zLeft x (evalCA rule30Local singleOneCfg T0)) 8)
    (heven : ∀ m : Nat, r30 (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, r30 (T0 + (m + m + 1)) x = true) :
    False :=
  rule30_period2_no_sparse_weight_le_8 singleOneCfg x T0 hw heven hodd

theorem singleOne_rule30_period2_no_bounded_variation_le_10 (x : Int) (T0 : Nat)
    (hf : HasAtMostFlips (zLeft x (evalCA rule30Local singleOneCfg T0)) 10)
    (heven : ∀ m : Nat, r30 (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, r30 (T0 + (m + m + 1)) x = true) :
    False :=
  rule30_period2_no_bounded_variation_le_10 singleOneCfg x T0 hf heven hodd

end Rule30Period2Frontier
end TetrahedralSkewBraces
