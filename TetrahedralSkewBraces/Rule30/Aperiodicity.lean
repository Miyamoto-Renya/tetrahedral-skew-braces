import TetrahedralSkewBraces.Rule30.Core
import TetrahedralSkewBraces.Rule30.Boundary

/-!
# Rule 30 Single-Column Aperiodicity: Zero-Wall Crystallization, Exponentially Many
# Unconditional Period Eliminations, Period-8 Event Horizon & Period-2 Servois Decoupling

This module pushes directly into the frontier of **Wolfram's Rule 30 Prize Problem 1**
(non-periodicity of single columns of single-`1` — and arbitrary nonzero left-bounded — Rule 30),
establishing **seven kernel-verified landmarks** in pure Lean 4.16.0 core:

1. **Landmark 1 (`rule30_no_two_adjacent_periodic_columns`,
   `rule30_no_two_adjacent_periodic_columns_diff_periods`)**:
   Universal nonzero left-bounded light-cone + finite-window sideways reconstruction theorem:
   for ANY nonzero left-bounded configuration `cfg` (including `singleOneCfg`), ANY column `x`,
   and ANY periods `P1, P2 ≥ 1` and preperiod `T0 : Nat`, columns `x` and `x + 1` can NEVER
   both be eventually periodic.
2. **Landmark 2 (`rule30_no_eventually_constant_column`)**:
   Unconditional **Single-Column Period-1 Elimination** for ALL nonzero left-bounded `cfg`,
   ALL `x : Int`, and ALL preperiods `T0 : Nat` (100% constructive, zero `Classical.choice`!).
3. **Landmark 3 (`rule30_zero_wall_crystallization_9step`,
   `rule30_zero_wall_crystal_growth_universal`)**:
   **The 9-Step Zero-Wall Crystallization Theorem** (exact width-6 finite-automaton certificate
   with zero `native_decide`) + **Inductive Arbitrary-Width Crystal Growth**: for EVERY `r : Nat`,
   whenever `c_0 = false` for `9 * r` consecutive steps starting from `x + 1 = true`, ALL
   `2 * r + 1` right-neighbor columns `x + 1, ..., x + 2*r + 1` unconditionally freeze to the
   alternating crystal `(true, false, true, false, ..., true)`, completely independent of all
   bits at `x' > x + 2*r + 1`!
4. **Landmark 4 (`rule30_011_anti_vacuum`, `rule30_exponential_family_aperiodic_universal`,
   `rule30_period8_00000011_aperiodic`)**:
   - **12-Line `011` Anti-Vacuum Theorem**: after `(0, 1, 1)` on column `x`, `(x+1..x+5)` can
     NEVER equal `(0, 0, 0, 0, 0)` on ANY Rule 30 spacetime.
   - **UNIVERSAL EXPONENTIAL SINGLE-COLUMN APERIODICITY THEOREM**: for EVERY nonzero left-bounded
     `cfg` (including Wolfram's single-`1` Rule 30!), EVERY `x : Int`, EVERY `T0 : Nat`, EVERY
     `m : Nat`, EVERY arbitrary binary word `u : Fin m → Bool` ($2^m$ distinct arbitrary words!),
     and EVERY `k ≥ 4 + 9 * r` with `m + 7 ≤ r + r`, column `x` can **NEVER** eventually repeat
     $w = 0^k \, u \, 011$!
   - **Sharp Period-8 (`00000011`) Event-Horizon Elimination**: via a constructive 17-level
     Lyapunov rank certificate on the 512-state width-6 automaton, single-`1` (and every nonzero
     left-bounded) Rule 30 can NEVER eventually repeat `(00000011)^ω` on ANY column `x` for ANY
     preperiod `T0 : Nat`!
5. **Landmark 5 (`rule30_no11_autonomous_zero_wall_decoupling`,
   `rule30_period2_golden_mean_and_runs`, `rule30_period2_six_column_linear_collapse`)**:
   - **Autonomous Zero-Wall Servois Decoupling** for ALL no-`11` (Golden-Mean) column patterns:
     the ENTIRE left half-plane `(-∞, x - 1]` decouples completely and evolves under the single
     parameter-free zero-wall operator `zeroWallStep`.
   - **Period-2 (`010101...`) Rigid Right/Left Laws**: even right-neighbor bits `u_m = C_{x+1}(T0+2m)`
     forbid BOTH `11` (Golden Mean) AND `00000` (width-4 algebraic chain), odd bits `v_m = C_{x+1}(T0+2m+1)`
     forbid BOTH `00` AND `111`, and coupled into the left half-plane ALL SIX columns `x-1 .. x-6`
     collapse to exact `𝔽₂`-linear formulas in `u_m`, with **`C_{x-4}(T0 + 2m) = false` identically**!
6. **Landmark 6 (`rule30_0k11_universal_phase_locking`)**:
   For EVERY `k ≥ 1` (covering even small periods `P = 3, 4, 5, 6, 7`: `011`, `0011`, `00011`, ...),
   if column `x` of a nonzero left-bounded Rule 30 configuration repeats `0^k 11`, then `k + 1` out
   of `k + 2` phases of column `x + 1` are unconditionally locked to `(1, ..., 1, 0)`.
7. **Landmark 7 (`rule30_no_nonabelian_w2_conservation_law`)**:
   Universal non-abelian gauge No-Go theorem: for EVERY cancellative monoid/group `G` (finite or
   infinite, abelian or non-abelian), every width-2 multiplicative conservation law of Rule 30
   collapses to a trivial coboundary (`M true true = 1`, `M false true * M true false = 1`).

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace Rule30Aperiodicity

open Rule30Core
open Rule30Boundary

/-! ## Part 1: Universal Nonzero Left-Bounded Light Cone & No-Two-Adjacent-Periodic-Columns (Landmark 1) -/

/-- A configuration `cfg : Int → Bool` is nonzero left-bounded with leftmost `1` at `L : Int`. -/
def IsNonzeroLeftBounded (cfg : Int → Bool) (L : Int) : Prop :=
  cfg L = true ∧ ∀ y : Int, y < L → cfg y = false

theorem singleOneCfg_isNonzeroLeftBounded : IsNonzeroLeftBounded singleOneCfg 0 := by
  refine ⟨rfl, ?_⟩
  intro y hy
  unfold singleOneCfg
  have hne : y ≠ 0 := by omega
  rw [if_neg hne]

/-- Vanishing strictly to the left of `L - t` for any nonzero left-bounded Rule 30 configuration. -/
theorem leftBounded_zero_left {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) :
    ∀ (t : Nat) (y : Int), y < L - (t : Int) → evalCA rule30Local cfg t y = false
  | 0, y, hy => hlb.2 y (by omega)
  | t + 1, y, hy => by
    change rule30Local (evalCA rule30Local cfg t (y - 1))
                       (evalCA rule30Local cfg t y)
                       (evalCA rule30Local cfg t (y + 1)) = false
    rw [leftBounded_zero_left hlb t (y - 1) (by omega),
        leftBounded_zero_left hlb t y (by omega),
        leftBounded_zero_left hlb t (y + 1) (by omega)]
    rfl

/-- The leftmost light-cone diagonal `L - t` stays identically `true` for all `t : Nat`. -/
theorem leftBounded_diag_true {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) :
    ∀ t : Nat, evalCA rule30Local cfg t (L - (t : Int)) = true
  | 0 => by
    have h0 : L - ((0 : Nat) : Int) = L := by omega
    rw [h0]; exact hlb.1
  | t + 1 => by
    change rule30Local (evalCA rule30Local cfg t (L - ((t + 1 : Nat) : Int) - 1))
                       (evalCA rule30Local cfg t (L - ((t + 1 : Nat) : Int)))
                       (evalCA rule30Local cfg t (L - ((t + 1 : Nat) : Int) + 1)) = true
    have h2 : L - ((t + 1 : Nat) : Int) + 1 = L - (t : Int) := by omega
    rw [leftBounded_zero_left hlb t _ (by omega),
        leftBounded_zero_left hlb t _ (by omega),
        h2, leftBounded_diag_true hlb t]
    rfl

private theorem evalCA_r30_step (cfg : Int → Bool) (t : Nat) (y : Int) :
    evalCA rule30Local cfg (t + 1) y =
      rule30Local (evalCA rule30Local cfg t (y - 1))
                  (evalCA rule30Local cfg t y)
                  (evalCA rule30Local cfg t (y + 1)) := rfl

/-- Finite-window congruence for sideways reconstruction: `reconstructLeft col0 col1 d t`
    depends ONLY on `col0` and `col1` on `[t, t + d]`. -/
theorem reconstructLeft_congr_window (col0 col1 : Nat → Bool) :
    ∀ (d t1 t2 : Nat),
      (∀ s : Nat, s ≤ d → col0 (t1 + s) = col0 (t2 + s)) →
      (∀ s : Nat, s ≤ d → col1 (t1 + s) = col1 (t2 + s)) →
      reconstructLeft col0 col1 d t1 = reconstructLeft col0 col1 d t2 := by
  have hpair : ∀ d : Nat,
      (∀ t1 t2 : Nat,
        (∀ s, s ≤ d → col0 (t1 + s) = col0 (t2 + s)) →
        (∀ s, s ≤ d → col1 (t1 + s) = col1 (t2 + s)) →
        reconstructLeft col0 col1 d t1 = reconstructLeft col0 col1 d t2) ∧
      (∀ t1 t2 : Nat,
        (∀ s, s ≤ d + 1 → col0 (t1 + s) = col0 (t2 + s)) →
        (∀ s, s ≤ d + 1 → col1 (t1 + s) = col1 (t2 + s)) →
        reconstructLeft col0 col1 (d + 1) t1 = reconstructLeft col0 col1 (d + 1) t2) := by
    intro d
    induction d with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro t1 t2 h0 _
        have h00 := h0 0 (Nat.le_refl 0)
        simp only [Nat.add_zero] at h00
        exact h00
      · intro t1 t2 h0 h1
        have h00 := h0 0 (Nat.zero_le 1)
        have h10 := h1 0 (Nat.zero_le 1)
        simp only [Nat.add_zero] at h00 h10
        simp only [reconstructLeft]
        rw [h0 1 (Nat.le_refl 1), h00, h10]
    | succ m ih =>
      rcases ih with ⟨ihm, ihm1⟩
      refine ⟨ihm1, ?_⟩
      intro t1 t2 h0 h1
      simp only [reconstructLeft]
      have hA : reconstructLeft col0 col1 (m + 1) (t1 + 1) =
          reconstructLeft col0 col1 (m + 1) (t2 + 1) := by
        apply ihm1 (t1 + 1) (t2 + 1)
        · intro s hs
          have h := h0 (s + 1) (by omega)
          have e1 : t1 + 1 + s = t1 + (s + 1) := by omega
          have e2 : t2 + 1 + s = t2 + (s + 1) := by omega
          rw [e1, e2]; exact h
        · intro s hs
          have h := h1 (s + 1) (by omega)
          have e1 : t1 + 1 + s = t1 + (s + 1) := by omega
          have e2 : t2 + 1 + s = t2 + (s + 1) := by omega
          rw [e1, e2]; exact h
      have hB : reconstructLeft col0 col1 (m + 1) t1 = reconstructLeft col0 col1 (m + 1) t2 :=
        ihm1 t1 t2 (fun s hs => h0 s (by omega)) (fun s hs => h1 s (by omega))
      have hC : reconstructLeft col0 col1 m t1 = reconstructLeft col0 col1 m t2 :=
        ihm t1 t2 (fun s hs => h0 s (by omega)) (fun s hs => h1 s (by omega))
      rw [hA, hB, hC]
  intro d t1 t2 h0 h1
  exact (hpair d).1 t1 t2 h0 h1

/-- **Finite-Window Two-Adjacent-Columns Contradiction Engine**. -/
theorem rule30_adjacent_window_contradiction {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (t1 P d : Nat) (hP : 1 ≤ P)
    (hxd : x - (d : Int) = L - ((t1 + P : Nat) : Int))
    (hcol0 : ∀ s : Nat, s ≤ d →
      evalCA rule30Local cfg (t1 + P + s) x = evalCA rule30Local cfg (t1 + s) x)
    (hcol1 : ∀ s : Nat, s ≤ d →
      evalCA rule30Local cfg (t1 + P + s) (x + 1) = evalCA rule30Local cfg (t1 + s) (x + 1)) :
    False := by
  have heq := reconstructLeft_congr_window
    (fun s => evalCA rule30Local cfg s x)
    (fun s => evalCA rule30Local cfg s (x + 1))
    d (t1 + P) t1 hcol0 hcol1
  rw [rule30_left_spacetime_reconstruction cfg x d (t1 + P),
      rule30_left_spacetime_reconstruction cfg x d t1, hxd] at heq
  rw [leftBounded_diag_true hlb (t1 + P),
      leftBounded_zero_left hlb t1 (L - ((t1 + P : Nat) : Int)) (by omega)] at heq
  exact Bool.noConfusion heq

/-- **LANDMARK 1A (No Two Adjacent Eventually Periodic Columns, Same Period `P ≥ 1`)**. -/
theorem rule30_no_two_adjacent_periodic_columns {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 P : Nat) (hP : 1 ≤ P)
    (h0 : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg (t + P) x = evalCA rule30Local cfg t x)
    (h1 : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg (t + P) (x + 1) = evalCA rule30Local cfg t (x + 1)) :
    False := by
  let t1 : Nat := T0 + (L - x).toNat
  let d : Nat := (x - (L - ((t1 + P : Nat) : Int))).toNat
  have hxd : x - (d : Int) = L - ((t1 + P : Nat) : Int) := by
    have hnn : 0 ≤ x - (L - ((t1 + P : Nat) : Int)) := by
      have h1' : L - x ≤ ((L - x).toNat : Int) := Int.self_le_toNat (L - x)
      omega
    have hd : (d : Int) = x - (L - ((t1 + P : Nat) : Int)) := Int.toNat_of_nonneg hnn
    omega
  apply rule30_adjacent_window_contradiction hlb x t1 P d hP hxd
  · intro s _
    have hs : t1 + P + s = (t1 + s) + P := by omega
    rw [hs]; exact h0 (t1 + s) (by omega)
  · intro s _
    have hs : t1 + P + s = (t1 + s) + P := by omega
    rw [hs]; exact h1 (t1 + s) (by omega)

private theorem period_mul (f : Nat → Bool) (T0 P : Nat)
    (hf : ∀ t, T0 ≤ t → f (t + P) = f t) :
    ∀ (q t : Nat), T0 ≤ t → f (t + P * q) = f t
  | 0, t, _ => by simp
  | q + 1, t, ht => by
    have h1 : t + P * (q + 1) = (t + P * q) + P := by rw [Nat.mul_succ]; omega
    rw [h1, hf (t + P * q) (by omega), period_mul f T0 P hf q t ht]

/-- **LANDMARK 1B (No Two Adjacent Eventually Periodic Columns, Arbitrary Distinct Periods `P1, P2 ≥ 1`)**. -/
theorem rule30_no_two_adjacent_periodic_columns_diff_periods {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 P1 P2 : Nat) (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    (h0 : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg (t + P1) x = evalCA rule30Local cfg t x)
    (h1 : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg (t + P2) (x + 1) = evalCA rule30Local cfg t (x + 1)) :
    False := by
  have hP : 1 ≤ P1 * P2 := by
    have : 1 * 1 ≤ P1 * P2 := Nat.mul_le_mul hP1 hP2
    omega
  apply rule30_no_two_adjacent_periodic_columns hlb x T0 (P1 * P2) hP
  · intro t ht; exact period_mul (fun s => evalCA rule30Local cfg s x) T0 P1 h0 P2 t ht
  · intro t ht
    rw [Nat.mul_comm P1 P2]
    exact period_mul (fun s => evalCA rule30Local cfg s (x + 1)) T0 P2 h1 P1 t ht

/-! ## Part 2: Unconditional Single-Column Period-1 Elimination (Landmark 2) -/

theorem rule30_right_ratchet_zero (cfg : Int → Bool) (x : Int) (t : Nat)
    (hc0 : evalCA rule30Local cfg t x = false)
    (hx1 : evalCA rule30Local cfg t (x + 1) = true) :
    evalCA rule30Local cfg (t + 1) (x + 1) = true := by
  change rule30Local (evalCA rule30Local cfg t (x + 1 - 1))
                     (evalCA rule30Local cfg t (x + 1))
                     (evalCA rule30Local cfg t (x + 1 + 1)) = true
  have hx : x + 1 - 1 = x := by omega
  rw [hx, hc0, hx1]; rfl

theorem rule30_right_ratchet_one (cfg : Int → Bool) (x : Int) (t : Nat)
    (hc0 : evalCA rule30Local cfg t x = true)
    (hx1 : evalCA rule30Local cfg t (x + 1) = true) :
    evalCA rule30Local cfg (t + 1) (x + 1) = false := by
  change rule30Local (evalCA rule30Local cfg t (x + 1 - 1))
                     (evalCA rule30Local cfg t (x + 1))
                     (evalCA rule30Local cfg t (x + 1 + 1)) = false
  have hx : x + 1 - 1 = x := by omega
  rw [hx, hc0, hx1]; rfl

theorem rule30_left_screening (cfg : Int → Bool) (x : Int) (t : Nat)
    (hc0 : evalCA rule30Local cfg t x = true) :
    evalCA rule30Local cfg t (x - 1) = !(evalCA rule30Local cfg (t + 1) x) := by
  rw [evalCA_r30_step, hc0]
  generalize evalCA rule30Local cfg t (x - 1) = a
  generalize evalCA rule30Local cfg t (x + 1) = c
  cases a <;> cases c <;> rfl

theorem rule30_right_ratchet_zero_iter (cfg : Int → Bool) (x : Int) (t1 : Nat) :
    ∀ s : Nat,
      evalCA rule30Local cfg t1 (x + 1) = true →
      (∀ j : Nat, j < s → evalCA rule30Local cfg (t1 + j) x = false) →
      evalCA rule30Local cfg (t1 + s) (x + 1) = true
  | 0, hx1, _ => hx1
  | s + 1, hx1, hc0 => by
    have hprev := rule30_right_ratchet_zero_iter cfg x t1 s hx1 (fun j hj => hc0 j (by omega))
    exact rule30_right_ratchet_zero cfg x (t1 + s) (hc0 s (Nat.lt_succ_self s)) hprev

theorem rule30_no_eventually_const_true_column {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 : Nat)
    (htrue : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg t x = true) :
    False := by
  apply rule30_no_two_adjacent_periodic_columns hlb (x - 1) T0 1 (Nat.le_refl 1)
  · intro t ht
    rw [rule30_left_screening cfg x (t + 1) (htrue (t + 1) (by omega)),
        rule30_left_screening cfg x t (htrue t ht),
        htrue (t + 2) (by omega), htrue (t + 1) (by omega)]
  · intro t ht
    have hx : x - 1 + 1 = x := by omega
    rw [hx, htrue (t + 1) (by omega), htrue t ht]

theorem rule30_no_eventually_const_false_column {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 : Nat)
    (hfalse : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg t x = false) :
    False := by
  let t1 : Nat := T0 + (L - x).toNat
  let d : Nat := (x - (L - ((t1 + 1 : Nat) : Int))).toNat
  have hxd : x - (d : Int) = L - ((t1 + 1 : Nat) : Int) := by
    have hnn : 0 ≤ x - (L - ((t1 + 1 : Nat) : Int)) := by
      have h1' : L - x ≤ ((L - x).toNat : Int) := Int.self_le_toNat (L - x)
      omega
    have hd : (d : Int) = x - (L - ((t1 + 1 : Nat) : Int)) := Int.toNat_of_nonneg hnn
    omega
  cases hsearch : findTrueUpto (fun s => evalCA rule30Local cfg (t1 + s) (x + 1)) (d + 1) with
  | none =>
    have hallF := findTrueUpto_none _ (d + 1) hsearch
    apply rule30_adjacent_window_contradiction hlb x t1 1 d (Nat.le_refl 1) hxd
    · intro s _
      rw [hfalse (t1 + 1 + s) (by omega), hfalse (t1 + s) (by omega)]
    · intro s hs
      have hA : t1 + 1 + s = t1 + (s + 1) := by omega
      rw [hA, hallF (s + 1) (by omega), hallF s (by omega)]
  | some k =>
    rcases findTrueUpto_some _ (d + 1) k hsearch with ⟨_, htrue_k⟩
    have hcol1_all : ∀ t : Nat, t1 + k ≤ t → evalCA rule30Local cfg t (x + 1) = true := by
      intro t ht
      have hts : t = (t1 + k) + (t - (t1 + k)) := by omega
      rw [hts]
      exact rule30_right_ratchet_zero_iter cfg x (t1 + k) (t - (t1 + k)) htrue_k
        (fun j _ => hfalse _ (by omega))
    apply rule30_no_two_adjacent_periodic_columns hlb x (t1 + k) 1 (Nat.le_refl 1)
    · intro t ht; rw [hfalse (t + 1) (by omega), hfalse t (by omega)]
    · intro t ht; rw [hcol1_all (t + 1) (by omega), hcol1_all t ht]

/-- **LANDMARK 2 (Unconditional Single-Column Period-1 Elimination for Rule 30)**. -/
theorem rule30_no_eventually_constant_column {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 : Nat) (b : Bool)
    (hconst : ∀ t : Nat, T0 ≤ t → evalCA rule30Local cfg t x = b) :
    False := by
  cases b with
  | false => exact rule30_no_eventually_const_false_column hlb x T0 hconst
  | true => exact rule30_no_eventually_const_true_column hlb x T0 hconst

/-! ## Part 3: The 9-Step Zero-Wall Crystallization Theorem & Arbitrary-Width Crystal Growth (Landmark 3) -/

private def inCrys0 (b1 _ _ _ _ _ : Bool) : Bool :=
  (if b1 then true else false)

private def inCrys1 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b1 then true else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b4 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys2 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then (if b1 then true else false) else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then (if b1 then true else false) else false)) else (if b2 then false else (if b1 then true else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys3 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then (if b1 then true else false) else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then (if b1 then true else false) else false)) else (if b2 then false else (if b1 then true else false)))
    else
      (if b4 then (if b2 then false else (if b1 then true else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys4 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then (if b1 then true else false) else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b2 then (if b1 then true else false) else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then (if b1 then true else false) else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else false))
    else
      (if b4 then (if b2 then false else (if b1 then true else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys5 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b2 then (if b1 then true else false) else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else (if b2 then false else (if b1 then true else false))) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else false))
    else
      (if b4 then (if b2 then false else (if b1 then true else false)) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys6 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b2 then (if b1 then true else false) else false)))
    else
      (if b4 then (if b3 then (if b1 then true else false) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b1 then true else false) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else false))
    else
      (if b4 then (if b3 then (if b2 then false else (if b1 then true else false)) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys7 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then false else (if b1 then true else false)) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b2 then (if b1 then true else false) else false)))
    else
      (if b4 then (if b3 then (if b2 then false else (if b1 then true else false)) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false))))
  else
    (if b5 then
      (if b3 then (if b2 then false else (if b1 then true else false)) else false)
    else
      (if b4 then (if b3 then (if b2 then false else (if b1 then true else false)) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b1 then true else false)))))

private def inCrys8 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b4 then (if b3 then (if b2 then false else (if b1 then true else false)) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b2 then (if b1 then true else false) else false)))
  else
    (if b5 then
      (if b3 then (if b2 then false else (if b1 then true else false)) else false)
    else
      (if b4 then (if b3 then (if b2 then false else (if b1 then true else false)) else false) else (if b3 then (if b2 then false else (if b1 then true else false)) else (if b2 then (if b1 then true else false) else false)))))

private def inCrys9 (b1 b2 b3 _ _ _ : Bool) : Bool :=
  (if b3 then (if b2 then false else (if b1 then true else false)) else false)

private theorem crys_step_01 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys0 b1 b2 b3 b4 b5 b6 = true →
    inCrys1 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_12 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys1 b1 b2 b3 b4 b5 b6 = true →
    inCrys2 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_23 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys2 b1 b2 b3 b4 b5 b6 = true →
    inCrys3 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_34 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys3 b1 b2 b3 b4 b5 b6 = true →
    inCrys4 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_45 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys4 b1 b2 b3 b4 b5 b6 = true →
    inCrys5 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_56 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys5 b1 b2 b3 b4 b5 b6 = true →
    inCrys6 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_67 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys6 b1 b2 b3 b4 b5 b6 = true →
    inCrys7 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_78 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys7 b1 b2 b3 b4 b5 b6 = true →
    inCrys8 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys_step_89 (b1 b2 b3 b4 b5 b6 xr : Bool) :
    inCrys8 b1 b2 b3 b4 b5 b6 = true →
    inCrys9 (rule30Local false b1 b2) (rule30Local b1 b2 b3) (rule30Local b2 b3 b4)
            (rule30Local b3 b4 b5) (rule30Local b4 b5 b6) (rule30Local b5 b6 xr) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases xr <;>
    intro h <;> first | exact h | rfl | exact Bool.noConfusion h

private theorem crys9_spec (b1 b2 b3 b4 b5 b6 : Bool) :
    inCrys9 b1 b2 b3 b4 b5 b6 = true → b1 = true ∧ b2 = false ∧ b3 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> intro h <;> first | exact ⟨rfl, rfl, rfl⟩ | exact Bool.noConfusion h

private theorem evalCA_win6_step (cfg : Int → Bool) (x : Int) (t : Nat)
    (hc0 : evalCA rule30Local cfg t x = false) :
    evalCA rule30Local cfg (t + 1) (x + 1) =
      rule30Local false (evalCA rule30Local cfg t (x + 1)) (evalCA rule30Local cfg t (x + 2)) ∧
    evalCA rule30Local cfg (t + 1) (x + 2) =
      rule30Local (evalCA rule30Local cfg t (x + 1)) (evalCA rule30Local cfg t (x + 2)) (evalCA rule30Local cfg t (x + 3)) ∧
    evalCA rule30Local cfg (t + 1) (x + 3) =
      rule30Local (evalCA rule30Local cfg t (x + 2)) (evalCA rule30Local cfg t (x + 3)) (evalCA rule30Local cfg t (x + 4)) ∧
    evalCA rule30Local cfg (t + 1) (x + 4) =
      rule30Local (evalCA rule30Local cfg t (x + 3)) (evalCA rule30Local cfg t (x + 4)) (evalCA rule30Local cfg t (x + 5)) ∧
    evalCA rule30Local cfg (t + 1) (x + 5) =
      rule30Local (evalCA rule30Local cfg t (x + 4)) (evalCA rule30Local cfg t (x + 5)) (evalCA rule30Local cfg t (x + 6)) ∧
    evalCA rule30Local cfg (t + 1) (x + 6) =
      rule30Local (evalCA rule30Local cfg t (x + 5)) (evalCA rule30Local cfg t (x + 6)) (evalCA rule30Local cfg t (x + 7)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change rule30Local (evalCA rule30Local cfg t (x + 1 - 1)) _ _ = _
    have h : x + 1 - 1 = x := by omega
    have h2 : x + 1 + 1 = x + 2 := by omega
    rw [h, h2, hc0]
  · change rule30Local (evalCA rule30Local cfg t (x + 2 - 1)) _ _ = _
    have h1 : x + 2 - 1 = x + 1 := by omega
    have h2 : x + 2 + 1 = x + 3 := by omega
    rw [h1, h2]
  · change rule30Local (evalCA rule30Local cfg t (x + 3 - 1)) _ _ = _
    have h1 : x + 3 - 1 = x + 2 := by omega
    have h2 : x + 3 + 1 = x + 4 := by omega
    rw [h1, h2]
  · change rule30Local (evalCA rule30Local cfg t (x + 4 - 1)) _ _ = _
    have h1 : x + 4 - 1 = x + 3 := by omega
    have h2 : x + 4 + 1 = x + 5 := by omega
    rw [h1, h2]
  · change rule30Local (evalCA rule30Local cfg t (x + 5 - 1)) _ _ = _
    have h1 : x + 5 - 1 = x + 4 := by omega
    have h2 : x + 5 + 1 = x + 6 := by omega
    rw [h1, h2]
  · change rule30Local (evalCA rule30Local cfg t (x + 6 - 1)) _ _ = _
    have h1 : x + 6 - 1 = x + 5 := by omega
    have h2 : x + 6 + 1 = x + 7 := by omega
    rw [h1, h2]

/-- **LANDMARK 3A (The 9-Step Zero-Wall Crystallization Theorem)**. -/
theorem rule30_zero_wall_crystallization_9step (cfg : Int → Bool) (x : Int) (t0 : Nat)
    (hx1 : evalCA rule30Local cfg t0 (x + 1) = true)
    (hc0 : ∀ s : Nat, s < 9 → evalCA rule30Local cfg (t0 + s) x = false) :
    evalCA rule30Local cfg (t0 + 9) (x + 1) = true ∧
    evalCA rule30Local cfg (t0 + 9) (x + 2) = false ∧
    evalCA rule30Local cfg (t0 + 9) (x + 3) = true := by
  have h0 : inCrys0 (evalCA rule30Local cfg t0 (x + 1)) (evalCA rule30Local cfg t0 (x + 2))
      (evalCA rule30Local cfg t0 (x + 3)) (evalCA rule30Local cfg t0 (x + 4))
      (evalCA rule30Local cfg t0 (x + 5)) (evalCA rule30Local cfg t0 (x + 6)) = true := by
    unfold inCrys0; rw [hx1]; rfl
  rcases evalCA_win6_step cfg x t0 (hc0 0 (by omega)) with ⟨a1, a2, a3, a4, a5, a6⟩
  have h1 : inCrys1 (evalCA rule30Local cfg (t0 + 1) (x + 1)) (evalCA rule30Local cfg (t0 + 1) (x + 2))
      (evalCA rule30Local cfg (t0 + 1) (x + 3)) (evalCA rule30Local cfg (t0 + 1) (x + 4))
      (evalCA rule30Local cfg (t0 + 1) (x + 5)) (evalCA rule30Local cfg (t0 + 1) (x + 6)) = true := by
    rw [a1, a2, a3, a4, a5, a6]; exact crys_step_01 _ _ _ _ _ _ _ h0
  rcases evalCA_win6_step cfg x (t0 + 1) (hc0 1 (by omega)) with ⟨b1, b2, b3, b4, b5, b6⟩
  have h2 : inCrys2 (evalCA rule30Local cfg (t0 + 2) (x + 1)) (evalCA rule30Local cfg (t0 + 2) (x + 2))
      (evalCA rule30Local cfg (t0 + 2) (x + 3)) (evalCA rule30Local cfg (t0 + 2) (x + 4))
      (evalCA rule30Local cfg (t0 + 2) (x + 5)) (evalCA rule30Local cfg (t0 + 2) (x + 6)) = true := by
    rw [b1, b2, b3, b4, b5, b6]; exact crys_step_12 _ _ _ _ _ _ _ h1
  rcases evalCA_win6_step cfg x (t0 + 2) (hc0 2 (by omega)) with ⟨c1, c2, c3, c4, c5, c6⟩
  have h3 : inCrys3 (evalCA rule30Local cfg (t0 + 3) (x + 1)) (evalCA rule30Local cfg (t0 + 3) (x + 2))
      (evalCA rule30Local cfg (t0 + 3) (x + 3)) (evalCA rule30Local cfg (t0 + 3) (x + 4))
      (evalCA rule30Local cfg (t0 + 3) (x + 5)) (evalCA rule30Local cfg (t0 + 3) (x + 6)) = true := by
    rw [c1, c2, c3, c4, c5, c6]; exact crys_step_23 _ _ _ _ _ _ _ h2
  rcases evalCA_win6_step cfg x (t0 + 3) (hc0 3 (by omega)) with ⟨d1, d2, d3, d4, d5, d6⟩
  have h4 : inCrys4 (evalCA rule30Local cfg (t0 + 4) (x + 1)) (evalCA rule30Local cfg (t0 + 4) (x + 2))
      (evalCA rule30Local cfg (t0 + 4) (x + 3)) (evalCA rule30Local cfg (t0 + 4) (x + 4))
      (evalCA rule30Local cfg (t0 + 4) (x + 5)) (evalCA rule30Local cfg (t0 + 4) (x + 6)) = true := by
    rw [d1, d2, d3, d4, d5, d6]; exact crys_step_34 _ _ _ _ _ _ _ h3
  rcases evalCA_win6_step cfg x (t0 + 4) (hc0 4 (by omega)) with ⟨e1, e2, e3, e4, e5, e6⟩
  have h5 : inCrys5 (evalCA rule30Local cfg (t0 + 5) (x + 1)) (evalCA rule30Local cfg (t0 + 5) (x + 2))
      (evalCA rule30Local cfg (t0 + 5) (x + 3)) (evalCA rule30Local cfg (t0 + 5) (x + 4))
      (evalCA rule30Local cfg (t0 + 5) (x + 5)) (evalCA rule30Local cfg (t0 + 5) (x + 6)) = true := by
    rw [e1, e2, e3, e4, e5, e6]; exact crys_step_45 _ _ _ _ _ _ _ h4
  rcases evalCA_win6_step cfg x (t0 + 5) (hc0 5 (by omega)) with ⟨f1, f2, f3, f4, f5, f6⟩
  have h6 : inCrys6 (evalCA rule30Local cfg (t0 + 6) (x + 1)) (evalCA rule30Local cfg (t0 + 6) (x + 2))
      (evalCA rule30Local cfg (t0 + 6) (x + 3)) (evalCA rule30Local cfg (t0 + 6) (x + 4))
      (evalCA rule30Local cfg (t0 + 6) (x + 5)) (evalCA rule30Local cfg (t0 + 6) (x + 6)) = true := by
    rw [f1, f2, f3, f4, f5, f6]; exact crys_step_56 _ _ _ _ _ _ _ h5
  rcases evalCA_win6_step cfg x (t0 + 6) (hc0 6 (by omega)) with ⟨g1, g2, g3, g4, g5, g6⟩
  have h7 : inCrys7 (evalCA rule30Local cfg (t0 + 7) (x + 1)) (evalCA rule30Local cfg (t0 + 7) (x + 2))
      (evalCA rule30Local cfg (t0 + 7) (x + 3)) (evalCA rule30Local cfg (t0 + 7) (x + 4))
      (evalCA rule30Local cfg (t0 + 7) (x + 5)) (evalCA rule30Local cfg (t0 + 7) (x + 6)) = true := by
    rw [g1, g2, g3, g4, g5, g6]; exact crys_step_67 _ _ _ _ _ _ _ h6
  rcases evalCA_win6_step cfg x (t0 + 7) (hc0 7 (by omega)) with ⟨k1, k2, k3, k4, k5, k6⟩
  have h8 : inCrys8 (evalCA rule30Local cfg (t0 + 8) (x + 1)) (evalCA rule30Local cfg (t0 + 8) (x + 2))
      (evalCA rule30Local cfg (t0 + 8) (x + 3)) (evalCA rule30Local cfg (t0 + 8) (x + 4))
      (evalCA rule30Local cfg (t0 + 8) (x + 5)) (evalCA rule30Local cfg (t0 + 8) (x + 6)) = true := by
    rw [k1, k2, k3, k4, k5, k6]; exact crys_step_78 _ _ _ _ _ _ _ h7
  rcases evalCA_win6_step cfg x (t0 + 8) (hc0 8 (by omega)) with ⟨m1, m2, m3, m4, m5, m6⟩
  have h9 : inCrys9 (evalCA rule30Local cfg (t0 + 9) (x + 1)) (evalCA rule30Local cfg (t0 + 9) (x + 2))
      (evalCA rule30Local cfg (t0 + 9) (x + 3)) (evalCA rule30Local cfg (t0 + 9) (x + 4))
      (evalCA rule30Local cfg (t0 + 9) (x + 5)) (evalCA rule30Local cfg (t0 + 9) (x + 6)) = true := by
    rw [m1, m2, m3, m4, m5, m6]; exact crys_step_89 _ _ _ _ _ _ _ h8
  exact crys9_spec _ _ _ _ _ _ h9

theorem rule30_crystal_triple_stable (cfg : Int → Bool) (x : Int) (t : Nat)
    (hc0 : evalCA rule30Local cfg t x = false)
    (h1 : evalCA rule30Local cfg t (x + 1) = true)
    (h2 : evalCA rule30Local cfg t (x + 2) = false)
    (h3 : evalCA rule30Local cfg t (x + 3) = true) :
    evalCA rule30Local cfg (t + 1) (x + 1) = true ∧
    evalCA rule30Local cfg (t + 1) (x + 2) = false ∧
    evalCA rule30Local cfg (t + 1) (x + 3) = true := by
  refine ⟨?_, ?_, ?_⟩
  · change rule30Local (evalCA rule30Local cfg t (x + 1 - 1)) _ (evalCA rule30Local cfg t (x + 1 + 1)) = true
    have e1 : x + 1 - 1 = x := by omega
    have e2 : x + 1 + 1 = x + 2 := by omega
    rw [e1, e2, hc0, h1, h2]; rfl
  · change rule30Local (evalCA rule30Local cfg t (x + 2 - 1)) _ (evalCA rule30Local cfg t (x + 2 + 1)) = false
    have e1 : x + 2 - 1 = x + 1 := by omega
    have e2 : x + 2 + 1 = x + 3 := by omega
    rw [e1, e2, h1, h2, h3]; rfl
  · change rule30Local (evalCA rule30Local cfg t (x + 3 - 1)) _ _ = true
    have e1 : x + 3 - 1 = x + 2 := by omega
    rw [e1, h2, h3]
    unfold rule30Local
    cases evalCA rule30Local cfg t (x + 3 + 1) <;> rfl

theorem rule30_crystal_triple_stable_iter (cfg : Int → Bool) (x : Int) (t0 : Nat) :
    ∀ s : Nat,
      evalCA rule30Local cfg t0 (x + 1) = true →
      evalCA rule30Local cfg t0 (x + 2) = false →
      evalCA rule30Local cfg t0 (x + 3) = true →
      (∀ j : Nat, j < s → evalCA rule30Local cfg (t0 + j) x = false) →
      evalCA rule30Local cfg (t0 + s) (x + 1) = true ∧
      evalCA rule30Local cfg (t0 + s) (x + 2) = false ∧
      evalCA rule30Local cfg (t0 + s) (x + 3) = true
  | 0, h1, h2, h3, _ => ⟨h1, h2, h3⟩
  | s + 1, h1, h2, h3, hc0 => by
    rcases rule30_crystal_triple_stable_iter cfg x t0 s h1 h2 h3 (fun j hj => hc0 j (by omega)) with
      ⟨p1, p2, p3⟩
    exact rule30_crystal_triple_stable cfg x (t0 + s) (hc0 s (Nat.lt_succ_self s)) p1 p2 p3

/-- **LANDMARK 3B (Inductive Arbitrary-Width Zero-Wall Crystal Growth Theorem, ALL `r : Nat`)**. -/
theorem rule30_zero_wall_crystal_growth_universal :
    ∀ (r : Nat) (cfg : Int → Bool) (x : Int) (t0 : Nat),
      evalCA rule30Local cfg t0 (x + 1) = true →
      (∀ s : Nat, s < 9 * r → evalCA rule30Local cfg (t0 + s) x = false) →
      ∀ j : Nat, 1 ≤ j → j ≤ r + r + 1 →
        evalCA rule30Local cfg (t0 + 9 * r) (x + (j : Int)) = isOddNat j
  | 0, cfg, x, t0, hx1, _, j, hj1, hj2 => by
    have hj : j = 1 := by omega
    subst hj; exact hx1
  | r + 1, cfg, x, t0, hx1, hc0, j, hj1, hj2 => by
    rcases rule30_zero_wall_crystallization_9step cfg x t0 hx1 (fun s hs => hc0 s (by omega)) with
      ⟨c1, c2, c3⟩
    have hstab : ∀ s : Nat, s ≤ 9 * r →
        evalCA rule30Local cfg (t0 + 9 + s) (x + 1) = true ∧
        evalCA rule30Local cfg (t0 + 9 + s) (x + 2) = false ∧
        evalCA rule30Local cfg (t0 + 9 + s) (x + 3) = true := by
      intro s hs
      exact rule30_crystal_triple_stable_iter cfg x (t0 + 9) s c1 c2 c3
        (fun i hi => by
          have e : t0 + 9 + i = t0 + (9 + i) := by omega
          rw [e]; exact hc0 (9 + i) (by omega))
    have ht_eq : t0 + 9 * (r + 1) = t0 + 9 + 9 * r := by omega
    rw [ht_eq]
    cases j with
    | zero => exact False.elim (by omega)
    | succ j' =>
      cases j' with
      | zero => exact (hstab (9 * r) (Nat.le_refl _)).1
      | succ j'' =>
        cases j'' with
        | zero => exact (hstab (9 * r) (Nat.le_refl _)).2.1
        | succ k =>
          have ih := rule30_zero_wall_crystal_growth_universal r cfg (x + 2) (t0 + 9)
            (by
              have e : x + 2 + 1 = x + 3 := by omega
              rw [e]; exact c3)
            (fun s hs => (hstab s (by omega)).2.1)
            (k + 1) (by omega) (by omega)
          have hx_eq : x + ((k + 1 + 1 + 1 : Nat) : Int) = x + 2 + ((k + 1 : Nat) : Int) := by omega
          rw [hx_eq, ih]
          rfl

/-! ## Part 4: The 12-Line `011` Anti-Vacuum Theorem, Universal Exponential Aperiodicity & Period-8 Event Horizon (Landmark 4) -/

/-- **LANDMARK 4A (The 12-Line `011` Anti-Vacuum Theorem)**. -/
theorem rule30_011_anti_vacuum (cfg : Int → Bool) (x : Int) (t : Nat)
    (h0 : evalCA rule30Local cfg t x = false)
    (h1 : evalCA rule30Local cfg (t + 1) x = true)
    (h2 : evalCA rule30Local cfg (t + 2) x = true)
    (z1 : evalCA rule30Local cfg (t + 3) (x + 1) = false)
    (z2 : evalCA rule30Local cfg (t + 3) (x + 2) = false)
    (z3 : evalCA rule30Local cfg (t + 3) (x + 3) = false)
    (z4 : evalCA rule30Local cfg (t + 3) (x + 4) = false)
    (z5 : evalCA rule30Local cfg (t + 3) (x + 5) = false) :
    False := by
  have stepAt : ∀ (s : Nat) (k : Int),
      evalCA rule30Local cfg (s + 1) k =
      rule30Local (evalCA rule30Local cfg s (k - 1))
                  (evalCA rule30Local cfg s k)
                  (evalCA rule30Local cfg s (k + 1)) := fun _ _ => rfl
  have e2_1 : rule30Local true (evalCA rule30Local cfg (t + 2) (x + 1)) (evalCA rule30Local cfg (t + 2) (x + 2)) = false := by
    have := stepAt (t + 2) (x + 1)
    have ex0 : x + 1 - 1 = x := by omega
    have ex2 : x + 1 + 1 = x + 2 := by omega
    rw [ex0, ex2, h2] at this; rw [← this, z1]
  have e2_2 : rule30Local (evalCA rule30Local cfg (t + 2) (x + 1)) (evalCA rule30Local cfg (t + 2) (x + 2))
      (evalCA rule30Local cfg (t + 2) (x + 3)) = false := by
    have := stepAt (t + 2) (x + 2)
    have ex1 : x + 2 - 1 = x + 1 := by omega
    have ex3 : x + 2 + 1 = x + 3 := by omega
    rw [ex1, ex3] at this; rw [← this, z2]
  have e2_3 : rule30Local (evalCA rule30Local cfg (t + 2) (x + 2)) (evalCA rule30Local cfg (t + 2) (x + 3))
      (evalCA rule30Local cfg (t + 2) (x + 4)) = false := by
    have := stepAt (t + 2) (x + 3)
    have ex2 : x + 3 - 1 = x + 2 := by omega
    have ex4 : x + 3 + 1 = x + 4 := by omega
    rw [ex2, ex4] at this; rw [← this, z3]
  have e2_4 : rule30Local (evalCA rule30Local cfg (t + 2) (x + 3)) (evalCA rule30Local cfg (t + 2) (x + 4))
      (evalCA rule30Local cfg (t + 2) (x + 5)) = false := by
    have := stepAt (t + 2) (x + 4)
    have ex3 : x + 4 - 1 = x + 3 := by omega
    have ex5 : x + 4 + 1 = x + 5 := by omega
    rw [ex3, ex5] at this; rw [← this, z4]
  have e2_5 : rule30Local (evalCA rule30Local cfg (t + 2) (x + 4)) (evalCA rule30Local cfg (t + 2) (x + 5))
      (evalCA rule30Local cfg (t + 2) (x + 6)) = false := by
    have := stepAt (t + 2) (x + 5)
    have ex4 : x + 5 - 1 = x + 4 := by omega
    have ex6 : x + 5 + 1 = x + 6 := by omega
    rw [ex4, ex6] at this; rw [← this, z5]
  have p2_1 : evalCA rule30Local cfg (t + 2) (x + 1) = true := by
    cases hA : evalCA rule30Local cfg (t + 2) (x + 1) with
    | true => rfl
    | false =>
      rw [hA] at e2_1 e2_2
      cases hB : evalCA rule30Local cfg (t + 2) (x + 2) with
      | false => rw [hB] at e2_1; exact Bool.noConfusion e2_1
      | true =>
        rw [hB] at e2_2
        cases evalCA rule30Local cfg (t + 2) (x + 3) <;> exact Bool.noConfusion e2_2
  rw [p2_1] at e2_2
  have p2_2 : evalCA rule30Local cfg (t + 2) (x + 2) = true := by
    cases hA : evalCA rule30Local cfg (t + 2) (x + 2) with
    | true => rfl
    | false =>
      rw [hA] at e2_2 e2_3
      cases hB : evalCA rule30Local cfg (t + 2) (x + 3) with
      | false => rw [hB] at e2_2; exact Bool.noConfusion e2_2
      | true =>
        rw [hB] at e2_3
        cases evalCA rule30Local cfg (t + 2) (x + 4) <;> exact Bool.noConfusion e2_3
  rw [p2_2] at e2_3
  have p2_3 : evalCA rule30Local cfg (t + 2) (x + 3) = true := by
    cases hA : evalCA rule30Local cfg (t + 2) (x + 3) with
    | true => rfl
    | false =>
      rw [hA] at e2_3 e2_4
      cases hB : evalCA rule30Local cfg (t + 2) (x + 4) with
      | false => rw [hB] at e2_3; exact Bool.noConfusion e2_3
      | true =>
        rw [hB] at e2_4
        cases evalCA rule30Local cfg (t + 2) (x + 5) <;> exact Bool.noConfusion e2_4
  rw [p2_3] at e2_4
  have p2_4 : evalCA rule30Local cfg (t + 2) (x + 4) = true := by
    cases hA : evalCA rule30Local cfg (t + 2) (x + 4) with
    | true => rfl
    | false =>
      rw [hA] at e2_4 e2_5
      cases hB : evalCA rule30Local cfg (t + 2) (x + 5) with
      | false => rw [hB] at e2_4; exact Bool.noConfusion e2_4
      | true =>
        rw [hB] at e2_5
        cases evalCA rule30Local cfg (t + 2) (x + 6) <;> exact Bool.noConfusion e2_5
  have e1_1 : rule30Local true (evalCA rule30Local cfg (t + 1) (x + 1)) (evalCA rule30Local cfg (t + 1) (x + 2)) = true := by
    have := stepAt (t + 1) (x + 1)
    have ex0 : x + 1 - 1 = x := by omega
    have ex2 : x + 1 + 1 = x + 2 := by omega
    rw [ex0, ex2, h1] at this; rw [← this, p2_1]
  have p1_12 : evalCA rule30Local cfg (t + 1) (x + 1) = false ∧ evalCA rule30Local cfg (t + 1) (x + 2) = false := by
    cases hA : evalCA rule30Local cfg (t + 1) (x + 1) <;> cases hB : evalCA rule30Local cfg (t + 1) (x + 2) <;>
      rw [hA, hB] at e1_1 <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion e1_1
  have e1_2 : rule30Local false false (evalCA rule30Local cfg (t + 1) (x + 3)) = true := by
    have := stepAt (t + 1) (x + 2)
    have ex1 : x + 2 - 1 = x + 1 := by omega
    have ex3 : x + 2 + 1 = x + 3 := by omega
    rw [ex1, ex3, p1_12.1, p1_12.2] at this; rw [← this, p2_2]
  have p1_3 : evalCA rule30Local cfg (t + 1) (x + 3) = true := by
    cases hA : evalCA rule30Local cfg (t + 1) (x + 3) <;> rw [hA] at e1_2 <;>
      first | rfl | exact Bool.noConfusion e1_2
  have e1_4 : rule30Local true (evalCA rule30Local cfg (t + 1) (x + 4)) (evalCA rule30Local cfg (t + 1) (x + 5)) = true := by
    have := stepAt (t + 1) (x + 4)
    have ex3 : x + 4 - 1 = x + 3 := by omega
    have ex5 : x + 4 + 1 = x + 5 := by omega
    rw [ex3, ex5, p1_3] at this; rw [← this, p2_4]
  have p1_4 : evalCA rule30Local cfg (t + 1) (x + 4) = false := by
    cases hA : evalCA rule30Local cfg (t + 1) (x + 4) <;> cases hB : evalCA rule30Local cfg (t + 1) (x + 5) <;>
      rw [hA, hB] at e1_4 <;> first | rfl | exact Bool.noConfusion e1_4
  have e0_1 : rule30Local false (evalCA rule30Local cfg t (x + 1)) (evalCA rule30Local cfg t (x + 2)) = false := by
    have := stepAt t (x + 1)
    have ex0 : x + 1 - 1 = x := by omega
    have ex2 : x + 1 + 1 = x + 2 := by omega
    rw [ex0, ex2, h0] at this; rw [← this, p1_12.1]
  have p0_12 : evalCA rule30Local cfg t (x + 1) = false ∧ evalCA rule30Local cfg t (x + 2) = false := by
    cases hA : evalCA rule30Local cfg t (x + 1) <;> cases hB : evalCA rule30Local cfg t (x + 2) <;>
      rw [hA, hB] at e0_1 <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion e0_1
  have e0_2 : rule30Local false false (evalCA rule30Local cfg t (x + 3)) = false := by
    have := stepAt t (x + 2)
    have ex1 : x + 2 - 1 = x + 1 := by omega
    have ex3 : x + 2 + 1 = x + 3 := by omega
    rw [ex1, ex3, p0_12.1, p0_12.2] at this; rw [← this, p1_12.2]
  have p0_3 : evalCA rule30Local cfg t (x + 3) = false := by
    cases hA : evalCA rule30Local cfg t (x + 3) <;> rw [hA] at e0_2 <;>
      first | rfl | exact Bool.noConfusion e0_2
  have e0_3 : rule30Local false false (evalCA rule30Local cfg t (x + 4)) = true := by
    have := stepAt t (x + 3)
    have ex2 : x + 3 - 1 = x + 2 := by omega
    have ex4 : x + 3 + 1 = x + 4 := by omega
    rw [ex2, ex4, p0_12.2, p0_3] at this; rw [← this, p1_3]
  have p0_4 : evalCA rule30Local cfg t (x + 4) = true := by
    cases hA : evalCA rule30Local cfg t (x + 4) <;> rw [hA] at e0_3 <;>
      first | rfl | exact Bool.noConfusion e0_3
  have e0_4 : rule30Local false true (evalCA rule30Local cfg t (x + 5)) = false := by
    have := stepAt t (x + 4)
    have ex3 : x + 4 - 1 = x + 3 := by omega
    have ex5 : x + 4 + 1 = x + 5 := by omega
    rw [ex3, ex5, p0_3, p0_4] at this; rw [← this, p1_4]
  cases evalCA rule30Local cfg t (x + 5) <;> exact Bool.noConfusion e0_4

theorem rule30_left_moving_one_wave_5 (cfg : Int → Bool) (x : Int) (t0 : Nat)
    (hc0 : ∀ s : Nat, s < 4 → evalCA rule30Local cfg (t0 + s) x = false)
    (hne : ¬ (evalCA rule30Local cfg t0 (x + 1) = false ∧
              evalCA rule30Local cfg t0 (x + 2) = false ∧
              evalCA rule30Local cfg t0 (x + 3) = false ∧
              evalCA rule30Local cfg t0 (x + 4) = false ∧
              evalCA rule30Local cfg t0 (x + 5) = false)) :
    evalCA rule30Local cfg (t0 + 4) (x + 1) = true := by
  have hwave : ∀ (j : Nat) (t : Nat),
      evalCA rule30Local cfg t (x + ((j + 1 : Nat) : Int)) = true →
      (∀ i : Nat, i < j → evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int)) = false) →
      (∀ s : Nat, s < j → evalCA rule30Local cfg (t + s) x = false) →
      evalCA rule30Local cfg (t + j) (x + 1) = true := by
    intro j
    induction j with
    | zero => intro t hj _ _; exact hj
    | succ r ih =>
      intro t hj hlow hc
      have hstep_top : evalCA rule30Local cfg (t + 1) (x + ((r + 1 : Nat) : Int)) = true := by
        change rule30Local (evalCA rule30Local cfg t (x + ((r + 1 : Nat) : Int) - 1))
                           (evalCA rule30Local cfg t (x + ((r + 1 : Nat) : Int)))
                           (evalCA rule30Local cfg t (x + ((r + 1 : Nat) : Int) + 1)) = true
        have hr2 : x + ((r + 1 : Nat) : Int) + 1 = x + ((r + 2 : Nat) : Int) := by omega
        have hr1 : evalCA rule30Local cfg t (x + ((r + 1 : Nat) : Int)) = false := hlow r (Nat.lt_succ_self r)
        have hr0 : evalCA rule30Local cfg t (x + ((r + 1 : Nat) : Int) - 1) = false := by
          cases r with
          | zero =>
            have e : x + ((1 : Nat) : Int) - 1 = x := by omega
            rw [e]; exact hc 0 (Nat.zero_lt_succ 0)
          | succ q =>
            have e : x + ((q + 2 : Nat) : Int) - 1 = x + ((q + 1 : Nat) : Int) := by omega
            rw [e]; exact hlow q (by omega)
        rw [hr0, hr1, hr2, hj]; rfl
      have hstep_low : ∀ i : Nat, i < r → evalCA rule30Local cfg (t + 1) (x + ((i + 1 : Nat) : Int)) = false := by
        intro i hi
        change rule30Local (evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int) - 1))
                           (evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int)))
                           (evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int) + 1)) = false
        have hi0 : evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int) - 1) = false := by
          cases i with
          | zero =>
            have e : x + ((1 : Nat) : Int) - 1 = x := by omega
            rw [e]; exact hc 0 (by omega)
          | succ q =>
            have e : x + ((q + 2 : Nat) : Int) - 1 = x + ((q + 1 : Nat) : Int) := by omega
            rw [e]; exact hlow q (by omega)
        have hi1 : evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int)) = false := hlow i (by omega)
        have hi2 : evalCA rule30Local cfg t (x + ((i + 1 : Nat) : Int) + 1) = false := by
          have e : x + ((i + 1 : Nat) : Int) + 1 = x + ((i + 2 : Nat) : Int) := by omega
          rw [e]; exact hlow (i + 1) (by omega)
        rw [hi0, hi1, hi2]; rfl
      have hres := ih (t + 1) hstep_top hstep_low (fun s hs => by
        have e : t + 1 + s = t + (s + 1) := by omega
        rw [e]; exact hc (s + 1) (by omega))
      have et : t + 1 + r = t + (r + 1) := by omega
      rw [← et]; exact hres
  cases b1 : evalCA rule30Local cfg t0 (x + 1) with
  | true => exact rule30_right_ratchet_zero_iter cfg x t0 4 b1 hc0
  | false =>
    cases b2 : evalCA rule30Local cfg t0 (x + 2) with
    | true =>
      have h := hwave 1 t0 b2
        (fun i hi => by
          have : i = 0 := by omega
          subst this; exact b1)
        (fun s hs => hc0 s (by omega))
      exact rule30_right_ratchet_zero_iter cfg x (t0 + 1) 3 h (fun s hs => by
        have e : t0 + 1 + s = t0 + (s + 1) := by omega
        rw [e]; exact hc0 (s + 1) (by omega))
    | false =>
      cases b3 : evalCA rule30Local cfg t0 (x + 3) with
      | true =>
        have h := hwave 2 t0 b3 (fun i hi => by
          cases i with
          | zero => exact b1
          | succ i' =>
            have : i' = 0 := by omega
            subst this; exact b2)
          (fun s hs => hc0 s (by omega))
        exact rule30_right_ratchet_zero_iter cfg x (t0 + 2) 2 h (fun s hs => by
          have e : t0 + 2 + s = t0 + (s + 2) := by omega
          rw [e]; exact hc0 (s + 2) (by omega))
      | false =>
        cases b4 : evalCA rule30Local cfg t0 (x + 4) with
        | true =>
          have h := hwave 3 t0 b4 (fun i hi => by
            cases i with
            | zero => exact b1
            | succ i' =>
              cases i' with
              | zero => exact b2
              | succ i'' =>
                have : i'' = 0 := by omega
                subst this; exact b3)
            (fun s hs => hc0 s (by omega))
          exact rule30_right_ratchet_zero_iter cfg x (t0 + 3) 1 h (fun s hs => by
            have e : t0 + 3 + s = t0 + (s + 3) := by omega
            rw [e]; exact hc0 (s + 3) (by omega))
        | false =>
          cases b5 : evalCA rule30Local cfg t0 (x + 5) with
          | false => exact False.elim (hne ⟨b1, b2, b3, b4, b5⟩)
          | true =>
            exact hwave 4 t0 b5 (fun i hi => by
              cases i with
              | zero => exact b1
              | succ i1 =>
                cases i1 with
                | zero => exact b2
                | succ i2 =>
                  cases i2 with
                  | zero => exact b3
                  | succ i3 =>
                    have : i3 = 0 := by omega
                    subst this; exact b4)
              hc0

theorem rule30_right_cone_determinism (cfg : Int → Bool) (x : Int) (t1 t2 : Nat) :
    ∀ (D s : Nat), s ≤ D →
      (∀ u : Nat, u < s → evalCA rule30Local cfg (t1 + u) x = evalCA rule30Local cfg (t2 + u) x) →
      (∀ j : Nat, 1 ≤ j → j ≤ D + 1 →
        evalCA rule30Local cfg t1 (x + (j : Int)) = evalCA rule30Local cfg t2 (x + (j : Int))) →
      ∀ j : Nat, 1 ≤ j → j ≤ D - s + 1 →
        evalCA rule30Local cfg (t1 + s) (x + (j : Int)) = evalCA rule30Local cfg (t2 + s) (x + (j : Int))
  | D, 0, _, _, hinit, j, hj1, hj2 => hinit j hj1 (by omega)
  | D, s + 1, hsle, hwall, hinit, j, hj1, hj2 => by
    have ih := rule30_right_cone_determinism cfg x t1 t2 D s (by omega)
      (fun u hu => hwall u (by omega)) hinit
    change rule30Local (evalCA rule30Local cfg (t1 + s) (x + (j : Int) - 1))
                       (evalCA rule30Local cfg (t1 + s) (x + (j : Int)))
                       (evalCA rule30Local cfg (t1 + s) (x + (j : Int) + 1)) =
           rule30Local (evalCA rule30Local cfg (t2 + s) (x + (j : Int) - 1))
                       (evalCA rule30Local cfg (t2 + s) (x + (j : Int)))
                       (evalCA rule30Local cfg (t2 + s) (x + (j : Int) + 1))
    have hL : evalCA rule30Local cfg (t1 + s) (x + (j : Int) - 1) =
              evalCA rule30Local cfg (t2 + s) (x + (j : Int) - 1) := by
      cases (inferInstance : Decidable (j = 1)) with
      | isTrue hj =>
        subst hj
        have e : x + ((1 : Nat) : Int) - 1 = x := by omega
        rw [e]; exact hwall s (Nat.lt_succ_self s)
      | isFalse hj =>
        have e : x + (j : Int) - 1 = x + ((j - 1 : Nat) : Int) := by omega
        rw [e]; exact ih (j - 1) (by omega) (by omega)
    have hC : evalCA rule30Local cfg (t1 + s) (x + (j : Int)) =
              evalCA rule30Local cfg (t2 + s) (x + (j : Int)) := ih j hj1 (by omega)
    have hR : evalCA rule30Local cfg (t1 + s) (x + (j : Int) + 1) =
              evalCA rule30Local cfg (t2 + s) (x + (j : Int) + 1) := by
      have e : x + (j : Int) + 1 = x + ((j + 1 : Nat) : Int) := by omega
      rw [e]; exact ih (j + 1) (by omega) (by omega)
    rw [hL, hC, hR]

def patZeroKU011 (k m : Nat) (u : Fin m → Bool) (j : Fin (k + m + 3)) : Bool :=
  if _ : j.val < k then false
  else if _ : j.val < k + m then u ⟨j.val - k, by omega⟩
  else if j.val = k + m then false
  else true

/-- **LANDMARK 4B (THE UNIVERSAL EXPONENTIAL SINGLE-COLUMN APERIODICITY THEOREM FOR RULE 30)**. -/
theorem rule30_exponential_family_aperiodic_universal
    {cfg : Int → Bool} {L : Int} (hlb : IsNonzeroLeftBounded cfg L)
    (x : Int) (T0 k m r : Nat) (u : Fin m → Bool)
    (hr : m + 7 ≤ r + r) (hk : 4 + 9 * r ≤ k)
    (hper : ∀ (q : Nat) (j : Fin (k + m + 3)),
      evalCA rule30Local cfg (T0 + q * (k + m + 3) + j.val) x = patZeroKU011 k m u j) :
    False := by
  let P : Nat := k + m + 3
  have hPpos : 1 ≤ P := by omega
  have hcol0_per : ∀ (t : Nat), T0 ≤ t →
      evalCA rule30Local cfg (t + P) x = evalCA rule30Local cfg t x := by
    intro t ht
    have hdecomp : ∀ n : Nat, ∃ q : Nat, ∃ j : Fin P, n = q * P + j.val := by
      intro n
      induction n with
      | zero => exact ⟨0, ⟨0, by omega⟩, by dsimp only; omega⟩
      | succ a iha =>
        rcases iha with ⟨q, j, ha⟩
        cases (inferInstance : Decidable (j.val + 1 < P)) with
        | isTrue hlt => exact ⟨q, ⟨j.val + 1, hlt⟩, by dsimp only; omega⟩
        | isFalse hge =>
          have hj : j.val + 1 = P := by have := j.isLt; omega
          exact ⟨q + 1, ⟨0, by omega⟩, by
            dsimp only
            have : (q + 1) * P = q * P + P := Nat.succ_mul q P
            omega⟩
    rcases hdecomp (t - T0) with ⟨q, j, hq⟩
    have ht1 : t = T0 + q * P + j.val := by omega
    have ht2 : t + P = T0 + (q + 1) * P + j.val := by
      have : (q + 1) * P = q * P + P := Nat.succ_mul q P
      omega
    rw [ht2, ht1, hper (q + 1) j, hper q j]
  have hzero_block : ∀ (q s : Nat), s < k →
      evalCA rule30Local cfg (T0 + q * P + s) x = false := by
    intro q s hs
    have h := hper q ⟨s, by omega⟩
    unfold patZeroKU011 at h
    dsimp only at h
    rw [dif_pos hs] at h
    exact h
  have h011_block : ∀ q : Nat,
      evalCA rule30Local cfg (T0 + q * P + (k + m)) x = false ∧
      evalCA rule30Local cfg (T0 + q * P + (k + m + 1)) x = true ∧
      evalCA rule30Local cfg (T0 + q * P + (k + m + 2)) x = true := by
    intro q
    refine ⟨?_, ?_, ?_⟩
    · have h := hper q ⟨k + m, by omega⟩
      unfold patZeroKU011 at h; dsimp only at h
      have hn1 : ¬ (k + m < k) := by omega
      have hn2 : ¬ (k + m < k + m) := by omega
      rw [dif_neg hn1, dif_neg hn2, if_pos rfl] at h; exact h
    · have h := hper q ⟨k + m + 1, by omega⟩
      unfold patZeroKU011 at h; dsimp only at h
      have hn1 : ¬ (k + m + 1 < k) := by omega
      have hn2 : ¬ (k + m + 1 < k + m) := by omega
      have hn3 : ¬ (k + m + 1 = k + m) := by omega
      rw [dif_neg hn1, dif_neg hn2, if_neg hn3] at h; exact h
    · have h := hper q ⟨k + m + 2, by omega⟩
      unfold patZeroKU011 at h; dsimp only at h
      have hn1 : ¬ (k + m + 2 < k) := by omega
      have hn2 : ¬ (k + m + 2 < k + m) := by omega
      have hn3 : ¬ (k + m + 2 = k + m) := by omega
      rw [dif_neg hn1, dif_neg hn2, if_neg hn3] at h; exact h
  have hlock_x1 : ∀ (q s : Nat), 1 ≤ q → 4 ≤ s → s ≤ k →
      evalCA rule30Local cfg (T0 + q * P + s) (x + 1) = true := by
    intro q s hq hs4 hsk
    let q0 : Nat := q - 1
    have hqeq : q = q0 + 1 := by omega
    rcases h011_block q0 with ⟨ha, hb, hc⟩
    have hbase := rule30_011_anti_vacuum cfg x (T0 + q0 * P + (k + m)) ha
      (by
        have e : T0 + q0 * P + (k + m) + 1 = T0 + q0 * P + (k + m + 1) := by omega
        rw [e]; exact hb)
      (by
        have e : T0 + q0 * P + (k + m) + 2 = T0 + q0 * P + (k + m + 2) := by omega
        rw [e]; exact hc)
    have hshift : T0 + q0 * P + (k + m) + 3 = T0 + q * P := by
      have : q * P = q0 * P + P := by rw [hqeq, Nat.succ_mul]
      omega
    rw [hshift] at hbase
    have hx4 : evalCA rule30Local cfg (T0 + q * P + 4) (x + 1) = true :=
      rule30_left_moving_one_wave_5 cfg x (T0 + q * P)
        (fun i hi => hzero_block q i (by omega))
        (fun ⟨z1, z2, z3, z4, z5⟩ => hbase z1 z2 z3 z4 z5)
    have hts : T0 + q * P + s = (T0 + q * P + 4) + (s - 4) := by omega
    rw [hts]
    exact rule30_right_ratchet_zero_iter cfg x (T0 + q * P + 4) (s - 4) hx4
      (fun i hi => by
        have e : T0 + q * P + 4 + i = T0 + q * P + (4 + i) := by omega
        rw [e]; exact hzero_block q (4 + i) (by omega))
  have hcrys : ∀ (q : Nat), 1 ≤ q → ∀ j : Nat, 1 ≤ j → j ≤ r + r + 1 →
      evalCA rule30Local cfg (T0 + q * P + k) (x + (j : Int)) = isOddNat j := by
    intro q hq j hj1 hj2
    have hstart : evalCA rule30Local cfg (T0 + q * P + (k - 9 * r)) (x + 1) = true :=
      hlock_x1 q (k - 9 * r) hq (by omega) (by omega)
    have hcg := rule30_zero_wall_crystal_growth_universal r cfg x (T0 + q * P + (k - 9 * r)) hstart
      (fun s hs => by
        have e : T0 + q * P + (k - 9 * r) + s = T0 + q * P + (k - 9 * r + s) := by omega
        rw [e]; exact hzero_block q (k - 9 * r + s) (by omega))
      j hj1 hj2
    have ht_eq : T0 + q * P + (k - 9 * r) + 9 * r = T0 + q * P + k := by omega
    rw [ht_eq] at hcg
    exact hcg
  have hcol1_per : ∀ (t : Nat), T0 + P + k ≤ t →
      evalCA rule30Local cfg (t + P) (x + 1) = evalCA rule30Local cfg t (x + 1) := by
    intro t ht
    have hdecomp : ∀ n : Nat, ∃ q : Nat, ∃ s : Nat, s < P ∧ n = q * P + s := by
      intro n
      induction n with
      | zero => exact ⟨0, 0, by omega, by omega⟩
      | succ a iha =>
        rcases iha with ⟨q, s, hs, ha⟩
        cases (inferInstance : Decidable (s + 1 < P)) with
        | isTrue hlt => exact ⟨q, s + 1, hlt, by omega⟩
        | isFalse hge =>
          have : s + 1 = P := by omega
          exact ⟨q + 1, 0, by omega, by rw [Nat.succ_mul]; omega⟩
    rcases hdecomp (t - (T0 + P + k)) with ⟨q, s, hsP, hqs⟩
    have ht_eq : t = T0 + (q + 1) * P + k + s := by
      have : (q + 1) * P = q * P + P := Nat.succ_mul q P
      omega
    have htP_eq : t + P = T0 + (q + 2) * P + k + s := by
      have e1 : (q + 2) * P = (q + 1) * P + P := Nat.succ_mul (q + 1) P
      omega
    rw [htP_eq, ht_eq]
    cases (inferInstance : Decidable (s ≤ m + 7)) with
    | isTrue hs_small =>
      have hdet := rule30_right_cone_determinism cfg x
        (T0 + (q + 2) * P + k) (T0 + (q + 1) * P + k) (m + 7) s hs_small
        (fun u _ => by
          have e1 : T0 + (q + 2) * P + k + u = (T0 + (q + 1) * P + k + u) + P := by
            have : (q + 2) * P = (q + 1) * P + P := Nat.succ_mul (q + 1) P
            omega
          rw [e1]; exact hcol0_per _ (by omega))
        (fun j hj1 hj2 => by
          rw [hcrys (q + 2) (by omega) j hj1 (by omega),
              hcrys (q + 1) (by omega) j hj1 (by omega)])
        1 (Nat.le_refl 1) (by omega)
      exact hdet
    | isFalse hs_big =>
      have e1 : T0 + (q + 2) * P + k + s = T0 + (q + 3) * P + (s - (m + 3)) := by
        have : (q + 3) * P = (q + 2) * P + P := Nat.succ_mul (q + 2) P
        omega
      have e2 : T0 + (q + 1) * P + k + s = T0 + (q + 2) * P + (s - (m + 3)) := by
        have : (q + 2) * P = (q + 1) * P + P := Nat.succ_mul (q + 1) P
        omega
      rw [e1, e2,
          hlock_x1 (q + 3) (s - (m + 3)) (by omega) (by omega) (by omega),
          hlock_x1 (q + 2) (s - (m + 3)) (by omega) (by omega) (by omega)]
  exact rule30_no_two_adjacent_periodic_columns hlb x (T0 + P + k) P hPpos
    (fun t ht => hcol0_per t (by omega)) hcol1_per

/-! ### Sharp Period-8 (`00000011`) Event-Horizon Elimination via 17-Level Lyapunov Rank (Landmark 4C) -/

def pat00000011 (ph : Fin 8) : Bool :=
  if ph.val < 6 then false else true

private def rankP8_0 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 3 else 11)) else (if b2 then (if b1 then 1 else 7) else (if b1 then 9 else 5))) else (if b3 then (if b2 then (if b1 then 0 else 3) else 3) else (if b2 then (if b1 then 2 else 5) else (if b1 then 0 else 5))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 3 else 2)) else (if b2 then (if b1 then 1 else 2) else (if b1 then 5 else 9))) else (if b3 then (if b2 then (if b1 then 0 else 2) else 2) else (if b2 then (if b1 then 3 else 6) else (if b1 then 0 else 11)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then 1 else (if b1 then 3 else 11)) else (if b2 then (if b1 then 1 else 7) else 9)) else (if b3 then (if b2 then (if b1 then 0 else 3) else 3) else (if b1 then 2 else 5)))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 3) else 3) else (if b2 then 2 else (if b1 then 5 else 10))) else (if b3 then (if b2 then (if b1 then 0 else 6) else 3) else (if b2 then (if b1 then 3 else 6) else (if b1 then 0 else 15))))))

private def inS2P8_0 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      false
    else
      (if b4 then false else (if b3 then false else (if b2 then (if b1 then false else true) else false))))
  else
    (if b5 then
      false
    else
      (if b4 then false else (if b2 then (if b1 then false else true) else false))))

private def rankP8_1 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 3 else 1) else (if b1 then 1 else 9)) else (if b2 then (if b1 then 1 else 10) else (if b1 then 0 else 4))) else (if b3 then (if b2 then (if b1 then 6 else 2) else (if b1 then 2 else 4)) else (if b2 then (if b1 then 0 else 1) else (if b1 then 0 else 10))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 4 else 1) else (if b1 then 1 else 8)) else (if b2 then (if b1 then 1 else 2) else (if b1 then 0 else 3))) else (if b3 then (if b2 then (if b1 then 6 else 1) else (if b1 then 2 else 3)) else (if b2 then (if b1 then 0 else 2) else (if b1 then 0 else 10)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 4 else 1) else (if b1 then 1 else 9)) else (if b2 then (if b1 then 0 else 10) else (if b1 then 1 else 4))) else (if b3 then (if b2 then (if b1 then 8 else 2) else (if b1 then 2 else 4)) else (if b2 then (if b1 then 2 else 1) else (if b1 then 0 else 10))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 8 else 2) else (if b1 then 2 else 4)) else (if b2 then (if b1 then 6 else 1) else (if b1 then 0 else 16))) else (if b3 then (if b2 then (if b1 then 1 else 10) else (if b1 then 2 else 4)) else (if b2 then (if b1 then 0 else 10) else (if b1 then 0 else 14))))))

private def inS2P8_1 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b4 then false else (if b3 then (if b2 then (if b1 then true else false) else false) else false))
  else
    (if b5 then
      false
    else
      (if b4 then (if b3 then false else (if b2 then (if b1 then true else false) else false)) else false)))

private def rankP8_2 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 2) else (if b1 then 1 else 15)) else (if b2 then (if b1 then 0 else 8) else (if b1 then 6 else 4))) else (if b3 then (if b2 then (if b1 then 1 else 3) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 0 else 1) else (if b1 then 7 else 9))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 2) else (if b1 then 1 else 2)) else (if b2 then (if b1 then 1 else 7) else (if b1 then 0 else 9))) else (if b3 then (if b2 then (if b1 then 9 else 7) else (if b1 then 0 else 2)) else (if b2 then (if b1 then 0 else 8) else (if b1 then 3 else 8)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 2) else (if b1 then 0 else 15)) else (if b2 then (if b1 then 0 else 8) else (if b1 then 6 else 9))) else (if b3 then (if b1 then 1 else 3) else (if b2 then 1 else (if b1 then 6 else 9))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 3) else (if b1 then 1 else 3)) else (if b2 then (if b1 then 9 else 7) else (if b1 then 0 else 11))) else (if b3 then (if b2 then (if b1 then 1 else 8) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 0 else 8) else (if b1 then 2 else 13))))))

private def inS2P8_2 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then false else (if b2 then false else (if b1 then true else false))) else false)
    else
      false)
  else
    (if b5 then
      (if b3 then false else (if b2 then false else (if b1 then true else false)))
    else
      false))

private def rankP8_3 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 0 else 10)) else (if b2 then (if b1 then 6 else 14) else (if b1 then 8 else 4))) else (if b3 then (if b2 then (if b1 then 7 else 2) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 2 else 1) else (if b1 then 0 else 7))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 0 else 8)) else (if b2 then (if b1 then 6 else 2) else (if b1 then 0 else 8))) else (if b3 then (if b2 then (if b1 then 7 else 1) else (if b1 then 0 else 2)) else (if b2 then (if b1 then 1 else 8) else (if b1 then 0 else 10)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 0 else 10)) else (if b2 then (if b1 then 6 else 14) else 8)) else (if b3 then (if b2 then (if b1 then 7 else 2) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 2 else 1) else (if b1 then 0 else 7))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 6 else 2) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 7 else 1) else (if b1 then 0 else 8))) else (if b3 then (if b2 then (if b1 then 7 else 14) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 1 else 14) else (if b1 then 0 else 12))))))

private def inS2P8_3 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then false else (if b2 then (if b1 then true else false) else false)) else false)
    else
      false)
  else
    (if b5 then
      (if b4 then (if b3 then false else (if b2 then (if b1 then true else false) else false)) else false)
    else
      (if b4 then (if b3 then (if b2 then (if b1 then true else false) else false) else false) else false)))

private def rankP8_4 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 0 else 7)) else (if b2 then (if b1 then 0 else 9) else (if b1 then 6 else 5))) else (if b3 then (if b2 then (if b1 then 7 else 2) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 0 else 7) else (if b1 then 6 else 9))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 0 else 7)) else (if b2 then (if b1 then 1 else 8) else (if b1 then 5 else 6))) else (if b3 then (if b2 then (if b1 then 13 else 7) else (if b1 then 0 else 2)) else (if b2 then (if b1 then 0 else 6) else (if b1 then 0 else 7)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 1) else (if b1 then 1 else 7)) else (if b2 then (if b1 then 0 else 9) else 6)) else (if b3 then (if b2 then (if b1 then 7 else 2) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 1 else 7) else (if b1 then 6 else 9))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 7 else 2) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 13 else 7) else (if b1 then 6 else 11))) else (if b3 then (if b2 then (if b1 then 1 else 9) else (if b1 then 0 else 3)) else (if b2 then (if b1 then 0 else 9) else (if b1 then 0 else 11))))))

private def inS2P8_4 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      (if b4 then false else (if b3 then false else (if b2 then false else (if b1 then true else false))))
    else
      false)
  else
    (if b5 then
      (if b4 then false else (if b3 then false else (if b2 then false else (if b1 then true else false))))
    else
      (if b4 then (if b3 then false else (if b2 then false else (if b1 then true else false))) else false)))

private def rankP8_5 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 6 else 1) else (if b1 then 0 else 10)) else (if b2 then 6 else (if b1 then 12 else 8))) else (if b3 then (if b2 then (if b1 then 5 else 2) else (if b1 then 0 else 4)) else (if b2 then (if b1 then 0 else 1) else 6)))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 4 else 1) else (if b1 then 0 else 5)) else (if b2 then (if b1 then 7 else 6) else (if b1 then 0 else 8))) else (if b3 then (if b2 then (if b1 then 8 else 6) else (if b1 then 0 else 8)) else (if b2 then (if b1 then 0 else 12) else (if b1 then 0 else 6)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 6 else 1) else (if b1 then 0 else 10)) else (if b2 then 6 else (if b1 then 12 else 8))) else (if b3 then (if b2 then (if b1 then 5 else 2) else (if b1 then 0 else 4)) else (if b2 then 1 else 6)))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 5 else 2) else (if b1 then 0 else 4)) else (if b2 then (if b1 then 8 else 6) else (if b1 then 0 else 13))) else (if b3 then (if b2 then (if b1 then 7 else 6) else (if b1 then 0 else 6)) else (if b2 then (if b1 then 0 else 6) else (if b1 then 0 else 10))))))

private def inS2P8_5 (b1 b2 _ b4 b5 _ : Bool) : Bool :=
  (if b5 then
      (if b4 then (if b2 then (if b1 then true else false) else false) else false)
    else
      false)

private def rankP8_6 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 7) else (if b1 then 0 else 12)) else (if b2 then (if b1 then 5 else 9) else (if b1 then 7 else 5))) else (if b3 then (if b2 then (if b1 then 11 else 3) else (if b1 then 0 else 7)) else (if b2 then (if b1 then 0 else 7) else (if b1 then 4 else 5))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 5) else (if b1 then 0 else 7)) else (if b2 then (if b1 then 5 else 4) else (if b1 then 6 else 4))) else (if b3 then (if b2 then (if b1 then 5 else 4) else (if b1 then 0 else 17)) else (if b2 then (if b1 then 0 else 7) else (if b1 then 3 else 9)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 0 else 7) else (if b1 then 0 else 12)) else (if b2 then (if b1 then 5 else 9) else (if b1 then 7 else 5))) else (if b3 then (if b2 then (if b1 then 11 else 3) else (if b1 then 0 else 7)) else (if b2 then (if b1 then 1 else 7) else (if b1 then 4 else 5))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 11 else 3) else (if b1 then 0 else 7)) else (if b2 then (if b1 then 5 else 4) else (if b1 then 6 else 5))) else (if b3 then (if b2 then (if b1 then 5 else 9) else (if b1 then 0 else 13)) else (if b2 then (if b1 then 0 else 9) else (if b1 then 6 else 8))))))

private def inS2P8_6 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b5 then
      false
    else
      (if b4 then (if b3 then false else (if b2 then false else (if b1 then true else false))) else false))
  else
    (if b5 then
      false
    else
      (if b3 then false else (if b2 then false else (if b1 then true else false)))))

private def rankP8_7 (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b6 then
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 16 else 6) else (if b1 then 4 else 0)) else (if b2 then (if b1 then 11 else 3) else 4)) else (if b3 then (if b2 then 6 else (if b1 then 4 else 0)) else (if b2 then (if b1 then 12 else 2) else (if b1 then 8 else 10))))
    else
      (if b4 then (if b3 then (if b2 then (if b1 then 12 else 6) else (if b1 then 3 else 0)) else (if b2 then (if b1 then 10 else 3) else (if b1 then 2 else 4))) else (if b3 then (if b2 then (if b1 then 6 else 8) else (if b1 then 12 else 0)) else (if b2 then 4 else (if b1 then 6 else 0)))))
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then 16 else 6) else (if b1 then 4 else 0)) else (if b2 then (if b1 then 11 else 3) else 4)) else (if b3 then (if b2 then 6 else (if b1 then 4 else 0)) else (if b2 then (if b1 then 12 else 2) else (if b1 then 8 else 10))))
    else
      (if b4 then (if b3 then (if b2 then 6 else (if b1 then 4 else 0)) else (if b2 then (if b1 then 10 else 8) else (if b1 then 2 else 4))) else (if b3 then (if b2 then (if b1 then 11 else 3) else (if b1 then 4 else 0)) else (if b2 then (if b1 then 4 else 6) else (if b1 then 7 else 0))))))

private def inS2P8_7 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (if b6 then
    (if b4 then (if b3 then (if b2 then (if b1 then false else true) else false) else false) else false)
  else
    (if b5 then
      (if b4 then (if b3 then (if b2 then (if b1 then false else true) else false) else false) else false)
    else
      (if b4 then false else (if b3 then false else (if b2 then (if b1 then false else true) else false)))))

private def rankP8 (ph : Fin 8) (b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  match ph.val with
  | 0 => rankP8_0 b1 b2 b3 b4 b5 b6
  | 1 => rankP8_1 b1 b2 b3 b4 b5 b6
  | 2 => rankP8_2 b1 b2 b3 b4 b5 b6
  | 3 => rankP8_3 b1 b2 b3 b4 b5 b6
  | 4 => rankP8_4 b1 b2 b3 b4 b5 b6
  | 5 => rankP8_5 b1 b2 b3 b4 b5 b6
  | 6 => rankP8_6 b1 b2 b3 b4 b5 b6
  | _ => rankP8_7 b1 b2 b3 b4 b5 b6

private def inS2P8 (ph : Fin 8) (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  match ph.val with
  | 0 => inS2P8_0 b1 b2 b3 b4 b5 b6
  | 1 => inS2P8_1 b1 b2 b3 b4 b5 b6
  | 2 => inS2P8_2 b1 b2 b3 b4 b5 b6
  | 3 => inS2P8_3 b1 b2 b3 b4 b5 b6
  | 4 => inS2P8_4 b1 b2 b3 b4 b5 b6
  | 5 => inS2P8_5 b1 b2 b3 b4 b5 b6
  | 6 => inS2P8_6 b1 b2 b3 b4 b5 b6
  | _ => inS2P8_7 b1 b2 b3 b4 b5 b6

private def x1S1P8 (ph : Fin 8) : Bool := if ph.val = 7 then false else true

private def x1S2P8 (ph : Fin 8) : Bool := if ph.val = 0 then false else if ph.val = 7 then false else true

private def checkP8Edge (ph : Fin 8) (b1 b2 b3 b4 b5 b6 xr : Bool) : Bool :=
  let c0 := pat00000011 ph
  let nph := nextPh8 ph
  let n1 := rule30Local c0 b1 b2
  let n2 := rule30Local b1 b2 b3
  let n3 := rule30Local b2 b3 b4
  let n4 := rule30Local b3 b4 b5
  let n5 := rule30Local b4 b5 b6
  let n6 := rule30Local b5 b6 xr
  let r := rankP8 ph b1 b2 b3 b4 b5 b6
  let nr := rankP8 nph n1 n2 n3 n4 n5 n6
  let s2 := inS2P8 ph b1 b2 b3 b4 b5 b6
  let ns2 := inS2P8 nph n1 n2 n3 n4 n5 n6
  (r ≤ 17) &&
  (if r == 0 then (nr == 0) && (b1 == x1S1P8 ph)
   else if s2 then (b1 == x1S2P8 ph) && (ns2 || (nr < 6))
   else (nr < r))

private def checkP8AllForPh (ph : Fin 8) : Bool :=
  let bs : List Bool := [false, true]
  bs.all fun b1 => bs.all fun b2 => bs.all fun b3 => bs.all fun b4 =>
    bs.all fun b5 => bs.all fun b6 => bs.all fun xr => checkP8Edge ph b1 b2 b3 b4 b5 b6 xr

private theorem checkP8AllForPh_sound (ph : Fin 8)
    (h : checkP8AllForPh ph = true) (b1 b2 b3 b4 b5 b6 xr : Bool) :
    checkP8Edge ph b1 b2 b3 b4 b5 b6 xr = true := by
  unfold checkP8AllForPh at h
  dsimp only at h
  have h1 := list_all_bool_spec _ h b1
  have h2 := list_all_bool_spec _ h1 b2
  have h3 := list_all_bool_spec _ h2 b3
  have h4 := list_all_bool_spec _ h3 b4
  have h5 := list_all_bool_spec _ h4 b5
  have h6 := list_all_bool_spec _ h5 b6
  exact list_all_bool_spec _ h6 xr

private theorem checkP8_0 : checkP8AllForPh ⟨0, by omega⟩ = true := by decide
private theorem checkP8_1 : checkP8AllForPh ⟨1, by omega⟩ = true := by decide
private theorem checkP8_2 : checkP8AllForPh ⟨2, by omega⟩ = true := by decide
private theorem checkP8_3 : checkP8AllForPh ⟨3, by omega⟩ = true := by decide
private theorem checkP8_4 : checkP8AllForPh ⟨4, by omega⟩ = true := by decide
private theorem checkP8_5 : checkP8AllForPh ⟨5, by omega⟩ = true := by decide
private theorem checkP8_6 : checkP8AllForPh ⟨6, by omega⟩ = true := by decide
private theorem checkP8_7 : checkP8AllForPh ⟨7, by omega⟩ = true := by decide

private theorem checkP8Edge_all (ph : Fin 8) (b1 b2 b3 b4 b5 b6 xr : Bool) :
    checkP8Edge ph b1 b2 b3 b4 b5 b6 xr = true := by
  cases hph : ph.val with
  | zero => have e : ph = ⟨0, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_0 _ _ _ _ _ _ _
  | succ p1 => cases p1 with
    | zero => have e : ph = ⟨1, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_1 _ _ _ _ _ _ _
    | succ p2 => cases p2 with
      | zero => have e : ph = ⟨2, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_2 _ _ _ _ _ _ _
      | succ p3 => cases p3 with
        | zero => have e : ph = ⟨3, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_3 _ _ _ _ _ _ _
        | succ p4 => cases p4 with
          | zero => have e : ph = ⟨4, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_4 _ _ _ _ _ _ _
          | succ p5 => cases p5 with
            | zero => have e : ph = ⟨5, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_5 _ _ _ _ _ _ _
            | succ p6 => cases p6 with
              | zero => have e : ph = ⟨6, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_6 _ _ _ _ _ _ _
              | succ p7 =>
                have h7 : p7 = 0 := by have := ph.isLt; omega
                subst h7
                have e : ph = ⟨7, by omega⟩ := Fin.ext hph; rw [e]; exact checkP8AllForPh_sound _ checkP8_7 _ _ _ _ _ _ _

private def checkS2Rank6ForPh (ph : Fin 8) : Bool :=
  let bs : List Bool := [false, true]
  bs.all fun b1 => bs.all fun b2 => bs.all fun b3 => bs.all fun b4 =>
    bs.all fun b5 => bs.all fun b6 =>
      !(decide (rankP8 ph b1 b2 b3 b4 b5 b6 < 6) && inS2P8 ph b1 b2 b3 b4 b5 b6)

private theorem checkS2Rank6_0 : checkS2Rank6ForPh ⟨0, by omega⟩ = true := by decide
private theorem checkS2Rank6_1 : checkS2Rank6ForPh ⟨1, by omega⟩ = true := by decide
private theorem checkS2Rank6_2 : checkS2Rank6ForPh ⟨2, by omega⟩ = true := by decide
private theorem checkS2Rank6_3 : checkS2Rank6ForPh ⟨3, by omega⟩ = true := by decide
private theorem checkS2Rank6_4 : checkS2Rank6ForPh ⟨4, by omega⟩ = true := by decide
private theorem checkS2Rank6_5 : checkS2Rank6ForPh ⟨5, by omega⟩ = true := by decide
private theorem checkS2Rank6_6 : checkS2Rank6ForPh ⟨6, by omega⟩ = true := by decide
private theorem checkS2Rank6_7 : checkS2Rank6ForPh ⟨7, by omega⟩ = true := by decide

private theorem checkS2Rank6_sound (ph : Fin 8) (h : checkS2Rank6ForPh ph = true)
    (b1 b2 b3 b4 b5 b6 : Bool) :
    (decide (rankP8 ph b1 b2 b3 b4 b5 b6 < 6) && inS2P8 ph b1 b2 b3 b4 b5 b6) = false := by
  unfold checkS2Rank6ForPh at h
  dsimp only at h
  have h1 := list_all_bool_spec _ h b1
  have h2 := list_all_bool_spec _ h1 b2
  have h3 := list_all_bool_spec _ h2 b3
  have h4 := list_all_bool_spec _ h3 b4
  have h5 := list_all_bool_spec _ h4 b5
  have h6 := list_all_bool_spec _ h5 b6
  cases hb : (decide (rankP8 ph b1 b2 b3 b4 b5 b6 < 6) && inS2P8 ph b1 b2 b3 b4 b5 b6) with
  | false => rfl
  | true => rw [hb] at h6; exact Bool.noConfusion h6

private theorem s2_not_rank_lt6 (ph : Fin 8) (b1 b2 b3 b4 b5 b6 : Bool) :
    (decide (rankP8 ph b1 b2 b3 b4 b5 b6 < 6) && inS2P8 ph b1 b2 b3 b4 b5 b6) = false := by
  cases hph : ph.val with
  | zero => have e : ph = ⟨0, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_0 _ _ _ _ _ _
  | succ p1 => cases p1 with
    | zero => have e : ph = ⟨1, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_1 _ _ _ _ _ _
    | succ p2 => cases p2 with
      | zero => have e : ph = ⟨2, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_2 _ _ _ _ _ _
      | succ p3 => cases p3 with
        | zero => have e : ph = ⟨3, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_3 _ _ _ _ _ _
        | succ p4 => cases p4 with
          | zero => have e : ph = ⟨4, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_4 _ _ _ _ _ _
          | succ p5 => cases p5 with
            | zero => have e : ph = ⟨5, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_5 _ _ _ _ _ _
            | succ p6 => cases p6 with
              | zero => have e : ph = ⟨6, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_6 _ _ _ _ _ _
              | succ p7 =>
                have h7 : p7 = 0 := by have := ph.isLt; omega
                subst h7
                have e : ph = ⟨7, by omega⟩ := Fin.ext hph; rw [e]; exact checkS2Rank6_sound _ checkS2Rank6_7 _ _ _ _ _ _

/-- **LANDMARK 4C (Sharp Period-8 `00000011` Unconditional Single-Column Aperiodicity)**. -/
theorem rule30_period8_00000011_aperiodic {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 : Nat)
    (hper : ∀ s : Nat, evalCA rule30Local cfg (T0 + s) x = pat00000011 (ph8OfNat s)) :
    False := by
  let R : Nat → Nat := fun s =>
    rankP8 (ph8OfNat s)
      (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2))
      (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4))
      (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6))
  let S2 : Nat → Bool := fun s =>
    inS2P8 (ph8OfNat s)
      (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2))
      (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4))
      (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6))
  have hstep : ∀ s : Nat,
      R s ≤ 17 ∧
      (R s = 0 → R (s + 1) = 0 ∧ evalCA rule30Local cfg (T0 + s) (x + 1) = x1S1P8 (ph8OfNat s)) ∧
      (R s ≠ 0 → S2 s = true →
        evalCA rule30Local cfg (T0 + s) (x + 1) = x1S2P8 (ph8OfNat s) ∧ (S2 (s + 1) = true ∨ R (s + 1) < 6)) ∧
      (R s ≠ 0 → S2 s = false → R (s + 1) < R s) := by
    intro s
    have hedge := checkP8Edge_all (ph8OfNat s)
      (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2))
      (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4))
      (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6))
      (evalCA rule30Local cfg (T0 + s) (x + 7))
    have hwin1 : evalCA rule30Local cfg (T0 + (s + 1)) (x + 1) =
        rule30Local (pat00000011 (ph8OfNat s)) (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 1 - 1 = x := by omega
      have e2 : x + 1 + 1 = x + 2 := by omega
      rw [e1, e2, hper s]
    have hwin2 : evalCA rule30Local cfg (T0 + (s + 1)) (x + 2) =
        rule30Local (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2)) (evalCA rule30Local cfg (T0 + s) (x + 3)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 2 - 1 = x + 1 := by omega
      have e2 : x + 2 + 1 = x + 3 := by omega
      rw [e1, e2]
    have hwin3 : evalCA rule30Local cfg (T0 + (s + 1)) (x + 3) =
        rule30Local (evalCA rule30Local cfg (T0 + s) (x + 2)) (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 3 - 1 = x + 2 := by omega
      have e2 : x + 3 + 1 = x + 4 := by omega
      rw [e1, e2]
    have hwin4 : evalCA rule30Local cfg (T0 + (s + 1)) (x + 4) =
        rule30Local (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4)) (evalCA rule30Local cfg (T0 + s) (x + 5)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 4 - 1 = x + 3 := by omega
      have e2 : x + 4 + 1 = x + 5 := by omega
      rw [e1, e2]
    have hwin5 : evalCA rule30Local cfg (T0 + (s + 1)) (x + 5) =
        rule30Local (evalCA rule30Local cfg (T0 + s) (x + 4)) (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 5 - 1 = x + 4 := by omega
      have e2 : x + 5 + 1 = x + 6 := by omega
      rw [e1, e2]
    have hwin6 : evalCA rule30Local cfg (T0 + (s + 1)) (x + 6) =
        rule30Local (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6)) (evalCA rule30Local cfg (T0 + s) (x + 7)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 6 - 1 = x + 5 := by omega
      have e2 : x + 6 + 1 = x + 7 := by omega
      rw [e1, e2]
    unfold checkP8Edge at hedge
    dsimp only at hedge
    rw [Bool.and_eq_true] at hedge
    rcases hedge with ⟨hle17, hbody⟩
    have hR17 : R s ≤ 17 := of_decide_eq_true hle17
    have hRnext : R (s + 1) = rankP8 (nextPh8 (ph8OfNat s))
        (rule30Local (pat00000011 (ph8OfNat s)) (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2)) (evalCA rule30Local cfg (T0 + s) (x + 3)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 2)) (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4)) (evalCA rule30Local cfg (T0 + s) (x + 5)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 4)) (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6)) (evalCA rule30Local cfg (T0 + s) (x + 7))) := by
      dsimp only [R, ph8OfNat]; rw [hwin1, hwin2, hwin3, hwin4, hwin5, hwin6]
    have hS2next : S2 (s + 1) = inS2P8 (nextPh8 (ph8OfNat s))
        (rule30Local (pat00000011 (ph8OfNat s)) (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2)) (evalCA rule30Local cfg (T0 + s) (x + 3)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 2)) (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4)) (evalCA rule30Local cfg (T0 + s) (x + 5)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 4)) (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6)))
        (rule30Local (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6)) (evalCA rule30Local cfg (T0 + s) (x + 7))) := by
      dsimp only [S2, ph8OfNat]; rw [hwin1, hwin2, hwin3, hwin4, hwin5, hwin6]
    rw [← hRnext, ← hS2next] at hbody
    change (if (R s == 0) = true then ((R (s + 1) == 0) && (evalCA rule30Local cfg (T0 + s) (x + 1) == x1S1P8 (ph8OfNat s)))
            else if S2 s = true then ((evalCA rule30Local cfg (T0 + s) (x + 1) == x1S2P8 (ph8OfNat s)) && (S2 (s + 1) || decide (R (s + 1) < 6)))
            else decide (R (s + 1) < R s)) = true at hbody
    refine ⟨hR17, ?_, ?_, ?_⟩
    · intro hR0
      have hbeq : (R s == 0) = true := beq_iff_eq.mpr hR0
      rw [if_pos hbeq, Bool.and_eq_true] at hbody
      exact ⟨beq_iff_eq.mp hbody.1, beq_iff_eq.mp hbody.2⟩
    · intro hRne hS2
      have hbeq : (R s == 0) = false := by cases hb : (R s == 0) with | false => rfl | true => exact False.elim (hRne (beq_iff_eq.mp hb))
      rw [if_neg (by rw [hbeq]; exact Bool.false_ne_true), if_pos hS2, Bool.and_eq_true, Bool.or_eq_true] at hbody
      exact ⟨beq_iff_eq.mp hbody.1, match hbody.2 with | Or.inl a => Or.inl a | Or.inr b => Or.inr (of_decide_eq_true b)⟩
    · intro hRne hS2
      have hbeq : (R s == 0) = false := by cases hb : (R s == 0) with | false => rfl | true => exact False.elim (hRne (beq_iff_eq.mp hb))
      rw [if_neg (by rw [hbeq]; exact Bool.false_ne_true), if_neg (by rw [hS2]; exact Bool.false_ne_true)] at hbody
      exact of_decide_eq_true hbody
  have hkill_R0 : ∀ s0 : Nat, R s0 = 0 → False := by
    intro s0 hR0
    have hall0 : ∀ k : Nat, R (s0 + k) = 0 := by
      intro k
      induction k with
      | zero => exact hR0
      | succ q ih => exact ((hstep (s0 + q)).2.1 ih).1
    apply rule30_no_two_adjacent_periodic_columns hlb x (T0 + s0) 8 (by omega)
    · intro t ht
      have e1 : t + 8 = T0 + (t - T0 + 8) := by omega
      have e2 : t = T0 + (t - T0) := by omega
      have hA := hper (t - T0 + 8); rw [← e1] at hA
      have hB := hper (t - T0); rw [← e2] at hB
      rw [hA, hB, ph8OfNat_add8]
    · intro t ht
      have e1 : t + 8 = T0 + (s0 + (t - (T0 + s0) + 8)) := by omega
      have e2 : t = T0 + (s0 + (t - (T0 + s0))) := by omega
      have hA := ((hstep (s0 + (t - (T0 + s0) + 8))).2.1 (hall0 _)).2; rw [← e1] at hA
      have hB := ((hstep (s0 + (t - (T0 + s0)))).2.1 (hall0 _)).2; rw [← e2] at hB
      rw [hA, hB]
      have e3 : s0 + (t - (T0 + s0) + 8) = (s0 + (t - (T0 + s0))) + 8 := by omega
      rw [e3, ph8OfNat_add8]
  have hdescend : ∀ (b s : Nat), R s ≤ b → ∃ s1 : Nat, S2 s1 = true := by
    intro b
    induction b with
    | zero => intro s hs; exact False.elim (hkill_R0 s (by omega))
    | succ q ih =>
      intro s hs
      cases hR0 : R s with
      | zero => exact False.elim (hkill_R0 s hR0)
      | succ r =>
        cases hS2 : S2 s with
        | true => exact ⟨s, hS2⟩
        | false =>
          have hlt := (hstep s).2.2.2 (by rw [hR0]; omega) hS2
          exact ih (s + 1) (by omega)
  have hS2_rank6 : ∀ s : Nat, R s < 6 → S2 s = false := by
    intro s hlt
    have hc := s2_not_rank_lt6 (ph8OfNat s)
      (evalCA rule30Local cfg (T0 + s) (x + 1)) (evalCA rule30Local cfg (T0 + s) (x + 2))
      (evalCA rule30Local cfg (T0 + s) (x + 3)) (evalCA rule30Local cfg (T0 + s) (x + 4))
      (evalCA rule30Local cfg (T0 + s) (x + 5)) (evalCA rule30Local cfg (T0 + s) (x + 6))
    change (decide (R s < 6) && S2 s) = false at hc
    rw [decide_eq_true hlt, Bool.true_and] at hc
    exact hc
  have hkill_lt6 : ∀ (b s : Nat), b < 6 → R s ≤ b → False := by
    intro b
    induction b with
    | zero => intro s _ hs; exact hkill_R0 s (by omega)
    | succ q ih =>
      intro s hq hs
      cases hR0 : R s with
      | zero => exact hkill_R0 s hR0
      | succ r =>
        have hlt := (hstep s).2.2.2 (by rw [hR0]; omega) (hS2_rank6 s (by omega))
        exact ih (s + 1) (by omega) (by omega)
  rcases hdescend 17 0 (hstep 0).1 with ⟨s1, hS2_1⟩
  let t1 : Nat := T0 + s1 + (L - x).toNat
  let d : Nat := (x - (L - ((t1 + 8 : Nat) : Int))).toNat
  have hxd : x - (d : Int) = L - ((t1 + 8 : Nat) : Int) := by
    have hnn : 0 ≤ x - (L - ((t1 + 8 : Nat) : Int)) := by
      have h1' : L - x ≤ ((L - x).toNat : Int) := Int.self_le_toNat (L - x)
      omega
    have hd : (d : Int) = x - (L - ((t1 + 8 : Nat) : Int)) := Int.toNat_of_nonneg hnn
    omega
  let win : Nat := (L - x).toNat + d + 8
  cases hf : findTrueUpto (fun j => !(S2 (s1 + j))) win with
  | none =>
    have hallS2 : ∀ j ≤ win, S2 (s1 + j) = true := by
      intro j hj
      have h := findTrueUpto_none _ win hf j hj
      cases hbj : S2 (s1 + j) with
      | true => rfl
      | false => rw [hbj] at h; exact Bool.noConfusion h
    apply rule30_adjacent_window_contradiction hlb x t1 8 d (by omega) hxd
    · intro j _
      have e1 : t1 + 8 + j = T0 + (s1 + ((L - x).toNat + j) + 8) := by omega
      have e2 : t1 + j = T0 + (s1 + ((L - x).toNat + j)) := by omega
      have hA := hper (s1 + ((L - x).toNat + j) + 8); rw [← e1] at hA
      have hB := hper (s1 + ((L - x).toNat + j)); rw [← e2] at hB
      rw [hA, hB, ph8OfNat_add8]
    · intro j hj
      have hA_S2 := hallS2 ((L - x).toNat + j + 8) (by omega)
      have hB_S2 := hallS2 ((L - x).toNat + j) (by omega)
      have hA_ne0 : R (s1 + ((L - x).toNat + j + 8)) ≠ 0 := fun h0 => hkill_R0 _ h0
      have hB_ne0 : R (s1 + ((L - x).toNat + j)) ≠ 0 := fun h0 => hkill_R0 _ h0
      have e1 : t1 + 8 + j = T0 + (s1 + ((L - x).toNat + j + 8)) := by omega
      have e2 : t1 + j = T0 + (s1 + ((L - x).toNat + j)) := by omega
      have hA := ((hstep _).2.2.1 hA_ne0 hA_S2).1; rw [← e1] at hA
      have hB := ((hstep _).2.2.1 hB_ne0 hB_S2).1; rw [← e2] at hB
      rw [hA, hB]
      have e3 : s1 + ((L - x).toNat + j + 8) = (s1 + ((L - x).toNat + j)) + 8 := by omega
      rw [e3, ph8OfNat_add8]
  | some k =>
    rcases findTrueUpto_some _ win k hf with ⟨_, hfk⟩
    have hS2_k : S2 (s1 + k) = false := by
      cases hbk : S2 (s1 + k) with
      | false => rfl
      | true => rw [hbk] at hfk; exact Bool.noConfusion hfk
    have hex_drop : ∀ n : Nat, S2 (s1 + n) = false →
        ∃ m : Nat, S2 (s1 + m) = true ∧ S2 (s1 + m + 1) = false := by
      intro n
      induction n with
      | zero => intro h0; simp only [Nat.add_zero] at h0; rw [hS2_1] at h0; exact Bool.noConfusion h0
      | succ q ih =>
        intro hq1
        cases hq : S2 (s1 + q) with
        | true => exact ⟨q, hq, hq1⟩
        | false => exact ih hq
    rcases hex_drop k hS2_k with ⟨m, hmT, hmF⟩
    have hne0 : R (s1 + m) ≠ 0 := fun h0 => hkill_R0 _ h0
    have hor := ((hstep (s1 + m)).2.2.1 hne0 hmT).2
    cases hor with
    | inl hT => rw [hmF] at hT; exact Bool.noConfusion hT
    | inr hlt6 => exact hkill_lt6 5 (s1 + m + 1) (by omega) (by omega)

/-! ## Part 5: Period-2 (`01`) & All No-`11` Patterns — Autonomous Zero-Wall Decoupling, Golden-Mean Laws & 6-Column Linear Collapse (Landmark 5) -/

def zeroWallStep (x : Int) (row : Int → Bool) : Int → Bool :=
  fun y =>
    if y < x then
      rule30Local (row (y - 1)) (row y) (if y + 1 < x then row (y + 1) else false)
    else false

def evalZeroWall (x : Int) (init : Int → Bool) : Nat → Int → Bool
  | 0 => fun y => if y < x then init y else false
  | t + 1 => zeroWallStep x (evalZeroWall x init t)

/-- **LANDMARK 5A (Exact Autonomous Zero-Wall Servois Decoupling for ALL No-`11` Columns)**. -/
theorem rule30_no11_autonomous_zero_wall_decoupling (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (hno11 : ∀ t : Nat, T0 ≤ t →
      ¬ (evalCA rule30Local cfg t x = true ∧ evalCA rule30Local cfg (t + 1) x = true)) :
    ∀ (s : Nat) (y : Int), y < x →
      evalCA rule30Local cfg (T0 + s) y =
      evalZeroWall x (evalCA rule30Local cfg T0) s y
  | 0, y, hy => by unfold evalZeroWall; rw [if_pos hy, Nat.add_zero]
  | s + 1, y, hy => by
    unfold evalZeroWall zeroWallStep
    rw [if_pos hy, ← Nat.add_assoc, evalCA_r30_step]
    rw [rule30_no11_autonomous_zero_wall_decoupling cfg x T0 hno11 s (y - 1) (by omega),
        rule30_no11_autonomous_zero_wall_decoupling cfg x T0 hno11 s y hy]
    cases (inferInstance : Decidable (y + 1 < x)) with
    | isTrue hy1 =>
      rw [if_pos hy1, rule30_no11_autonomous_zero_wall_decoupling cfg x T0 hno11 s (y + 1) hy1]
    | isFalse hy1 =>
      rw [if_neg hy1]
      have hyx : y + 1 = x := by omega
      have hyxm1 : y = x - 1 := by omega
      rw [hyx]
      cases hc : evalCA rule30Local cfg (T0 + s) x with
      | false => rfl
      | true =>
        have hc_next : evalCA rule30Local cfg (T0 + s + 1) x = false := by
          cases hn : evalCA rule30Local cfg (T0 + s + 1) x with
          | false => rfl
          | true => exact False.elim (hno11 (T0 + s) (by omega) ⟨hc, hn⟩)
        have hxm1 : evalCA rule30Local cfg (T0 + s) (x - 1) = true := by
          rw [rule30_left_screening cfg x (T0 + s) hc, hc_next]; rfl
        have hy_true : evalZeroWall x (evalCA rule30Local cfg T0) s y = true := by
          rw [← rule30_no11_autonomous_zero_wall_decoupling cfg x T0 hno11 s y hy, hyxm1]
          exact hxm1
        rw [hy_true]
        unfold rule30Local; rfl

private theorem p2_bool_z1 (b2 b3 b4 b5 : Bool) :
    let c1 := rule30Local false false b2
    let c2 := rule30Local false b2 b3
    let c3 := rule30Local b2 b3 b4
    let c4 := rule30Local b3 b4 b5
    rule30Local true c1 c2 = false →
    ¬ (rule30Local c1 c2 c3 = true ∧ rule30Local c2 c3 c4 = true) := by
  revert b2 b3 b4 b5; decide

private theorem p2_bool_z2 (b2 b3 b4 b5 : Bool) :
    let c1 := rule30Local false false b2
    let c2 := rule30Local false b2 b3
    let c3 := rule30Local b2 b3 b4
    let c4 := rule30Local b3 b4 b5
    ¬ (b2 = true ∧ b3 = true) →
    rule30Local true c1 c2 = false →
    rule30Local c2 c3 c4 = false := by
  revert b2 b3 b4 b5; decide

private theorem p2_bool_z3 (b2 b4 b5 : Bool) :
    let c1 := rule30Local false false b2
    let c2 := rule30Local false b2 false
    let c3 := rule30Local b2 false b4
    let c4 := rule30Local false b4 b5
    rule30Local true c1 c2 = false →
    rule30Local c1 c2 c3 = false ∧ rule30Local c2 c3 c4 = false := by
  revert b2 b4 b5; decide

private theorem p2_bool_no_v00 (b1 b2 b3 b4 : Bool) :
    let c1 := rule30Local false b1 b2
    let c2 := rule30Local b1 b2 b3
    let c3 := rule30Local b2 b3 b4
    let q1 := rule30Local true c1 c2
    let q2 := rule30Local c1 c2 c3
    c1 = false → rule30Local false q1 q2 = false → False := by
  revert b1 b2 b3 b4; decide

private theorem p2_bool_no_v111 (b2 b3 b4 : Bool) :
    let c1 := rule30Local false false b2
    let c2 := rule30Local false b2 b3
    let c3 := rule30Local b2 b3 b4
    let q1 := rule30Local true c1 c2
    let q2 := rule30Local c1 c2 c3
    c1 = true → q1 = false → rule30Local false q1 q2 = true → False := by
  revert b2 b3 b4; decide

/-- **LANDMARK 5B (Period-2 `010101...` Right-Neighbor Golden-Mean Law & Forbidden Runs)**. -/
theorem rule30_period2_golden_mean_and_runs (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true) :
    let u : Nat → Bool := fun m => evalCA rule30Local cfg (T0 + (m + m)) (x + 1)
    let v : Nat → Bool := fun m => evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 1)
    (∀ m : Nat, ¬ (u m = true ∧ u (m + 1) = true)) ∧
    (∀ m : Nat, ¬ (u m = false ∧ u (m + 1) = false ∧ u (m + 2) = false ∧
                   u (m + 3) = false ∧ u (m + 4) = false)) ∧
    (∀ m : Nat, ¬ (v m = false ∧ v (m + 1) = false)) ∧
    (∀ m : Nat, ¬ (v m = true ∧ v (m + 1) = true ∧ v (m + 2) = true)) := by
  dsimp only
  have h2step : ∀ m : Nat,
      let b1 := evalCA rule30Local cfg (T0 + (m + m)) (x + 1)
      let b2 := evalCA rule30Local cfg (T0 + (m + m)) (x + 2)
      let b3 := evalCA rule30Local cfg (T0 + (m + m)) (x + 3)
      let b4 := evalCA rule30Local cfg (T0 + (m + m)) (x + 4)
      let b5 := evalCA rule30Local cfg (T0 + (m + m)) (x + 5)
      let xr1 := evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 5)
      let c1 := rule30Local false b1 b2
      let c2 := rule30Local b1 b2 b3
      let c3 := rule30Local b2 b3 b4
      let c4 := rule30Local b3 b4 b5
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 1) = c1 ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 2) = c2 ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 3) = c3 ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 4) = c4 ∧
      evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = rule30Local true c1 c2 ∧
      evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 2) = rule30Local c1 c2 c3 ∧
      evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 3) = rule30Local c2 c3 c4 ∧
      evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 4) = rule30Local c3 c4 xr1 := by
    intro m
    have ha1 : evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 1) =
        rule30Local false (evalCA rule30Local cfg (T0 + (m + m)) (x + 1)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 2)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 1 - 1 = x := by omega
      have e2 : x + 1 + 1 = x + 2 := by omega
      rw [e1, e2, heven m]
    have ha2 : evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 2) =
        rule30Local (evalCA rule30Local cfg (T0 + (m + m)) (x + 1)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 2)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 3)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 2 - 1 = x + 1 := by omega
      have e2 : x + 2 + 1 = x + 3 := by omega
      rw [e1, e2]
    have ha3 : evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 3) =
        rule30Local (evalCA rule30Local cfg (T0 + (m + m)) (x + 2)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 3)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 4)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 3 - 1 = x + 2 := by omega
      have e2 : x + 3 + 1 = x + 4 := by omega
      rw [e1, e2]
    have ha4 : evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 4) =
        rule30Local (evalCA rule30Local cfg (T0 + (m + m)) (x + 3)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 4)) (evalCA rule30Local cfg (T0 + (m + m)) (x + 5)) := by
      rw [← Nat.add_assoc, evalCA_r30_step]
      have e1 : x + 4 - 1 = x + 3 := by omega
      have e2 : x + 4 + 1 = x + 5 := by omega
      rw [e1, e2]
    have et : T0 + ((m + 1) + (m + 1)) = T0 + (m + m + 1) + 1 := by omega
    refine ⟨ha1, ha2, ha3, ha4, ?_, ?_, ?_, ?_⟩
    · rw [et, evalCA_r30_step]
      have e1 : x + 1 - 1 = x := by omega
      have e2 : x + 1 + 1 = x + 2 := by omega
      rw [e1, e2, hodd m, ha1, ha2]
    · rw [et, evalCA_r30_step]
      have e1 : x + 2 - 1 = x + 1 := by omega
      have e2 : x + 2 + 1 = x + 3 := by omega
      rw [e1, e2, ha1, ha2, ha3]
    · rw [et, evalCA_r30_step]
      have e1 : x + 3 - 1 = x + 2 := by omega
      have e2 : x + 3 + 1 = x + 4 := by omega
      rw [e1, e2, ha2, ha3, ha4]
    · rw [et, evalCA_r30_step]
      have e1 : x + 4 - 1 = x + 3 := by omega
      have e2 : x + 4 + 1 = x + 5 := by omega
      rw [e1, e2, ha3, ha4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m ⟨hu0, hu1⟩
    have hv : evalCA rule30Local cfg (T0 + (m + m + 1)) (x + 1) = true :=
      rule30_right_ratchet_zero cfg x (T0 + (m + m)) (heven m) hu0
    have hu1' : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = false := by
      have et : T0 + ((m + 1) + (m + 1)) = T0 + (m + m + 1) + 1 := by omega
      rw [et]; exact rule30_right_ratchet_one cfg x (T0 + (m + m + 1)) (hodd m) hv
    rw [hu1'] at hu1; exact Bool.noConfusion hu1
  · intro m ⟨u0, u1, u2, u3, u4⟩
    have hZ1 : ¬ (evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 2) = true ∧
                  evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 3) = true) := by
      rcases h2step m with ⟨_, _, _, _, q1, q2, q3, _⟩
      rw [u0] at q1 q2 q3; rw [q1] at u1; rw [q2, q3]
      exact p2_bool_z1 _ _ _ _ u1
    have hZ2 : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 3) = false := by
      rcases h2step (m + 1) with ⟨_, _, _, _, q1, _, q3, _⟩
      rw [u1] at q1 q3; rw [q1] at u2; rw [q3]
      exact p2_bool_z2 _ _ _ _ hZ1 u2
    have hZ3 : evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 2) = false ∧
               evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 3) = false := by
      rcases h2step (m + 2) with ⟨_, _, _, _, q1, q2, q3, _⟩
      rw [u2, hZ2] at q1 q2 q3; rw [q1] at u3; rw [q2, q3]
      exact p2_bool_z3 _ _ _ u3
    rcases h2step (m + 3) with ⟨_, _, _, _, q1, _, _, _⟩
    rw [u3, hZ3.1, hZ3.2] at q1; rw [q1] at u4
    exact Bool.noConfusion u4
  · intro m ⟨v0, v1⟩
    rcases h2step m with ⟨c1, _, _, _, q1, q2, _, _⟩
    rcases h2step (m + 1) with ⟨d1, _, _, _, _, _, _, _⟩
    rw [v0] at c1; rw [q1, q2] at d1; rw [v1] at d1
    exact p2_bool_no_v00 _ _ _ _ c1.symm d1.symm
  · intro m ⟨v0, v1, v2⟩
    have u1 : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) = false := by
      have et : T0 + ((m + 1) + (m + 1)) = T0 + (m + m + 1) + 1 := by omega
      rw [et]; exact rule30_right_ratchet_one cfg x (T0 + (m + m + 1)) (hodd m) v0
    have u2 : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) = false := by
      have et : T0 + ((m + 2) + (m + 2)) = T0 + ((m + 1) + (m + 1) + 1) + 1 := by omega
      rw [et]; exact rule30_right_ratchet_one cfg x (T0 + ((m + 1) + (m + 1) + 1)) (hodd (m + 1)) v1
    rcases h2step (m + 1) with ⟨c1, _, _, _, q1, q2, _, _⟩
    rcases h2step (m + 2) with ⟨d1, _, _, _, _, _, _, _⟩
    rw [u1] at c1 q1 q2; rw [v1] at c1
    rw [q1, q2] at d1; rw [v2] at d1; rw [u2] at q1
    exact p2_bool_no_v111 _ _ _ c1.symm q1.symm d1.symm

/-- **LANDMARK 5C (Period-2 `01` Six-Column Exact `𝔽₂`-Linear Collapse & `C_{x-4}(T0 + 2m) = false`)**. -/
theorem rule30_period2_six_column_linear_collapse (cfg : Int → Bool) (x : Int) (T0 : Nat)
    (heven : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m)) x = false)
    (hodd : ∀ m : Nat, evalCA rule30Local cfg (T0 + (m + m + 1)) x = true) :
    let u : Nat → Bool := fun m => evalCA rule30Local cfg (T0 + (m + m)) (x + 1)
    ∀ m : Nat,
      evalCA rule30Local cfg (T0 + (m + m)) (x - 1) = !(u m) ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 1) = true ∧
      evalCA rule30Local cfg (T0 + (m + m)) (x - 2) = u m ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 2) = u (m + 1) ∧
      evalCA rule30Local cfg (T0 + (m + m)) (x - 3) = !(u (m + 1)) ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 3) = !(u (m + 1)) ∧
      evalCA rule30Local cfg (T0 + (m + m)) (x - 4) = false ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 4) = u (m + 2) ∧
      evalCA rule30Local cfg (T0 + (m + m)) (x - 5) = !(xor (u (m + 1)) (u (m + 2))) ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 5) = !(u (m + 1)) ∧
      evalCA rule30Local cfg (T0 + (m + m)) (x - 6) = u (m + 2) ∧
      evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 6) = xor (u (m + 1)) (xor (u (m + 2)) (u (m + 3))) := by
  have hgm := (rule30_period2_golden_mean_and_runs cfg x T0 heven hodd).1
  dsimp only
  have hinv : ∀ (y : Int) (t : Nat),
      evalCA rule30Local cfg t (y - 1) =
      xor (evalCA rule30Local cfg (t + 1) y)
          (evalCA rule30Local cfg t y || evalCA rule30Local cfg t (y + 1)) := by
    intro y t
    exact (rule30Local_left_inv (evalCA rule30Local cfg t (y - 1))
                                (evalCA rule30Local cfg t y)
                                (evalCA rule30Local cfg t (y + 1))).symm
  have hc1e : ∀ m, evalCA rule30Local cfg (T0 + (m + m)) (x - 1) =
      !(evalCA rule30Local cfg (T0 + (m + m)) (x + 1)) := by
    intro m; rw [hinv x (T0 + (m + m))]
    have e : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
    rw [e, hodd m, heven m]
    cases evalCA rule30Local cfg (T0 + (m + m)) (x + 1) <;> rfl
  have hc1o : ∀ m, evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 1) = true := by
    intro m; rw [rule30_left_screening cfg x (T0 + (m + m + 1)) (hodd m)]
    have e : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
    rw [e, heven (m + 1)]; rfl
  have hc2e : ∀ m, evalCA rule30Local cfg (T0 + (m + m)) (x - 2) =
      evalCA rule30Local cfg (T0 + (m + m)) (x + 1) := by
    intro m
    have ex : x - 2 = (x - 1) - 1 := by omega
    have ex0 : (x - 1) + 1 = x := by omega
    rw [ex, hinv (x - 1) (T0 + (m + m)), ex0]
    have e : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
    rw [e, hc1o m, hc1e m, heven m]
    cases evalCA rule30Local cfg (T0 + (m + m)) (x + 1) <;> rfl
  have hc2o : ∀ m, evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 2) =
      evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) := by
    intro m
    have ex : x - 2 = (x - 1) - 1 := by omega
    have ex0 : (x - 1) + 1 = x := by omega
    rw [ex, hinv (x - 1) (T0 + (m + m + 1)), ex0]
    have e : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
    rw [e, hc1e (m + 1), hc1o m, hodd m]
    cases evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;> rfl
  have hc3e : ∀ m, evalCA rule30Local cfg (T0 + (m + m)) (x - 3) =
      !(evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1)) := by
    intro m
    have ex : x - 3 = (x - 2) - 1 := by omega
    have ex1 : (x - 2) + 1 = x - 1 := by omega
    rw [ex, hinv (x - 2) (T0 + (m + m)), ex1]
    have e : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
    rw [e, hc2o m, hc2e m, hc1e m]
    cases evalCA rule30Local cfg (T0 + (m + m)) (x + 1) <;>
      cases evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;> rfl
  have hc3o : ∀ m, evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 3) =
      !(evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1)) := by
    intro m
    have ex : x - 3 = (x - 2) - 1 := by omega
    have ex1 : (x - 2) + 1 = x - 1 := by omega
    rw [ex, hinv (x - 2) (T0 + (m + m + 1)), ex1]
    have e : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
    rw [e, hc2e (m + 1), hc2o m, hc1o m]
    cases evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;> rfl
  have hc4e : ∀ m, evalCA rule30Local cfg (T0 + (m + m)) (x - 4) = false := by
    intro m
    have ex : x - 4 = (x - 3) - 1 := by omega
    have ex2 : (x - 3) + 1 = x - 2 := by omega
    rw [ex, hinv (x - 3) (T0 + (m + m)), ex2]
    have e : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
    rw [e, hc3o m, hc3e m, hc2e m]
    cases ha : evalCA rule30Local cfg (T0 + (m + m)) (x + 1) <;>
      cases hb : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;>
      first | rfl | exact False.elim (hgm m ⟨ha, hb⟩)
  have hc4o : ∀ m, evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 4) =
      evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) := by
    intro m
    have ex : x - 4 = (x - 3) - 1 := by omega
    have ex2 : (x - 3) + 1 = x - 2 := by omega
    rw [ex, hinv (x - 3) (T0 + (m + m + 1)), ex2]
    have e : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
    rw [e, hc3e (m + 1), hc3o m, hc2o m]
    cases evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;>
      cases evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) <;> rfl
  have hc5e : ∀ m, evalCA rule30Local cfg (T0 + (m + m)) (x - 5) =
      !(xor (evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1))
            (evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1))) := by
    intro m
    have ex : x - 5 = (x - 4) - 1 := by omega
    have ex3 : (x - 4) + 1 = x - 3 := by omega
    rw [ex, hinv (x - 4) (T0 + (m + m)), ex3]
    have e : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
    rw [e, hc4o m, hc4e m, hc3e m]
    cases evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;>
      cases evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) <;> rfl
  have hc5o : ∀ m, evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 5) =
      !(evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1)) := by
    intro m
    have ex : x - 5 = (x - 4) - 1 := by omega
    have ex3 : (x - 4) + 1 = x - 3 := by omega
    rw [ex, hinv (x - 4) (T0 + (m + m + 1)), ex3]
    have e : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
    rw [e, hc4e (m + 1), hc4o m, hc3o m]
    cases ha : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;>
      cases hb : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) <;>
      first | rfl | exact False.elim (hgm (m + 1) ⟨ha, hb⟩)
  have hc6e : ∀ m, evalCA rule30Local cfg (T0 + (m + m)) (x - 6) =
      evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) := by
    intro m
    have ex : x - 6 = (x - 5) - 1 := by omega
    have ex4 : (x - 5) + 1 = x - 4 := by omega
    rw [ex, hinv (x - 5) (T0 + (m + m)), ex4]
    have e : T0 + (m + m) + 1 = T0 + (m + m + 1) := by omega
    rw [e, hc5o m, hc5e m, hc4e m]
    cases evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;>
      cases evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) <;> rfl
  have hc6o : ∀ m, evalCA rule30Local cfg (T0 + (m + m + 1)) (x - 6) =
      xor (evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1))
          (xor (evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1))
               (evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 1))) := by
    intro m
    have ex : x - 6 = (x - 5) - 1 := by omega
    have ex4 : (x - 5) + 1 = x - 4 := by omega
    rw [ex, hinv (x - 5) (T0 + (m + m + 1)), ex4]
    have e : T0 + (m + m + 1) + 1 = T0 + ((m + 1) + (m + 1)) := by omega
    rw [e, hc5e (m + 1), hc5o m, hc4o m]
    cases ha : evalCA rule30Local cfg (T0 + ((m + 1) + (m + 1))) (x + 1) <;>
      cases hb : evalCA rule30Local cfg (T0 + ((m + 2) + (m + 2))) (x + 1) <;>
      cases hc : evalCA rule30Local cfg (T0 + ((m + 3) + (m + 3))) (x + 1) <;>
      first | rfl | exact False.elim (hgm (m + 1) ⟨ha, hb⟩)
  intro m
  exact ⟨hc1e m, hc1o m, hc2e m, hc2o m, hc3e m, hc3o m, hc4e m, hc4o m, hc5e m, hc5o m, hc6e m, hc6o m⟩

/-! ## Part 6: Universal Infinite-Family `(k+1)/(k+2)` Phase-Locking for ALL `0^k 11` (`k ≥ 1`) (Landmark 6) -/

def pat0k11 (k : Nat) (j : Fin (k + 2)) : Bool :=
  if j.val < k then false else true

/-- **LANDMARK 6 (Universal Infinite-Family `(k+1)/(k+2)` Phase-Locking for ALL `0^k 11`, `k ≥ 1`)**. -/
theorem rule30_0k11_universal_phase_locking {cfg : Int → Bool} {L : Int}
    (hlb : IsNonzeroLeftBounded cfg L) (x : Int) (T0 k : Nat) (hk : 1 ≤ k)
    (hper : ∀ (q : Nat) (j : Fin (k + 2)),
      evalCA rule30Local cfg (T0 + q * (k + 2) + j.val) x = pat0k11 k j) :
    ∃ q0 : Nat, ∀ q : Nat, q0 ≤ q →
      (∀ j : Nat, 1 ≤ j → j ≤ k → evalCA rule30Local cfg (T0 + q * (k + 2) + j) (x + 1) = true) ∧
      evalCA rule30Local cfg (T0 + q * (k + 2) + (k + 1)) (x + 1) = false := by
  let P : Nat := k + 2
  have hzero : ∀ (q j : Nat), j < k → evalCA rule30Local cfg (T0 + q * P + j) x = false := by
    intro q j hj
    have h := hper q ⟨j, by omega⟩
    unfold pat0k11 at h; dsimp only at h; rw [if_pos hj] at h; exact h
  have hone1 : ∀ q : Nat, evalCA rule30Local cfg (T0 + q * P + k) x = true := by
    intro q
    have h := hper q ⟨k, by omega⟩
    unfold pat0k11 at h; dsimp only at h; rw [if_neg (Nat.lt_irrefl k)] at h; exact h
  have hone2 : ∀ q : Nat, evalCA rule30Local cfg (T0 + q * P + (k + 1)) x = true := by
    intro q
    have h := hper q ⟨k + 1, by omega⟩
    unfold pat0k11 at h; dsimp only at h; rw [if_neg (by omega)] at h; exact h
  have hlock_step : ∀ q : Nat,
      evalCA rule30Local cfg (T0 + q * P + (k + 1)) (x + 1) = false →
      (∀ j : Nat, 1 ≤ j → j ≤ k → evalCA rule30Local cfg (T0 + (q + 1) * P + j) (x + 1) = true) ∧
      evalCA rule30Local cfg (T0 + (q + 1) * P + (k + 1)) (x + 1) = false := by
    intro q hlastF
    have hq1 : T0 + (q + 1) * P = T0 + q * P + (k + 1) + 1 := by
      have : (q + 1) * P = q * P + P := Nat.succ_mul q P; omega
    have hph1 : evalCA rule30Local cfg (T0 + (q + 1) * P + 1) (x + 1) = true := by
      cases hph0 : evalCA rule30Local cfg (T0 + (q + 1) * P) (x + 1) with
      | true =>
        have hz0 := hzero (q + 1) 0 (by omega)
        simp only [Nat.add_zero] at hz0
        exact rule30_right_ratchet_zero cfg x (T0 + (q + 1) * P) hz0 hph0
      | false =>
        have hx1_next : rule30Local true false (evalCA rule30Local cfg (T0 + q * P + (k + 1)) (x + 2)) = false := by
          have := hph0; rw [hq1, evalCA_r30_step] at this
          have e1 : x + 1 - 1 = x := by omega
          have e2 : x + 1 + 1 = x + 2 := by omega
          rw [e1, e2, hone2 q, hlastF] at this; exact this
        have hx2_prev : evalCA rule30Local cfg (T0 + q * P + (k + 1)) (x + 2) = true := by
          cases h2 : evalCA rule30Local cfg (T0 + q * P + (k + 1)) (x + 2) <;> rw [h2] at hx1_next <;>
            first | rfl | exact Bool.noConfusion hx1_next
        have hx2_0 : evalCA rule30Local cfg (T0 + (q + 1) * P) (x + 2) = true := by
          rw [hq1, evalCA_r30_step]
          have e1 : x + 2 - 1 = x + 1 := by omega
          rw [e1, hlastF, hx2_prev]
          cases evalCA rule30Local cfg (T0 + q * P + (k + 1)) (x + 2 + 1) <;> rfl
        rw [evalCA_r30_step]
        have e1 : x + 1 - 1 = x := by omega
        have e2 : x + 1 + 1 = x + 2 := by omega
        have hz0 := hzero (q + 1) 0 (by omega)
        simp only [Nat.add_zero] at hz0
        rw [e1, e2, hz0, hph0, hx2_0]; rfl
    have hall1 : ∀ j : Nat, 1 ≤ j → j ≤ k →
        evalCA rule30Local cfg (T0 + (q + 1) * P + j) (x + 1) = true := by
      intro j hj1 hjk
      have e : T0 + (q + 1) * P + j = (T0 + (q + 1) * P + 1) + (j - 1) := by omega
      rw [e]
      exact rule30_right_ratchet_zero_iter cfg x (T0 + (q + 1) * P + 1) (j - 1) hph1
        (fun i hi => by
          have e2 : T0 + (q + 1) * P + 1 + i = T0 + (q + 1) * P + (1 + i) := by omega
          rw [e2]; exact hzero (q + 1) (1 + i) (by omega))
    have hlast_next : evalCA rule30Local cfg (T0 + (q + 1) * P + (k + 1)) (x + 1) = false := by
      rw [← Nat.add_assoc]
      exact rule30_right_ratchet_one cfg x (T0 + (q + 1) * P + k) (hone1 (q + 1)) (hall1 k hk (Nat.le_refl k))
    exact ⟨hall1, hlast_next⟩
  have hlock_forever : ∀ q0 : Nat,
      evalCA rule30Local cfg (T0 + q0 * P + (k + 1)) (x + 1) = false →
      ∀ q : Nat, q0 + 1 ≤ q →
        (∀ j : Nat, 1 ≤ j → j ≤ k → evalCA rule30Local cfg (T0 + q * P + j) (x + 1) = true) ∧
        evalCA rule30Local cfg (T0 + q * P + (k + 1)) (x + 1) = false := by
    intro q0 hF q hq
    have hq_eq : q = q0 + 1 + (q - (q0 + 1)) := by omega
    rw [hq_eq]
    induction (q - (q0 + 1)) with
    | zero => exact hlock_step q0 hF
    | succ r ih =>
      have e : q0 + 1 + (r + 1) = (q0 + 1 + r) + 1 := by omega
      rw [e]; exact hlock_step (q0 + 1 + r) ih.2
  let qA : Nat := (L - x).toNat + 1
  let t1 : Nat := T0 + qA * P
  let d : Nat := (x - (L - ((t1 + P : Nat) : Int))).toNat
  have hxd : x - (d : Int) = L - ((t1 + P : Nat) : Int) := by
    have hnn : 0 ≤ x - (L - ((t1 + P : Nat) : Int)) := by
      have h1' : L - x ≤ ((L - x).toNat : Int) := Int.self_le_toNat (L - x)
      have hqP : qA ≤ qA * P := Nat.le_mul_of_pos_right qA (by omega)
      omega
    have hd : (d : Int) = x - (L - ((t1 + P : Nat) : Int)) := Int.toNat_of_nonneg hnn
    omega
  let nwin : Nat := d + 2
  cases hf : findTrueUpto (fun r => !(evalCA rule30Local cfg (T0 + (qA + r) * P + (k + 1)) (x + 1))) nwin with
  | some r =>
    rcases findTrueUpto_some _ nwin r hf with ⟨_, hfr⟩
    have hF : evalCA rule30Local cfg (T0 + (qA + r) * P + (k + 1)) (x + 1) = false := by
      cases hb : evalCA rule30Local cfg (T0 + (qA + r) * P + (k + 1)) (x + 1) with
      | false => rfl
      | true => rw [hb] at hfr; exact Bool.noConfusion hfr
    exact ⟨qA + r + 1, hlock_forever (qA + r) hF⟩
  | none =>
    have hallT : ∀ r ≤ nwin, evalCA rule30Local cfg (T0 + (qA + r) * P + (k + 1)) (x + 1) = true := by
      intro r hr
      have h := findTrueUpto_none _ nwin hf r hr
      cases hb : evalCA rule30Local cfg (T0 + (qA + r) * P + (k + 1)) (x + 1) with
      | true => rfl
      | false => rw [hb] at h; exact Bool.noConfusion h
    have hall_ph : ∀ (r : Nat) (j : Fin P), r ≤ nwin →
        evalCA rule30Local cfg (T0 + (qA + r) * P + j.val) (x + 1) = decide (j.val = k + 1) := by
      intro r j hr
      cases (inferInstance : Decidable (j.val = k + 1)) with
      | isTrue hlast => rw [hlast, decide_eq_true rfl]; exact hallT r hr
      | isFalse hnotlast =>
        rw [decide_eq_false hnotlast]
        cases hb : evalCA rule30Local cfg (T0 + (qA + r) * P + j.val) (x + 1) with
        | false => rfl
        | true =>
          have hxk : evalCA rule30Local cfg (T0 + (qA + r) * P + k) (x + 1) = true := by
            have e : T0 + (qA + r) * P + k = (T0 + (qA + r) * P + j.val) + (k - j.val) := by have := j.isLt; omega
            rw [e]
            exact rule30_right_ratchet_zero_iter cfg x _ (k - j.val) hb
              (fun i hi => by
                have e2 : T0 + (qA + r) * P + j.val + i = T0 + (qA + r) * P + (j.val + i) := by omega
                rw [e2]; exact hzero (qA + r) (j.val + i) (by have := j.isLt; omega))
          have hF := rule30_right_ratchet_one cfg x (T0 + (qA + r) * P + k) (hone1 (qA + r)) hxk
          rw [Nat.add_assoc, hallT r hr] at hF; exact Bool.noConfusion hF
    have hdecomp : ∀ s : Nat, ∃ r : Nat, ∃ j : Fin P, r ≤ s ∧ s = r * P + j.val := by
      intro s
      induction s with
      | zero => exact ⟨0, ⟨0, by omega⟩, Nat.le_refl 0, by dsimp only; omega⟩
      | succ a iha =>
        rcases iha with ⟨r, j, hra, ha⟩
        cases (inferInstance : Decidable (j.val + 1 < P)) with
        | isTrue hlt => exact ⟨r, ⟨j.val + 1, hlt⟩, by omega, by dsimp only; omega⟩
        | isFalse hge =>
          have : j.val + 1 = P := by have := j.isLt; omega
          exact ⟨r + 1, ⟨0, by omega⟩, by omega, by dsimp only; rw [Nat.succ_mul]; omega⟩
    apply False.elim
    apply rule30_adjacent_window_contradiction hlb x t1 P d (by omega) hxd
    · intro s _
      rcases hdecomp s with ⟨r, j, _, hs⟩
      have e1 : t1 + P + s = T0 + (qA + r + 1) * P + j.val := by
        have m1 : (qA + r + 1) * P = qA * P + r * P + P := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have e2 : t1 + s = T0 + (qA + r) * P + j.val := by
        have m2 : (qA + r) * P = qA * P + r * P := Nat.add_mul qA r P
        omega
      rw [e1, e2, hper, hper]
    · intro s hsd
      rcases hdecomp s with ⟨r, j, hrs, hs⟩
      have e1 : t1 + P + s = T0 + (qA + (r + 1)) * P + j.val := by
        have m1 : (qA + (r + 1)) * P = qA * P + (r * P + P) := by
          rw [Nat.add_mul qA (r + 1) P, Nat.succ_mul r P]
        omega
      have e2 : t1 + s = T0 + (qA + r) * P + j.val := by
        have m2 : (qA + r) * P = qA * P + r * P := Nat.add_mul qA r P
        omega
      rw [e1, e2, hall_ph (r + 1) j (by omega), hall_ph r j (by omega)]

/-! ## Part 7: Universal Non-Abelian Multiplicative Conservation Law No-Go Theorem (Landmark 7) -/

def prodW2 {G : Type} (mul : G → G → G) (one : G) (M : Bool → Bool → G) : List Bool → G
  | [] => one
  | [_] => one
  | a :: b :: rest => mul (M a b) (prodW2 mul one M (b :: rest))

def stepListR30 : List Bool → List Bool
  | a :: b :: c :: rest => rule30Local a b c :: stepListR30 (b :: c :: rest)
  | _ => []

/-- **LANDMARK 7 (Universal Non-Abelian Width-2 Multiplicative Conservation Law No-Go Theorem)**.
    Holds for EVERY cancellative unital magma (hence every finite or infinite, abelian or
    non-abelian group, monoid, loop, or quasigroup — not even associativity is required!). -/
theorem rule30_no_nonabelian_w2_conservation_law {G : Type}
    (mul : G → G → G) (one : G)
    (hone_mul : ∀ a : G, mul one a = a)
    (hmul_one : ∀ a : G, mul a one = a)
    (hcancel_left : ∀ a b c : G, mul a b = mul a c → b = c)
    (hcancel_right : ∀ a b c : G, mul a c = mul b c → a = b)
    (M : Bool → Bool → G) (hM00 : M false false = one)
    (hcons : ∀ s : List Bool,
      prodW2 mul one M ([false, false] ++ s ++ [false, false]) =
      prodW2 mul one M ([false] ++ stepListR30 ([false, false] ++ s ++ [false, false]) ++ [false])) :
    M true true = one ∧ mul (M false true) (M true false) = one := by
  have h2 := hcons [true, true]
  simp only [List.cons_append, List.nil_append, stepListR30, rule30Local, prodW2,
             hM00, hone_mul, hmul_one, Bool.false_or, Bool.true_or, Bool.or_true, Bool.or_false,
             Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at h2
  have h2a := hcancel_left (M false true) _ _ h2
  have h2b := hcancel_left (M true true) _ _ h2a
  have h2c : mul (M true false) one = mul (M true false) (mul (M false true) (M true false)) := by
    rw [hmul_one]; exact h2b
  have h0110 : mul (M false true) (M true false) = one := (hcancel_left (M true false) _ _ h2c).symm
  have h3 := hcons [true, true, true]
  simp only [List.cons_append, List.nil_append, stepListR30, rule30Local, prodW2,
             hM00, hone_mul, hmul_one, Bool.false_or, Bool.true_or, Bool.or_true, Bool.or_false,
             Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at h3
  have h3a := hcancel_left (M false true) _ _ h3
  have h3b := hcancel_left (M true true) _ _ h3a
  rw [h0110, hmul_one] at h3b
  have h3c : mul (M true true) (M true false) = mul one (M true false) := by
    rw [hone_mul]; exact h3b
  have h11 : M true true = one := hcancel_right _ _ (M true false) h3c
  exact ⟨h11, h0110⟩

/-! ## Part 8: Direct Wolfram Single-`1` Rule 30 Corollaries -/

theorem singleOne_rule30_no_two_adjacent_periodic_columns (x : Int) (T0 P1 P2 : Nat)
    (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    (h0 : ∀ t : Nat, T0 ≤ t → r30 (t + P1) x = r30 t x)
    (h1 : ∀ t : Nat, T0 ≤ t → r30 (t + P2) (x + 1) = r30 t (x + 1)) :
    False :=
  rule30_no_two_adjacent_periodic_columns_diff_periods singleOneCfg_isNonzeroLeftBounded
    x T0 P1 P2 hP1 hP2 h0 h1

theorem singleOne_rule30_no_eventually_constant_column (x : Int) (T0 : Nat) (b : Bool)
    (hconst : ∀ t : Nat, T0 ≤ t → r30 t x = b) :
    False :=
  rule30_no_eventually_constant_column singleOneCfg_isNonzeroLeftBounded x T0 b hconst

/-- Direct Wolfram Single-`1` Rule 30 Exponential Single-Column Aperiodicity Theorem:
    for ANY column `x` (including the center column `x = 0`), ANY preperiod `T0 : Nat`,
    ANY `m : Nat`, ANY arbitrary binary word `u : Fin m → Bool` (`2^m` arbitrary words!),
    and ANY `k ≥ 4 + 9 * r` with `m + 7 ≤ 2 * r`, column `x` of `r30` can NEVER eventually
    repeat `0^k u 011`. -/
theorem singleOne_rule30_exponential_family_aperiodic
    (x : Int) (T0 k m r : Nat) (u : Fin m → Bool)
    (hr : m + 7 ≤ r + r) (hk : 4 + 9 * r ≤ k)
    (hper : ∀ (q : Nat) (j : Fin (k + m + 3)),
      r30 (T0 + q * (k + m + 3) + j.val) x = patZeroKU011 k m u j) :
    False :=
  rule30_exponential_family_aperiodic_universal singleOneCfg_isNonzeroLeftBounded
    x T0 k m r u hr hk hper

/-- Direct Wolfram Single-`1` Rule 30 Sharp Period-8 (`00000011`) Event-Horizon Theorem:
    NO column `x` of `r30` (including the center column `x = 0`) can EVER eventually repeat
    `(00000011)^ω` for ANY preperiod `T0 : Nat`. -/
theorem singleOne_rule30_period8_00000011_aperiodic (x : Int) (T0 : Nat)
    (hper : ∀ s : Nat, r30 (T0 + s) x = pat00000011 (ph8OfNat s)) :
    False :=
  rule30_period8_00000011_aperiodic singleOneCfg_isNonzeroLeftBounded x T0 hper

end Rule30Aperiodicity
end TetrahedralSkewBraces
