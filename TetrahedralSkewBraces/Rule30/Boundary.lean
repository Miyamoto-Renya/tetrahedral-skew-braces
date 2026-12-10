import TetrahedralSkewBraces.SpinorNOF.HigherNOF

/-!
# Rule 30 Reducibility vs. All-$k$ NOF / Gowers-$U^k$ Irreducibility Boundary

This module establishes a sharp, kernel-verified mathematical separation between the
**genuinely reducible ($O(1)$-shortcut) sectors** and the **unconditionally $k$-party
NOF / Gowers-$U^k$ irreducible sectors** of Wolfram's Elementary Cellular Automaton **Rule 30**
($x_i^{t+1} = x_{i-1}^t \oplus (x_i^t \lor x_{i+1}^t)$), contrasting it with linear **Rule 90**
($x_i^{t+1} = x_{i-1}^t \oplus x_{i+1}^t$).

## Seven Kernel-Verified Landmarks

### Part A: Exact $O(1)$ Shortcuts, Universal Diagonal Periodicity & Spacetime Duality
1. **Landmark 1 (`rule30_rightDiag_period_pow2`, `rule30_rightDiag_closed_forms`)**:
   For **EVERY** diagonal depth $d \in \mathbb{N}$ and **EVERY** time $t \in \mathbb{N}$
   (with **ZERO preperiod!**), the $d$-th right light-cone diagonal of single-`1` Rule 30
   is strictly periodic with exact power-of-2 period dividing $2^d$ (and $2^{d-1}$ for $d \ge 2$):
   $$\mathrm{r30}\bigl(t + 2^d,\; t + 2^d - d\bigr) = \mathrm{r30}(t,\; t - d).$$
   Explicit $O(1)$ closed forms are proved for $d = 0, 1, 2, 3$:
   $R_0(t) = \mathrm{true}$, $R_1(t) = R_2(t) = (t \bmod 2 == 1)$, $R_3(t) = ((t / 2) \bmod 2 == 1)$.
2. **Landmark 2 (`rule30_left_spacetime_reconstruction`)**:
   Exact left-permutive spacetime duality: for **ANY** initial configuration `cfg : Int → Bool`,
   **ANY** anchor column `x : Int`, and **ANY** `d, t : Nat`, the entire left half-plane
   `evalCA rule30Step cfg t (x - d)` is deterministically reconstructed solely from the two
   adjacent columns at `x` and `x + 1` on `[t, t + d]`, without knowing `cfg` at any site `< x`.
3. **Landmark 3 (`rule30_surjective_no_garden_of_eden`, `rule30_non_injective`)**:
   Rule 30 is constructively surjective on all right-bounded configurations (zero finite
   Garden-of-Eden patterns!), yet strictly non-injective (irreversible).

### Part B: Exact Linear Separation, $k$-Collapse & Universal All-$k$ NOF / Gowers-$U^k$ Barrier
4. **Landmark 4 (`rule30_cone_linear_leftmost`, `rule30_step1_nof3_collapse`,
   `rule30_full_cone_collapse`)**:
   For **EVERY** step depth $t \in \mathbb{N}$, the $t$-step light-cone function
   $F_t : (\mathrm{Fin}\; (2t + 1) \to \mathrm{Bool}) \to \mathrm{Bool}$ linearly separates
   its leftmost bit: $F_t(x_0, x_1, \dots, x_{2t}) = x_0 \oplus F_t(\mathrm{false}, x_1, \dots, x_{2t})$.
   Consequently:
   - At **$t = 1$ step**, Rule 30 collapses to **3-party NOF Rank 1** (`IsNOFkFactorizable 3`).
   - At **EVERY $t \ge 1$**, the full $(2t + 1)$-variable cone collapses to **$(2t + 1)$-party NOF Rank 1**.
5. **Landmark 5 (`rule30_pat_rightmost_collision_universal`, `rule30_pat_DK_true_all_t`,
   `rule30_all_k_not_nofk`)**:
   Via an exact light-cone wall-collision theorem on the $(t + 1)$-bit sparse input pattern
   $\mathrm{pat}_t(u_0, \dots, u_t) = (0, u_0, 0, u_1, \dots, 0, u_{t-1}, u_t)$, for **EVERY $t \ge 1$**:
   $$F_t(\mathrm{pat}_t(u, 0)) \oplus F_t(\mathrm{pat}_t(u, 1)) = \mathbf{1}[u = \vec{0}],$$
   immediately yielding **`DK (t + 1) (rule30Pat t) = true`** and
   **`¬ IsNOFkFactorizable (t + 1) (rule30Pat t)`** for **ALL $k = t + 1 \ge 2$**!
6. **Landmark 6 (`rule30_all_k_exp_nof_lower_bound`, `rule30_step2_nof3_exp_lower_bound`,
   `rule30_step3_nof4_exp_lower_bound`)**:
   Plugged directly into our pure-integer Gowers-$U^k$ engine (`HigherSpinorNOF`), for
   **EVERY $t \ge 1$ ($k = t + 1 \ge 2$)**, **EVERY $n \in \mathbb{N}$**, and **EVERY**
   $(t + 1)$-party NOF decomposition $D$ of `(rule30Pat t)^{\otimes n}`:
   $$\bigl(4^{t + 1}\bigr)^n \le W(D)^{2^{t + 1}} \cdot \bigl(4^{t + 1} - 2\bigr)^n.$$
   Explicitly: at $t = 2$ ($k = 3$): $64^n \le W(D)^8 \cdot 62^n$;
   at $t = 3$ ($k = 4$): $256^n \le W(D)^{16} \cdot 254^n$.
7. **Landmark 7 (`rule90_vs_rule30_all_k_phase_transition`)**:
   Linear Rule 90 collapses to $k$-party NOF Rank 1 for **ALL $t \in \mathbb{N}$ and ALL $k \ge 2$**,
   whereas Rule 30 exhibits exact reducibility on every right diagonal $d \in \mathbb{N}$ and at
   $k = 2t + 1$, yet breaks $(t + 1)$-party NOF with exponential Gowers-$U^{t+1}$ lower bounds
   for EVERY $t \ge 1$.

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace Rule30Boundary

open SpinorSuperAlgebra
open HigherSpinorNOF

/-! ## Part 1: Elementary Cellular Automaton Rule 30 & Rule 90 on `Int` -/

/-- Local Rule 30 transition: `a ⊕ (b ∨ c)`. -/
def rule30Local (a b c : Bool) : Bool := xor a (b || c)

/-- Local Rule 90 transition: `a ⊕ c`. -/
def rule90Local (a _ c : Bool) : Bool := xor a c

/-- One global step of a 1D ECA on `Int → Bool`. -/
def caStep (localRule : Bool → Bool → Bool → Bool) (cfg : Int → Bool) : Int → Bool :=
  fun x => localRule (cfg (x - 1)) (cfg x) (cfg (x + 1))

/-- `t`-step evolution of a 1D ECA from initial configuration `cfg : Int → Bool`. -/
def evalCA (localRule : Bool → Bool → Bool → Bool) (cfg : Int → Bool) : Nat → Int → Bool
  | 0 => cfg
  | t + 1 => caStep localRule (evalCA localRule cfg t)

/-- Single-`1` initial configuration `...0001000...` (`true` iff `x = 0`). -/
def singleOneCfg (x : Int) : Bool := if x = 0 then true else false

/-- Single-`1` Rule 30 spacetime array `r30 t x`. -/
def r30 (t : Nat) (x : Int) : Bool := evalCA rule30Local singleOneCfg t x

/-! ### Light-Cone Vanishing Outside `[-t, t]` -/

theorem r30_zero_right (t : Nat) : ∀ x : Int, (t : Int) < x → r30 t x = false := by
  induction t with
  | zero =>
    intro x hx
    unfold r30 evalCA singleOneCfg
    have hne : x ≠ 0 := by omega
    rw [if_neg hne]
  | succ s ih =>
    intro x hx
    change rule30Local (r30 s (x - 1)) (r30 s x) (r30 s (x + 1)) = false
    have h1 : (s : Int) < x - 1 := by omega
    have h2 : (s : Int) < x := by omega
    have h3 : (s : Int) < x + 1 := by omega
    rw [ih (x - 1) h1, ih x h2, ih (x + 1) h3]
    rfl

theorem r30_zero_left (t : Nat) : ∀ x : Int, x < -(t : Int) → r30 t x = false := by
  induction t with
  | zero =>
    intro x hx
    unfold r30 evalCA singleOneCfg
    have hne : x ≠ 0 := by omega
    rw [if_neg hne]
  | succ s ih =>
    intro x hx
    change rule30Local (r30 s (x - 1)) (r30 s x) (r30 s (x + 1)) = false
    have h1 : x - 1 < -(s : Int) := by omega
    have h2 : x < -(s : Int) := by omega
    have h3 : x + 1 < -(s : Int) := by omega
    rw [ih (x - 1) h1, ih x h2, ih (x + 1) h3]
    rfl

/-! ## Part 2: Universal Right-Diagonal Power-of-2 Periodicity & Exact $O(1)$ Shortcuts (Landmark 1) -/

/-- The `d`-th right light-cone diagonal of single-`1` Rule 30: `R_d(t) = r30 t (t - d)`. -/
def rightDiag (d t : Nat) : Bool := r30 t ((t : Int) - (d : Int))

/-- Exact causal lower-triangular recurrence for `rightDiag d`:
    - `d = 0`: `R_0(t + 1) = R_0(t)`
    - `d = 1`: `R_1(t + 1) = R_1(t) ⊕ R_0(t)`
    - `d + 2`: `R_{d+2}(t + 1) = R_{d+2}(t) ⊕ (R_{d+1}(t) ∨ R_d(t))` -/
theorem rightDiag_zero_step (t : Nat) : rightDiag 0 (t + 1) = rightDiag 0 t := by
  unfold rightDiag
  change rule30Local (r30 t (((t + 1 : Nat) : Int) - 0 - 1))
                     (r30 t (((t + 1 : Nat) : Int) - 0))
                     (r30 t (((t + 1 : Nat) : Int) - 0 + 1)) = r30 t ((t : Int) - 0)
  have h0 : ((t + 1 : Nat) : Int) - 0 - 1 = (t : Int) - 0 := by omega
  have h1 : (t : Int) < ((t + 1 : Nat) : Int) - 0 := by omega
  have h2 : (t : Int) < ((t + 1 : Nat) : Int) - 0 + 1 := by omega
  rw [h0, r30_zero_right t _ h1, r30_zero_right t _ h2]
  unfold rule30Local
  cases r30 t ((t : Int) - 0) <;> rfl

theorem rightDiag_one_step (t : Nat) :
    rightDiag 1 (t + 1) = xor (rightDiag 1 t) (rightDiag 0 t) := by
  unfold rightDiag
  change rule30Local (r30 t (((t + 1 : Nat) : Int) - 1 - 1))
                     (r30 t (((t + 1 : Nat) : Int) - 1))
                     (r30 t (((t + 1 : Nat) : Int) - 1 + 1)) =
         xor (r30 t ((t : Int) - 1)) (r30 t ((t : Int) - 0))
  have h0 : ((t + 1 : Nat) : Int) - 1 - 1 = (t : Int) - 1 := by omega
  have h1 : ((t + 1 : Nat) : Int) - 1 = (t : Int) - 0 := by omega
  have h2 : (t : Int) < ((t + 1 : Nat) : Int) - 1 + 1 := by omega
  rw [r30_zero_right t _ h2, h0, h1]
  unfold rule30Local
  cases r30 t ((t : Int) - 1) <;> cases r30 t ((t : Int) - 0) <;> rfl

theorem rightDiag_succ2_step (d t : Nat) :
    rightDiag (d + 2) (t + 1) =
    xor (rightDiag (d + 2) t) (rightDiag (d + 1) t || rightDiag d t) := by
  unfold rightDiag
  change rule30Local (r30 t (((t + 1 : Nat) : Int) - ((d + 2 : Nat) : Int) - 1))
                     (r30 t (((t + 1 : Nat) : Int) - ((d + 2 : Nat) : Int)))
                     (r30 t (((t + 1 : Nat) : Int) - ((d + 2 : Nat) : Int) + 1)) =
         xor (r30 t ((t : Int) - ((d + 2 : Nat) : Int)))
             (r30 t ((t : Int) - ((d + 1 : Nat) : Int)) || r30 t ((t : Int) - (d : Int)))
  have h0 : ((t + 1 : Nat) : Int) - ((d + 2 : Nat) : Int) - 1 = (t : Int) - ((d + 2 : Nat) : Int) := by omega
  have h1 : ((t + 1 : Nat) : Int) - ((d + 2 : Nat) : Int) = (t : Int) - ((d + 1 : Nat) : Int) := by omega
  have h2 : ((t + 1 : Nat) : Int) - ((d + 2 : Nat) : Int) + 1 = (t : Int) - (d : Int) := by omega
  rw [h2, h0, h1]
  rfl

/-- XOR accumulation of `f` over `P` consecutive steps starting at `t`. -/
def xorStepSum (f : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | P + 1 => xor (xorStepSum f t P) (f (t + P))

theorem xor_recurrence_advance (g f : Nat → Bool)
    (hstep : ∀ t, g (t + 1) = xor (g t) (f t)) (t P : Nat) :
    g (t + P) = xor (g t) (xorStepSum f t P) := by
  induction P with
  | zero =>
    simp only [Nat.add_zero, xorStepSum]
    cases g t <;> rfl
  | succ m ih =>
    have hadd : t + (m + 1) = (t + m) + 1 := by omega
    rw [hadd, hstep (t + m), ih]
    simp only [xorStepSum]
    cases g t <;> cases xorStepSum f t m <;> cases f (t + m) <;> rfl

theorem xorStepSum_add (f : Nat → Bool) (t P Q : Nat) :
    xorStepSum f t (P + Q) = xor (xorStepSum f t P) (xorStepSum f (t + P) Q) := by
  induction Q with
  | zero =>
    simp only [Nat.add_zero, xorStepSum]
    cases xorStepSum f t P <;> rfl
  | succ m ih =>
    have hadd : P + (m + 1) = (P + m) + 1 := by omega
    have hadd2 : t + (P + m) = (t + P) + m := by omega
    rw [hadd]
    simp only [xorStepSum]
    rw [ih, hadd2]
    cases xorStepSum f t P <;> cases xorStepSum f (t + P) m <;> cases f ((t + P) + m) <;> rfl

theorem xorStepSum_congr (f1 f2 : Nat → Bool) (t1 t2 P : Nat)
    (h : ∀ s, s < P → f1 (t1 + s) = f2 (t2 + s)) :
    xorStepSum f1 t1 P = xorStepSum f2 t2 P := by
  induction P with
  | zero => rfl
  | succ m ih =>
    simp only [xorStepSum]
    rw [ih (fun s hs => h s (Nat.lt_succ_of_lt hs)), h m (Nat.lt_succ_self m)]

/-- **Core Period-Doubling Lemma**: if `g(t + 1) = g(t) ⊕ f(t)` and `f` has period `P`,
    then `g` has exact period `2 * P` for ALL `t : Nat` (ZERO preperiod)! -/
theorem xor_recurrence_period_double (g f : Nat → Bool) (P : Nat)
    (hstep : ∀ t, g (t + 1) = xor (g t) (f t))
    (hfper : ∀ t, f (t + P) = f t) :
    ∀ t, g (t + 2 * P) = g t := by
  intro t
  have h2P : 2 * P = P + P := by omega
  rw [xor_recurrence_advance g f hstep t (2 * P), h2P, xorStepSum_add]
  have hsame : xorStepSum f (t + P) P = xorStepSum f t P := by
    apply xorStepSum_congr
    intro s _
    have hcomm : (t + P) + s = (t + s) + P := by omega
    rw [hcomm, hfper (t + s)]
  rw [hsame]
  cases g t <;> cases xorStepSum f t P <;> rfl

/-- Helper: if `f` has period `P`, it also has period `2 * P`. -/
private theorem period_double_of_period (f : Nat → Bool) (P : Nat)
    (h : ∀ t, f (t + P) = f t) : ∀ t, f (t + 2 * P) = f t := by
  intro t
  have h1 : t + 2 * P = (t + P) + P := by omega
  rw [h1, h (t + P), h t]

/-- **LANDMARK 1A (Universal Power-of-2 Right-Diagonal Periodicity, ALL `d : Nat`, ALL `t : Nat`)**:
    For EVERY diagonal depth `d : Nat` and EVERY time `t : Nat` (ZERO preperiod!),
    the `d`-th right diagonal of single-`1` Rule 30 is strictly periodic with period dividing `2^d`:
    `rightDiag d (t + 2 ^ d) = rightDiag d t`! -/
theorem rule30_rightDiag_period_pow2 : ∀ (d t : Nat), rightDiag d (t + 2 ^ d) = rightDiag d t := by
  have hpair : ∀ d : Nat,
      (∀ t, rightDiag d (t + 2 ^ d) = rightDiag d t) ∧
      (∀ t, rightDiag (d + 1) (t + 2 ^ (d + 1)) = rightDiag (d + 1) t) := by
    intro d
    induction d with
    | zero =>
      have h0 : ∀ t, rightDiag 0 (t + 2 ^ 0) = rightDiag 0 t := by
        intro t; exact rightDiag_zero_step t
      have h1 : ∀ t, rightDiag 1 (t + 2 ^ 1) = rightDiag 1 t := by
        have h := xor_recurrence_period_double (rightDiag 1) (rightDiag 0) 1
          rightDiag_one_step h0
        exact h
      exact ⟨h0, h1⟩
    | succ m ih =>
      rcases ih with ⟨hm, hm1⟩
      refine ⟨hm1, ?_⟩
      have hm_dbl : ∀ t, rightDiag m (t + 2 ^ (m + 1)) = rightDiag m t := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        exact period_double_of_period (rightDiag m) (2 ^ m) hm
      have hfor : ∀ t,
          (rightDiag (m + 1) (t + 2 ^ (m + 1)) || rightDiag m (t + 2 ^ (m + 1))) =
          (rightDiag (m + 1) t || rightDiag m t) := by
        intro t; rw [hm1 t, hm_dbl t]
      have h2 := xor_recurrence_period_double (rightDiag (m + 2))
        (fun t => rightDiag (m + 1) t || rightDiag m t) (2 ^ (m + 1))
        (rightDiag_succ2_step m) hfor
      intro t
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact h2 t
  intro d t
  exact (hpair d).1 t

/-- **LANDMARK 1B (Exact $O(1)$ Closed-Form Shortcuts for Right Diagonals `d = 0, 1, 2, 3`)**:
    - `R_0(t) = true` (period 1)
    - `R_1(t) = (t % 2 == 1)` (period 2)
    - `R_2(t) = (t % 2 == 1)` (period 2, identically equal to `R_1(t)`!)
    - `R_3(t) = ((t / 2) % 2 == 1)` (period 4) -/
theorem rule30_rightDiag0_const (t : Nat) : rightDiag 0 t = true := by
  induction t with
  | zero => rfl
  | succ s ih => rw [rightDiag_zero_step, ih]

theorem rule30_rightDiag1_closed (t : Nat) : rightDiag 1 t = (t % 2 == 1) := by
  induction t with
  | zero => rfl
  | succ s ih =>
    rw [rightDiag_one_step, ih, rule30_rightDiag0_const]
    have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hs : (s + 1) % 2 = 1 := by omega
      rw [h0, hs]; rfl
    · have hs : (s + 1) % 2 = 0 := by omega
      rw [h1, hs]; rfl

theorem rule30_rightDiag2_eq_rightDiag1 (t : Nat) : rightDiag 2 t = rightDiag 1 t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    rw [rightDiag_succ2_step 0 s, rightDiag_one_step, ih, rule30_rightDiag0_const]
    cases rightDiag 1 s <;> rfl

theorem rule30_rightDiag3_closed (t : Nat) : rightDiag 3 t = ((t / 2) % 2 == 1) := by
  induction t with
  | zero => rfl
  | succ s ih =>
    rw [rightDiag_succ2_step 1 s, ih, rule30_rightDiag2_eq_rightDiag1, rule30_rightDiag1_closed]
    have hmod4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
    rcases hmod4 with h0 | h1 | h2 | h3
    · have a1 : s % 2 = 0 := by omega
      have a2 : (s / 2) % 2 = 0 := by omega
      have a3 : ((s + 1) / 2) % 2 = 0 := by omega
      rw [a1, a2, a3]; rfl
    · have a1 : s % 2 = 1 := by omega
      have a2 : (s / 2) % 2 = 0 := by omega
      have a3 : ((s + 1) / 2) % 2 = 1 := by omega
      rw [a1, a2, a3]; rfl
    · have a1 : s % 2 = 0 := by omega
      have a2 : (s / 2) % 2 = 1 := by omega
      have a3 : ((s + 1) / 2) % 2 = 1 := by omega
      rw [a1, a2, a3]; rfl
    · have a1 : s % 2 = 1 := by omega
      have a2 : (s / 2) % 2 = 1 := by omega
      have a3 : ((s + 1) / 2) % 2 = 0 := by omega
      rw [a1, a2, a3]; rfl

/-- **Sharpened Universal Periodicity (`∀ m t`, period `2 ^ (m + 1)` for `d = m + 2 ≥ 2`)**:
    Because `R_2 = R_1` already has period `2 = 2^1` (not `4 = 2^2`), EVERY diagonal `d ≥ 2`
    actually has period dividing `2 ^ (d - 1)`! -/
theorem rule30_rightDiag_period_half_pow2 :
    ∀ (m t : Nat), rightDiag (m + 2) (t + 2 ^ (m + 1)) = rightDiag (m + 2) t := by
  have hpair : ∀ m : Nat,
      (∀ t, rightDiag (m + 1) (t + 2 ^ (m + 1)) = rightDiag (m + 1) t) ∧
      (∀ t, rightDiag (m + 2) (t + 2 ^ (m + 1)) = rightDiag (m + 2) t) := by
    intro m
    induction m with
    | zero =>
      have h1 : ∀ t, rightDiag 1 (t + 2 ^ 1) = rightDiag 1 t := rule30_rightDiag_period_pow2 1
      have h2 : ∀ t, rightDiag 2 (t + 2 ^ 1) = rightDiag 2 t := by
        intro t; rw [rule30_rightDiag2_eq_rightDiag1, rule30_rightDiag2_eq_rightDiag1, h1 t]
      exact ⟨h1, h2⟩
    | succ r ih =>
      rcases ih with ⟨h1, h2⟩
      have h1' : ∀ t, rightDiag (r + 2) (t + 2 ^ (r + 2)) = rightDiag (r + 2) t := by
        have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        exact period_double_of_period (rightDiag (r + 2)) (2 ^ (r + 1)) h2
      have hfor : ∀ t,
          (rightDiag (r + 2) (t + 2 ^ (r + 1)) || rightDiag (r + 1) (t + 2 ^ (r + 1))) =
          (rightDiag (r + 2) t || rightDiag (r + 1) t) := by
        intro t; rw [h2 t, h1 t]
      have h3 := xor_recurrence_period_double (rightDiag (r + 3))
        (fun t => rightDiag (r + 2) t || rightDiag (r + 1) t) (2 ^ (r + 1))
        (rightDiag_succ2_step (r + 1)) hfor
      have h2' : ∀ t, rightDiag (r + 3) (t + 2 ^ (r + 2)) = rightDiag (r + 3) t := by
        intro t
        have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]; exact h3 t
      exact ⟨h1', h2'⟩
  intro m t
  exact (hpair m).2 t

/-! ## Part 3: Exact Left-Permutive Spacetime Duality & Surjectivity (Landmarks 2 & 3) -/

/-- Exact left-inversion of Rule 30: `a = R30(a, b, c) ⊕ (b ∨ c)`. -/
theorem rule30Local_left_inv (a b c : Bool) :
    xor (rule30Local a b c) (b || c) = a := by
  unfold rule30Local
  cases a <;> cases b <;> cases c <;> rfl

/-- Deterministic sideways reconstruction of the entire left half-plane `x - d`
    solely from two adjacent columns `col0(t) = state t x` and `col1(t) = state t (x + 1)`! -/
def reconstructLeft (col0 col1 : Nat → Bool) : Nat → Nat → Bool
  | 0, t => col0 t
  | 1, t => xor (col0 (t + 1)) (col0 t || col1 t)
  | d + 2, t =>
      xor (reconstructLeft col0 col1 (d + 1) (t + 1))
          (reconstructLeft col0 col1 (d + 1) t || reconstructLeft col0 col1 d t)

/-- **LANDMARK 2 (Exact Sideways Spacetime Duality of Rule 30)**:
    For **ANY** initial configuration `cfg : Int → Bool`, **ANY** column `x : Int`,
    and **ANY** `d, t : Nat`, `reconstructLeft` recovers `evalCA rule30Local cfg t (x - d)`
    solely from the two columns at `x` and `x + 1` (ZERO knowledge of `cfg` at any site `< x`!). -/
theorem rule30_left_spacetime_reconstruction (cfg : Int → Bool) (x : Int) :
    ∀ (d t : Nat),
      reconstructLeft (fun s => evalCA rule30Local cfg s x)
                      (fun s => evalCA rule30Local cfg s (x + 1)) d t =
      evalCA rule30Local cfg t (x - (d : Int)) := by
  have hpair : ∀ d : Nat,
      (∀ t, reconstructLeft (fun s => evalCA rule30Local cfg s x)
                            (fun s => evalCA rule30Local cfg s (x + 1)) d t =
            evalCA rule30Local cfg t (x - (d : Int))) ∧
      (∀ t, reconstructLeft (fun s => evalCA rule30Local cfg s x)
                            (fun s => evalCA rule30Local cfg s (x + 1)) (d + 1) t =
            evalCA rule30Local cfg t (x - ((d + 1 : Nat) : Int))) := by
    intro d
    induction d with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro t; simp only [reconstructLeft]; congr 1; omega
      · intro t
        simp only [reconstructLeft]
        change xor (rule30Local (evalCA rule30Local cfg t (x - 1))
                                (evalCA rule30Local cfg t x)
                                (evalCA rule30Local cfg t (x + 1)))
                   (evalCA rule30Local cfg t x || evalCA rule30Local cfg t (x + 1)) =
               evalCA rule30Local cfg t (x - 1)
        exact rule30Local_left_inv _ _ _
    | succ m ih =>
      rcases ih with ⟨hm, hm1⟩
      refine ⟨hm1, ?_⟩
      intro t
      simp only [reconstructLeft]
      rw [hm1 (t + 1), hm1 t, hm t]
      have hx0 : x - ((m + 1 : Nat) : Int) - 1 = x - ((m + 2 : Nat) : Int) := by omega
      have hx2 : x - ((m + 1 : Nat) : Int) + 1 = x - (m : Int) := by omega
      change xor (rule30Local (evalCA rule30Local cfg t (x - ((m + 1 : Nat) : Int) - 1))
                              (evalCA rule30Local cfg t (x - ((m + 1 : Nat) : Int)))
                              (evalCA rule30Local cfg t (x - ((m + 1 : Nat) : Int) + 1)))
                 (evalCA rule30Local cfg t (x - ((m + 1 : Nat) : Int)) ||
                  evalCA rule30Local cfg t (x - (m : Int))) =
             evalCA rule30Local cfg t (x - ((m + 2 : Nat) : Int))
      rw [hx0, hx2]
      exact rule30Local_left_inv _ _ _
  intro d t
  exact (hpair d).1 t

/-- Constructive left-sweeping preimage of any right-bounded configuration `y : Int → Bool`
    (`∀ x > B, y x = false`). -/
def rule30PreimageAux (y : Int → Bool) (B : Int) : Nat → Bool
  | 0 => false
  | 1 => false
  | k + 2 =>
      xor (y (B + 1 - (k : Int)))
          (rule30PreimageAux y B (k + 1) || rule30PreimageAux y B k)

def rule30Preimage (y : Int → Bool) (B : Int) (x : Int) : Bool :=
  if x ≤ B + 1 then
    rule30PreimageAux y B ((B + 2 - x).toNat)
  else
    false

/-- **LANDMARK 3A (Constructive Surjectivity / Zero Finite Garden-of-Eden Patterns for Rule 30)**:
    For ANY target configuration `y : Int → Bool` vanishing to the right of `B : Int`
    (`∀ x > B, y x = false`), `caStep rule30Local (rule30Preimage y B) = y` EVERYWHERE on `Int`! -/
theorem rule30_surjective_no_garden_of_eden (y : Int → Bool) (B : Int)
    (hright : ∀ x : Int, B < x → y x = false) :
    caStep rule30Local (rule30Preimage y B) = y := by
  have toNat_cast : ∀ n : Nat, ((n : Int)).toNat = n := fun _ => rfl
  funext x
  unfold caStep rule30Preimage
  cases (inferInstance : Decidable (B < x)) with
  | isTrue hgt =>
    rw [hright x hgt]
    cases (inferInstance : Decidable (x = B + 1)) with
    | isTrue hxeq =>
      have h1 : x - 1 ≤ B + 1 := by omega
      have h2 : x ≤ B + 1 := by omega
      have h3 : ¬ (x + 1 ≤ B + 1) := by omega
      rw [if_pos h1, if_pos h2, if_neg h3]
      have hB1 : B + 2 - x = ((1 : Nat) : Int) := by omega
      have hB2 : B + 2 - (x - 1) = ((2 : Nat) : Int) := by omega
      rw [hB1, hB2, toNat_cast, toNat_cast]
      change rule30Local (xor (y (B + 1 - ((0 : Nat) : Int))) (false || false)) false false = false
      have hy1 : y (B + 1 - ((0 : Nat) : Int)) = false := hright (B + 1 - ((0 : Nat) : Int)) (by omega)
      rw [hy1]; rfl
    | isFalse hxne =>
      have h2 : ¬ (x ≤ B + 1) := by omega
      have h3 : ¬ (x + 1 ≤ B + 1) := by omega
      rw [if_neg h2, if_neg h3]
      cases (inferInstance : Decidable (x - 1 ≤ B + 1)) with
      | isFalse h1 => rw [if_neg h1]; rfl
      | isTrue h1 =>
        rw [if_pos h1]
        have hB1 : B + 2 - (x - 1) = ((1 : Nat) : Int) := by omega
        rw [hB1, toNat_cast]; rfl
  | isFalse hle =>
    have h1 : x - 1 ≤ B + 1 := by omega
    have h2 : x ≤ B + 1 := by omega
    have h3 : x + 1 ≤ B + 1 := by omega
    rw [if_pos h1, if_pos h2, if_pos h3]
    let k : Nat := (B + 1 - x).toNat
    have hkx : (k : Int) = B + 1 - x := by
      have hnn : 0 ≤ B + 1 - x := by omega
      exact Int.toNat_of_nonneg hnn
    have hk0 : B + 2 - (x + 1) = ((k : Nat) : Int) := by omega
    have hk1 : B + 2 - x = ((k + 1 : Nat) : Int) := by omega
    have hk2 : B + 2 - (x - 1) = ((k + 2 : Nat) : Int) := by omega
    have hxk : B + 1 - (k : Int) = x := by omega
    rw [hk0, hk1, hk2, toNat_cast, toNat_cast, toNat_cast]
    change rule30Local
      (xor (y (B + 1 - (k : Int))) (rule30PreimageAux y B (k + 1) || rule30PreimageAux y B k))
      (rule30PreimageAux y B (k + 1)) (rule30PreimageAux y B k) = y x
    rw [hxk]
    unfold rule30Local
    cases y x <;> cases rule30PreimageAux y B (k + 1) <;> cases rule30PreimageAux y B k <;> rfl

/-- **LANDMARK 3B (Irreversibility / Non-Injectivity of Rule 30)**:
    Explicit distinct configurations `allFalse ≠ allTrue` colliding to `allFalse` in a single step. -/
theorem rule30_non_injective :
    ∃ cfg1 cfg2 : Int → Bool, cfg1 ≠ cfg2 ∧
      caStep rule30Local cfg1 = caStep rule30Local cfg2 := by
  refine ⟨fun _ => false, fun _ => true, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    exact Bool.noConfusion h0
  · funext x; rfl

/-! ## Part 4: Exact Light-Cone Linear Separation & $k$-Collapse (Landmark 4) -/

/-- One step shrinking a row of length `L + 2` to length `L` under `localRule`. -/
def stepRow (localRule : Bool → Bool → Bool → Bool) {L : Nat}
    (r : Fin (L + 2) → Bool) : Fin L → Bool :=
  fun j => localRule
    (r ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self L))⟩)
    (r ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩)
    (r ⟨j.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt)⟩)

/-- `t`-step light-cone output bit `F_t(x_0, ..., x_{2t})` of a 1D ECA (using `2 * t + 1` as `t + t + 1`). -/
def evalCone (localRule : Bool → Bool → Bool → Bool) :
    (t : Nat) → (Fin (t + t + 1) → Bool) → Bool
  | 0, r => r ⟨0, Nat.zero_lt_one⟩
  | t + 1, r =>
      evalCone localRule t
        (stepRow localRule (L := t + t + 1) (fun j => r ⟨j.val, by have := j.isLt; omega⟩))

/-- Zeroing out coordinate `0` of a row `r : Fin (L + 1) → Bool`. -/
def zeroHead {L : Nat} (r : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  fun j => if j.val = 0 then false else r j

/-- Flipping coordinate `0` of `r` flips ONLY coordinate `0` of `stepRow rule30Local r`! -/
private theorem stepRow_rule30_zeroHead {L : Nat} (r : Fin (L + 3) → Bool) :
    stepRow rule30Local (L := L + 1) r =
    fun j : Fin (L + 1) =>
      if j.val = 0 then xor (r ⟨0, by omega⟩) (stepRow rule30Local (L := L + 1) (zeroHead r) j)
      else stepRow rule30Local (L := L + 1) (zeroHead r) j := by
  funext j
  unfold stepRow zeroHead rule30Local
  cases (inferInstance : Decidable (j.val = 0)) with
  | isTrue hj0 =>
    rw [if_pos hj0, if_pos hj0]
    have h1 : ¬ (j.val + 1 = 0) := by omega
    have h2 : ¬ (j.val + 2 = 0) := by omega
    rw [if_neg h1, if_neg h2]
    have hjfin : (⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self (L + 1)))⟩ : Fin (L + 3)) =
        ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjfin]
    cases r ⟨0, by omega⟩ <;>
      cases r ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩ <;>
      cases r ⟨j.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt)⟩ <;> rfl
  | isFalse hj0 =>
    rw [if_neg hj0, if_neg hj0]
    have h1 : ¬ (j.val + 1 = 0) := by omega
    have h2 : ¬ (j.val + 2 = 0) := by omega
    rw [if_neg h1, if_neg h2]

/-- **LANDMARK 4A (Exact Leftmost Linear Separation of `t`-Step Rule 30, ALL `t : Nat`)**:
    For EVERY step depth `t : Nat` and EVERY input `r : Fin (t + t + 1) → Bool`:
    `evalCone rule30Local t r = xor (r 0) (evalCone rule30Local t (zeroHead r))`! -/
theorem rule30_cone_linear_leftmost :
    ∀ (t : Nat) (r : Fin (t + t + 1) → Bool),
      evalCone rule30Local t r =
      xor (r ⟨0, Nat.zero_lt_succ (t + t)⟩) (evalCone rule30Local t (zeroHead r))
  | 0, r => by
    unfold evalCone zeroHead
    rw [if_pos rfl]
    cases r ⟨0, Nat.zero_lt_one⟩ <;> rfl
  | t + 1, r => by
    simp only [evalCone]
    let r' : Fin (t + t + 1 + 2) → Bool := fun j => r ⟨j.val, by have := j.isLt; omega⟩
    have hzr : (fun j : Fin (t + t + 1 + 2) => zeroHead r ⟨j.val, by have := j.isLt; omega⟩) =
        zeroHead r' := by
      funext j; unfold zeroHead; rfl
    rw [hzr]
    have h1 := rule30_cone_linear_leftmost t (stepRow rule30Local (L := t + t + 1) r')
    have h2 := rule30_cone_linear_leftmost t (stepRow rule30Local (L := t + t + 1) (zeroHead r'))
    have hstep := stepRow_rule30_zeroHead (L := t + t) r'
    have hzeroEq : zeroHead (stepRow rule30Local (L := t + t + 1) r') =
        zeroHead (stepRow rule30Local (L := t + t + 1) (zeroHead r')) := by
      funext j
      unfold zeroHead
      cases (inferInstance : Decidable (j.val = 0)) with
      | isTrue hj0 => rw [if_pos hj0, if_pos hj0]
      | isFalse hj0 =>
        rw [if_neg hj0, if_neg hj0]
        have hj := congrFun hstep j
        rw [if_neg hj0] at hj
        exact hj
    have hhead : stepRow rule30Local (L := t + t + 1) r' ⟨0, Nat.zero_lt_succ (t + t)⟩ =
        xor (r ⟨0, Nat.zero_lt_succ ((t + 1) + (t + 1))⟩)
            (stepRow rule30Local (L := t + t + 1) (zeroHead r') ⟨0, Nat.zero_lt_succ (t + t)⟩) := by
      have hj := congrFun hstep ⟨0, Nat.zero_lt_succ (t + t)⟩
      rw [if_pos rfl] at hj
      exact hj
    rw [h1, h2, hzeroEq, hhead]
    cases r ⟨0, Nat.zero_lt_succ ((t + 1) + (t + 1))⟩ <;>
      cases stepRow rule30Local (L := t + t + 1) (zeroHead r') ⟨0, Nat.zero_lt_succ (t + t)⟩ <;>
      cases evalCone rule30Local t (zeroHead (stepRow rule30Local (L := t + t + 1) (zeroHead r'))) <;> rfl

/-- **LANDMARK 4B (Exact Full-Cone `(2*t + 1)`-Party NOF Collapse for ALL `t ≥ 1`)**:
    Because `x_0` is linearly separated from `(x_1, ..., x_{2t})`, the FULL `(t + t + 1)`-variable
    `t`-step Rule 30 cone function `evalCone rule30Local t` ALWAYS collapses to `(t + t + 1)`-party
    NOF Rank 1 (`IsNOFkFactorizable` and `DK (t + t + 1) ≡ false`)!
    In particular, at `t = 1` step, Rule 30 collapses to **3-party NOF Rank 1**! -/
theorem rule30_full_cone_collapse (t : Nat) (ht : 1 ≤ t) :
    IsNOFkFactorizable (evalCone rule30Local t) ∧
    ∀ a b : Fin (t + t + 1) → Bool, DK (t + t + 1) (evalCone rule30Local t) a b = false := by
  have hfac : IsNOFkFactorizable (evalCone rule30Local t) := by
    cases t with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
    | succ m =>
      let j0 : Fin ((m + 1) + (m + 1) + 1) := ⟨0, by omega⟩
      let G : (j : Fin ((m + 1) + (m + 1) + 1)) → (Fin ((m + 1) + (m + 1) + 1) → Bool) → Bool := fun j r =>
        if j.val = 0 then evalCone rule30Local (m + 1) (zeroHead r)
        else if j.val = 1 then r j0
        else false
      refine ⟨G, ?_, ?_⟩
      · intro j u v huv
        dsimp only [G]
        cases (inferInstance : Decidable (j.val = 0)) with
        | isTrue hj0 =>
          rw [if_pos hj0, if_pos hj0]
          congr 1; funext i
          unfold zeroHead
          cases (inferInstance : Decidable (i.val = 0)) with
          | isTrue hi0 => rw [if_pos hi0, if_pos hi0]
          | isFalse hi0 =>
            rw [if_neg hi0, if_neg hi0]
            apply huv i
            intro heq; exact hi0 ((congrArg Fin.val heq).trans hj0)
        | isFalse hj0 =>
          rw [if_neg hj0, if_neg hj0]
          cases (inferInstance : Decidable (j.val = 1)) with
          | isTrue hj1 =>
            rw [if_pos hj1, if_pos hj1]
            apply huv j0
            intro heq
            have h01 : (0 : Nat) = 1 := (congrArg Fin.val heq).trans hj1
            exact Nat.zero_ne_one h01
          | isFalse hj1 => rw [if_neg hj1, if_neg hj1]
      · intro r
        rw [rule30_cone_linear_leftmost (m + 1) r]
        rw [xorFin_cons, xorFin_cons]
        dsimp only
        have hG0 : G ⟨0, Nat.zero_lt_succ ((m + 1) + (m + 1))⟩ r = evalCone rule30Local (m + 1) (zeroHead r) := rfl
        have hG1 : G ⟨1, by omega⟩ r = r j0 := rfl
        rw [hG0, hG1]
        have htail : xorFin (fun i : Fin (m + 1 + m) =>
            G ⟨i.val + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩ r) = false := by
          have hrest : (fun i : Fin (m + 1 + m) =>
              G ⟨i.val + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ i.isLt)⟩ r) = (fun _ => false) := by
            funext i; dsimp only [G]
            have hn0 : ¬ (i.val + 1 + 1 = 0) := by omega
            have hn1 : ¬ (i.val + 1 + 1 = 1) := by omega
            rw [if_neg hn0, if_neg hn1]
          rw [hrest]; exact xorFin_false
        exact Eq.trans
          (by cases r j0 <;> cases evalCone rule30Local (m + 1) (zeroHead r) <;> rfl)
          (congrArg (fun z => evalCone rule30Local (m + 1) (zeroHead r) ^^ (r j0 ^^ z)) htail.symm)
  exact ⟨hfac, (nofk_factorizable_iff_DK_zero false (t + t) (evalCone rule30Local t)).mp hfac⟩

theorem rule30_step1_nof3_collapse :
    IsNOFkFactorizable (evalCone rule30Local 1) ∧
    ∀ a b : Fin 3 → Bool, DK 3 (evalCone rule30Local 1) a b = false :=
  rule30_full_cone_collapse 1 (Nat.le_refl 1)

/-! ## Part 5: Exact Light-Cone Collision Theorem & All-$k$ Rule 30 NOF / Gowers-$U^k$ Barrier (Landmarks 5 & 6) -/

/-- Constructive oddness + division-by-2 decoder (zero `%`, zero `/`, zero `Classical.choice`). -/
private def isOddDiv2 : Nat → Option Nat
  | 0 => none
  | 1 => some 0
  | n + 2 => match isOddDiv2 n with | none => none | some k => some (k + 1)

private theorem isOddDiv2_double : ∀ k : Nat, isOddDiv2 (k + k) = none
  | 0 => rfl
  | k + 1 => by
    have h : (k + 1) + (k + 1) = (k + k) + 2 := by omega
    rw [h]; unfold isOddDiv2; rw [isOddDiv2_double k]

private theorem isOddDiv2_double_succ : ∀ k : Nat, isOddDiv2 (k + k + 1) = some k
  | 0 => rfl
  | k + 1 => by
    have h : (k + 1) + (k + 1) + 1 = (k + k + 1) + 2 := by omega
    rw [h]; unfold isOddDiv2; rw [isOddDiv2_double_succ k]

private theorem isOddDiv2_some_eq : ∀ {n k : Nat}, isOddDiv2 n = some k → n = k + k + 1
  | 0, _, h => False.elim (Option.noConfusion h)
  | 1, k, h => by have hk : 0 = k := Option.some.inj h; subst hk; rfl
  | n + 2, k, h => by
    unfold isOddDiv2 at h
    cases hrec : isOddDiv2 n with
    | none => rw [hrec] at h; exact False.elim (Option.noConfusion h)
    | some q =>
      rw [hrec] at h
      have hk : q + 1 = k := Option.some.inj h
      subst hk
      have ih := isOddDiv2_some_eq hrec
      omega

/-- Sparse `(t + 1)`-variable input pattern into the `(t + t + 1)`-bit light cone of `t`-step Rule 30:
    `patRow t u b = (0, u_0, 0, u_1, 0, ..., 0, u_{t - 1}, b)`. -/
def patRow (t : Nat) (u : Fin t → Bool) (b : Bool) : Fin (t + t + 1) → Bool :=
  fun j =>
    if j.val = t + t then b
    else match isOddDiv2 j.val with
         | none => false
         | some k => if hk : k < t then u ⟨k, hk⟩ else false

/-- `t`-step Rule 30 restricted to the `(t + 1)`-bit pattern `patRow`, viewed on `FinVec (t + 1) 2`
    (`Fin (t + 1) → Fin 2`) for direct plug-in to `HigherSpinorNOF`! -/
def rule30Pat (t : Nat) (v : FinVec (t + 1) 2) : Bool :=
  evalCone rule30Local t
    (patRow t (fun i : Fin t => decide ((v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = 1))
              (decide ((v ⟨t, Nat.lt_succ_self t⟩).val = 1)))

private theorem patRow_allZero_eval (t : Nat) (b : Bool) (j : Fin (t + t + 1)) :
    patRow t (fun _ => false) b j = if j.val = t + t then b else false := by
  unfold patRow
  cases (inferInstance : Decidable (j.val = t + t)) with
  | isTrue h => rw [if_pos h, if_pos h]
  | isFalse h =>
    rw [if_neg h, if_neg h]
    cases isOddDiv2 j.val with
    | none => rfl
    | some k =>
      dsimp only
      cases (inferInstance : Decidable (k < t)) with
      | isTrue hk => rw [dif_pos hk]
      | isFalse hk => rw [dif_neg hk]

/-- **Case 1 (All-Zero Input)**: `b` travels unimpeded along the rightmost diagonal to the output! -/
theorem evalCone_patRow_allZero :
    ∀ (t : Nat) (b : Bool), evalCone rule30Local t (patRow t (fun _ => false) b) = b
  | 0, b => by
    unfold evalCone
    rw [patRow_allZero_eval 0 b ⟨0, Nat.zero_lt_one⟩]
    rfl
  | t + 1, b => by
    simp only [evalCone]
    have hstep : stepRow rule30Local (L := t + t + 1)
        (fun j => patRow (t + 1) (fun _ => false) b ⟨j.val, by have := j.isLt; omega⟩) =
        patRow t (fun _ => false) b := by
      funext j
      unfold stepRow rule30Local
      dsimp only
      rw [patRow_allZero_eval (t + 1) b ⟨j.val, by have := j.isLt; omega⟩,
          patRow_allZero_eval (t + 1) b ⟨j.val + 1, by have := j.isLt; omega⟩,
          patRow_allZero_eval (t + 1) b ⟨j.val + 2, by have := j.isLt; omega⟩,
          patRow_allZero_eval t b j]
      have hjlt := j.isLt
      cases (inferInstance : Decidable (j.val = t + t)) with
      | isTrue hlast =>
        rw [if_pos hlast]
        have hn0 : ¬ (j.val = (t + 1) + (t + 1)) := by omega
        have hn1 : ¬ (j.val + 1 = (t + 1) + (t + 1)) := by omega
        have hy2 : j.val + 2 = (t + 1) + (t + 1) := by omega
        rw [if_neg hn0, if_neg hn1, if_pos hy2]
        cases b <;> rfl
      | isFalse hlast =>
        rw [if_neg hlast]
        have hn0 : ¬ (j.val = (t + 1) + (t + 1)) := by omega
        have hn1 : ¬ (j.val + 1 = (t + 1) + (t + 1)) := by omega
        have hn2 : ¬ (j.val + 2 = (t + 1) + (t + 1)) := by omega
        rw [if_neg hn0, if_neg hn1, if_neg hn2]
        rfl
    rw [hstep]
    exact evalCone_patRow_allZero t b

/-- **Core Light-Cone Wall-Collision Lemma**:
    If two rows `r0, r1 : Fin (s + s + 1) → Bool` agree everywhere except possibly the rightmost
    bit `s + s`, and have a `true` wall at index `m + m + 1 < s + s` separated from `s + s` by an
    all-`false` moat, then `evalCone rule30Local s r0 = evalCone rule30Local s r1`! -/
private theorem evalCone_wall_collision :
    ∀ (s m : Nat) (hm : m < s) (r0 r1 : Fin (s + s + 1) → Bool),
      (∀ j : Fin (s + s + 1), j.val < s + s → r0 j = r1 j) →
      r0 ⟨m + m + 1, by omega⟩ = true →
      (∀ j : Fin (s + s + 1), m + m + 1 < j.val → j.val < s + s → r0 j = false) →
      evalCone rule30Local s r0 = evalCone rule30Local s r1
  | 0, m, hm, _, _, _, _, _ => False.elim (Nat.not_lt_zero m hm)
  | s + 1, m, hm, r0, r1, hagree, hwall, hmoat => by
    simp only [evalCone]
    let r0' : Fin (s + s + 1 + 2) → Bool := fun j => r0 ⟨j.val, by have := j.isLt; omega⟩
    let r1' : Fin (s + s + 1 + 2) → Bool := fun j => r1 ⟨j.val, by have := j.isLt; omega⟩
    cases (inferInstance : Decidable (m = s)) with
    | isTrue hms =>
      have heqRow : stepRow rule30Local (L := s + s + 1) r0' =
          stepRow rule30Local (L := s + s + 1) r1' := by
        funext j
        unfold stepRow rule30Local
        dsimp only [r0', r1']
        have hjlt := j.isLt
        cases (inferInstance : Decidable (j.val = s + s)) with
        | isTrue hjlast =>
          have h0 : r0 ⟨j.val, by omega⟩ = r1 ⟨j.val, by omega⟩ :=
            hagree ⟨j.val, by omega⟩ (by dsimp only; omega)
          have hw0 : r0 ⟨j.val + 1, by omega⟩ = true := by
            have hf : (⟨j.val + 1, by omega⟩ : Fin ((s + 1) + (s + 1) + 1)) = ⟨m + m + 1, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [hf]; exact hwall
          have hw1 : r1 ⟨j.val + 1, by omega⟩ = true := by
            rw [← hagree ⟨j.val + 1, by omega⟩ (by dsimp only; omega), hw0]
          rw [h0, hw0, hw1]; rfl
        | isFalse hjlast =>
          have h0 : r0 ⟨j.val, by omega⟩ = r1 ⟨j.val, by omega⟩ :=
            hagree ⟨j.val, by omega⟩ (by dsimp only; omega)
          have h1 : r0 ⟨j.val + 1, by omega⟩ = r1 ⟨j.val + 1, by omega⟩ :=
            hagree ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
          have h2 : r0 ⟨j.val + 2, by omega⟩ = r1 ⟨j.val + 2, by omega⟩ :=
            hagree ⟨j.val + 2, by omega⟩ (by dsimp only; omega)
          rw [h0, h1, h2]
      exact congrArg (evalCone rule30Local s) heqRow
    | isFalse hms =>
      have hmlt : m < s := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hms
      apply evalCone_wall_collision s m hmlt
        (stepRow rule30Local (L := s + s + 1) r0') (stepRow rule30Local (L := s + s + 1) r1')
      · intro j hj
        unfold stepRow
        dsimp only [r0', r1']
        have h0 := hagree ⟨j.val, by omega⟩ (by dsimp only; omega)
        have h1 := hagree ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
        have h2 := hagree ⟨j.val + 2, by omega⟩ (by dsimp only; omega)
        rw [h0, h1, h2]
      · unfold stepRow rule30Local
        dsimp only [r0']
        have hw : r0 ⟨m + m + 1, by omega⟩ = true := hwall
        have hm1 : r0 ⟨m + m + 1 + 1, by omega⟩ = false :=
          hmoat ⟨m + m + 1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hm2 : r0 ⟨m + m + 1 + 2, by omega⟩ = false :=
          hmoat ⟨m + m + 1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [hw, hm1, hm2]; rfl
      · intro j hlo hhi
        unfold stepRow rule30Local
        dsimp only [r0']
        have hm0 : r0 ⟨j.val, by omega⟩ = false :=
          hmoat ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hm1 : r0 ⟨j.val + 1, by omega⟩ = false :=
          hmoat ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hm2 : r0 ⟨j.val + 2, by omega⟩ = false :=
          hmoat ⟨j.val + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [hm0, hm1, hm2]; rfl

/-- Constructively find the LARGEST index `m : Fin t` with `u m = true`, if any exists. -/
private def findMaxTrue : {t : Nat} → (Fin t → Bool) → Option (Fin t)
  | 0, _ => none
  | t + 1, u =>
    if u ⟨t, Nat.lt_succ_self t⟩ then some ⟨t, Nat.lt_succ_self t⟩
    else match findMaxTrue (fun i : Fin t => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
         | none => none
         | some m => some ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩

private theorem findMaxTrue_none_iff {t : Nat} (u : Fin t → Bool) :
    findMaxTrue u = none → ∀ i : Fin t, u i = false := by
  induction t with
  | zero => intro _ i; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ m ih =>
    intro hnone i
    unfold findMaxTrue at hnone
    cases hlast : u ⟨m, Nat.lt_succ_self m⟩ with
    | true =>
      rw [hlast, if_pos rfl] at hnone
      exact False.elim (Option.noConfusion hnone)
    | false =>
      rw [hlast, if_neg Bool.false_ne_true] at hnone
      cases hrec : findMaxTrue (fun j : Fin m => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | some k =>
        rw [hrec] at hnone
        exact False.elim (Option.noConfusion hnone)
      | none =>
        cases (inferInstance : Decidable (i.val = m)) with
        | isTrue him =>
          have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
          rw [hi, hlast]
        | isFalse him =>
          have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) him
          have h := ih (fun j : Fin m => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hrec ⟨i.val, hlt⟩
          have hi : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i := Fin.ext rfl
          rw [hi] at h; exact h

private theorem findMaxTrue_some_spec {t : Nat} (u : Fin t → Bool) (m : Fin t) :
    findMaxTrue u = some m →
    u m = true ∧ ∀ i : Fin t, m.val < i.val → u i = false := by
  induction t with
  | zero => intro _; exact False.elim (Nat.not_lt_zero _ m.isLt)
  | succ n ih =>
    intro hsome
    unfold findMaxTrue at hsome
    cases hlast : u ⟨n, Nat.lt_succ_self n⟩ with
    | true =>
      rw [hlast, if_pos rfl] at hsome
      have hm : m = ⟨n, Nat.lt_succ_self n⟩ := Option.some.inj hsome.symm
      rw [hm]
      exact ⟨hlast, fun i hi => False.elim (by have := i.isLt; dsimp only at hi; omega)⟩
    | false =>
      rw [hlast, if_neg Bool.false_ne_true] at hsome
      cases hrec : findMaxTrue (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | none =>
        rw [hrec] at hsome
        exact False.elim (Option.noConfusion hsome)
      | some k =>
        rw [hrec] at hsome
        have hm : m = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Option.some.inj hsome.symm
        rcases ih (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) k hrec with ⟨hk, hgt⟩
        rw [hm]
        refine ⟨hk, ?_⟩
        intro i hi
        cases (inferInstance : Decidable (i.val = n)) with
        | isTrue hin =>
          have hif : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
          rw [hif, hlast]
        | isFalse hin =>
          have hilt : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hin
          have h1 := hgt ⟨i.val, hilt⟩ hi
          have hif : (⟨i.val, Nat.lt_succ_of_lt hilt⟩ : Fin (n + 1)) = i := Fin.ext rfl
          rw [hif] at h1; exact h1

/-- **LANDMARK 5A (Exact Rightmost-Bit Sensitivity Theorem for `t`-Step Rule 30, ALL `t ≥ 1`)**:
    On `patRow t u b = (0, u_0, 0, u_1, ..., 0, u_{t-1}, b)`:
    - If `u = (false, ..., false)`: flipping `b` ALWAYS flips the output (`XOR = true`).
    - If ANY `u_i = true`: the rightmost `true` wall absorbs `b`, so `evalCone (patRow t u false) =
      evalCone (patRow t u true)` (`XOR = false`)! -/
theorem rule30_pat_rightmost_collision_universal (t : Nat) (u : Fin t → Bool) :
    xor (evalCone rule30Local t (patRow t u false))
        (evalCone rule30Local t (patRow t u true)) =
    match findMaxTrue u with | none => true | some _ => false := by
  cases hmax : findMaxTrue u with
  | none =>
    have hall : u = (fun _ => false) := by funext i; exact findMaxTrue_none_iff u hmax i
    rw [hall, evalCone_patRow_allZero t false, evalCone_patRow_allZero t true]
    rfl
  | some m =>
    rcases findMaxTrue_some_spec u m hmax with ⟨hm, hgt⟩
    have heq : evalCone rule30Local t (patRow t u false) =
        evalCone rule30Local t (patRow t u true) := by
      apply evalCone_wall_collision t m m.isLt (patRow t u false) (patRow t u true)
      · intro j hj
        unfold patRow
        have hn : ¬ (j.val = t + t) := by omega
        rw [if_neg hn, if_neg hn]
      · unfold patRow
        have hn : ¬ (m.val + m.val + 1 = t + t) := by have := m.isLt; omega
        rw [if_neg hn, isOddDiv2_double_succ m.val]
        dsimp only
        rw [dif_pos m.isLt]
        exact hm
      · intro j hlo hhi
        unfold patRow
        have hn : ¬ (j.val = t + t) := by omega
        rw [if_neg hn]
        cases hodd : isOddDiv2 j.val with
        | none => rfl
        | some k =>
          dsimp only
          have hjeq := isOddDiv2_some_eq hodd
          have hklt : k < t := by omega
          rw [dif_pos hklt]
          exact hgt ⟨k, hklt⟩ (by dsimp only; omega)
    rw [heq]
    cases evalCone rule30Local t (patRow t u true) <;> rfl

/-- Helper: XOR of `f` over all `2^t` Boolean cubes when `f` equals `true` at the UNIQUE point `0`. -/
private theorem dk_eq_true_of_unique_zero :
    ∀ (t : Nat) (g : (Fin t → Bool) → Bool),
      (∀ u : Fin t → Bool, g u = match findMaxTrue u with | none => true | some _ => false) →
      DK t g (fun _ => false) (fun _ => true) = true
  | 0, g, hg => by
    unfold DK
    rw [hg Fin.elim0]
    rfl
  | t + 1, g, hg => by
    have hcons_false : ∀ (u' : Fin t → Bool),
        (match findMaxTrue (gCons false u') with | none => true | some _ => false) =
        (match findMaxTrue u' with | none => true | some _ => false) := by
      intro u'
      cases h1 : findMaxTrue (gCons false u') with
      | none =>
        have hall := findMaxTrue_none_iff _ h1
        cases h2 : findMaxTrue u' with
        | none => rfl
        | some m =>
          have hm := (findMaxTrue_some_spec u' m h2).1
          have hz := hall ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩
          change u' m = false at hz
          rw [hm] at hz; exact False.elim (Bool.noConfusion hz)
      | some m =>
        have hm := (findMaxTrue_some_spec _ m h1).1
        cases h2 : findMaxTrue u' with
        | some _ => rfl
        | none =>
          have hall := findMaxTrue_none_iff u' h2
          cases hmv : m.val with
          | zero =>
            have hm0 : m = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext hmv
            rw [hm0] at hm; exact False.elim (Bool.noConfusion hm)
          | succ k =>
            have hmlt := m.isLt; rw [hmv] at hmlt
            have hk : k < t := Nat.lt_of_succ_lt_succ hmlt
            have hmk : m = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hmv
            rw [hmk] at hm
            change u' ⟨k, hk⟩ = true at hm
            rw [hall ⟨k, hk⟩] at hm; exact False.elim (Bool.noConfusion hm)
    have hcons_true : ∀ (u' : Fin t → Bool),
        (match findMaxTrue (gCons true u') with | none => true | some _ => false) = false := by
      intro u'
      cases h1 : findMaxTrue (gCons true u') with
      | some _ => rfl
      | none =>
        have h0 := findMaxTrue_none_iff _ h1 ⟨0, Nat.zero_lt_succ t⟩
        exact False.elim (Bool.noConfusion h0)
    unfold DK
    have hleft : DK t (fun v => g (gCons false v)) (fun _ => false) (fun _ => true) = true := by
      apply dk_eq_true_of_unique_zero t (fun v => g (gCons false v))
      intro v
      rw [hg (gCons false v)]
      have hc := hcons_false v
      cases h1 : findMaxTrue (gCons false v) <;> cases h2 : findMaxTrue v <;>
        rw [h1, h2] at hc <;> exact hc
    have hright : DK t (fun v => g (gCons true v)) (fun _ => false) (fun _ => true) = false := by
      have hz : (fun v : Fin t → Bool => g (gCons true v)) = (fun _ => false) := by
        funext v
        rw [hg (gCons true v)]
        have hc := hcons_true v
        cases h1 : findMaxTrue (gCons true v) <;> rw [h1] at hc <;> exact hc
      rw [hz]
      have hdkz : ∀ (m : Nat) (a b : Fin m → Bool), DK m (fun _ => false) a b = false := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro a b; unfold DK; dsimp only
          rw [ihr _ _]; rfl
      exact hdkz t _ _
    have htailF : gTail (fun _ : Fin (t + 1) => false) = (fun _ : Fin t => false) := rfl
    have htailT : gTail (fun _ : Fin (t + 1) => true) = (fun _ : Fin t => true) := rfl
    change xor (DK t (fun v => g (gCons false v)) (gTail (fun _ => false)) (gTail (fun _ => true)))
               (DK t (fun v => g (gCons true v)) (gTail (fun _ => false)) (gTail (fun _ => true))) = true
    rw [htailF, htailT, hleft, hright]
    rfl

/-- Helper: peeling the LAST coordinate of `DK (t + 1)` (`Fin (t + 1)` -> `Fin t` + last bit `b`). -/
private theorem dk_peel_last :
    ∀ (t : Nat) (f : (Fin (t + 1) → Bool) → Bool) (a b : Fin (t + 1) → Bool),
      DK (t + 1) f a b =
      DK t (fun u : Fin t → Bool =>
        xor (f (fun j => if h : j.val < t then u ⟨j.val, h⟩ else a ⟨t, Nat.lt_succ_self t⟩))
            (f (fun j => if h : j.val < t then u ⟨j.val, h⟩ else b ⟨t, Nat.lt_succ_self t⟩)))
        (fun i : Fin t => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin t => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  | 0, f, a, b => by
    dsimp only [DK]
    have h1 : (fun j : Fin 1 => if h : j.val < 0 then Fin.elim0 ⟨j.val, h⟩ else a ⟨0, Nat.zero_lt_one⟩) =
        gCons (gHead a) Fin.elim0 := by
      funext j
      cases hj : j.val with
      | zero =>
        rw [dif_neg (Nat.not_lt_zero 0)]
        have hjeq : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hj
        rw [hjeq]; rfl
      | succ k => exact False.elim (by have := j.isLt; omega)
    have h2 : (fun j : Fin 1 => if h : j.val < 0 then Fin.elim0 ⟨j.val, h⟩ else b ⟨0, Nat.zero_lt_one⟩) =
        gCons (gHead b) Fin.elim0 := by
      funext j
      cases hj : j.val with
      | zero =>
        rw [dif_neg (Nat.not_lt_zero 0)]
        have hjeq : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hj
        rw [hjeq]; rfl
      | succ k => exact False.elim (by have := j.isLt; omega)
    rw [h1, h2]
  | t + 1, f, a, b => by
    change xor (DK (t + 1) (fun v => f (gCons (gHead a) v)) (gTail a) (gTail b))
               (DK (t + 1) (fun v => f (gCons (gHead b) v)) (gTail a) (gTail b)) = _
    rw [dk_peel_last t (fun v => f (gCons (gHead a) v)) (gTail a) (gTail b),
        dk_peel_last t (fun v => f (gCons (gHead b) v)) (gTail a) (gTail b)]
    change xor _ _ =
      xor (DK t (fun u' => xor _ _) _ _) (DK t (fun u' => xor _ _) _ _)
    have hconsEq : ∀ (x : Bool) (u' : Fin t → Bool) (z : Bool),
        gCons x (fun j : Fin (t + 1) => if h : j.val < t then u' ⟨j.val, h⟩ else z) =
        (fun j : Fin (t + 2) => if h : j.val < t + 1 then gCons x u' ⟨j.val, h⟩ else z) := by
      intro x u' z; funext j
      cases hj : j.val with
      | zero =>
        rw [dif_pos (Nat.zero_lt_succ t)]
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hjeq]; rfl
      | succ k =>
        have hjeq : j = ⟨k + 1, by have := j.isLt; omega⟩ := Fin.ext hj
        rw [hjeq]
        cases (inferInstance : Decidable (k < t)) with
        | isTrue hkt =>
          have hlt : k + 1 < t + 1 := Nat.succ_lt_succ hkt
          rw [dif_pos hlt]
          change (if h : k < t then u' ⟨k, h⟩ else z) = u' ⟨k, hkt⟩
          rw [dif_pos hkt]
        | isFalse hkt =>
          have hlt : ¬ (k + 1 < t + 1) := by omega
          rw [dif_neg hlt]
          change (if h : k < t then u' ⟨k, h⟩ else z) = z
          rw [dif_neg hkt]
    congr 1
    · congr 1; funext u'
      dsimp only [gTail, gHead]
      rw [hconsEq (a ⟨0, Nat.zero_lt_succ (t + 1)⟩) u' (a ⟨t + 1, Nat.lt_succ_self (t + 1)⟩),
          hconsEq (a ⟨0, Nat.zero_lt_succ (t + 1)⟩) u' (b ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)]
    · congr 1; funext u'
      dsimp only [gTail, gHead]
      rw [hconsEq (b ⟨0, Nat.zero_lt_succ (t + 1)⟩) u' (a ⟨t + 1, Nat.lt_succ_self (t + 1)⟩),
          hconsEq (b ⟨0, Nat.zero_lt_succ (t + 1)⟩) u' (b ⟨t + 1, Nat.lt_succ_self (t + 1)⟩)]

/-- **LANDMARK 5B (Universal `DK (t + 1) = true` & Non-Factorizability of `t`-Step Rule 30, ALL `t ≥ 1`)**:
    For **EVERY** `t : Nat` (so EVERY `k = t + 1 ≥ 1`, and for `t ≥ 1` EVERY `k ≥ 2`!),
    `DK (t + 1) (rule30Pat t) (fun _ => ⟨0, by omega⟩) (fun _ => ⟨1, by omega⟩) = true`,
    hence `¬ IsNOFkFactorizable (rule30Pat t)`! -/
theorem rule30_pat_DK_true_all_t (t : Nat) :
    DK (t + 1) (rule30Pat t) (fun _ => (⟨0, by omega⟩ : Fin 2))
                             (fun _ => (⟨1, by omega⟩ : Fin 2)) = true := by
  let φBool : (Fin (t + 1) → Bool) → Bool := fun v =>
    evalCone rule30Local t (patRow t (fun i : Fin t => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                      (v ⟨t, Nat.lt_succ_self t⟩))
  have hnat : ∀ {k : Nat} (g : (Fin k → Bool) → Bool) (a b : Fin k → Fin 2),
      DK k (fun v : Fin k → Fin 2 => g (fun j => decide ((v j).val = 1))) a b =
      DK k g (fun j => decide ((a j).val = 1)) (fun j => decide ((b j).val = 1)) := by
    intro k
    induction k with
    | zero =>
      intro g a b; unfold DK
      have he0 : (fun j : Fin 0 => decide ((@Fin.elim0 (Fin 2) j).val = 1)) = Fin.elim0 := by
        funext i; exact False.elim (Nat.not_lt_zero _ i.isLt)
      exact congrArg g he0
    | succ m ih =>
      intro g a b; unfold DK
      have h1 : (fun v : Fin m → Fin 2 => g (fun j => decide ((gCons (gHead a) v j).val = 1))) =
          (fun v : Fin m → Fin 2 => g (gCons (decide ((gHead a).val = 1)) (fun j => decide ((v j).val = 1)))) := by
        funext v; congr 1; funext j
        cases hj : j.val with
        | zero => have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj; rw [hjeq]; rfl
        | succ r =>
          have hjlt := j.isLt; rw [hj] at hjlt
          have hjeq : j = ⟨r + 1, hjlt⟩ := Fin.ext hj; rw [hjeq]; rfl
      have h2 : (fun v : Fin m → Fin 2 => g (fun j => decide ((gCons (gHead b) v j).val = 1))) =
          (fun v : Fin m → Fin 2 => g (gCons (decide ((gHead b).val = 1)) (fun j => decide ((v j).val = 1)))) := by
        funext v; congr 1; funext j
        cases hj : j.val with
        | zero => have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj; rw [hjeq]; rfl
        | succ r =>
          have hjlt := j.isLt; rw [hj] at hjlt
          have hjeq : j = ⟨r + 1, hjlt⟩ := Fin.ext hj; rw [hjeq]; rfl
      rw [h1, h2, ih (fun v => g (gCons (decide ((gHead a).val = 1)) v)) (gTail a) (gTail b),
          ih (fun v => g (gCons (decide ((gHead b).val = 1)) v)) (gTail a) (gTail b)]
      rfl
  have hconv : rule30Pat t = fun v : Fin (t + 1) → Fin 2 => φBool (fun j => decide ((v j).val = 1)) := rfl
  rw [hconv, hnat φBool]
  have h0 : (fun _ : Fin (t + 1) => decide (((⟨0, by omega⟩ : Fin 2)).val = 1)) = (fun _ => false) := rfl
  have h1 : (fun _ : Fin (t + 1) => decide (((⟨1, by omega⟩ : Fin 2)).val = 1)) = (fun _ => true) := rfl
  rw [h0, h1, dk_peel_last t φBool (fun _ => false) (fun _ => true)]
  apply dk_eq_true_of_unique_zero t
  intro u
  have heqF : (fun i : Fin t =>
      if h : i.val < t then u ⟨i.val, h⟩ else false) = u := by
    funext i; rw [dif_pos i.isLt]
  have heqT : (fun i : Fin t =>
      if h : i.val < t then u ⟨i.val, h⟩ else true) = u := by
    funext i; rw [dif_pos i.isLt]
  have hlastF : (if h : t < t then u ⟨t, h⟩ else false) = false := dif_neg (Nat.lt_irrefl t)
  have hlastT : (if h : t < t then u ⟨t, h⟩ else true) = true := dif_neg (Nat.lt_irrefl t)
  dsimp only [φBool]
  rw [heqF, heqT, hlastF, hlastT]
  exact rule30_pat_rightmost_collision_universal t u

theorem rule30_all_k_not_nofk (t : Nat) :
    ¬ IsNOFkFactorizable (rule30Pat t) := by
  intro hfac
  have hzero := (nofk_factorizable_iff_DK_zero (⟨0, by omega⟩ : Fin 2) t (rule30Pat t)).mp hfac
    (fun _ => ⟨0, by omega⟩) (fun _ => ⟨1, by omega⟩)
  rw [rule30_pat_DK_true_all_t t] at hzero
  exact Bool.noConfusion hzero

/-- **LANDMARK 6 (Unconditional Exponential `(t + 1)`-Party NOF / Gowers-`U^{t+1}` Lower Bound
    for `t`-Step Rule 30, ALL `t ≥ 1` and ALL `n : Nat`)**:
    For EVERY `t ≥ 1` (`k = t + 1 ≥ 2`), EVERY `n R : Nat`, and EVERY bounded `(t + 1)`-party
    NOF decomposition `D` of the `n`-fold tensor power of `sgnBool ∘ rule30Pat t`:
    $$((2^{t + 1})^2)^n \le W(D)^{2^{t + 1}} \cdot ((2^{t + 1})^2 - 2)^n.$$ -/
theorem rule30_all_k_exp_nof_lower_bound (t n R : Nat)
    (D : NOFkDecomp (t + 1) (2 ^ n) (tensorPowK (fun v => sgnBool (rule30Pat t v)) n) R) :
    intPow (intPow (intPow (2 : Int) (t + 1)) 2) n ≤
    intPow (nofkWeight D) (2 ^ (t + 1)) *
      intPow (intPow (intPow (2 : Int) (t + 1)) 2 - 2) n := by
  have hlt : cubeNormSumK (t + 1) 2 (fun v => sgnBool (rule30Pat t v)) ≤
      intPow (intPow (2 : Int) (t + 1)) 2 - 2 := by
    have h := DK_nonzero_implies_cubeNormSumK_lt (rule30Pat t) (rule30_pat_DK_true_all_t t)
    change cubeNormSumK (t + 1) 2 (fun v => sgnBool (rule30Pat t v)) + 2 ≤
      intPow (intPow (2 : Int) (t + 1)) 2 at h
    omega
  have hmain := nofk_decomp_exp_lower_bound (m := t) (M := 2)
    (Φ := fun v => sgnBool (rule30Pat t v)) (fun v => sgnBool_mul_self _) n R D
  have hnn : 0 ≤ cubeNormSumK (t + 1) 2 (fun v => sgnBool (rule30Pat t v)) :=
    cubeNormSumK_nonneg t 2 (fun v => sgnBool (rule30Pat t v))
  have hpow_le : intPow (cubeNormSumK (t + 1) 2 (fun v => sgnBool (rule30Pat t v))) n ≤
      intPow (intPow (intPow (2 : Int) (t + 1)) 2 - 2) n := by
    clear hmain D
    induction n with
    | zero => exact Int.le_refl 1
    | succ r ih =>
      simp only [intPow]
      have hpos : 0 ≤ intPow (cubeNormSumK (t + 1) 2 (fun v => sgnBool (rule30Pat t v))) r := by
        clear ih
        induction r with
        | zero => exact Int.ofNat_nonneg 1
        | succ q ihq => simp only [intPow]; exact Int.mul_nonneg ihq hnn
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih hnn)
        (Int.mul_le_mul_of_nonneg_left hlt (Int.le_trans hpos ih))
  have hW_nn : 0 ≤ intPow (nofkWeight D) (2 ^ (t + 1)) := by
    have hw : 0 ≤ nofkWeight D := by
      unfold nofkWeight
      exact sumFin_nonneg (fun r => Int.ofNat_nonneg _)
    clear hmain hpow_le hlt hnn
    induction (2 ^ (t + 1)) with
    | zero => exact Int.ofNat_nonneg 1
    | succ q ihq => simp only [intPow]; exact Int.mul_nonneg ihq hw
  exact Int.le_trans hmain (Int.mul_le_mul_of_nonneg_left hpow_le hW_nn)

/-- Explicit `t = 2` (`k = 3`, 3-party NOF) exponential lower bound: `64^n ≤ W(D)^8 · 62^n`!
    (Sharply contrasting with `rule30_step1_nof3_collapse`: at `t = 1`, 3-party NOF collapses to Rank 1!) -/
theorem rule30_step2_nof3_exp_lower_bound (n R : Nat)
    (D : NOFkDecomp 3 (2 ^ n) (tensorPowK (fun v => sgnBool (rule30Pat 2 v)) n) R) :
    intPow 64 n ≤ intPow (nofkWeight D) 8 * intPow 62 n :=
  rule30_all_k_exp_nof_lower_bound 2 n R D

/-- Explicit `t = 3` (`k = 4`, 4-party NOF) exponential lower bound: `256^n ≤ W(D)^16 · 254^n`! -/
theorem rule30_step3_nof4_exp_lower_bound (n R : Nat)
    (D : NOFkDecomp 4 (2 ^ n) (tensorPowK (fun v => sgnBool (rule30Pat 3 v)) n) R) :
    intPow 256 n ≤ intPow (nofkWeight D) 16 * intPow 254 n :=
  rule30_all_k_exp_nof_lower_bound 3 n R D

/-! ## Part 6: Linear Rule 90 All-$t$ All-$k$ Collapse vs. Rule 30 Boundary (Landmark 7) -/

/-- Exact `𝔽₂`-additivity of `t`-step Rule 90 (`evalCone rule90Local t (u ⊕ v) = F(u) ⊕ F(v)`). -/
theorem rule90_cone_xor_additive :
    ∀ (t : Nat) (u v : Fin (t + t + 1) → Bool),
      evalCone rule90Local t (fun j => xor (u j) (v j)) =
      xor (evalCone rule90Local t u) (evalCone rule90Local t v)
  | 0, u, v => rfl
  | t + 1, u, v => by
    simp only [evalCone]
    have hstep : stepRow rule90Local (L := t + t + 1)
        (fun j => xor (u ⟨j.val, by have := j.isLt; omega⟩) (v ⟨j.val, by have := j.isLt; omega⟩)) =
        fun j => xor (stepRow rule90Local (L := t + t + 1) (fun i => u ⟨i.val, by have := i.isLt; omega⟩) j)
                     (stepRow rule90Local (L := t + t + 1) (fun i => v ⟨i.val, by have := i.isLt; omega⟩) j) := by
      funext j
      unfold stepRow rule90Local
      dsimp only
      cases u ⟨j.val, by have := j.isLt; omega⟩ <;> cases v ⟨j.val, by have := j.isLt; omega⟩ <;>
        cases u ⟨j.val + 2, by have := j.isLt; omega⟩ <;> cases v ⟨j.val + 2, by have := j.isLt; omega⟩ <;> rfl
    rw [hstep]
    exact rule90_cone_xor_additive t _ _

/-- Any `𝔽₂`-linear function on `Fin (m + 2) → Bool` (`k ≥ 2`) has `DK (m + 2) ≡ false`! -/
theorem dk_zero_of_xor_additive {m : Nat} (f : (Fin (m + 2) → Bool) → Bool)
    (hadd : ∀ u v, f (fun j => xor (u j) (v j)) = xor (f u) (f v))
    (a b : Fin (m + 2) → Bool) :
    DK (m + 2) f a b = false := by
  have hfac : IsNOFkFactorizable f := by
    let g0 : (Fin (m + 2) → Bool) → Bool := fun u =>
      f (fun j => if j.val = 0 then u j else false)
    let g1 : (Fin (m + 2) → Bool) → Bool := fun u =>
      f (fun j => if j.val = 0 then false else u j)
    let G : (j : Fin (m + 2)) → (Fin (m + 2) → Bool) → Bool := fun j u =>
      if j.val = 0 then g1 u else if j.val = 1 then g0 u else false
    refine ⟨G, ?_, ?_⟩
    · intro j u v huv
      dsimp only [G, g0, g1]
      cases (inferInstance : Decidable (j.val = 0)) with
      | isTrue hj0 =>
        rw [if_pos hj0, if_pos hj0]
        congr 1; funext i
        cases (inferInstance : Decidable (i.val = 0)) with
        | isTrue hi0 => rw [if_pos hi0, if_pos hi0]
        | isFalse hi0 =>
          rw [if_neg hi0, if_neg hi0]
          exact huv i (fun heq => hi0 ((congrArg Fin.val heq).trans hj0))
      | isFalse hj0 =>
        rw [if_neg hj0, if_neg hj0]
        cases (inferInstance : Decidable (j.val = 1)) with
        | isTrue hj1 =>
          rw [if_pos hj1, if_pos hj1]
          congr 1; funext i
          cases (inferInstance : Decidable (i.val = 0)) with
          | isFalse hi0 => rw [if_neg hi0, if_neg hi0]
          | isTrue hi0 =>
            rw [if_pos hi0, if_pos hi0]
            exact huv i (fun heq => Nat.zero_ne_one (hi0.symm.trans ((congrArg Fin.val heq).trans hj1)))
        | isFalse hj1 => rw [if_neg hj1, if_neg hj1]
    · intro u
      have hsplit : u = fun j => xor (if j.val = 0 then u j else false)
                                     (if j.val = 0 then false else u j) := by
        funext j
        cases (inferInstance : Decidable (j.val = 0)) with
        | isTrue hj0 => rw [if_pos hj0, if_pos hj0]; cases u j <;> rfl
        | isFalse hj0 => rw [if_neg hj0, if_neg hj0]; cases u j <;> rfl
      have hf : f u = xor (g0 u) (g1 u) := by
        conv => lhs; rw [hsplit]
        exact hadd _ _
      rw [hf, xorFin_cons, xorFin_cons]
      have hG0 : G ⟨0, by omega⟩ u = g1 u := rfl
      have hG1 : G ⟨1, by omega⟩ u = g0 u := rfl
      have hrest : (fun i : Fin m => G ⟨i.val + 1 + 1, by omega⟩ u) = (fun _ => false) := by
        funext i
        dsimp only [G]
        have hn0 : ¬ (i.val + 1 + 1 = 0) := by omega
        have hn1 : ¬ (i.val + 1 + 1 = 1) := by omega
        rw [if_neg hn0, if_neg hn1]
      rw [hG0, hG1, hrest, xorFin_false]
      cases g0 u <;> cases g1 u <;> rfl
  exact (nofk_factorizable_iff_DK_zero false (m + 1) f).mp hfac a b

private theorem dk_cast_len {k1 k2 : Nat} (h : k1 = k2) (f : (Fin k1 → Bool) → Bool)
    (a b : Fin k1 → Bool) :
    DK k1 f a b =
    DK k2 (fun u => f (fun j => u ⟨j.val, h ▸ j.isLt⟩))
      (fun j => a ⟨j.val, h.symm ▸ j.isLt⟩) (fun j => b ⟨j.val, h.symm ▸ j.isLt⟩) := by
  subst h; rfl

/-- **LANDMARK 7 (Complete Reducibility vs. Irreducibility Phase Transition: Rule 90 vs. Rule 30)**:
    1. **Linear Rule 90**: collapses to `(t + t + 1)`-party NOF Rank 1 for ALL `t ≥ 1` (`DK ≡ false`).
    2. **Rule 30 Reducible Side**:
       - EVERY right light-cone diagonal `d : Nat` of single-`1` Rule 30 has exact $O(1)$ power-of-2
         periodicity `rightDiag d (t + 2^d) = rightDiag d t` for ALL `t : Nat` (ZERO preperiod!);
       - At `t = 1` step, Rule 30 collapses to 3-party NOF Rank 1 (`DK 3 ≡ false`);
       - At EVERY `t ≥ 1`, the full `(t + t + 1)`-variable cone collapses to `(t + t + 1)`-party NOF Rank 1.
    3. **Rule 30 Irreducible Side**:
       - For EVERY `t : Nat` (`k = t + 1`), `t`-step Rule 30 SHATTERS `(t + 1)`-party NOF
         (`DK (t + 1) = true`, `¬ IsNOFkFactorizable`) with unconditional exponential Gowers-`U^{t+1}`
         lower bound `((2^(t+1))^2)^n ≤ W(D)^{2^(t+1)} · ((2^(t+1))^2 - 2)^n` for ALL `n : Nat`! -/
theorem rule90_vs_rule30_all_k_phase_transition :
    (∀ t : Nat, 1 ≤ t →
      IsNOFkFactorizable (evalCone rule90Local t) ∧
      ∀ a b, DK (t + t + 1) (evalCone rule90Local t) a b = false) ∧
    (∀ d t : Nat, rightDiag d (t + 2 ^ d) = rightDiag d t) ∧
    (∀ t : Nat, 1 ≤ t → IsNOFkFactorizable (evalCone rule30Local t)) ∧
    (∀ t : Nat, ¬ IsNOFkFactorizable (rule30Pat t)) ∧
    (∀ (t n R : Nat)
      (D : NOFkDecomp (t + 1) (2 ^ n) (tensorPowK (fun v => sgnBool (rule30Pat t v)) n) R),
      intPow (intPow (intPow (2 : Int) (t + 1)) 2) n ≤
      intPow (nofkWeight D) (2 ^ (t + 1)) * intPow (intPow (intPow (2 : Int) (t + 1)) 2 - 2) n) := by
  refine ⟨?_, rule30_rightDiag_period_pow2, fun t ht => (rule30_full_cone_collapse t ht).1,
          rule30_all_k_not_nofk, rule30_all_k_exp_nof_lower_bound⟩
  intro t ht
  cases t with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
  | succ m =>
    have hdk : ∀ a b, DK ((m + 1) + (m + 1) + 1) (evalCone rule90Local (m + 1)) a b = false := by
      have heq : (m + 1) + (m + 1) + 1 = (m + m + 1) + 2 := by omega
      intro a b
      rw [dk_cast_len heq (evalCone rule90Local (m + 1)) a b]
      apply dk_zero_of_xor_additive
      intro u v
      exact rule90_cone_xor_additive (m + 1) _ _
    exact ⟨(nofk_factorizable_iff_DK_zero false ((m + 1) + (m + 1)) (evalCone rule90Local (m + 1))).mpr hdk, hdk⟩

end Rule30Boundary
end TetrahedralSkewBraces
