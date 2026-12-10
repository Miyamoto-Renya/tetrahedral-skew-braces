import TetrahedralSkewBraces.SpinorNOF.GaugeNOF

/-!
# Average-Case, Sparsity & Symmetry-Free Reynolds-Fourier Non-Cauchy–Schwarz Theory

This module pushes the Non-Cauchy–Schwarz 4D Spinor-Gauge Obstruction theory
(`SpinorGaugeNOF`) past pointwise symmetry defects to **global average-case**,
**unbounded $\ell_0$-sparsity**, and **completely symmetry-free Reynolds-Fourier** theorems
for arbitrary (non-equivariant!) $k$-party NOF decompositions — with **ZERO Cauchy–Schwarz**,
**ZERO $1/2^k$ exponent loss**, **ZERO real analysis**, and **ZERO `Classical.choice`**.

## Five Core Universal Engines

1. **Constructive Pure-`Nat` $k$-Variable AM–GM Inequality (`amgm_nat_prod_le_sum_pow`)**:
   Proved from scratch in pure `Nat` via Cauchy forward-backward induction (doubling + exact
   denominator-free step-down `k + 1 → k`, zero Mathlib, zero real numbers):
   $$k \cdot \prod_{j=0}^{k-1} a_j \le \sum_{j=0}^{k-1} a_j^k \qquad (\forall k \ge 1,\; a : \mathrm{Fin}\; k \to \mathbb{N}).$$

2. **Symmetry-Free Universal Reynolds-Spinor Vanishing & Canonical Gauge-Breaking Decomposition
   (`nonEquiv_player_reynolds_spinor_vanishes`, `nonEquiv_player_canonical_decomp`,
   `nonEquiv_bosShadow_anomalyDiff_vanishes`)**:
   For **EVERY COMPLETELY ARBITRARY (ZERO SYMMETRY! UNBOUNDED!)** NOF player $F_j : G^k \to \mathbb{Z}$
   ignoring coordinate $j$, at ANY punctured-obstructed tuple $v$:
   $$\sum_{g \in G} (-1)^{\Omega_g^{(-j)}(v)}\, F_j(g \cdot v) = 0.$$
   Moreover, $F_j$ canonically splits as $|G|\,F_j = \Pi_j^{\mathrm{bos}} F_j + R_j$, where the
   bosonic Reynolds shadow $\prod_j \Pi_j^{\mathrm{bos}} F_j$ of EVERY arbitrary NOF cylinder is
   **100% annihilated** by every global anomaly difference $\Delta_h(f)(v) := f(v) - f(h \cdot v)$,
   while every spinorial target satisfies $\Delta_h(\Psi)(v) = 2 \cdot \Psi(v)$.

3. **Global $\ell_k$-Average Non-CS $+k$-Exponent Amplification (`nonCS_avg_lk_defect_exp_k`,
   `nonCS_avg_lk_mean_scaled_exp_k`, `nonCS_avg_mixed_bosonic_spinorial_tradeoff`)**:
   Across ANY family of $N$ all-punctured-obstructed tuples $v_0, \dots, v_{N-1}$, completely
   eliminating pointwise defect bounds (players may cheat arbitrarily on individual points!):
   - Pure $\ell_k$-mean: $(2 M)^k \cdot |\sum_t \Psi(v_t)| \le W(D) \cdot N \cdot \bar{\delta}^k$.
   - Global average mixed bosonic + spinorial tradeoff (zero pointwise bound on EITHER type!):
     $$2 \cdot 2^k \cdot \Bigl|\sum_{t=0}^{N-1} T(v_t)\Bigr| \le 2^k \cdot N \cdot W_B(D) \cdot \bar{\delta}_B + 2 \cdot N \cdot W_S(D) \cdot \bar{\delta}_S^k.$$

4. **Unbounded $\ell_0$-Sparsity Rank Lower Bound (`nonCS_unbounded_sparsity_rank_lower_bound`)**:
   With **ZERO amplitude bound and ZERO $\ell_1$ weight bound** (cheating players may take
   arbitrarily huge integer values!), if a completely arbitrary rank-$R$ NOF decomposition
   represents $T$ with $T(v_t) \neq 0$ for all $t \in \mathrm{Fin}\; N$, and each cylinder has
   at least one player breaking gauge symmetry on $\le s$ of the $N$ tuples, then $N \le R \cdot s$.

5. **Multi-Orbit 4D Spinor State (`multiOrbitSpinorState_isSpinorial`,
   `multiOrbitSpinorState_eval_at_base`)**:
   For ANY $N$ tuples with pairwise disjoint $G$-orbits, the sum of their Reynolds orbit states
   lies in $\mathcal{A}_1^{\mathrm{spin}}(G, k)$ and evaluates with ZERO inter-orbit interference
   at every base tuple $u_t$.

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace SpinorAverageNOF

open SpinorSuperAlgebra
open HigherSpinorNOF
open SpinorGaugeNOF

/-! ## Part 1: Constructive Pure-`Nat` $k$-Variable AM–GM Inequality (Zero Reals, Zero `Classical.choice`) -/

/-- Exact 2-variable `Nat` AM–GM in power form: `4 * (a * b) ≤ (a + b)^2`. -/
theorem amgm_nat_two (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have hexp : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    omega
  rw [hexp]
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue hle =>
    have hdiff : (b - a) * (b - a) + 2 * (a * b) = a * a + b * b := by
      have h1 : b = a + (b - a) := (Nat.add_sub_of_le hle).symm
      generalize hd : b - a = d at h1 ⊢
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
      omega
    omega
  | isFalse hgt =>
    have hle : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le hgt)
    have hdiff : (a - b) * (a - b) + 2 * (a * b) = a * a + b * b := by
      have h1 : a = b + (a - b) := (Nat.add_sub_of_le hle).symm
      generalize hd : a - b = d at h1 ⊢
      rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]
      omega
    omega

/-- Monotonicity of `Nat.pow`: `a ≤ b → a ^ k ≤ b ^ k`. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Strict monotonicity of `Nat.pow` for `k ≥ 1`: `a < b → a ^ (k + 1) < b ^ (k + 1)`. -/
theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) (k : Nat) : a ^ (k + 1) < b ^ (k + 1) := by
  induction k with
  | zero => rw [Nat.pow_one, Nat.pow_one]; exact h
  | succ m ih =>
    rw [Nat.pow_succ a (m + 1), Nat.pow_succ b (m + 1)]
    have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
    have h1 : a ^ (m + 1) * a ≤ a ^ (m + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
    have h2 : (a ^ (m + 1) + 1) * b ≤ b ^ (m + 1) * b := Nat.mul_le_mul_right b ih
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

/-- Constructive `Nat` root comparison (zero `Classical.choice`): `k ≥ 1 → u ^ k ≤ v ^ k → u ≤ v`. -/
theorem nat_le_of_pow_le_pow {u v k : Nat} (hk : 0 < k) (h : u ^ k ≤ v ^ k) : u ≤ v := by
  cases (inferInstance : Decidable (u ≤ v)) with
  | isTrue hle => exact hle
  | isFalse hgt =>
    have hlt : v < u := Nat.lt_of_not_le hgt
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk)
    | succ m =>
      have hpow := nat_pow_lt_pow_left hlt m
      exact False.elim (Nat.not_lt_of_ge h hpow)

/-- Constructive right/left cancellation for `≤` on `Nat` (zero `Classical.choice`). -/
theorem nat_le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue hle => exact hle
  | isFalse hgt =>
    have hlt : b + 1 ≤ a := Nat.lt_of_not_le hgt
    have hmul : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem nat_le_of_mul_le_mul_left' {a b c : Nat} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b] at h
  exact nat_le_of_mul_le_mul_right' h hc

theorem nat_pow_pos {c : Nat} (hc : 0 < c) (k : Nat) : 0 < c ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ c ^ m * c := Nat.mul_le_mul ih hc
    omega

theorem sumFinNat_const {n : Nat} (c : Nat) :
    sumFinNat (n := n) (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih, Nat.add_mul, Nat.one_mul]

theorem sumFinNat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFinNat (fun i => sumFinNat (fun j => f i j)) =
    sumFinNat (fun j => sumFinNat (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    have hz : sumFinNat (n := n) (fun _ => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
    exact hz.symm
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFinNat_add]

theorem sumFinNat_ge_term {n : Nat} (f : Fin n → Nat) (j : Fin n) : f j ≤ sumFinNat f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [sumFinNat]
    cases (inferInstance : Decidable (j.val = m)) with
    | isTrue hjm =>
      have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      rw [hj]; omega
    | isFalse hjm =>
      have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjm
      have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩
      dsimp only at h1
      have heq : (⟨j.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = j := Fin.ext rfl
      rw [heq] at h1; omega

/-- Splitting `prodFinNat` at `k + m`. -/
theorem prodFinNat_add {k m : Nat} (f : Fin (k + m) → Nat) :
    prodFinNat f =
      prodFinNat (fun i : Fin k => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩) *
      prodFinNat (fun j : Fin m => f ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) := by
  induction k with
  | zero =>
    simp only [prodFinNat, Nat.one_mul]
    have heq : (fun j : Fin m => f ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩) =
        (fun j : Fin m => f ⟨j.val, by omega⟩) := by
      funext j; congr 1; apply Fin.ext; exact Nat.zero_add j.val
    have hcast : ∀ {a b : Nat} (h : a = b) (g : Fin a → Nat),
        prodFinNat g = prodFinNat (fun j : Fin b => g ⟨j.val, h ▸ j.isLt⟩) := by
      intro a b h; subst h; intro g; rfl
    rw [heq]
    exact hcast (Nat.zero_add m) f
  | succ t ih =>
    have hsum : t + 1 + m = (t + m) + 1 := by omega
    have hstep : prodFinNat (n := t + 1 + m) f =
        f ⟨0, by omega⟩ * prodFinNat (n := t + m) (fun i => f ⟨i.val + 1, by omega⟩) := by
      have hgen : ∀ {a b : Nat} (h : a = b + 1) (g : Fin a → Nat),
          prodFinNat g = g ⟨0, h ▸ Nat.zero_lt_succ b⟩ *
            prodFinNat (fun i : Fin b => g ⟨i.val + 1, h ▸ Nat.succ_lt_succ i.isLt⟩) := by
        intro a b h; subst h; intro g; rfl
      exact hgen hsum f
    rw [hstep, ih (fun i : Fin (t + m) => f ⟨i.val + 1, by omega⟩)]
    simp only [prodFinNat]
    rw [Nat.mul_assoc]
    congr 1
    congr 1
    have h2 : (fun j : Fin m => f ⟨t + j.val + 1, by omega⟩) =
        (fun j : Fin m => f ⟨t + 1 + j.val, Nat.add_lt_add_left j.isLt (t + 1)⟩) := by
      funext j; congr 1; apply Fin.ext; dsimp only; omega
    exact congrArg prodFinNat h2

/-- Splitting `sumFinNat` at `k + m`. -/
theorem sumFinNat_split_add {k m : Nat} (f : Fin (k + m) → Nat) :
    sumFinNat f =
      sumFinNat (fun i : Fin k => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩) +
      sumFinNat (fun j : Fin m => f ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) := by
  induction m with
  | zero =>
    simp only [sumFinNat, Nat.add_zero]
    rfl
  | succ t ih =>
    change sumFinNat (n := (k + t) + 1) f = _
    simp only [sumFinNat]
    rw [ih (fun i : Fin (k + t) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    dsimp only
    omega

/-- `prodFinNat` at `k + 1` peeled from the right (matching `sumFinNat`). -/
theorem prodFinNat_snoc {k : Nat} (f : Fin (k + 1) → Nat) :
    prodFinNat f =
      prodFinNat (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * f ⟨k, Nat.lt_succ_self k⟩ := by
  have h := prodFinNat_add (k := k) (m := 1) f
  simp only [prodFinNat, Nat.mul_one, Nat.add_zero] at h
  exact h

/-- Power-form AM–GM predicate `P(k)`: `∀ x : Fin k → Nat, k^k * prodFinNat x ≤ (sumFinNat x)^k`. -/
private def AMGMProp (k : Nat) : Prop :=
  ∀ x : Fin k → Nat, k ^ k * prodFinNat x ≤ (sumFinNat x) ^ k

/-- Cauchy doubling step: `AMGMProp k → AMGMProp (k + k)`. -/
private theorem amgm_double {k : Nat} (hk : AMGMProp k) : AMGMProp (k + k) := by
  intro x
  let x1 : Fin k → Nat := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k k)⟩
  let x2 : Fin k → Nat := fun j => x ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
  let P1 := prodFinNat x1
  let P2 := prodFinNat x2
  let S1 := sumFinNat x1
  let S2 := sumFinNat x2
  have hP : prodFinNat x = P1 * P2 := prodFinNat_add x
  have hS : sumFinNat x = S1 + S2 := sumFinNat_split_add x
  have h1 : k ^ k * P1 ≤ S1 ^ k := hk x1
  have h2 : k ^ k * P2 ≤ S2 ^ k := hk x2
  have h2k : k + k = 2 * k := by omega
  have hpow2k : (k + k) ^ (k + k) = 4 ^ k * (k ^ k * k ^ k) := by
    calc (k + k) ^ (k + k)
        = (2 * k) ^ (2 * k) := by rw [h2k]
      _ = ((2 * k) ^ 2) ^ k := by rw [Nat.pow_mul]
      _ = (2 ^ 2 * k ^ 2) ^ k := by rw [Nat.mul_pow]
      _ = (4 * k ^ 2) ^ k := rfl
      _ = 4 ^ k * (k ^ 2) ^ k := Nat.mul_pow 4 (k ^ 2) k
      _ = 4 ^ k * k ^ (2 * k) := by rw [← Nat.pow_mul]
      _ = 4 ^ k * (k ^ k * k ^ k) := by rw [← h2k, Nat.pow_add]
  have h4pow : 4 ^ k * (S1 ^ k * S2 ^ k) ≤ (S1 + S2) ^ (k + k) := by
    calc 4 ^ k * (S1 ^ k * S2 ^ k)
        = (4 * (S1 * S2)) ^ k := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ ((S1 + S2) ^ 2) ^ k := nat_pow_le_pow_left (amgm_nat_two S1 S2) k
      _ = (S1 + S2) ^ (k + k) := by rw [← Nat.pow_mul, ← h2k]
  rw [hP, hS, hpow2k]
  calc 4 ^ k * (k ^ k * k ^ k) * (P1 * P2)
      = 4 ^ k * ((k ^ k * k ^ k) * (P1 * P2)) := Nat.mul_assoc _ _ _
    _ = 4 ^ k * ((k ^ k * P1) * (k ^ k * P2)) := by
        congr 1
        calc (k ^ k * k ^ k) * (P1 * P2)
            = k ^ k * (k ^ k * (P1 * P2)) := Nat.mul_assoc _ _ _
          _ = k ^ k * ((k ^ k * P1) * P2) := by rw [← Nat.mul_assoc (k ^ k) P1 P2]
          _ = k ^ k * ((P1 * k ^ k) * P2) := by rw [Nat.mul_comm (k ^ k) P1]
          _ = k ^ k * (P1 * (k ^ k * P2)) := by rw [Nat.mul_assoc P1 (k ^ k) P2]
          _ = (k ^ k * P1) * (k ^ k * P2) := (Nat.mul_assoc _ _ _).symm
    _ ≤ 4 ^ k * (S1 ^ k * S2 ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ ≤ (S1 + S2) ^ (k + k) := h4pow

/-- Cauchy exact denominator-free downward step in pure `Nat`: `AMGMProp (k + 1) → AMGMProp k`. -/
private theorem amgm_step_down {k : Nat} (hkpos : 0 < k) (hk1 : AMGMProp (k + 1)) : AMGMProp k := by
  intro x
  let S := sumFinNat x
  cases hS : S with
  | zero =>
    have h0 : x ⟨0, hkpos⟩ = 0 := by
      have hle := sumFinNat_ge_term x ⟨0, hkpos⟩
      change x ⟨0, hkpos⟩ ≤ S at hle
      rw [hS] at hle; omega
    have hpz : prodFinNat x = 0 := by
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hkpos)
      | succ m => simp only [prodFinNat]; rw [h0, Nat.zero_mul]
    rw [hpz, Nat.mul_zero]; exact Nat.zero_le _
  | succ s' =>
    have hSpos : 0 < S := by rw [hS]; exact Nat.zero_lt_succ s'
    let y : Fin (k + 1) → Nat := fun j =>
      if hj : j.val < k then k * x ⟨j.val, hj⟩ else S
    have hsumY : sumFinNat y = (k + 1) * S := by
      simp only [sumFinNat]
      have hlast : y ⟨k, Nat.lt_succ_self k⟩ = S := dif_neg (Nat.lt_irrefl k)
      have hpre : (fun i : Fin k => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = (fun i : Fin k => k * x i) := by
        funext i; exact dif_pos i.isLt
      rw [hlast, hpre, sumFinNat_mul_left]
      change k * S + S = (k + 1) * S
      rw [Nat.add_mul, Nat.one_mul]
    have hprodY : prodFinNat y = k ^ k * prodFinNat x * S := by
      rw [prodFinNat_snoc]
      have hlast : y ⟨k, Nat.lt_succ_self k⟩ = S := dif_neg (Nat.lt_irrefl k)
      have hpre : (fun i : Fin k => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = (fun i : Fin k => k * x i) := by
        funext i; exact dif_pos i.isLt
      rw [hlast, hpre, prodFinNat_mul, prodFinNat_const]
    have hmain := hk1 y
    rw [hsumY, hprodY, Nat.mul_pow, Nat.pow_succ S k] at hmain
    have hcancel1 : k ^ k * prodFinNat x * S ≤ S ^ k * S := by
      have hk1pos : 0 < (k + 1) ^ (k + 1) := nat_pow_pos (Nat.zero_lt_succ k) (k + 1)
      exact nat_le_of_mul_le_mul_left' hmain hk1pos
    exact nat_le_of_mul_le_mul_right' hcancel1 hSpos

/-- `AMGMProp (2 ^ e)` holds for all `e : Nat`. -/
private theorem amgm_pow2 (e : Nat) : AMGMProp (2 ^ e) := by
  induction e with
  | zero =>
    intro x
    simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul, prodFinNat, sumFinNat, Nat.zero_add, Nat.mul_one]
    exact Nat.le_refl _
  | succ r ih =>
    have heq : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
    rw [heq]
    exact amgm_double ih

/-- Downward induction from `m` to `k` whenever `0 < k ≤ m`. -/
private theorem amgm_down {k m : Nat} (hkpos : 0 < k) (hle : k ≤ m) (hm : AMGMProp m) : AMGMProp k := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hkpos hle))
  | succ r ih =>
    cases (inferInstance : Decidable (k = r + 1)) with
    | isTrue heq => rw [heq]; exact hm
    | isFalse hne =>
      have hle' : k ≤ r := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne)
      have hrpos : 0 < r := Nat.lt_of_lt_of_le hkpos hle'
      exact ih hle' (amgm_step_down hrpos hm)

/-- **Universal Pure-`Nat` Power-Form AM–GM Inequality (`∀ k ≥ 1`)**:
    `k^k * prodFinNat x ≤ (sumFinNat x)^k`. -/
theorem amgm_nat_power_all {k : Nat} (hk : 0 < k) (x : Fin k → Nat) :
    k ^ k * prodFinNat x ≤ (sumFinNat x) ^ k := by
  have hle : k ≤ 2 ^ k := by
    clear hk x
    induction k with
    | zero => exact Nat.zero_le 1
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := nat_pow_pos (by omega) m
      rw [Nat.pow_succ]; omega
  exact amgm_down hk hle (amgm_pow2 k) x

/-- Helper: `prodFinNat (fun i => a i ^ k) = (prodFinNat a) ^ k`. -/
theorem prodFinNat_pow {n : Nat} (a : Fin n → Nat) (k : Nat) :
    prodFinNat (fun i => a i ^ k) = (prodFinNat a) ^ k := by
  induction n with
  | zero => simp [prodFinNat, Nat.one_pow]
  | succ m ih =>
    simp only [prodFinNat]
    rw [ih (fun i => a i.succ), Nat.mul_pow]

/-- **THEOREM 1 (Universal Pure-`Nat` $k$-Variable AM–GM / $\ell_k$-Product Inequality, `∀ k ≥ 1`)**:
    `k * prodFinNat a ≤ sumFinNat (fun j => a j ^ k)`.
    Proved completely constructively with ZERO Mathlib, ZERO Reals, ZERO `Classical.choice`! -/
theorem amgm_nat_prod_le_sum_pow {k : Nat} (hk : 0 < k) (a : Fin k → Nat) :
    k * prodFinNat a ≤ sumFinNat (fun j => a j ^ k) := by
  apply nat_le_of_pow_le_pow hk
  rw [Nat.mul_pow, ← prodFinNat_pow a k]
  exact amgm_nat_power_all hk (fun j => a j ^ k)

/-! ## Part 2: Symmetry-Free Universal Reynolds-Spinor Vanishing & Canonical Decomposition -/

section ReynoldsFourier

variable {G : Type u} [SpinorExtension G] [FiniteSpinorGroup G]

/-- Player-level bosonic Reynolds symmetrization over `G`:
    `(Π^{bos} F)(v) = ∑_{g ∈ G} F(conjVec g v)`. -/
def playerBosProj {k : Nat} (F : (Fin k → G) → Int) (v : Fin k → G) : Int :=
  sumFin (n := FiniteSpinorGroup.card (G := G)) (fun i =>
    F (conjVec (FiniteSpinorGroup.enum i) v))

/-- Player-level 4D spinor Reynolds Fourier projection at player `j`:
    `(Π_j^{spin} F)(v) = ∑_{g ∈ G} (-1)^{Ω_g^{(-j)}(v)} · F(conjVec g v)`. -/
def playerSpinProj {k : Nat} (j : Fin k) (F : (Fin k → G) → Int) (v : Fin k → G) : Int :=
  sumFin (n := FiniteSpinorGroup.card (G := G)) (fun i =>
    let g := FiniteSpinorGroup.enum i
    sgnBool (puncturedOm g j v) * F (conjVec g v))

/-- Pure non-abelian gauge-breaking residual of an arbitrary player `F`:
    `R_F(v) = |G| · F(v) - (Π^{bos} F)(v)`. -/
def playerGaugeResidual {k : Nat} (F : (Fin k → G) → Int) (v : Fin k → G) : Int :=
  (FiniteSpinorGroup.card (G := G) : Int) * F v - playerBosProj F v

/-- Global anomaly difference operator `Δ_h(f)(v) = f(v) - f(conjVec h v)`. -/
def anomalyDiff {k : Nat} (h : G) (f : (Fin k → G) → Int) (v : Fin k → G) : Int :=
  f v - f (conjVec h v)

/-- Left-multiplication shift invariance of `sumFin` over `FiniteSpinorGroup G`. -/
theorem sumFin_group_mul_left (a : G) (φ : G → Int) :
    sumFin (n := FiniteSpinorGroup.card (G := G))
      (fun i => φ (SpinorExtension.mul a (FiniteSpinorGroup.enum i))) =
    sumFin (n := FiniteSpinorGroup.card (G := G))
      (fun i => φ (FiniteSpinorGroup.enum i)) := by
  let σ : Fin (FiniteSpinorGroup.card (G := G)) → Fin (FiniteSpinorGroup.card (G := G)) :=
    fun i => FiniteSpinorGroup.idx (SpinorExtension.mul a (FiniteSpinorGroup.enum i))
  let σInv : Fin (FiniteSpinorGroup.card (G := G)) → Fin (FiniteSpinorGroup.card (G := G)) :=
    fun i => FiniteSpinorGroup.idx (SpinorExtension.mul (SpinorExtension.inv a) (FiniteSpinorGroup.enum i))
  have hR : ∀ i, σ (σInv i) = i := by
    intro i; dsimp only [σ, σInv]
    rw [FiniteSpinorGroup.enum_idx, mul_inv_cancel_left, FiniteSpinorGroup.idx_enum]
  have hL : ∀ i, σInv (σ i) = i := by
    intro i; dsimp only [σ, σInv]
    rw [FiniteSpinorGroup.enum_idx, inv_mul_cancel_left, FiniteSpinorGroup.idx_enum]
  have hrew : (fun i : Fin (FiniteSpinorGroup.card (G := G)) =>
      φ (SpinorExtension.mul a (FiniteSpinorGroup.enum i))) =
      (fun i => φ (FiniteSpinorGroup.enum (σ i))) := by
    funext i; dsimp only [σ]; rw [FiniteSpinorGroup.enum_idx]
  rw [hrew]
  exact sumFin_bij (fun i => φ (FiniteSpinorGroup.enum i)) σ σInv hR hL

omit [FiniteSpinorGroup G] in
/-- Helper: `puncturedOm g j` depends ONLY on coordinates `i ≠ j`. -/
theorem puncturedOm_eq_of_agree_ne {k : Nat} (g : G) (j : Fin k) {u v : Fin k → G}
    (h : ∀ i : Fin k, i ≠ j → u i = v i) :
    puncturedOm g j u = puncturedOm g j v := by
  unfold puncturedOm
  congr 1; funext i
  cases (inferInstance : Decidable (i = j)) with
  | isTrue heq => rw [if_pos heq, if_pos heq]
  | isFalse hne => rw [if_neg hne, if_neg hne, h i hne]

/-- **THEOREM 2 (Symmetry-Free Universal Reynolds-Spinor Vanishing Law, ZERO SYMMETRY, UNBOUNDED!)**:
    For **EVERY COMPLETELY ARBITRARY (NON-EQUIVARIANT! UNBOUNDED!)** NOF player `F` ignoring
    coordinate `j`, at ANY weak punctured-obstructed tuple `v`, its 4D spinor Reynolds Fourier
    projection VANISHES IDENTICALLY:
    $$\sum_{g \in G} (-1)^{\Omega_g^{(-j)}(v)}\, F(g \cdot v) = 0.$$ -/
theorem nonEquiv_player_reynolds_spinor_vanishes {k : Nat} {j : Fin k}
    {F : (Fin k → G) → Int} (hign : IgnoresCoord j F)
    {v : Fin k → G} (hobs : IsPuncturedObstructedAt k j v) :
    playerSpinProj j F v = 0 := by
  rcases hobs with ⟨gj, hfix, hom⟩
  have hshift := sumFin_group_mul_left (G := G) gj
    (fun x => sgnBool (puncturedOm x j v) * F (conjVec x v))
  have hneg : sumFin (n := FiniteSpinorGroup.card (G := G))
      (fun i => sgnBool (puncturedOm (SpinorExtension.mul gj (FiniteSpinorGroup.enum i)) j v) *
        F (conjVec (SpinorExtension.mul gj (FiniteSpinorGroup.enum i)) v)) =
      -(playerSpinProj j F v) := by
    unfold playerSpinProj
    have hmulNeg : -(sumFin (n := FiniteSpinorGroup.card (G := G))
        (fun i => sgnBool (puncturedOm (FiniteSpinorGroup.enum i) j v) *
          F (conjVec (FiniteSpinorGroup.enum i) v))) =
        (-1 : Int) * sumFin (n := FiniteSpinorGroup.card (G := G))
        (fun i => sgnBool (puncturedOm (FiniteSpinorGroup.enum i) j v) *
          F (conjVec (FiniteSpinorGroup.enum i) v)) := by omega
    rw [hmulNeg, ← sumFin_mul_left]
    apply sumFin_congr
    intro i
    let x := FiniteSpinorGroup.enum i
    have hpom : puncturedOm (SpinorExtension.mul gj x) j v =
        xor true (puncturedOm x j v) := by
      rw [puncturedOm_mul, hom]
      congr 1
      exact puncturedOm_eq_of_agree_ne x j (u := conjVec gj v) (v := v) hfix
    have hF : F (conjVec (SpinorExtension.mul gj x) v) = F (conjVec x v) := by
      rw [conjVec_mul]
      apply hign
      intro t ht
      change conj x (conj gj (v t)) = conj x (v t)
      rw [hfix t ht]
    rw [hpom, hF, sgnBool_xor, sgnBool_true, Int.mul_assoc]
  have hEq : -(playerSpinProj j F v) = playerSpinProj j F v := by
    rw [← hneg]
    exact hshift
  omega

/-- `playerBosProj F` ignores coordinate `j` and is EXACTLY `G`-invariant (`IsBosonic`). -/
theorem playerBosProj_ignores {k : Nat} {j : Fin k} {F : (Fin k → G) → Int}
    (hign : IgnoresCoord j F) : IgnoresCoord j (playerBosProj F) := by
  intro u v huv
  unfold playerBosProj
  apply sumFin_congr
  intro i
  apply hign
  intro t ht
  change conj (FiniteSpinorGroup.enum i) (u t) = conj (FiniteSpinorGroup.enum i) (v t)
  rw [huv t ht]

theorem playerBosProj_isBosonic {k : Nat} (F : (Fin k → G) → Int) :
    IsBosonic k (playerBosProj F) := by
  intro g; funext v
  simp only [U0, playerBosProj]
  have h1 : (fun i : Fin (FiniteSpinorGroup.card (G := G)) =>
      F (conjVec (FiniteSpinorGroup.enum i) (conjVec g v))) =
      (fun i => F (conjVec (SpinorExtension.mul g (FiniteSpinorGroup.enum i)) v)) := by
    funext i; rw [conjVec_mul]
  rw [h1]
  exact sumFin_group_mul_left g (fun x => F (conjVec x v))

/-- **THEOREM 3 (Canonical Symmetry-Free Gauge-Breaking Decomposition of Any NOF Player)**:
    Every completely arbitrary (non-equivariant!) NOF player `F` splits canonically as
    `|G| · F(v) = (Π^{bos} F)(v) + R_F(v)` where the non-abelian residual `R_F` has
    BOTH zero bosonic projection AND zero spinorial projection at every punctured-obstructed `v`! -/
theorem nonEquiv_player_canonical_decomp {k : Nat} {j : Fin k}
    {F : (Fin k → G) → Int} (hign : IgnoresCoord j F)
    {v : Fin k → G} (hobs : IsPuncturedObstructedAt k j v) :
    ((FiniteSpinorGroup.card (G := G) : Int) * F v = playerBosProj F v + playerGaugeResidual F v) ∧
    playerBosProj (playerGaugeResidual F) v = 0 ∧
    playerSpinProj j (playerGaugeResidual F) v = 0 := by
  have hsplit : (FiniteSpinorGroup.card (G := G) : Int) * F v =
      playerBosProj F v + playerGaugeResidual F v := by
    unfold playerGaugeResidual; omega
  have hbosZero : playerBosProj (playerGaugeResidual F) v = 0 := by
    unfold playerBosProj playerGaugeResidual
    have hsub : ∀ {n : Nat} (a b : Fin n → Int),
        sumFin (fun i => a i - b i) = sumFin a - sumFin b := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro a b; simp only [sumFin]
        rw [ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
               (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
        omega
    rw [hsub, sumFin_mul_left]
    have hconst : (fun i : Fin (FiniteSpinorGroup.card (G := G)) =>
        playerBosProj F (conjVec (FiniteSpinorGroup.enum i) v)) =
        (fun _ => playerBosProj F v) := by
      funext i; exact congrFun (playerBosProj_isBosonic F (FiniteSpinorGroup.enum i)) v
    rw [hconst, sumFin_const]
    change (FiniteSpinorGroup.card (G := G) : Int) * playerBosProj F v -
      (FiniteSpinorGroup.card (G := G) : Int) * playerBosProj F v = 0
    omega
  have hignRes : IgnoresCoord j (playerGaugeResidual F) := by
    intro u w huw
    unfold playerGaugeResidual
    rw [hign u w huw, playerBosProj_ignores hign u w huw]
  exact ⟨hsplit, hbosZero, nonEquiv_player_reynolds_spinor_vanishes hignRes hobs⟩

/-- Bosonic Reynolds shadow of ANY completely arbitrary `GenNOFkCylinder`:
    `bosShadow C v = ∏_j (Π^{bos} (C.F j))(v)`. -/
def bosShadowCyl {k : Nat} (C : GenNOFkCylinder G k) (v : Fin k → G) : Int :=
  SpinorGaugeNOF.prodFin (fun j => playerBosProj (C.F j) v)

/-- **THEOREM 4 (Exact Bosonic-Shadow Annihilation vs Spinor Amplification under `Δ_h`)**:
    For ANY completely arbitrary (non-equivariant!) `C : GenNOFkCylinder G k` and ANY `h : G`,
    its bosonic Reynolds shadow is 100% annihilated by `Δ_h`:
    `anomalyDiff h (bosShadowCyl C) v = 0`,
    whereas EVERY spinorial state `Ψ ∈ 𝒜_1^spin` with `totalOm h v = true` is doubled:
    `anomalyDiff h Ψ v = 2 * Ψ v`! -/
theorem nonEquiv_bosShadow_anomalyDiff_vanishes {k : Nat} (C : GenNOFkCylinder G k)
    (h : G) (v : Fin k → G) :
    anomalyDiff h (bosShadowCyl C) v = 0 := by
  unfold anomalyDiff bosShadowCyl
  have heq : SpinorGaugeNOF.prodFin (fun j => playerBosProj (C.F j) (conjVec h v)) =
      SpinorGaugeNOF.prodFin (fun j => playerBosProj (C.F j) v) := by
    apply SpinorGaugeNOF.prodFin_congr; intro j
    exact congrFun (playerBosProj_isBosonic (C.F j) h) v
  rw [heq]; omega

omit [FiniteSpinorGroup G] in
theorem spinorial_anomalyDiff_eq_two_mul {k : Nat} {Ψ : (Fin k → G) → Int}
    (hspin : IsSpinorial k Ψ) {h : G} {v : Fin k → G} (hact : totalOm h v = true) :
    anomalyDiff h Ψ v = 2 * Ψ v := by
  unfold anomalyDiff
  have htw := congrFun (hspin h) v
  simp only [Utw, hact, sgnBool_true] at htw
  omega

end ReynoldsFourier

/-! ## Part 3: Global $\ell_k$-Average Non-CS $+k$-Exponent Lower Bounds (Zero Pointwise Assumption!) -/

section AverageCaseTheory

variable {G : Type u} [SpinorExtension G]

/-- Total global $\ell_k$ punctured spinor defect sum of an arbitrary cylinder `C` across `N` tuples
    `v : Fin N → (Fin k → G)` with punctured witnesses `g : Fin N → Fin k → G`:
    `∑_{t : Fin N} ∑_{j : Fin k} (puncturedSpinorDefect (C.F j) j (g t j) (v t))^k`. -/
def cylLkDefectSum {k N : Nat} (C : GenNOFkCylinder G k)
    (v : Fin N → Fin k → G) (g : Fin N → Fin k → G) : Nat :=
  sumFinNat (fun t : Fin N =>
    sumFinNat (fun j : Fin k => (puncturedSpinorDefect (C.F j) j (g t j) (v t)) ^ k))

/-- Core single-point AM–GM cylinder bound (ZERO Cauchy–Schwarz, ZERO pointwise bound!):
    `k * 2^k * |C(v)| ≤ ∑_j (puncturedSpinorDefect (C.F j) j (g j) v)^k`. -/
theorem cyl_amgm_lk_bound_at {k : Nat} (hk : 0 < k) (C : GenNOFkCylinder G k)
    {v : Fin k → G} (g : Fin k → G)
    (hfix : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g j) (v i) = v i)
    (hom : ∀ j : Fin k, puncturedOm (g j) j v = true) :
    k * (2 ^ k * (evalGenCyl C v).natAbs) ≤
    sumFinNat (fun j : Fin k => (puncturedSpinorDefect (C.F j) j (g j) v) ^ k) := by
  unfold evalGenCyl
  rw [prodFin_natAbs, ← prodFinNat_const (n := k) 2, ← prodFinNat_mul]
  have hEq : (fun j : Fin k => 2 * (C.F j v).natAbs) =
      (fun j : Fin k => puncturedSpinorDefect (C.F j) j (g j) v) := by
    funext j
    exact two_mul_natAbs_eq_puncturedSpinorDefect (C.ignores j) (hfix j) (hom j)
  rw [hEq]
  exact amgm_nat_prod_le_sum_pow hk (fun j => puncturedSpinorDefect (C.F j) j (g j) v)

/-- **THEOREM 5 (Global $\ell_k$-Average Non-Cauchy–Schwarz $+k$-Exponent Inequality, ZERO Pointwise Bound!)**:
    For ANY `k ≥ 1`, ANY `N` all-punctured-obstructed tuples `v_0, ..., v_{N-1}`, ANY target `T`,
    and ANY **COMPLETELY ARBITRARY (NON-EQUIVARIANT!)** `k`-party NOF decomposition `D` of `T`:
    $$k \cdot 2^k \cdot \Bigl|\sum_{t=0}^{N-1} T(v_t)\Bigr| \le \sum_{r=0}^{R-1} |c_r| \cdot \mathcal{E}_k(C_r).$$
    Players may break gauge symmetry arbitrarily badly on individual points! -/
theorem nonCS_avg_lk_defect_exp_k {k N R : Nat} (hk : 0 < k) {T : (Fin k → G) → Int}
    (D : GenNOFkDecomp G k R T) (v : Fin N → Fin k → G) (g : Fin N → Fin k → G)
    (hfix : ∀ t : Fin N, ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g t j) (v t i) = v t i)
    (hom : ∀ t : Fin N, ∀ j : Fin k, puncturedOm (g t j) j (v t) = true) :
    k * (2 ^ k * (sumFin (fun t : Fin N => T (v t))).natAbs) ≤
    sumFinNat (fun r : Fin R => (D.coeff r).natAbs * cylLkDefectSum (D.cyl r) v g) := by
  have hTsum : sumFin (fun t : Fin N => T (v t)) =
      sumFin (fun r : Fin R => D.coeff r * sumFin (fun t : Fin N => evalGenCyl (D.cyl r) (v t))) := by
    have h1 : (fun t : Fin N => T (v t)) =
        (fun t : Fin N => sumFin (fun r : Fin R => D.coeff r * evalGenCyl (D.cyl r) (v t))) := by
      funext t; exact (D.decomp_eq (v t)).symm
    rw [h1, sumFin_swap]
    apply sumFin_congr
    intro r
    exact sumFin_mul_left (D.coeff r) (fun t => evalGenCyl (D.cyl r) (v t))
  have habs : (sumFin (fun t : Fin N => T (v t))).natAbs ≤
      sumFinNat (fun r : Fin R => (D.coeff r).natAbs *
        sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs)) := by
    rw [hTsum]
    have h1 := sumFin_natAbs_le (fun r : Fin R =>
      D.coeff r * sumFin (fun t : Fin N => evalGenCyl (D.cyl r) (v t)))
    refine Nat.le_trans h1 ?_
    apply sumFinNat_le_sumFinNat
    intro r
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (sumFin_natAbs_le (fun t => evalGenCyl (D.cyl r) (v t)))
  have hcyl : ∀ r : Fin R,
      k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs)) ≤
      cylLkDefectSum (D.cyl r) v g := by
    intro r
    unfold cylLkDefectSum
    rw [← sumFinNat_mul_left (2 ^ k), ← sumFinNat_mul_left k]
    apply sumFinNat_le_sumFinNat
    intro t
    exact cyl_amgm_lk_bound_at hk (D.cyl r) (g t) (hfix t) (hom t)
  calc k * (2 ^ k * (sumFin (fun t : Fin N => T (v t))).natAbs)
      ≤ k * (2 ^ k * sumFinNat (fun r : Fin R => (D.coeff r).natAbs *
          sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs))) :=
        Nat.mul_le_mul_left k (Nat.mul_le_mul_left (2 ^ k) habs)
    _ = sumFinNat (fun r : Fin R =>
          k * (2 ^ k * ((D.coeff r).natAbs *
            sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs)))) := by
        rw [← sumFinNat_mul_left (2 ^ k), ← sumFinNat_mul_left k]
    _ ≤ sumFinNat (fun r : Fin R => (D.coeff r).natAbs * cylLkDefectSum (D.cyl r) v g) := by
        apply sumFinNat_le_sumFinNat
        intro r
        have hrearr :
            k * (2 ^ k * ((D.coeff r).natAbs *
              sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs))) =
            (D.coeff r).natAbs *
              (k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs))) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (k * 2 ^ k) (D.coeff r).natAbs,
              Nat.mul_assoc, Nat.mul_assoc]
        rw [hrearr]
        exact Nat.mul_le_mul_left _ (hcyl r)

private theorem int_ofNat_pow' (M k : Nat) : ((M : Int) ^ k) = ((M ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Nat.pow_succ, Int.pow_succ, ih, Int.ofNat_mul]

/-- **THEOREM 6 (Scale-Invariant Global $\ell_k$-Mean $+k$-Exponent Lower Bound)**:
    If `D` represents `M^k · Ψ` and EVERY cylinder has global $\ell_k$-mean defect `≤ δ` across
    the `N` tuples (`cylLkDefectSum (D.cyl r) v g ≤ k * N * δ^k`), then:
    $$(2 M)^k \cdot \Bigl|\sum_{t=0}^{N-1} \Psi(v_t)\Bigr| \le W(D) \cdot N \cdot \delta^k.$$ -/
theorem nonCS_avg_lk_mean_scaled_exp_k {k N R : Nat} (hk : 0 < k) {Ψ : (Fin k → G) → Int} (M : Nat)
    (D : GenNOFkDecomp G k R (fun x => (M ^ k : Int) * Ψ x))
    (v : Fin N → Fin k → G) (g : Fin N → Fin k → G)
    (hfix : ∀ t : Fin N, ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g t j) (v t i) = v t i)
    (hom : ∀ t : Fin N, ∀ j : Fin k, puncturedOm (g t j) j (v t) = true)
    (δ : Nat)
    (havg : ∀ r : Fin R, cylLkDefectSum (D.cyl r) v g ≤ k * (N * δ ^ k)) :
    (2 * M) ^ k * (sumFin (fun t : Fin N => Ψ (v t))).natAbs ≤
    genDecompWeight D * (N * δ ^ k) := by
  have hmain := nonCS_avg_lk_defect_exp_k hk D v g hfix hom
  have hscale : (sumFin (fun t : Fin N => (M ^ k : Int) * Ψ (v t))).natAbs =
      M ^ k * (sumFin (fun t : Fin N => Ψ (v t))).natAbs := by
    rw [sumFin_mul_left, int_ofNat_pow' M k, Int.natAbs_mul]; rfl
  rw [hscale] at hmain
  have hrhs : sumFinNat (fun r : Fin R => (D.coeff r).natAbs * cylLkDefectSum (D.cyl r) v g) ≤
      k * (genDecompWeight D * (N * δ ^ k)) := by
    calc sumFinNat (fun r : Fin R => (D.coeff r).natAbs * cylLkDefectSum (D.cyl r) v g)
        ≤ sumFinNat (fun r : Fin R => (D.coeff r).natAbs * (k * (N * δ ^ k))) := by
          apply sumFinNat_le_sumFinNat; intro r; exact Nat.mul_le_mul_left _ (havg r)
      _ = genDecompWeight D * (k * (N * δ ^ k)) := sumFinNat_mul_right _ _
      _ = k * (genDecompWeight D * (N * δ ^ k)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (genDecompWeight D) k, Nat.mul_assoc]
  have hcomb : k * ((2 * M) ^ k * (sumFin (fun t : Fin N => Ψ (v t))).natAbs) ≤
      k * (genDecompWeight D * (N * δ ^ k)) := by
    rw [Nat.mul_pow, Nat.mul_assoc (2 ^ k)]
    exact Nat.le_trans hmain hrhs
  exact nat_le_of_mul_le_mul_left' hcomb hk

/-- **THEOREM 7 (Global Average Mixed Bosonic + $\ell_k$-Spinorial Tradeoff, ZERO Pointwise Bound!)**:
    Across `N` simultaneously all-punctured-obstructed & globally-active tuples `(v_t, h_t)`,
    ANY completely arbitrary (non-equivariant!) `k`-party NOF decomposition `D` of `T ∈ 𝒜_1^spin`
    partitioned arbitrarily via `isSpin : Fin R → Bool` satisfies:
    $$2 \cdot 2^k \cdot \Bigl|\sum_{t=0}^{N-1} T(v_t)\Bigr| \le
      2^k \cdot (N \cdot W_B(D) \cdot \bar{\delta}_B) + 2 \cdot (N \cdot W_S(D) \cdot \bar{\delta}_S^k)$$
    requiring ONLY average bosonic variation `≤ N · δB` and global $\ell_k$-mean spinorial defect
    `≤ k · N · δS^k` (ZERO pointwise bound on EITHER bosonic OR spinorial players!). -/
theorem nonCS_avg_mixed_bosonic_spinorial_tradeoff {k N R : Nat} (hk : 0 < k)
    {T : (Fin k → G) → Int} (hTspin : IsSpinorial k T) (D : GenNOFkDecomp G k R T)
    (v : Fin N → Fin k → G) (h : Fin N → G)
    (hact : ∀ t : Fin N, totalOm (h t) (v t) = true)
    (g : Fin N → Fin k → G)
    (hfix : ∀ t : Fin N, ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g t j) (v t i) = v t i)
    (hom : ∀ t : Fin N, ∀ j : Fin k, puncturedOm (g t j) j (v t) = true)
    (isSpin : Fin R → Bool) (δB δS : Nat)
    (hbos : ∀ r : Fin R, isSpin r = false →
      sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
        evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs) ≤ N * δB)
    (hspinV : ∀ r : Fin R, isSpin r = true →
      cylLkDefectSum (D.cyl r) v g ≤ k * (N * δS ^ k))
    (hspinHV : ∀ r : Fin R, isSpin r = true →
      cylLkDefectSum (D.cyl r) (fun t => conjVec (h t) (v t))
        (fun t j => conj (h t) (g t j)) ≤ k * (N * δS ^ k)) :
    let WB := sumFinNat (fun r => if isSpin r then 0 else (D.coeff r).natAbs)
    let WS := sumFinNat (fun r => if isSpin r then (D.coeff r).natAbs else 0)
    2 * (2 ^ k * (sumFin (fun t : Fin N => T (v t))).natAbs) ≤
    2 ^ k * (N * WB * δB) + 2 * (N * WS * δS ^ k) := by
  intro WB WS
  have h2T : 2 * sumFin (fun t : Fin N => T (v t)) =
      sumFin (fun r : Fin R => D.coeff r *
        sumFin (fun t : Fin N => evalGenCyl (D.cyl r) (v t) -
          evalGenCyl (D.cyl r) (conjVec (h t) (v t)))) := by
    have h1 : 2 * sumFin (fun t : Fin N => T (v t)) =
        sumFin (fun t : Fin N => T (v t) - T (conjVec (h t) (v t))) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro t
      exact (spinorial_anomalyDiff_eq_two_mul hTspin (hact t)).symm
    rw [h1]
    have h2 : (fun t : Fin N => T (v t) - T (conjVec (h t) (v t))) =
        (fun t : Fin N => sumFin (fun r : Fin R =>
          D.coeff r * (evalGenCyl (D.cyl r) (v t) - evalGenCyl (D.cyl r) (conjVec (h t) (v t))))) := by
      funext t
      rw [← D.decomp_eq (v t), ← D.decomp_eq (conjVec (h t) (v t))]
      have hsub : ∀ {m : Nat} (a b : Fin m → Int),
          sumFin a - sumFin b = sumFin (fun i => a i - b i) := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ s ih =>
          intro a b; simp only [sumFin]
          have hs := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                        (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          omega
      rw [hsub]
      apply sumFin_congr; intro r; exact (Int.mul_sub _ _ _).symm
    rw [h2, sumFin_swap]
    apply sumFin_congr; intro r
    exact sumFin_mul_left (D.coeff r) _
  have h2Tabs : 2 * (sumFin (fun t : Fin N => T (v t))).natAbs ≤
      sumFinNat (fun r : Fin R => (D.coeff r).natAbs *
        sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
          evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs)) := by
    have h1 : (2 * sumFin (fun t : Fin N => T (v t))).natAbs =
        2 * (sumFin (fun t : Fin N => T (v t))).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, h2T]
    refine Nat.le_trans (sumFin_natAbs_le _) ?_
    apply sumFinNat_le_sumFinNat; intro r
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (sumFin_natAbs_le _)
  -- Orbit-translated punctured witnesses at `conjVec (h t) (v t)`
  have hfixH : ∀ t : Fin N, ∀ j : Fin k, ∀ i : Fin k, i ≠ j →
      conj (conj (h t) (g t j)) (conjVec (h t) (v t) i) = conjVec (h t) (v t) i := by
    intro t j i hi
    change conj (conj (h t) (g t j)) (conj (h t) (v t i)) = conj (h t) (v t i)
    rw [conj_equiv_conj, hfix t j i hi]
  have homH : ∀ t : Fin N, ∀ j : Fin k,
      puncturedOm (conj (h t) (g t j)) j (conjVec (h t) (v t)) = true := by
    intro t j
    rw [puncturedOm_conj_of_fixed (h t) (g t j) j (v t) (hfix t j), hom t j]
  -- Multiply by `k * 2^k` and cancel `k > 0` at the end!
  have hkbound :
      k * (2 * (2 ^ k * (sumFin (fun t : Fin N => T (v t))).natAbs)) ≤
      k * (2 ^ k * (N * WB * δB) + 2 * (N * WS * δS ^ k)) := by
    have hterm : ∀ r : Fin R,
        k * (2 ^ k * ((D.coeff r).natAbs *
          sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
            evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs))) ≤
        k * (2 ^ k * (N * (if isSpin r then 0 else (D.coeff r).natAbs) * δB)) +
        k * (2 * (N * (if isSpin r then (D.coeff r).natAbs else 0) * δS ^ k)) := by
      intro r
      cases hsr : isSpin r with
      | false =>
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
        have hb := hbos r hsr
        have hstep : (D.coeff r).natAbs *
            sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
              evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs) ≤
            N * (D.coeff r).natAbs * δB := by
          calc (D.coeff r).natAbs *
                sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
                  evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs)
              ≤ (D.coeff r).natAbs * (N * δB) := Nat.mul_le_mul_left _ hb
            _ = N * (D.coeff r).natAbs * δB := by
                rw [← Nat.mul_assoc, Nat.mul_comm (D.coeff r).natAbs N]
        exact Nat.mul_le_mul_left k (Nat.mul_le_mul_left (2 ^ k) hstep)
      | true =>
        rw [if_pos rfl, if_pos rfl]
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
        have hcv : k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs)) ≤
            k * (N * δS ^ k) := by
          rw [← sumFinNat_mul_left (2 ^ k), ← sumFinNat_mul_left k]
          refine Nat.le_trans (sumFinNat_le_sumFinNat (fun t =>
            cyl_amgm_lk_bound_at hk (D.cyl r) (g t) (hfix t) (hom t))) (hspinV r hsr)
        have hchv : k * (2 ^ k * sumFinNat (fun t : Fin N =>
            (evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs)) ≤
            k * (N * δS ^ k) := by
          rw [← sumFinNat_mul_left (2 ^ k), ← sumFinNat_mul_left k]
          refine Nat.le_trans (sumFinNat_le_sumFinNat (fun t =>
            cyl_amgm_lk_bound_at hk (D.cyl r) (fun j => conj (h t) (g t j)) (hfixH t) (homH t)))
            (hspinHV r hsr)
        have htri : sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
              evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs) ≤
            sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs) +
            sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs) := by
          rw [← sumFinNat_add]
          apply sumFinNat_le_sumFinNat; intro t
          exact int_natAbs_sub_le _ _
        have hcomb : k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
              evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs)) ≤
            k * (2 * (N * δS ^ k)) := by
          calc k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
                evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs))
              ≤ k * (2 ^ k * (sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs) +
                sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs))) :=
                Nat.mul_le_mul_left k (Nat.mul_le_mul_left (2 ^ k) htri)
            _ = k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t)).natAbs)) +
                k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs)) := by
                rw [Nat.mul_add (2 ^ k), Nat.mul_add k]
            _ ≤ k * (N * δS ^ k) + k * (N * δS ^ k) := Nat.add_le_add hcv hchv
            _ = k * (2 * (N * δS ^ k)) := by
                rw [← Nat.mul_add, ← Nat.two_mul]
        have hrearrL :
            k * (2 ^ k * ((D.coeff r).natAbs *
              sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
                evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs))) =
            (D.coeff r).natAbs *
              (k * (2 ^ k * sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
                evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs))) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (k * 2 ^ k) (D.coeff r).natAbs,
              Nat.mul_assoc, Nat.mul_assoc]
        have hrearrR :
            (D.coeff r).natAbs * (k * (2 * (N * δS ^ k))) =
            k * (2 * (N * (D.coeff r).natAbs * δS ^ k)) := by
          calc (D.coeff r).natAbs * (k * (2 * (N * δS ^ k)))
              = k * ((D.coeff r).natAbs * (2 * (N * δS ^ k))) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (D.coeff r).natAbs k, Nat.mul_assoc]
            _ = k * (2 * ((D.coeff r).natAbs * (N * δS ^ k))) := by
                rw [← Nat.mul_assoc (D.coeff r).natAbs 2, Nat.mul_comm (D.coeff r).natAbs 2, Nat.mul_assoc 2]
            _ = k * (2 * (N * (D.coeff r).natAbs * δS ^ k)) := by
                rw [← Nat.mul_assoc (D.coeff r).natAbs N, Nat.mul_comm (D.coeff r).natAbs N]
        rw [hrearrL, ← hrearrR]
        exact Nat.mul_le_mul_left _ hcomb
    calc k * (2 * (2 ^ k * (sumFin (fun t : Fin N => T (v t))).natAbs))
        = k * (2 ^ k * (2 * (sumFin (fun t : Fin N => T (v t))).natAbs)) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), Nat.mul_assoc]
      _ ≤ k * (2 ^ k * sumFinNat (fun r : Fin R => (D.coeff r).natAbs *
            sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
              evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs))) :=
          Nat.mul_le_mul_left k (Nat.mul_le_mul_left (2 ^ k) h2Tabs)
      _ = sumFinNat (fun r : Fin R => k * (2 ^ k * ((D.coeff r).natAbs *
            sumFinNat (fun t : Fin N => (evalGenCyl (D.cyl r) (v t) -
              evalGenCyl (D.cyl r) (conjVec (h t) (v t))).natAbs)))) := by
          rw [← sumFinNat_mul_left (2 ^ k), ← sumFinNat_mul_left k]
      _ ≤ sumFinNat (fun r : Fin R =>
            k * (2 ^ k * (N * (if isSpin r then 0 else (D.coeff r).natAbs) * δB)) +
            k * (2 * (N * (if isSpin r then (D.coeff r).natAbs else 0) * δS ^ k))) :=
          sumFinNat_le_sumFinNat hterm
      _ = sumFinNat (fun r : Fin R => k * (2 ^ k * (N * (if isSpin r then 0 else (D.coeff r).natAbs) * δB))) +
          sumFinNat (fun r : Fin R => k * (2 * (N * (if isSpin r then (D.coeff r).natAbs else 0) * δS ^ k))) :=
          sumFinNat_add _ _
      _ = k * (2 ^ k * (N * WB * δB) + 2 * (N * WS * δS ^ k)) := by
          rw [sumFinNat_mul_left, sumFinNat_mul_left, sumFinNat_mul_left, sumFinNat_mul_left,
              sumFinNat_mul_right, sumFinNat_mul_right, sumFinNat_mul_left, sumFinNat_mul_left,
              ← Nat.mul_add]
  exact nat_le_of_mul_le_mul_left' hkbound hk

/-! ## Part 4: Unbounded $\ell_0$-Sparsity Rank Lower Bound (Zero Amplitude Bound!) -/

/-- Exact count of tuples `t : Fin N` where player `f` breaks 4D spinor-gauge symmetry
    (`puncturedSpinorDefect f j (g t j) (v t) ≠ 0`), regardless of amplitude magnitude! -/
def countSpinorViolations {k N : Nat} (f : (Fin k → G) → Int) (j : Fin k)
    (v : Fin N → Fin k → G) (g : Fin N → Fin k → G) : Nat :=
  sumFinNat (fun t : Fin N =>
    if puncturedSpinorDefect f j (g t j) (v t) == 0 then 0 else 1)

/-- If `f` has zero punctured spinor defect at `(v, j, g)` and ignores coordinate `j`,
    then `f v = 0` (ZERO amplitude bound!). -/
theorem eq_zero_of_puncturedSpinorDefect_zero {k : Nat} {f : (Fin k → G) → Int}
    {j : Fin k} (hign : IgnoresCoord j f) {g : G} {v : Fin k → G}
    (hfix : ∀ i : Fin k, i ≠ j → conj g (v i) = v i) (hom : puncturedOm g j v = true)
    (hzero : puncturedSpinorDefect f j g v = 0) :
    f v = 0 := by
  have h2 := two_mul_natAbs_eq_puncturedSpinorDefect hign hfix hom
  rw [hzero] at h2
  have habs : (f v).natAbs = 0 := by omega
  exact Int.natAbs_eq_zero.mp habs

/-- **THEOREM 8 (Unbounded $\ell_0$-Sparsity Exponential Rank Lower Bound, ZERO Amplitude Bound!)**:
    Suppose `T (v t) ≠ 0` on ALL `N` all-punctured-obstructed tuples `v_0, ..., v_{N-1}`.
    Let `D : GenNOFkDecomp G k R T` be **ANY COMPLETELY ARBITRARY UNBOUNDED** `k`-party NOF
    decomposition of rank `R` (coefficients and player amplitudes can be arbitrarily huge!).
    If EVERY cylinder `r` has at least one player `j_r` whose gauge-breaking support size in
    `{v_0, ..., v_{N-1}}` is `≤ s` (`countSpinorViolations ((D.cyl r).F j_r) j_r v g ≤ s`), then:
    $$N \le R \cdot s.$$ -/
theorem nonCS_unbounded_sparsity_rank_lower_bound {k N R s : Nat} {T : (Fin k → G) → Int}
    (D : GenNOFkDecomp G k R T) (v : Fin N → Fin k → G) (g : Fin N → Fin k → G)
    (hfix : ∀ t : Fin N, ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g t j) (v t i) = v t i)
    (hom : ∀ t : Fin N, ∀ j : Fin k, puncturedOm (g t j) j (v t) = true)
    (hnz : ∀ t : Fin N, T (v t) ≠ 0)
    (jWitness : Fin R → Fin k)
    (hsparse : ∀ r : Fin R, countSpinorViolations ((D.cyl r).F (jWitness r)) (jWitness r) v g ≤ s) :
    N ≤ R * s := by
  -- For EVERY tuple t : Fin N, since T(v t) ≠ 0, at least ONE cylinder r has nonzero violation at (r, jWitness r, t)!
  have hcover : ∀ t : Fin N,
      1 ≤ sumFinNat (fun r : Fin R =>
        if puncturedSpinorDefect ((D.cyl r).F (jWitness r)) (jWitness r) (g t (jWitness r)) (v t) == 0
        then 0 else 1) := by
    intro t
    cases hsum : sumFinNat (fun r : Fin R =>
        if puncturedSpinorDefect ((D.cyl r).F (jWitness r)) (jWitness r) (g t (jWitness r)) (v t) == 0
        then 0 else 1) with
    | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
    | zero =>
      -- Then every cylinder r has defect 0 at jWitness r, hence evalGenCyl = 0, hence T(v t) = 0!
      have hallz : ∀ r : Fin R, evalGenCyl (D.cyl r) (v t) = 0 := by
        intro r
        have hle := sumFinNat_ge_term (fun r' : Fin R =>
          if puncturedSpinorDefect ((D.cyl r').F (jWitness r')) (jWitness r') (g t (jWitness r')) (v t) == 0
          then 0 else 1) r
        rw [hsum] at hle
        have hdef0 : puncturedSpinorDefect ((D.cyl r).F (jWitness r)) (jWitness r) (g t (jWitness r)) (v t) = 0 := by
          cases hbeq : (puncturedSpinorDefect ((D.cyl r).F (jWitness r)) (jWitness r)
              (g t (jWitness r)) (v t) == 0) with
          | true => exact eq_of_beq hbeq
          | false =>
            rw [hbeq, if_neg Bool.false_ne_true] at hle
            omega
        have hfz := eq_zero_of_puncturedSpinorDefect_zero ((D.cyl r).ignores (jWitness r))
          (hfix t (jWitness r)) (hom t (jWitness r)) hdef0
        exact prodFin_zero_of_exists (fun j => (D.cyl r).F j (v t)) (jWitness r) hfz
      have hTz : T (v t) = 0 := by
        rw [← D.decomp_eq (v t)]
        have htermz : (fun r : Fin R => D.coeff r * evalGenCyl (D.cyl r) (v t)) = (fun _ => 0) := by
          funext r; rw [hallz r, Int.mul_zero]
        rw [htermz]; exact sumFin_zero
      exact False.elim (hnz t hTz)
  calc N = N * 1 := (Nat.mul_one N).symm
    _ = sumFinNat (n := N) (fun _ => 1) := (sumFinNat_const 1).symm
    _ ≤ sumFinNat (fun t : Fin N =>
          sumFinNat (fun r : Fin R =>
            if puncturedSpinorDefect ((D.cyl r).F (jWitness r)) (jWitness r) (g t (jWitness r)) (v t) == 0
            then 0 else 1)) := sumFinNat_le_sumFinNat hcover
    _ = sumFinNat (fun r : Fin R =>
          countSpinorViolations ((D.cyl r).F (jWitness r)) (jWitness r) v g) :=
        sumFinNat_swap _
    _ ≤ sumFinNat (n := R) (fun _ => s) := sumFinNat_le_sumFinNat hsparse
    _ = R * s := sumFinNat_const s

/-! ## Part 5: Universal Multi-Orbit 4D Spinor State (`multiOrbitSpinorState`) -/

/-- Sum of `N` Reynolds orbit spinor states `Ψ_{u_0} + ... + Ψ_{u_{N-1}}`. -/
def multiOrbitSpinorState [FiniteSpinorGroup G] {k N : Nat}
    (u : Fin N → Fin k → G) (v : Fin k → G) : Int :=
  sumFin (fun t : Fin N => spinorOrbitState (u t) v)

/-- **THEOREM 9 (Universal Spinoriality of `multiOrbitSpinorState`)**:
    For ANY finite `SpinorExtension G`, ANY `k N`, and ANY family `u : Fin N → Fin k → G`,
    `multiOrbitSpinorState u ∈ 𝒜_1^spin(G, k)`! -/
theorem multiOrbitSpinorState_isSpinorial [FiniteSpinorGroup G] {k N : Nat}
    (u : Fin N → Fin k → G) :
    IsSpinorial k (multiOrbitSpinorState u) := by
  intro g; funext v
  simp only [Utw, multiOrbitSpinorState]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro t
  exact congrFun (spinorOrbitState_isSpinorial (u t) g) v

/-- **THEOREM 10 (Zero Inter-Orbit Interference for Pairwise Disjoint Orbits)**:
    If the `G`-orbits of `u 0, ..., u (N - 1)` are pairwise disjoint
    (`∀ s t g, conjVec g (u t) = u s → s = t`), then at EVERY `t : Fin N`:
    `multiOrbitSpinorState u (u t) = spinorOrbitState (u t) (u t)`! -/
theorem multiOrbitSpinorState_eval_at_base [FiniteSpinorGroup G] {k N : Nat}
    (u : Fin N → Fin k → G)
    (hdisj : ∀ (s t : Fin N) (g : G), conjVec g (u t) = u s → s = t)
    (t : Fin N) :
    multiOrbitSpinorState u (u t) = spinorOrbitState (u t) (u t) := by
  unfold multiOrbitSpinorState
  have hsingle : ∀ (s : Fin N), s ≠ t → spinorOrbitState (u s) (u t) = 0 := by
    intro s hne
    unfold spinorOrbitState
    have hz : (fun i : Fin (FiniteSpinorGroup.card (G := G)) =>
        let x := FiniteSpinorGroup.enum i
        if finFunEqBool (conjVec x (u t)) (u s) then sgnBool (totalOm x (u t)) else 0) =
        (fun _ => 0) := by
      funext i
      dsimp only
      cases hcond : finFunEqBool (conjVec (FiniteSpinorGroup.enum i) (u t)) (u s) with
      | false => rfl
      | true =>
        have heq := (finFunEqBool_true_iff _ _).mp hcond
        exact False.elim (hne (hdisj s t (FiniteSpinorGroup.enum i) heq))
    rw [hz]; exact sumFin_zero
  -- Evaluate `sumFin` where every term `s ≠ t` is 0
  have hsumDelta : ∀ {m : Nat} (f : Fin m → Int) (idx : Fin m),
      (∀ s : Fin m, s ≠ idx → f s = 0) → sumFin f = f idx := by
    intro m
    induction m with
    | zero => intro _ idx _; exact False.elim (Nat.not_lt_zero _ idx.isLt)
    | succ n ih =>
      intro f idx hzero
      simp only [sumFin]
      cases (inferInstance : Decidable (idx.val = n)) with
      | isTrue hlast =>
        have hidx : idx = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
        rw [hidx]
        have hpre : (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = (fun _ => 0) := by
          funext i
          apply hzero
          intro heq; exact Nat.ne_of_lt i.isLt ((congrArg Fin.val heq).trans hlast)
        rw [hpre, sumFin_zero, Int.zero_add]
      | isFalse hlast =>
        have hlt : idx.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ idx.isLt) hlast
        have hlastz : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
          apply hzero
          intro heq; exact hlast (congrArg Fin.val heq).symm
        rw [hlastz, Int.add_zero]
        have hih := ih (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨idx.val, hlt⟩
          (fun s hs => hzero ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
            (fun heq => hs (Fin.ext (show s.val = idx.val from congrArg Fin.val heq))))
        dsimp only at hih
        have heq : (⟨idx.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = idx := Fin.ext rfl
        rw [heq] at hih
        exact hih
  exact hsumDelta (fun s => spinorOrbitState (u s) (u t)) t hsingle

end AverageCaseTheory

end SpinorAverageNOF
end TetrahedralSkewBraces
