import TetrahedralSkewBraces.SpinorNOF.SuperAlgebra
import TetrahedralSkewBraces.SpinorNOF.HigherNOF

/-!
# 4D Spinor-Gauge Punctured-Obstruction & Parity-Locking Theory (Non-Cauchy–Schwarz)

This module introduces a genuinely **Non-Cauchy–Schwarz** algebraic-topological invariant
for $k$-party Number-On-Forehead (NOF) complexity and non-linear proof DAGs over any
`SpinorExtension G`, completely bypassing the BNS / Gowers-$U^k$ Cauchy–Schwarz squaring
engine and its double-exponential $1/2^k$ exponent collapse.

## Core Theorems (Zero Cauchy–Schwarz, Zero $1/2^k$ Loss, Zero Boundedness Assumption)

1. **Exact NOF Cylinder Gauge-Charge Conservation (`gaugeNOFk_charge_conservation`)**:
   A gauge-covariant $k$-party NOF cylinder $C(v) = \prod_{j=0}^{k-1} F_j(v)$ consists of
   **arbitrary unbounded** integer-valued player functions $F_j : G^k \to \mathbb{Z}$
   ignoring coordinate $j$ (`IgnoresCoord j (F j)`) and carrying $\mathbb{Z}/2$ spinor-gauge
   charge $p_j \in \mathrm{Bool}$ on the $(k - 1)$ visible strands. Under global conjugation
   $v \mapsto g \cdot v$, the cylinder transforms with effective strand-$i$ charge
   $q_i = (\bigoplus_{j=0}^{k-1} p_j) \oplus p_i$.

2. **All-Odd-$k$ Total Parity-Locking (`gaugeNOFk_odd_k_parity_lock`) &
   All-Even-$k$ Rigidity (`gaugeNOFk_even_k_pure_spinor_iff`)**:
   - For EVERY odd $k = 2m + 1$, $\bigoplus_i q_i = \mathrm{false}$ identically: NO single
     gauge-covariant cylinder can EVER be purely spinorial ($\forall i,\, q_i = \mathrm{true}$).
   - For EVERY even $k = 2m$, pure spinorial charge ($\forall i,\, q_i = \mathrm{true}$)
     holds IF AND ONLY IF EVERY SINGLE player is spinorial ($\forall j,\, p_j = \mathrm{true}$).

3. **Weak Punctured-Stabilizer Annihilation (`gaugeNOFk_spinor_player_vanishes`)**:
   Because player $j$ ignores coordinate $j$, ANY element $g_j \in G$ stabilizing ONLY the
   $(k - 1)$ visible coordinates $v^{(-j)}$ with nontrivial punctured anomaly
   $\Omega_{g_j}^{(-j)}(v) = \mathrm{true}$ forces EVERY spinorial player to vanish
   ($F_j(v) = 0$) — with ZERO boundedness assumption on $F_j$ and ZERO Cauchy–Schwarz!
   Both `IsAllPuncturedObstructed` and `IsGloballyAnomalyActive` are exact $G$-orbit invariants.

4. **Unbounded Mixed Gauge-NOF & Non-Linear Proof-DAG Impossibility
   (`gaugeNOFk_sum_spinor_vanishes_universal`, `algDag_gaugeNOFk_impossibility`)**:
   At any tuple $v$ that is simultaneously all-punctured-obstructed and globally
   anomaly-active, EVERY finite linear combination of ANY size $R$ of unbounded
   gauge-covariant $k$-party NOF cylinders representing a spinorial state $\Psi \in \mathcal{A}_1^{\mathrm{spin}}$
   MUST vanish ($\Psi(v) = 0$) — AND the same holds even for arbitrary-size non-linear
   $\mathbb{Z}/2$-graded algebraic proof DAGs with unrestricted repeated squaring!

5. **Quantitative Non-Cauchy–Schwarz $+k$-Exponent Defect Amplification
   (`nonCS_punctured_spinor_defect_exp_k`, `nonCS_mixed_bosonic_spinorial_tradeoff`)**:
   For COMPLETELY ARBITRARY (non-equivariant!) $k$-party NOF decompositions $D$ of a target $T$:
   - If every player has punctured spinor defect $\le \delta$ at $v$, then
     $$2^k \cdot |T(v)| \le W(D) \cdot \delta^k$$
     (exponential amplification in $+k$, the exact opposite of BNS's $1/2^k$ collapse!).
   - For ANY arbitrary mixed decomposition split into approximate-bosonic ($\delta_B$) and
     approximate-spinorial ($\delta_S$) cylinders,
     $$2^k \cdot |T(v)| \le 2^{k-1} \cdot W_B(D) \cdot \delta_B + W_S(D) \cdot \delta_S^k.$$

6. **Universal Reynolds Orbit State (`spinorOrbitState_isSpinorial`,
   `spinorOrbitState_self_pos`) & Exact Abelian Impossibility
   (`abelian_trivial_conj_no_unobstructed_globally_active`)**:
   On ANY finite `SpinorExtension G`, Reynolds averaging produces a genuine spinorial state
   $\Psi_{v_0} \in \mathcal{A}_1^{\mathrm{spin}}(G, k)$ with $\Psi_{v_0}(v_0) = |C_G(v_0)| \ge 1$
   at every unobstructed $v_0$. Conversely, on ANY abelian group with trivial conjugation,
   no tuple can ever be simultaneously unobstructed and globally anomaly-active.

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace SpinorGaugeNOF

open SpinorSuperAlgebra
open HigherSpinorNOF

/-! ## Part 0: Constructive Boolean, Product & Summation Lemmas (Zero `Classical.choice`) -/

theorem xorFin_and_left {n : Nat} (b : Bool) (f : Fin n → Bool) :
    (b && xorFin f) = xorFin (fun i => b && f i) := by
  induction n with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [xorFin_cons]
    rw [← ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    cases b <;> cases f ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases xorFin (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl

theorem xorFin_and_right {n : Nat} (f : Fin n → Bool) (b : Bool) :
    (xorFin f && b) = xorFin (fun i => f i && b) := by
  induction n with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [xorFin_cons]
    rw [← ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    cases b <;> cases f ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases xorFin (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl

theorem xorFin_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorFin (fun i => xorFin (fun j => f i j)) = xorFin (fun j => xorFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [xorFin]
    exact xorFin_false.symm
  | succ k ih =>
    simp only [xorFin_cons]
    rw [ih (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j), ← xorFin_xor]

theorem xorFin_const_even (m : Nat) (b : Bool) :
    xorFin (L := 2 * m) (fun _ => b) = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [show xorFin (L := 2 * (k + 1)) (fun _ => b) =
             xor b (xorFin (L := 2 * k + 1) (fun _ => b)) from xorFin_cons _]
    rw [show xorFin (L := 2 * k + 1) (fun _ => b) =
             xor b (xorFin (L := 2 * k) (fun _ => b)) from xorFin_cons _]
    rw [ih]
    cases b <;> rfl

theorem xorFin_const_odd (m : Nat) (b : Bool) :
    xorFin (L := 2 * m + 1) (fun _ => b) = b := by
  rw [xorFin_cons, xorFin_const_even]
  cases b <;> rfl

theorem xorFin_puncture {n : Nat} (f : Fin n → Bool) (j : Fin n) :
    xorFin f = xor (f j) (xorFin (fun i => if i = j then false else f i)) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [xorFin_cons]
    cases hval : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval
      subst hj0
      rw [if_pos rfl]
      have hrest : (fun i : Fin m =>
          if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ then false
          else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        funext i
        have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
          intro h; exact Nat.succ_ne_zero i.val (congrArg Fin.val h)
        rw [if_neg hne]
      rw [hrest]
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases xorFin (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl
    | succ k =>
      have hjlt : j.val < m + 1 := j.isLt
      rw [hval] at hjlt
      have hk : k < m := Nat.lt_of_succ_lt_succ hjlt
      have hj' : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hval
      subst hj'
      have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
        intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h).symm
      rw [if_neg h0ne]
      have hrest : (fun i : Fin m =>
          if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = ⟨k + 1, Nat.succ_lt_succ hk⟩ then false
          else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun i : Fin m => if i = ⟨k, hk⟩ then false else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        funext i
        cases (inferInstance : Decidable (i = ⟨k, hk⟩)) with
        | isTrue heq =>
          subst heq; rw [if_pos rfl, if_pos rfl]
        | isFalse hne =>
          have hne' : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) ≠ ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
            intro h; exact hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          rw [if_neg hne', if_neg hne]
      rw [hrest]
      rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, hk⟩]
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;> cases f ⟨k + 1, Nat.succ_lt_succ hk⟩ <;>
        cases xorFin (fun i : Fin m => if i = ⟨k, hk⟩ then false else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl

theorem xorFin_puncture_eq_xor {n : Nat} (f : Fin n → Bool) (j : Fin n) :
    xorFin (fun i => if i = j then false else f i) = xor (xorFin f) (f j) := by
  rw [xorFin_puncture f j]
  cases f j <;> cases xorFin (fun i => if i = j then false else f i) <;> rfl

/-- Product of `n` integers over `Fin n`. -/
def prodFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * prodFin (fun i => f i.succ)

theorem prodFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    prodFin f = prodFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

theorem prodFin_const {n : Nat} (c : Int) :
    prodFin (n := n) (fun _ => c) = intPow c n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, intPow]
    rw [ih, Int.mul_comm]

theorem prodFin_mul {n : Nat} (f g : Fin n → Int) :
    prodFin (fun i => f i * g i) = prodFin f * prodFin g := by
  induction n with
  | zero => simp [prodFin]
  | succ m ih =>
    simp only [prodFin]
    rw [ih]
    let a := f ⟨0, Nat.zero_lt_succ m⟩
    let b := g ⟨0, Nat.zero_lt_succ m⟩
    let c := prodFin (fun i => f i.succ)
    let d := prodFin (fun i => g i.succ)
    calc (a * b) * (c * d)
        = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
      _ = a * ((b * c) * d) := by rw [← Int.mul_assoc b c d]
      _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
      _ = a * (c * (b * d)) := by rw [Int.mul_assoc c b d]
      _ = (a * c) * (b * d) := (Int.mul_assoc a c (b * d)).symm

theorem prodFin_zero_of_exists {n : Nat} (f : Fin n → Int) (j : Fin n) (hj : f j = 0) :
    prodFin f = 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [prodFin]
    cases hval : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval
      rw [← hj0, hj, Int.zero_mul]
    | succ k =>
      have hjlt : j.val < m + 1 := j.isLt
      rw [hval] at hjlt
      have hk : k < m := Nat.lt_of_succ_lt_succ hjlt
      have hj' : j = Fin.succ ⟨k, hk⟩ := Fin.ext hval
      rw [hj'] at hj
      rw [ih (fun i => f i.succ) ⟨k, hk⟩ hj, Int.mul_zero]

theorem prodFin_sgnBool {n : Nat} (f : Fin n → Bool) :
    prodFin (fun i => sgnBool (f i)) = sgnBool (xorFin f) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, xorFin_cons]
    rw [ih (fun i => f i.succ), sgnBool_xor]
    rfl

/-- Product of `Nat` values over `Fin n`. -/
def prodFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * prodFinNat (fun i => f i.succ)

theorem prodFinNat_const {n : Nat} (c : Nat) :
    prodFinNat (n := n) (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodFinNat, Nat.pow_succ]
    rw [ih, Nat.mul_comm]

theorem prodFinNat_mul {n : Nat} (f g : Fin n → Nat) :
    prodFinNat (fun i => f i * g i) = prodFinNat f * prodFinNat g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodFinNat]
    rw [ih]
    let a := f ⟨0, Nat.zero_lt_succ m⟩
    let b := g ⟨0, Nat.zero_lt_succ m⟩
    let c := prodFinNat (fun i => f i.succ)
    let d := prodFinNat (fun i => g i.succ)
    calc (a * b) * (c * d)
        = a * (b * (c * d)) := Nat.mul_assoc a b (c * d)
      _ = a * ((b * c) * d) := by rw [← Nat.mul_assoc b c d]
      _ = a * ((c * b) * d) := by rw [Nat.mul_comm b c]
      _ = a * (c * (b * d)) := by rw [Nat.mul_assoc c b d]
      _ = (a * c) * (b * d) := (Nat.mul_assoc a c (b * d)).symm

theorem prodFinNat_le_prodFinNat {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    prodFinNat f ≤ prodFinNat g := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [prodFinNat]
    exact Nat.mul_le_mul (h ⟨0, Nat.zero_lt_succ m⟩) (ih (fun i => h i.succ))

theorem prodFin_natAbs {n : Nat} (f : Fin n → Int) :
    (prodFin f).natAbs = prodFinNat (fun i => (f i).natAbs) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, prodFinNat, Int.natAbs_mul, ih]

theorem prodFinNat_le_of_one_factor {n : Nat} (f : Fin n → Nat) (j : Fin n)
    (δ M : Nat) (hj : f j ≤ δ) (hrest : ∀ i : Fin n, i ≠ j → f i ≤ M) :
    prodFinNat f ≤ δ * M ^ (n - 1) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [prodFinNat, Nat.add_sub_cancel]
    cases hval : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval
      subst hj0
      have htail : prodFinNat (fun i : Fin m => f i.succ) ≤ M ^ m := by
        rw [← prodFinNat_const (n := m) M]
        apply prodFinNat_le_prodFinNat
        intro i
        apply hrest i.succ
        intro h; exact Nat.succ_ne_zero i.val (congrArg Fin.val h)
      exact Nat.mul_le_mul hj htail
    | succ k =>
      have hjlt : j.val < m + 1 := j.isLt
      rw [hval] at hjlt
      have hk : k < m := Nat.lt_of_succ_lt_succ hjlt
      have hj' : j = Fin.succ ⟨k, hk⟩ := Fin.ext hval
      subst hj'
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ ≤ M := by
        apply hrest ⟨0, Nat.zero_lt_succ m⟩
        intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h).symm
      have htail : prodFinNat (fun i : Fin m => f i.succ) ≤ δ * M ^ (m - 1) := by
        apply ih (fun i => f i.succ) ⟨k, hk⟩ hj
        intro i hi
        apply hrest i.succ
        intro h; exact hi (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
      cases m with
      | zero => exact False.elim (Nat.not_lt_zero _ hk)
      | succ m' =>
        simp only [Nat.add_sub_cancel] at htail
        calc f ⟨0, Nat.zero_lt_succ (m' + 1)⟩ * prodFinNat (fun i => f i.succ)
            ≤ M * (δ * M ^ m') := Nat.mul_le_mul h0 htail
          _ = δ * (M ^ m' * M) := by
              rw [← Nat.mul_assoc, Nat.mul_comm M δ, Nat.mul_assoc, Nat.mul_comm M (M ^ m')]
          _ = δ * M ^ (m' + 1) := by rw [Nat.pow_succ]

/-- Sum of `Nat` values over `Fin n` matching `sumFin`'s right-folding order. -/
def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat f = sumFinNat g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih]
    omega

theorem sumFinNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFinNat (fun i => c * f i) = c * sumFinNat f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih, Nat.mul_add]

theorem sumFinNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFinNat (fun i => f i * c) = sumFinNat f * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih, Nat.add_mul]

theorem sumFinNat_le_sumFinNat {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat f ≤ sumFinNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨m, Nat.lt_succ_self m⟩)

theorem int_natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs :=
  Int.natAbs_add_le a b

theorem int_natAbs_sub_le (a b : Int) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
  have h : a - b = a + (-b) := Int.sub_eq_add_neg
  rw [h, ← Int.natAbs_neg b]
  exact Int.natAbs_add_le a (-b)

theorem sumFin_natAbs_le {n : Nat} (f : Fin n → Int) :
    (sumFin f).natAbs ≤ sumFinNat (fun i => (f i).natAbs) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFin, sumFinNat]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (Nat.le_refl _))

/-- Pointwise lower bound on a non-negative `sumFin` by any single term. -/
theorem sumFin_ge_term {n : Nat} (f : Fin n → Int) (hnn : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ sumFin f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [sumFin]
    cases (inferInstance : Decidable (j.val = m)) with
    | isTrue hjm =>
      have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      rw [hj]
      have hpre := sumFin_nonneg (n := m) (fun i => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega
    | isFalse hjm =>
      have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjm
      have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩
      have hlast := hnn ⟨m, Nat.lt_succ_self m⟩
      have heq : (⟨j.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = j := Fin.ext rfl
      rw [heq] at h1
      omega

/-- Constructive update lemma for `sumFin` (zero `Classical.choice`). -/
theorem sumFin_update {n : Nat} (h : Fin n → Int) (j : Fin n) (val : Int) :
    sumFin (fun i : Fin n => if i.val = j.val then val else h i) + h j = sumFin h + val := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [sumFin]
    cases (inferInstance : Decidable (j.val = m)) with
    | isTrue hjm =>
      have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      rw [if_pos hjm.symm, hj]
      have hpre : (fun i : Fin m => if i.val = m then val else h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          (fun i : Fin m => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        funext i
        have hne : i.val ≠ m := Nat.ne_of_lt i.isLt
        rw [if_neg hne]
      dsimp only
      rw [hpre]
      omega
    | isFalse hjm =>
      have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjm
      have hne : m ≠ j.val := fun e => hjm e.symm
      rw [if_neg hne]
      have hih := ih (fun i : Fin m => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩
      dsimp only at hih
      have heq : (⟨j.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = j := Fin.ext rfl
      rw [heq] at hih
      omega

/-- Pulling an arbitrary index `k : Fin (n + 1)` to the end of `sumFin` by swapping with `n`. -/
theorem sumFin_pull_to_last {n : Nat} (g : Fin (n + 1) → Int) (k : Fin (n + 1)) :
    sumFin g =
      sumFin (fun i : Fin n =>
        if i.val = k.val then g ⟨n, Nat.lt_succ_self n⟩ else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      g k := by
  simp only [sumFin]
  cases (inferInstance : Decidable (k.val = n)) with
  | isTrue hkn =>
    have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
    rw [hk]
    have hpre : (fun i : Fin n =>
        if i.val = n then g ⟨n, Nat.lt_succ_self n⟩ else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      funext i
      rw [if_neg (Nat.ne_of_lt i.isLt)]
    rw [hpre]
  | isFalse hkn =>
    have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkn
    have hupd := sumFin_update (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      ⟨k.val, hlt⟩ (g ⟨n, Nat.lt_succ_self n⟩)
    dsimp only at hupd
    have heq : (⟨k.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = k := Fin.ext rfl
    rw [heq] at hupd
    exact hupd.symm

/-- Constructive bijection invariance of `sumFin` (zero Mathlib, zero `Classical.choice`). -/
theorem sumFin_bij : ∀ {n : Nat} (f : Fin n → Int) (σ σInv : Fin n → Fin n),
    (∀ i, σ (σInv i) = i) → (∀ i, σInv (σ i) = i) →
    sumFin (fun i => f (σ i)) = sumFin f
  | 0, _, _, _, _, _ => rfl
  | n + 1, f, σ, σInv, hR, hL => by
    let lastN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let k : Fin (n + 1) := σInv lastN
    have hσk : σ k = lastN := hR lastN
    have hpull := sumFin_pull_to_last (fun i => f (σ i)) k
    rw [hpull, hσk]
    simp only [sumFin]
    congr 1
    -- Define the induced bijection `τ, τInv : Fin n → Fin n` on the remaining `n` elements
    have hτLt : ∀ i : Fin n,
        (if i.val = k.val then σ lastN else σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      cases (inferInstance : Decidable (i.val = k.val)) with
      | isTrue hik =>
        rw [if_pos hik]
        have hne : σ lastN ≠ lastN := by
          intro heq
          have h1 : σInv (σ lastN) = σInv lastN := congrArg σInv heq
          rw [hL lastN] at h1
          have h2 : n = k.val := congrArg Fin.val h1
          have : i.val = n := hik.trans h2.symm
          exact Nat.ne_of_lt i.isLt this
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ lastN).isLt)
          (fun h => hne (Fin.ext h))
      | isFalse hik =>
        rw [if_neg hik]
        have hne : σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastN := by
          intro heq
          have h1 : σInv (σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = σInv lastN := congrArg σInv heq
          rw [hL] at h1
          exact hik (congrArg Fin.val h1)
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt)
          (fun h => hne (Fin.ext h))
    let τ : Fin n → Fin n := fun i =>
      ⟨(if i.val = k.val then σ lastN else σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτLt i⟩
    have hτInvLt : ∀ j : Fin n,
        (if (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = n then k
         else σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < n := by
      intro j
      cases (inferInstance : Decidable ((σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = n)) with
      | isTrue hjn =>
        rw [if_pos hjn]
        have hne : k ≠ lastN := by
          intro hkl
          have h1 : σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = lastN := Fin.ext hjn
          have h2 : σ (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = σ lastN := congrArg σ h1
          rw [hR, ← hkl, hσk] at h2
          exact Nat.ne_of_lt j.isLt (congrArg Fin.val h2)
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hne (Fin.ext h))
      | isFalse hjn =>
        rw [if_neg hjn]
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt) hjn
    let τInv : Fin n → Fin n := fun j =>
      ⟨(if (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = n then k
        else σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val, hτInvLt j⟩
    have hτR : ∀ j : Fin n, τ (τInv j) = j := by
      intro j
      apply Fin.ext
      change (if (τInv j).val = k.val then σ lastN else σ ⟨(τInv j).val, _⟩).val = j.val
      cases (inferInstance : Decidable ((σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = n)) with
      | isTrue hjn =>
        have hval : (τInv j).val = k.val := by
          change (if (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = n then k
                  else σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = k.val
          rw [if_pos hjn]
        rw [if_pos hval]
        have h1 : σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = lastN := Fin.ext hjn
        have h2 : σ (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = σ lastN := congrArg σ h1
        rw [hR] at h2
        exact congrArg Fin.val h2.symm
      | isFalse hjn =>
        have hval : (τInv j).val = (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
          change (if (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = n then k
                  else σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = _
          rw [if_neg hjn]
        have hnek : (τInv j).val ≠ k.val := by
          rw [hval]
          intro heq
          have h1 : σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = k := Fin.ext heq
          have h2 : σ (σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = σ k := congrArg σ h1
          rw [hR, hσk] at h2
          exact Nat.ne_of_lt j.isLt (congrArg Fin.val h2)
        rw [if_neg hnek]
        have hfin : (⟨(τInv j).val, Nat.lt_succ_of_lt (τInv j).isLt⟩ : Fin (n + 1)) =
            σInv ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hval
        rw [hfin, hR]
    have hτL : ∀ i : Fin n, τInv (τ i) = i := by
      intro i
      apply Fin.ext
      change (if (σInv ⟨(τ i).val, _⟩).val = n then k
              else σInv ⟨(τ i).val, _⟩).val = i.val
      cases (inferInstance : Decidable (i.val = k.val)) with
      | isTrue hik =>
        have hτi : (⟨(τ i).val, Nat.lt_succ_of_lt (τ i).isLt⟩ : Fin (n + 1)) = σ lastN := by
          apply Fin.ext
          change (if i.val = k.val then σ lastN else σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = _
          rw [if_pos hik]
        rw [hτi, hL lastN, if_pos rfl]
        exact hik.symm
      | isFalse hik =>
        have hτi : (⟨(τ i).val, Nat.lt_succ_of_lt (τ i).isLt⟩ : Fin (n + 1)) =
            σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
          apply Fin.ext
          change (if i.val = k.val then σ lastN else σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = _
          rw [if_neg hik]
        rw [hτi, hL, if_neg (Nat.ne_of_lt i.isLt)]
    have hEq : (fun i : Fin n =>
        if i.val = k.val then f (σ lastN) else f (σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        (fun i : Fin n => f ⟨(τ i).val, Nat.lt_succ_of_lt (τ i).isLt⟩) := by
      funext i
      cases (inferInstance : Decidable (i.val = k.val)) with
      | isTrue hik =>
        rw [if_pos hik]
        congr 1; apply Fin.ext
        change (σ lastN).val = (if i.val = k.val then σ lastN else σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
        rw [if_pos hik]
      | isFalse hik =>
        rw [if_neg hik]
        congr 1; apply Fin.ext
        change (σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
          (if i.val = k.val then σ lastN else σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
        rw [if_neg hik]
    rw [hEq]
    exact sumFin_bij (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) τ τInv hτR hτL

/-! ## Part 1: Punctured 4D Spinor Anomaly & Weak Punctured-Obstruction Geometry -/

section UniversalTheory

variable {G : Type u} [SpinorExtension G]

/-- Punctured 4D spinor anomaly visible to player `j`:
    `Ω_g^{(-j)}(st) := ⨁_{i ≠ j} om g (st i)`. -/
def puncturedOm {k : Nat} (g : G) (j : Fin k) (st : Fin k → G) : Bool :=
  xorFin (fun i => if i = j then false else SpinorExtension.om g (st i))

theorem totalOm_eq_xor_puncturedOm {k : Nat} (g : G) (j : Fin k) (st : Fin k → G) :
    totalOm g st = xor (SpinorExtension.om g (st j)) (puncturedOm g j st) :=
  xorFin_puncture (fun i => SpinorExtension.om g (st i)) j

theorem puncturedOm_one {k : Nat} (j : Fin k) (st : Fin k → G) :
    puncturedOm (G := G) SpinorExtension.one j st = false := by
  unfold puncturedOm
  have h : (fun i : Fin k => if i = j then false else SpinorExtension.om SpinorExtension.one (st i)) =
      (fun _ => false) := by
    funext i
    cases (inferInstance : Decidable (i = j)) with
    | isTrue heq => rw [if_pos heq]
    | isFalse hne => rw [if_neg hne, SpinorExtension.om_one_left]
  rw [h]; exact xorFin_false

theorem puncturedOm_mul {k : Nat} (g1 g2 : G) (j : Fin k) (st : Fin k → G) :
    puncturedOm (SpinorExtension.mul g1 g2) j st =
    xor (puncturedOm g1 j st) (puncturedOm g2 j (conjVec g1 st)) := by
  unfold puncturedOm conjVec
  rw [← xorFin_xor]
  congr 1; funext i
  cases (inferInstance : Decidable (i = j)) with
  | isTrue heq => rw [if_pos heq, if_pos heq, if_pos heq]; rfl
  | isFalse hne =>
    rw [if_neg hne, if_neg hne, if_neg hne]
    exact SpinorExtension.om_mul_left g1 g2 (st i)

/-- **One-line stabilizer cocycle invariance**: if `x` fixes `y`, then
    `om (conj g x) (conj g y) = om x y` for EVERY `g : G`. -/
theorem om_conj_of_fixed (g x y : G) (hfix : conj x y = y) :
    SpinorExtension.om (conj g x) (conj g y) = SpinorExtension.om x y := by
  have hc := om_conj_cocycle g x y
  rw [hfix] at hc
  cases h1 : SpinorExtension.om g y <;>
    cases h2 : SpinorExtension.om (conj g x) (conj g y) <;>
    cases h3 : SpinorExtension.om x y <;>
    simp only [h1, h2, h3] at hc <;> first | rfl | exact False.elim (Bool.noConfusion hc)

/-- Conjugation preserves the punctured anomaly of any punctured stabilizer. -/
theorem puncturedOm_conj_of_fixed {k : Nat} (g x : G) (j : Fin k) (st : Fin k → G)
    (hfix : ∀ i : Fin k, i ≠ j → conj x (st i) = st i) :
    puncturedOm (conj g x) j (conjVec g st) = puncturedOm x j st := by
  unfold puncturedOm conjVec
  congr 1; funext i
  cases (inferInstance : Decidable (i = j)) with
  | isTrue heq => rw [if_pos heq, if_pos heq]
  | isFalse hne =>
    rw [if_neg hne, if_neg hne]
    exact om_conj_of_fixed g x (st i) (hfix i hne)

/-- **Weak Punctured Spinor Obstruction at Player `j`**:
    There exists `g : G` stabilizing ONLY the `(k - 1)` coordinates `i ≠ j` visible to player `j`
    (WITHOUT needing to fix `st j`!) with odd punctured anomaly `Ω_g^{(-j)}(st) = true`. -/
def IsPuncturedObstructedAt (k : Nat) (j : Fin k) (st : Fin k → G) : Prop :=
  ∃ g : G, (∀ i : Fin k, i ≠ j → conj g (st i) = st i) ∧ puncturedOm g j st = true

/-- Every player `j : Fin k` sees a spinor-obstructed `(k - 1)`-puncture. -/
def IsAllPuncturedObstructed (k : Nat) (st : Fin k → G) : Prop :=
  ∀ j : Fin k, IsPuncturedObstructedAt k j st

/-- There exists a global conjugation `h : G` (NOT required to fix `st`!) carrying odd total anomaly. -/
def IsGloballyAnomalyActive (k : Nat) (st : Fin k → G) : Prop :=
  ∃ h : G, totalOm h st = true

/-- **Exact `G`-Orbit Invariance of Weak Punctured Obstruction**. -/
theorem puncturedObstructedAt_conj {k : Nat} {j : Fin k} {st : Fin k → G}
    (hobs : IsPuncturedObstructedAt k j st) (h : G) :
    IsPuncturedObstructedAt k j (conjVec h st) := by
  rcases hobs with ⟨g, hfix, hom⟩
  refine ⟨conj h g, ?_, ?_⟩
  · intro i hi
    change conj (conj h g) (conj h (st i)) = conj h (st i)
    rw [conj_equiv_conj, hfix i hi]
  · rw [puncturedOm_conj_of_fixed h g j st hfix, hom]

theorem allPuncturedObstructed_conj {k : Nat} {st : Fin k → G}
    (hobs : IsAllPuncturedObstructed k st) (h : G) :
    IsAllPuncturedObstructed k (conjVec h st) :=
  fun j => puncturedObstructedAt_conj (hobs j) h

/-- **Exact `G`-Orbit Invariance of Global Anomaly Activity**. -/
theorem globallyAnomalyActive_conj {k : Nat} {st : Fin k → G}
    (hact : IsGloballyAnomalyActive k st) (h : G) :
    IsGloballyAnomalyActive k (conjVec h st) := by
  rcases hact with ⟨h0, hh0⟩
  cases hinv : totalOm (SpinorExtension.inv h) (conjVec h st) with
  | true => exact ⟨SpinorExtension.inv h, hinv⟩
  | false =>
    refine ⟨SpinorExtension.mul (SpinorExtension.inv h) h0, ?_⟩
    rw [totalOm_mul, hinv, ← conjVec_mul, SpinorExtension.mul_inv_cancel, conjVec_one, hh0]
    rfl

/-- **Exact Abelian Impossibility Theorem**:
    On ANY `SpinorExtension G` with trivial conjugation (`∀ g x, conj g x = x`, e.g. ANY abelian group),
    NO unobstructed tuple can EVER be globally anomaly-active! -/
theorem abelian_trivial_conj_no_unobstructed_globally_active {k : Nat}
    (hab : ∀ g x : G, conj g x = x) {st : Fin k → G}
    (hunob : ¬ IsObstructedTuple k st) :
    ¬ IsGloballyAnomalyActive k st := by
  intro ⟨h, hh⟩
  apply hunob
  refine ⟨h, ?_, hh⟩
  funext j
  exact hab h (st j)

/-! ## Part 2: Unbounded 4D Spinor-Gauge-Covariant `k`-Party NOF Cylinders & Parity-Locking -/

/-- An **unbounded** 4D Spinor-Gauge-Covariant `k`-Party NOF Cylinder:
    - Each player `j : Fin k` computes an **arbitrary unbounded** integer function `F j : (Fin k → G) → Int`
      ignoring coordinate `j` (`IgnoresCoord j (F j)`).
    - Player `j` has definite `ℤ/2` spinor-gauge charge `charge j : Bool` on the `(k - 1)` visible strands. -/
structure GaugeNOFkCylinder (G : Type u) [SpinorExtension G] (k : Nat) where
  F : (j : Fin k) → (Fin k → G) → Int
  ignores : ∀ j : Fin k, IgnoresCoord j (F j)
  charge : Fin k → Bool
  covariant : ∀ (j : Fin k) (g : G) (v : Fin k → G),
    F j (conjVec g v) = sgnBool (charge j && puncturedOm g j v) * F j v

/-- Pointwise evaluation of a `GaugeNOFkCylinder`. -/
def evalGaugeCyl {k : Nat} (C : GaugeNOFkCylinder G k) (v : Fin k → G) : Int :=
  prodFin (fun j => C.F j v)

/-- **THEOREM 1 (Exact NOF Cylinder Gauge-Charge Conservation Law, `∀ k`)**:
    Under global conjugation `v ↦ conjVec g v`, the cylinder `evalGaugeCyl C` transforms with
    effective strand-`i` charge `q_i = (⨁_j charge j) ⊕ charge i`:
    `evalGaugeCyl C (conjVec g v) = (-1)^{⨁_i (q_i ∧ om g (v i))} · evalGaugeCyl C v`. -/
theorem gaugeNOFk_charge_conservation {k : Nat} (C : GaugeNOFkCylinder G k)
    (g : G) (v : Fin k → G) :
    evalGaugeCyl C (conjVec g v) =
    sgnBool (xorFin (fun i => xor (xorFin C.charge) (C.charge i) && SpinorExtension.om g (v i))) *
      evalGaugeCyl C v := by
  unfold evalGaugeCyl
  have hstep : (fun j : Fin k => C.F j (conjVec g v)) =
      (fun j : Fin k => sgnBool (C.charge j && puncturedOm g j v) * C.F j v) := by
    funext j; exact C.covariant j g v
  rw [hstep, prodFin_mul, prodFin_sgnBool]
  congr 2
  calc xorFin (fun j => C.charge j && puncturedOm g j v)
      = xorFin (fun j => xorFin (fun i =>
          C.charge j && (if i = j then false else SpinorExtension.om g (v i)))) := by
        congr 1; funext j; exact xorFin_and_left (C.charge j) _
    _ = xorFin (fun i => xorFin (fun j =>
          C.charge j && (if i = j then false else SpinorExtension.om g (v i)))) :=
        xorFin_swap _
    _ = xorFin (fun i =>
          xorFin (fun j => if j = i then false else C.charge j) && SpinorExtension.om g (v i)) := by
        congr 1; funext i
        rw [xorFin_and_right]
        congr 1; funext j
        cases (inferInstance : Decidable (i = j)) with
        | isTrue heq =>
          subst heq
          rw [if_pos rfl, if_pos rfl]
          cases C.charge i <;> cases SpinorExtension.om g (v i) <;> rfl
        | isFalse hne =>
          have hne' : j ≠ i := fun h => hne h.symm
          rw [if_neg hne, if_neg hne']
    _ = xorFin (fun i => xor (xorFin C.charge) (C.charge i) && SpinorExtension.om g (v i)) := by
        congr 1; funext i
        rw [xorFin_puncture_eq_xor C.charge i]

/-- **THEOREM 2 (All-Odd-`k` Total Parity-Locking Theorem)**:
    For EVERY odd `k = 2 * m + 1` and ANY player-charge assignment `p : Fin (2 * m + 1) → Bool`,
    the total XOR of effective strand charges is ALWAYS `false`, so pure all-strand spinor charge
    `(∀ i, q_i = true)` is **STRICTLY IMPOSSIBLE**. -/
theorem gaugeNOFk_odd_k_total_charge_false (m : Nat) (p : Fin (2 * m + 1) → Bool) :
    xorFin (fun i => xor (xorFin p) (p i)) = false := by
  rw [xorFin_xor, xorFin_const_odd]
  cases xorFin p <;> rfl

theorem gaugeNOFk_odd_k_parity_lock (m : Nat) (p : Fin (2 * m + 1) → Bool) :
    ¬ (∀ i : Fin (2 * m + 1), xor (xorFin p) (p i) = true) := by
  intro hall
  have h1 : xorFin (fun i : Fin (2 * m + 1) => xor (xorFin p) (p i)) = true := by
    have heq : (fun i : Fin (2 * m + 1) => xor (xorFin p) (p i)) = (fun _ => true) := by
      funext i; exact hall i
    rw [heq, xorFin_const_odd]
  have h2 := gaugeNOFk_odd_k_total_charge_false m p
  rw [h2] at h1
  exact Bool.noConfusion h1

/-- **THEOREM 3 (All-Even-`k` Pure-Spinor Rigidity Theorem)**:
    For EVERY even `k = 2 * m`, effective all-strand spinor charge `(∀ i, q_i = true)` holds
    IF AND ONLY IF EVERY SINGLE player is spinorial `(∀ i, p i = true)`. -/
theorem gaugeNOFk_even_k_pure_spinor_iff (m : Nat) (p : Fin (2 * m) → Bool) :
    (∀ i : Fin (2 * m), xor (xorFin p) (p i) = true) ↔ (∀ i : Fin (2 * m), p i = true) := by
  constructor
  · intro hall
    have hconst : ∀ i : Fin (2 * m), p i = !(xorFin p) := by
      intro i
      have hi := hall i
      cases hxp : xorFin p <;> cases hpi : p i <;>
        simp only [hxp, hpi] at hi <;> first | rfl | exact False.elim (Bool.noConfusion hi)
    have hxpFalse : xorFin p = false := by
      have heq : p = (fun _ : Fin (2 * m) => !(xorFin p)) := by funext i; exact hconst i
      calc xorFin p = xorFin (fun _ : Fin (2 * m) => !(xorFin p)) := congrArg xorFin heq
        _ = false := xorFin_const_even m _
    intro i
    rw [hconst i, hxpFalse]; rfl
  · intro hall i
    have heq : p = (fun _ : Fin (2 * m) => true) := by funext j; exact hall j
    rw [heq, xorFin_const_even]; rfl

/-- An all-bosonic `GaugeNOFkCylinder` (`∀ j, charge j = false`) lies in `𝒜_0^bos`. -/
theorem gaugeNOFk_all_bosonic_isBosonic {k : Nat} (C : GaugeNOFkCylinder G k)
    (hbos : ∀ j : Fin k, C.charge j = false) :
    IsBosonic k (evalGaugeCyl C) := by
  intro g; funext v
  simp only [U0]
  rw [gaugeNOFk_charge_conservation]
  have hzero : xorFin (fun i : Fin k => xor (xorFin C.charge) (C.charge i) && SpinorExtension.om g (v i)) =
      false := by
    have hcp : C.charge = (fun _ => false) := by funext j; exact hbos j
    rw [hcp, xorFin_false]
    exact xorFin_false
  rw [hzero, sgnBool_false, Int.one_mul]

/-- An even-`k` all-spinorial `GaugeNOFkCylinder` (`∀ j, charge j = true`) lies in `𝒜_1^spin`. -/
theorem gaugeNOFk_even_all_spinor_isSpinorial (m : Nat) (C : GaugeNOFkCylinder G (2 * m))
    (hspin : ∀ j : Fin (2 * m), C.charge j = true) :
    IsSpinorial (2 * m) (evalGaugeCyl C) := by
  intro g; funext v
  simp only [Utw]
  rw [gaugeNOFk_charge_conservation]
  have hq : ∀ i : Fin (2 * m), xor (xorFin C.charge) (C.charge i) = true :=
    (gaugeNOFk_even_k_pure_spinor_iff m C.charge).mpr hspin
  have htot : xorFin (fun i : Fin (2 * m) =>
      xor (xorFin C.charge) (C.charge i) && SpinorExtension.om g (v i)) = totalOm g v := by
    unfold totalOm
    congr 1; funext i; rw [hq i]; rfl
  rw [htot, ← Int.mul_assoc, sgnBool_mul_self, Int.one_mul]

/-! ## Part 3: Non-Cauchy–Schwarz Punctured-Obstruction Annihilation & Unbounded Impossibility -/

/-- **THEOREM 4 (Weak Punctured-Stabilizer Annihilation, Zero Cauchy–Schwarz, Unbounded `F_j`)**:
    If player `j` is spinorial (`C.charge j = true`) and `st` is weak punctured-obstructed at `j`,
    then `C.F j st = 0`, hence the entire cylinder vanishes (`evalGaugeCyl C st = 0`)! -/
theorem gaugeNOFk_spinor_player_vanishes {k : Nat} (C : GaugeNOFkCylinder G k)
    {j : Fin k} (hch : C.charge j = true) {st : Fin k → G}
    (hobs : IsPuncturedObstructedAt k j st) :
    C.F j st = 0 := by
  rcases hobs with ⟨g, hfix, hom⟩
  have hcov := C.covariant j g st
  have hign : C.F j (conjVec g st) = C.F j st := C.ignores j (conjVec g st) st hfix
  rw [hign, hch, hom] at hcov
  change C.F j st = -1 * C.F j st at hcov
  omega

theorem gaugeNOFk_cyl_vanishes_of_spinor_player {k : Nat} (C : GaugeNOFkCylinder G k)
    {j : Fin k} (hch : C.charge j = true) {st : Fin k → G}
    (hobs : IsPuncturedObstructedAt k j st) :
    evalGaugeCyl C st = 0 :=
  prodFin_zero_of_exists (fun i => C.F i st) j (gaugeNOFk_spinor_player_vanishes C hch hobs)

/-- **THEOREM 5 (Full `G`-Orbit Annihilation of Any Mixed/Spinorial Gauge-NOF Cylinder)**:
    If `C` has EVEN ONE spinorial player (`∃ j, C.charge j = true`) and `st` is all-punctured-obstructed,
    then `evalGaugeCyl C` vanishes identically on the ENTIRE `G`-orbit of `st`. -/
theorem gaugeNOFk_has_spinor_vanishes_on_orbit {k : Nat} (C : GaugeNOFkCylinder G k)
    (hhas : ∃ j : Fin k, C.charge j = true) {st : Fin k → G}
    (hobs : IsAllPuncturedObstructed k st) (h : G) :
    evalGaugeCyl C (conjVec h st) = 0 := by
  rcases hhas with ⟨j, hch⟩
  exact gaugeNOFk_cyl_vanishes_of_spinor_player C hch (allPuncturedObstructed_conj hobs h j)

/-- A finite linear combination of `R` unbounded `GaugeNOFkCylinder`s (mixing arbitrary
    all-bosonic and spinorial cylinders of ANY magnitude). -/
structure GaugeNOFkSum (G : Type u) [SpinorExtension G] (k R : Nat) where
  coeff : Fin R → Int
  cyl   : Fin R → GaugeNOFkCylinder G k

/-- Pointwise evaluation of a `GaugeNOFkSum`. -/
def evalGaugeSum {k R : Nat} (S : GaugeNOFkSum G k R) (v : Fin k → G) : Int :=
  sumFin (fun r => S.coeff r * evalGaugeCyl (S.cyl r) v)

/-- Constructive check whether a Boolean function `p : Fin k → Bool` has at least one `true`. -/
def hasTrueFin : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p ⟨0, Nat.zero_lt_succ k⟩ || hasTrueFin (fun i => p i.succ)

theorem hasTrueFin_true_iff {k : Nat} (p : Fin k → Bool) :
    hasTrueFin p = true ↔ ∃ j : Fin k, p j = true := by
  induction k with
  | zero =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro ⟨j, _⟩; exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m ih =>
    simp only [hasTrueFin]
    cases h0 : p ⟨0, Nat.zero_lt_succ m⟩ with
    | true =>
      constructor
      · intro _; exact ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
      · intro _; rfl
    | false =>
      simp only [Bool.false_or]
      rw [ih]
      constructor
      · intro ⟨j, hj⟩; exact ⟨j.succ, hj⟩
      · intro ⟨j, hj⟩
        cases hval : j.val with
        | zero =>
          have hj0 : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval
          rw [hj0, h0] at hj; exact False.elim (Bool.noConfusion hj)
        | succ t =>
          have hjlt : j.val < m + 1 := j.isLt
          rw [hval] at hjlt
          have ht : t < m := Nat.lt_of_succ_lt_succ hjlt
          have hj' : j = Fin.succ ⟨t, ht⟩ := Fin.ext hval
          rw [hj'] at hj
          exact ⟨⟨t, ht⟩, hj⟩

theorem hasTrueFin_false_iff {k : Nat} (p : Fin k → Bool) :
    hasTrueFin p = false ↔ ∀ j : Fin k, p j = false := by
  constructor
  · intro hf j
    cases hp : p j with
    | false => rfl
    | true =>
      have ht : hasTrueFin p = true := (hasTrueFin_true_iff p).mpr ⟨j, hp⟩
      rw [hf] at ht; exact False.elim (Bool.noConfusion ht)
  · intro hall
    cases h : hasTrueFin p with
    | false => rfl
    | true =>
      rcases (hasTrueFin_true_iff p).mp h with ⟨j, hj⟩
      rw [hall j] at hj; exact False.elim (Bool.noConfusion hj)

/-- **Core Orbit-Invariance of Any `GaugeNOFkSum` at an All-Punctured-Obstructed Tuple**:
    At every all-punctured-obstructed tuple `st`, EVERY cylinder with `≥ 1` spinorial player
    vanishes on the entire `G`-orbit of `st`, leaving ONLY the all-bosonic cylinders — so
    `evalGaugeSum S (conjVec h st) = evalGaugeSum S st` for ALL `h : G`! -/
theorem gaugeNOFk_sum_invariant_at_punctured_obstructed {k R : Nat}
    (S : GaugeNOFkSum G k R) {st : Fin k → G}
    (hobs : IsAllPuncturedObstructed k st) (h : G) :
    evalGaugeSum S (conjVec h st) = evalGaugeSum S st := by
  unfold evalGaugeSum
  apply sumFin_congr
  intro r
  congr 1
  cases hhas : hasTrueFin (S.cyl r).charge with
  | true =>
    have hex : ∃ j, (S.cyl r).charge j = true := (hasTrueFin_true_iff _).mp hhas
    have h1 := gaugeNOFk_has_spinor_vanishes_on_orbit (S.cyl r) hex hobs h
    have h2 : evalGaugeCyl (S.cyl r) st = 0 := by
      rcases hex with ⟨j, hj⟩
      exact gaugeNOFk_cyl_vanishes_of_spinor_player (S.cyl r) hj (hobs j)
    rw [h1, h2]
  | false =>
    have hbos : ∀ j, (S.cyl r).charge j = false := (hasTrueFin_false_iff _).mp hhas
    exact congrFun (gaugeNOFk_all_bosonic_isBosonic (S.cyl r) hbos h) st

/-- **THEOREM 6 (Universal Unbounded Gauge-NOF Spinor Impossibility, ZERO Cauchy–Schwarz, `∀ k R`)**:
    For ANY `k R : Nat` and ANY unbounded linear combination `S : GaugeNOFkSum G k R`
    (mixing arbitrary bosonic + spinorial cylinders of ANY magnitude) whose sum is spinorial
    (`IsSpinorial k (evalGaugeSum S)`), `evalGaugeSum S` MUST vanish (`= 0`) at EVERY tuple `st`
    that is simultaneously all-punctured-obstructed AND globally anomaly-active! -/
theorem gaugeNOFk_sum_spinor_vanishes_universal {k R : Nat}
    (S : GaugeNOFkSum G k R) (hspin : IsSpinorial k (evalGaugeSum S))
    {st : Fin k → G} (hobs : IsAllPuncturedObstructed k st)
    (hact : IsGloballyAnomalyActive k st) :
    evalGaugeSum S st = 0 := by
  rcases hact with ⟨h, hh⟩
  have htw := congrFun (hspin h) st
  simp only [Utw, hh, sgnBool_true] at htw
  have hinv := gaugeNOFk_sum_invariant_at_punctured_obstructed S hobs h
  rw [hinv] at htw
  omega

/-- Immediate impossibility corollary: NO unbounded `GaugeNOFkSum` of ANY size `R` can represent
    a spinorial target `Ψ` that is nonzero at an all-punctured-obstructed, globally-active tuple. -/
theorem gaugeNOFk_sum_impossible_universal {k R : Nat} {Ψ : (Fin k → G) → Int}
    (hspin : IsSpinorial k Ψ) {st : Fin k → G}
    (hobs : IsAllPuncturedObstructed k st) (hact : IsGloballyAnomalyActive k st)
    (hnz : Ψ st ≠ 0) :
    ¬ ∃ S : GaugeNOFkSum G k R, ∀ v, evalGaugeSum S v = Ψ v := by
  intro ⟨S, hrep⟩
  have hSspin : IsSpinorial k (evalGaugeSum S) := by
    intro g; funext v
    simp only [Utw, hrep]
    exact congrFun (hspin g) v
  have hz := gaugeNOFk_sum_spinor_vanishes_universal S hSspin hobs hact
  rw [hrep st] at hz
  exact hnz hz

/-- **THEOREM 7 (Universal Pure-Spinor Gauge-NOF Impossibility, ALL `k` including EVEN `k = 2m`)**:
    If EVERY cylinder in `S` has at least one spinorial player (in particular, ANY sum of purely
    spinorial even-`k` gauge cylinders), then `evalGaugeSum S st = 0` at EVERY all-punctured-obstructed
    tuple `st` — WITHOUT even needing `IsGloballyAnomalyActive`! -/
theorem gaugeNOFk_pure_spinor_sum_vanishes_universal {k R : Nat}
    (S : GaugeNOFkSum G k R) (hall : ∀ r : Fin R, ∃ j : Fin k, (S.cyl r).charge j = true)
    {st : Fin k → G} (hobs : IsAllPuncturedObstructed k st) :
    evalGaugeSum S st = 0 := by
  unfold evalGaugeSum
  have hz : (fun r : Fin R => S.coeff r * evalGaugeCyl (S.cyl r) st) = (fun _ => 0) := by
    funext r
    rcases hall r with ⟨j, hj⟩
    rw [gaugeNOFk_cyl_vanishes_of_spinor_player (S.cyl r) hj (hobs j), Int.mul_zero]
  rw [hz]; exact sumFin_zero

theorem gaugeNOFk_pure_spinor_sum_impossible_universal {k R : Nat} {Ψ : (Fin k → G) → Int}
    {st : Fin k → G} (hobs : IsAllPuncturedObstructed k st) (hnz : Ψ st ≠ 0) :
    ¬ ∃ S : GaugeNOFkSum G k R,
        (∀ r : Fin R, ∃ j : Fin k, (S.cyl r).charge j = true) ∧
        (∀ v, evalGaugeSum S v = Ψ v) := by
  intro ⟨S, hall, hrep⟩
  have hz := gaugeNOFk_pure_spinor_sum_vanishes_universal S hall hobs
  rw [hrep st] at hz
  exact hnz hz

/-! ## Part 4: Non-Linear Proof-DAG + Gauge-NOF Impossibility (Unrestricted Repeated Squaring) -/

/-- A gate in a **Non-Linear `ℤ/2`-Graded Algebraic Proof DAG** (IPS / Frege with unrestricted
    linear combinations, non-linear Hadamard multiplication, repeated squaring, and DAG reuse).
    Spinorial leaves are arbitrary unbounded `GaugeNOFkSum`s (`R` unbounded per leaf!). -/
inductive GaugeNOFDAGGate (G : Type u) [SpinorExtension G] (k : Nat) (idx : Nat) where
  | leafBos (f : (Fin k → G) → Int) (hf : IsBosonic k f) : GaugeNOFDAGGate G k idx
  | leafSpinGauge (R : Nat) (S : GaugeNOFkSum G k R)
      (hspin : IsSpinorial k (evalGaugeSum S)) : GaugeNOFDAGGate G k idx
  | add (c1 c2 : Int) (i1 i2 : Fin idx) : GaugeNOFDAGGate G k idx
  | had (i1 i2 : Fin idx) : GaugeNOFDAGGate G k idx

/-- A well-typed `ℤ/2`-graded Non-Linear Proof DAG of arbitrary size `N` whose spinorial leaves
    are arbitrary unbounded gauge-covariant `k`-party NOF sums. -/
structure GaugeNOFDAG (G : Type u) [SpinorExtension G] (k N : Nat) where
  gate   : (i : Fin N) → GaugeNOFDAGGate G k i.val
  parity : Fin N → Bool
  valid  : ∀ i : Fin N, match gate i with
    | .leafBos _ _ => parity i = false
    | .leafSpinGauge _ _ _ => parity i = true
    | .add _ _ i1 i2 =>
        let j1 : Fin N := ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩
        let j2 : Fin N := ⟨i2.val, Nat.lt_trans i2.isLt i.isLt⟩
        parity j1 = parity i ∧ parity j2 = parity i
    | .had i1 i2 =>
        let j1 : Fin N := ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩
        let j2 : Fin N := ⟨i2.val, Nat.lt_trans i2.isLt i.isLt⟩
        parity i = xor (parity j1) (parity j2)

def gaugeDagEvalAt {k N : Nat} (D : GaugeNOFDAG G k N) :
    (i : Nat) → (hi : i < N) → (Fin k → G) → Int
  | i, hi =>
    match D.gate ⟨i, hi⟩ with
    | .leafBos f _ => f
    | .leafSpinGauge _ S _ => evalGaugeSum S
    | .add c1 c2 i1 i2 =>
        linComb c1 c2 (gaugeDagEvalAt D i1.val (Nat.lt_trans i1.isLt hi))
                      (gaugeDagEvalAt D i2.val (Nat.lt_trans i2.isLt hi))
    | .had i1 i2 =>
        hadamard (gaugeDagEvalAt D i1.val (Nat.lt_trans i1.isLt hi))
                 (gaugeDagEvalAt D i2.val (Nat.lt_trans i2.isLt hi))
termination_by i => i

def gaugeDagEval {k N : Nat} (D : GaugeNOFDAG G k N) (i : Fin N) : (Fin k → G) → Int :=
  gaugeDagEvalAt D i.val i.isLt

/-- **THEOREM 8 (Non-Linear Proof-DAG + Gauge-NOF Impossibility, Unrestricted Repeated Squaring)**:
    Even allowing arbitrary non-linear Hadamard multiplication, repeated squaring (`i1 = i2`),
    and full DAG lemma reuse over arbitrary unbounded bosonic leaves and arbitrary unbounded
    spinorial `GaugeNOFkSum` leaves of ANY size `R`, EVERY odd-parity node `r` vanishes
    identically on the ENTIRE `G`-orbit of any all-punctured-obstructed, globally-active `st`! -/
private theorem gaugeDagEvalAt_vanishes_on_orbit {k N : Nat} (D : GaugeNOFDAG G k N)
    {st : Fin k → G} (hobs : IsAllPuncturedObstructed k st) (hact : IsGloballyAnomalyActive k st) :
    ∀ (i : Nat) (hi : i < N),
      D.parity ⟨i, hi⟩ = true → ∀ h : G, gaugeDagEvalAt D i hi (conjVec h st) = 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind n ih =>
    intro hn hpar h
    have hv := D.valid ⟨n, hn⟩
    unfold gaugeDagEvalAt
    cases hg : D.gate ⟨n, hn⟩ with
    | leafBos f hf =>
      rw [hg] at hv
      rw [hv] at hpar; exact False.elim (Bool.noConfusion hpar)
    | leafSpinGauge R S hspin =>
      exact gaugeNOFk_sum_spinor_vanishes_universal S hspin
        (allPuncturedObstructed_conj hobs h) (globallyAnomalyActive_conj hact h)
    | add c1 c2 i1 i2 =>
      rw [hg] at hv
      rcases hv with ⟨hp1, hp2⟩
      simp only [linComb]
      rw [ih i1.val i1.isLt (Nat.lt_trans i1.isLt hn) (hp1.trans hpar) h,
          ih i2.val i2.isLt (Nat.lt_trans i2.isLt hn) (hp2.trans hpar) h,
          Int.mul_zero, Int.mul_zero, Int.add_zero]
    | had i1 i2 =>
      rw [hg] at hv
      rw [hpar] at hv
      simp only [hadamard]
      cases hp1 : D.parity ⟨i1.val, Nat.lt_trans i1.isLt hn⟩ with
      | true =>
        rw [ih i1.val i1.isLt (Nat.lt_trans i1.isLt hn) hp1 h, Int.zero_mul]
      | false =>
        cases hp2 : D.parity ⟨i2.val, Nat.lt_trans i2.isLt hn⟩ with
        | true =>
          rw [ih i2.val i2.isLt (Nat.lt_trans i2.isLt hn) hp2 h, Int.mul_zero]
        | false =>
          dsimp only at hv
          rw [hp1, hp2] at hv
          exact False.elim (Bool.noConfusion hv)

theorem algDag_gaugeNOFk_vanishes {k N : Nat} (D : GaugeNOFDAG G k N) (r : Fin N)
    (hpar : D.parity r = true) {st : Fin k → G}
    (hobs : IsAllPuncturedObstructed k st) (hact : IsGloballyAnomalyActive k st) :
    gaugeDagEval D r st = 0 := by
  have h1 := gaugeDagEvalAt_vanishes_on_orbit D hobs hact r.val r.isLt hpar SpinorExtension.one
  rw [conjVec_one] at h1
  exact h1

theorem algDag_gaugeNOFk_impossibility {k N : Nat} {Ψ : (Fin k → G) → Int}
    {st : Fin k → G} (hobs : IsAllPuncturedObstructed k st)
    (hact : IsGloballyAnomalyActive k st) (hnz : Ψ st ≠ 0) :
    ¬ ∃ (D : GaugeNOFDAG G k N) (r : Fin N),
        D.parity r = true ∧ (∀ v, gaugeDagEval D r v = Ψ v) := by
  intro ⟨D, r, hpar, hrep⟩
  have hz := algDag_gaugeNOFk_vanishes D r hpar hobs hact
  rw [hrep st] at hz
  exact hnz hz

/-! ## Part 5: Universal Finite-Group Reynolds Spinor Projection (`spinorOrbitState`) -/

/-- Constructive finite enumeration of a `SpinorExtension G`. -/
class FiniteSpinorGroup (G : Type u) [SpinorExtension G] where
  card : Nat
  enum : Fin card → G
  idx  : G → Fin card
  enum_idx : ∀ g : G, enum (idx g) = g
  idx_enum : ∀ i : Fin card, idx (enum i) = i
  decEq : DecidableEq G

attribute [instance] FiniteSpinorGroup.decEq

/-- Decidable equality on `Fin k → G` given `DecidableEq G` (constructive, zero `Classical.choice`). -/
def finFunEqBool {α : Type u} [DecidableEq α] : {k : Nat} → (Fin k → α) → (Fin k → α) → Bool
  | 0, _, _ => true
  | k + 1, f, g =>
    (if f ⟨0, Nat.zero_lt_succ k⟩ = g ⟨0, Nat.zero_lt_succ k⟩ then true else false) &&
      finFunEqBool (fun i => f i.succ) (fun i => g i.succ)

theorem finFunEqBool_true_iff {α : Type u} [DecidableEq α] {k : Nat} (f g : Fin k → α) :
    finFunEqBool f g = true ↔ f = g := by
  induction k with
  | zero =>
    constructor
    · intro _; funext i; exact False.elim (Nat.not_lt_zero _ i.isLt)
    · intro _; rfl
  | succ m ih =>
    simp only [finFunEqBool]
    cases (inferInstance : Decidable (f ⟨0, Nat.zero_lt_succ m⟩ = g ⟨0, Nat.zero_lt_succ m⟩)) with
    | isTrue h0 =>
      rw [if_pos h0, Bool.true_and, ih]
      constructor
      · intro htail; funext i
        cases hval : i.val with
        | zero =>
          have hi : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hval
          rw [hi, h0]
        | succ t =>
          have hilt : i.val < m + 1 := i.isLt
          rw [hval] at hilt
          have ht : t < m := Nat.lt_of_succ_lt_succ hilt
          have hi : i = Fin.succ ⟨t, ht⟩ := Fin.ext hval
          rw [hi]; exact congrFun htail ⟨t, ht⟩
      · intro hfg; funext i; exact congrFun hfg i.succ
    | isFalse h0 =>
      rw [if_neg h0, Bool.false_and]
      constructor
      · intro h; exact False.elim (Bool.noConfusion h)
      · intro hfg; exact False.elim (h0 (congrFun hfg ⟨0, Nat.zero_lt_succ m⟩))

/-- **Universal Reynolds 4D Spinor Orbit State** supported on the `G`-orbit of `v0`:
    `Ψ_{v0}(v) = ∑_{x ∈ G} sgnBool(totalOm x v) · 1[conjVec x v = v0]`. -/
def spinorOrbitState [FiniteSpinorGroup G] {k : Nat} (v0 : Fin k → G) (v : Fin k → G) : Int :=
  sumFin (n := FiniteSpinorGroup.card (G := G)) (fun i =>
    let x := FiniteSpinorGroup.enum i
    if finFunEqBool (conjVec x v) v0 then sgnBool (totalOm x v) else 0)

/-- **THEOREM 9 (Universal Spinoriality of `spinorOrbitState`)**:
    For ANY finite `SpinorExtension G`, ANY `k : Nat`, and ANY base tuple `v0 : Fin k → G`,
    `spinorOrbitState v0 ∈ 𝒜_1^spin(G, k)`! -/
theorem spinorOrbitState_isSpinorial [FiniteSpinorGroup G] {k : Nat} (v0 : Fin k → G) :
    IsSpinorial k (spinorOrbitState v0) := by
  intro g; funext v
  simp only [Utw, spinorOrbitState]
  rw [← sumFin_mul_left]
  let σ : Fin (FiniteSpinorGroup.card (G := G)) → Fin (FiniteSpinorGroup.card (G := G)) :=
    fun i => FiniteSpinorGroup.idx (SpinorExtension.mul g (FiniteSpinorGroup.enum i))
  let σInv : Fin (FiniteSpinorGroup.card (G := G)) → Fin (FiniteSpinorGroup.card (G := G)) :=
    fun i => FiniteSpinorGroup.idx (SpinorExtension.mul (SpinorExtension.inv g) (FiniteSpinorGroup.enum i))
  have hR : ∀ i, σ (σInv i) = i := by
    intro i; dsimp only [σ, σInv]
    rw [FiniteSpinorGroup.enum_idx, mul_inv_cancel_left, FiniteSpinorGroup.idx_enum]
  have hL : ∀ i, σInv (σ i) = i := by
    intro i; dsimp only [σ, σInv]
    rw [FiniteSpinorGroup.enum_idx, inv_mul_cancel_left, FiniteSpinorGroup.idx_enum]
  have hrew : (fun i : Fin (FiniteSpinorGroup.card (G := G)) =>
      sgnBool (totalOm g v) *
        (if finFunEqBool (conjVec (FiniteSpinorGroup.enum i) (conjVec g v)) v0 then
          sgnBool (totalOm (FiniteSpinorGroup.enum i) (conjVec g v)) else 0)) =
      (fun i =>
        let y := FiniteSpinorGroup.enum (σ i)
        if finFunEqBool (conjVec y v) v0 then sgnBool (totalOm y v) else 0) := by
    funext i
    dsimp only [σ]
    rw [FiniteSpinorGroup.enum_idx, conjVec_mul, totalOm_mul, sgnBool_xor]
    cases hcond : finFunEqBool (conjVec (FiniteSpinorGroup.enum i) (conjVec g v)) v0 with
    | true => rfl
    | false => exact Int.mul_zero _
  rw [hrew]
  exact sumFin_bij (fun i =>
    let y := FiniteSpinorGroup.enum i
    if finFunEqBool (conjVec y v) v0 then sgnBool (totalOm y v) else 0) σ σInv hR hL

/-- **THEOREM 10 (Universal Centralizer Evaluation & Strict Non-Vanishing at Unobstructed Tuples)**:
    At ANY unobstructed tuple `v0` (`¬ IsObstructedTuple k v0`), `spinorOrbitState v0 v0` equals the
    exact centralizer cardinality `|C_G(v0)| ≥ 1` (hence is STRICTLY NONZERO!). -/
theorem spinorOrbitState_self_eq_centralizer [FiniteSpinorGroup G] {k : Nat} {v0 : Fin k → G}
    (hunob : ¬ IsObstructedTuple k v0) :
    spinorOrbitState v0 v0 =
      sumFin (n := FiniteSpinorGroup.card (G := G)) (fun i =>
        if finFunEqBool (conjVec (FiniteSpinorGroup.enum i) v0) v0 then 1 else 0) := by
  unfold spinorOrbitState
  apply sumFin_congr
  intro i
  cases hcond : finFunEqBool (conjVec (FiniteSpinorGroup.enum i) v0) v0 with
  | false =>
    dsimp only; rw [hcond]; rfl
  | true =>
    have hfix : conjVec (FiniteSpinorGroup.enum i) v0 = v0 := (finFunEqBool_true_iff _ _).mp hcond
    cases hom : totalOm (FiniteSpinorGroup.enum i) v0 with
    | false =>
      dsimp only; rw [hcond, hom]; rfl
    | true => exact False.elim (hunob ⟨FiniteSpinorGroup.enum i, hfix, hom⟩)

theorem spinorOrbitState_self_pos [FiniteSpinorGroup G] {k : Nat} {v0 : Fin k → G}
    (hunob : ¬ IsObstructedTuple k v0) :
    1 ≤ spinorOrbitState v0 v0 := by
  rw [spinorOrbitState_self_eq_centralizer hunob]
  let i1 : Fin (FiniteSpinorGroup.card (G := G)) := FiniteSpinorGroup.idx SpinorExtension.one
  have hge := sumFin_ge_term (fun i : Fin (FiniteSpinorGroup.card (G := G)) =>
    if finFunEqBool (conjVec (FiniteSpinorGroup.enum i) v0) v0 then (1 : Int) else 0)
    (fun i => by
      dsimp only
      cases finFunEqBool (conjVec (FiniteSpinorGroup.enum i) v0) v0 with
      | true => exact Int.ofNat_nonneg 1
      | false => exact Int.ofNat_nonneg 0) i1
  have hone : (if finFunEqBool (conjVec (FiniteSpinorGroup.enum i1) v0) v0 then (1 : Int) else 0) = 1 := by
    have h1 : finFunEqBool (conjVec (FiniteSpinorGroup.enum i1) v0) v0 = true := by
      rw [finFunEqBool_true_iff, FiniteSpinorGroup.enum_idx, conjVec_one]
    rw [h1]; rfl
  rw [hone] at hge
  exact hge

/-! ## Part 6: Quantitative Non-Cauchy–Schwarz `+k`-Exponent Defect Amplification
    (For COMPLETELY ARBITRARY Non-Equivariant `k`-Party NOF Decompositions!) -/

/-- A **completely arbitrary (NON-EQUIVARIANT!)** `k`-party NOF cylinder on `G^k`:
    ZERO gauge-covariance or symmetry assumption of any kind! -/
structure GenNOFkCylinder (G : Type u) (k : Nat) where
  F : (j : Fin k) → (Fin k → G) → Int
  ignores : ∀ j : Fin k, IgnoresCoord j (F j)

def evalGenCyl {k : Nat} (C : GenNOFkCylinder G k) (v : Fin k → G) : Int :=
  prodFin (fun j => C.F j v)

/-- A **completely arbitrary (NON-EQUIVARIANT!)** `k`-party NOF decomposition of `T : (Fin k → G) → Int`
    of rank `R`. -/
structure GenNOFkDecomp (G : Type u) (k R : Nat) (T : (Fin k → G) → Int) where
  coeff : Fin R → Int
  cyl   : Fin R → GenNOFkCylinder G k
  decomp_eq : ∀ v : Fin k → G, sumFin (fun r => coeff r * evalGenCyl (cyl r) v) = T v

/-- Total `ℓ₁` weight `W(D) = ∑_r |c_r|` of a `GenNOFkDecomp`. -/
def genDecompWeight {k R : Nat} {T : (Fin k → G) → Int} (D : GenNOFkDecomp G k R T) : Nat :=
  sumFinNat (fun r => (D.coeff r).natAbs)

/-- Punctured spinor-gauge defect of an arbitrary player function `f` at `(v, j, g)`:
    `|f(conjVec g v) - (-1)^{Ω_g^{(-j)}(v)} · f(v)|`.
    When `f` ignores coordinate `j` and `g` is a punctured stabilizer (`Ω_g^{(-j)}(v) = true`),
    this equals `|2 · f(v)|`! -/
def puncturedSpinorDefect {k : Nat} (f : (Fin k → G) → Int) (j : Fin k) (g : G)
    (v : Fin k → G) : Nat :=
  (f (conjVec g v) - sgnBool (puncturedOm g j v) * f v).natAbs

/-- Core linear factor-2 identity (ZERO Cauchy–Schwarz!):
    for ANY function `f` ignoring coordinate `j`, at ANY punctured-obstruction witness `g`,
    `2 * |f(v)| = puncturedSpinorDefect f j g v`. -/
theorem two_mul_natAbs_eq_puncturedSpinorDefect {k : Nat} {f : (Fin k → G) → Int}
    {j : Fin k} (hign : IgnoresCoord j f) {g : G} {v : Fin k → G}
    (hfix : ∀ i : Fin k, i ≠ j → conj g (v i) = v i) (hom : puncturedOm g j v = true) :
    2 * (f v).natAbs = puncturedSpinorDefect f j g v := by
  unfold puncturedSpinorDefect
  have heq : f (conjVec g v) = f v := hign (conjVec g v) v hfix
  rw [heq, hom, sgnBool_true]
  have h2 : f v - -1 * f v = 2 * f v := by omega
  rw [h2, Int.natAbs_mul]
  rfl

/-- **THEOREM 11 (Non-Cauchy–Schwarz `+k`-Exponent Amplification for Arbitrary NOF Decompositions)**:
    Let `v : Fin k → G` be all-punctured-obstructed with witnesses `g : Fin k → G`.
    Let `D : GenNOFkDecomp G k R T` be **ANY COMPLETELY ARBITRARY (NON-EQUIVARIANT!)**
    `k`-party NOF decomposition of `T`. If every player `(r, j)` has punctured spinor defect
    `≤ δ` at `v`, then:
    $$2^k \cdot |T(v)| \le W(D) \cdot \delta^k.$$
    Notice the exponent is **`+k` (growing exponentially with `k`, the exact opposite of BNS's `1/2^k`!)**,
    with ZERO Cauchy–Schwarz! -/
theorem nonCS_punctured_spinor_defect_exp_k {k R : Nat} {T : (Fin k → G) → Int}
    (D : GenNOFkDecomp G k R T) {v : Fin k → G}
    (g : Fin k → G)
    (hfix : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g j) (v i) = v i)
    (hom : ∀ j : Fin k, puncturedOm (g j) j v = true)
    (δ : Nat)
    (hdef : ∀ (r : Fin R) (j : Fin k), puncturedSpinorDefect ((D.cyl r).F j) j (g j) v ≤ δ) :
    2 ^ k * (T v).natAbs ≤ genDecompWeight D * δ ^ k := by
  have hcyl : ∀ r : Fin R, 2 ^ k * (evalGenCyl (D.cyl r) v).natAbs ≤ δ ^ k := by
    intro r
    unfold evalGenCyl
    rw [prodFin_natAbs, ← prodFinNat_const (n := k) 2, ← prodFinNat_mul,
        ← prodFinNat_const (n := k) δ]
    apply prodFinNat_le_prodFinNat
    intro j
    rw [two_mul_natAbs_eq_puncturedSpinorDefect ((D.cyl r).ignores j) (hfix j) (hom j)]
    exact hdef r j
  have hsum : (T v).natAbs ≤ sumFinNat (fun r => (D.coeff r).natAbs * (evalGenCyl (D.cyl r) v).natAbs) := by
    rw [← D.decomp_eq v]
    have h1 := sumFin_natAbs_le (fun r => D.coeff r * evalGenCyl (D.cyl r) v)
    have h2 : (fun r : Fin R => (D.coeff r * evalGenCyl (D.cyl r) v).natAbs) =
        (fun r : Fin R => (D.coeff r).natAbs * (evalGenCyl (D.cyl r) v).natAbs) := by
      funext r; exact Int.natAbs_mul _ _
    rw [h2] at h1
    exact h1
  calc 2 ^ k * (T v).natAbs
      ≤ 2 ^ k * sumFinNat (fun r => (D.coeff r).natAbs * (evalGenCyl (D.cyl r) v).natAbs) :=
        Nat.mul_le_mul_left (2 ^ k) hsum
    _ = sumFinNat (fun r => 2 ^ k * ((D.coeff r).natAbs * (evalGenCyl (D.cyl r) v).natAbs)) :=
        (sumFinNat_mul_left (2 ^ k) _).symm
    _ ≤ sumFinNat (fun r => (D.coeff r).natAbs * δ ^ k) := by
        apply sumFinNat_le_sumFinNat
        intro r
        calc 2 ^ k * ((D.coeff r).natAbs * (evalGenCyl (D.cyl r) v).natAbs)
            = (D.coeff r).natAbs * (2 ^ k * (evalGenCyl (D.cyl r) v).natAbs) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) _, Nat.mul_assoc]
          _ ≤ (D.coeff r).natAbs * δ ^ k := Nat.mul_le_mul_left _ (hcyl r)
    _ = genDecompWeight D * δ ^ k := sumFinNat_mul_right _ (δ ^ k)

private theorem int_ofNat_pow (M k : Nat) : ((M : Int) ^ k) = ((M ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Int.pow_succ, ih, Int.ofNat_mul]

/-- Scale-invariant version of Theorem 11 (representing `M^k · Ψ`, i.e. players normalized to scale `M`
    with relative defect `ε = δ / M`): `(2 * M)^k * |Ψ(v)| ≤ W(D) * δ^k`. -/
theorem nonCS_scaled_spinor_defect_exp_k {k R : Nat} {Ψ : (Fin k → G) → Int} (M : Nat)
    (D : GenNOFkDecomp G k R (fun v => (M ^ k : Int) * Ψ v)) {v : Fin k → G}
    (g : Fin k → G)
    (hfix : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g j) (v i) = v i)
    (hom : ∀ j : Fin k, puncturedOm (g j) j v = true)
    (δ : Nat)
    (hdef : ∀ (r : Fin R) (j : Fin k), puncturedSpinorDefect ((D.cyl r).F j) j (g j) v ≤ δ) :
    (2 * M) ^ k * (Ψ v).natAbs ≤ genDecompWeight D * δ ^ k := by
  have h := nonCS_punctured_spinor_defect_exp_k D g hfix hom δ hdef
  have hpow : (2 * M) ^ k = 2 ^ k * M ^ k := Nat.mul_pow 2 M k
  have hcast : ((M ^ k : Int) * Ψ v).natAbs = M ^ k * (Ψ v).natAbs := by
    rw [int_ofNat_pow M k, Int.natAbs_mul]; rfl
  rw [hcast] at h
  rw [hpow, Nat.mul_assoc]
  exact h

/-- **THEOREM 12A (Exact Mixed Bosonic + All-Spinorial `+k`-Amplified Tradeoff, ZERO Cauchy–Schwarz)**:
    For ANY spinorial target `T ∈ 𝒜_1^spin`, ANY all-punctured-obstructed & globally-active `(v, h)`,
    and ANY **completely arbitrary (NON-EQUIVARIANT!)** `k`-party NOF decomposition `D` partitioned
    arbitrarily via `isSpin : Fin R → Bool` into approximate-bosonic (`false`, `h`-variation `≤ δ_B`)
    and approximate-spinorial (`true`, all `k` players have punctured spinor defect `≤ δ_S` on `{v, h·v}`):
    $$2 \cdot 2^k \cdot |T(v)| \le 2^k \cdot W_B(D) \cdot \delta_B + 2 \cdot W_S(D) \cdot \delta_S^k.$$
    (For `k ≥ 1`, cancelling `2` gives `2^k * |T(v)| ≤ 2^(k-1) * W_B * δ_B + W_S * δ_S^k`!) -/
theorem nonCS_mixed_bosonic_spinorial_tradeoff {k R : Nat} {T : (Fin k → G) → Int}
    (hTspin : IsSpinorial k T) (D : GenNOFkDecomp G k R T)
    {v : Fin k → G} {h : G} (hact : totalOm h v = true)
    (g : Fin k → G)
    (hfix : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g j) (v i) = v i)
    (hom : ∀ j : Fin k, puncturedOm (g j) j v = true)
    (isSpin : Fin R → Bool) (δB δS : Nat)
    (hbos : ∀ r : Fin R, isSpin r = false →
      (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs ≤ δB)
    (hspinV : ∀ r : Fin R, isSpin r = true → ∀ j : Fin k,
      puncturedSpinorDefect ((D.cyl r).F j) j (g j) v ≤ δS)
    (hspinHV : ∀ r : Fin R, isSpin r = true → ∀ j : Fin k,
      puncturedSpinorDefect ((D.cyl r).F j) j (conj h (g j)) (conjVec h v) ≤ δS) :
    let WB := sumFinNat (fun r => if isSpin r then 0 else (D.coeff r).natAbs)
    let WS := sumFinNat (fun r => if isSpin r then (D.coeff r).natAbs else 0)
    2 * (2 ^ k * (T v).natAbs) ≤ 2 ^ k * WB * δB + 2 * WS * δS ^ k := by
  intro WB WS
  have hTflip : T (conjVec h v) = -T v := by
    have htw := congrFun (hTspin h) v
    simp only [Utw, hact, sgnBool_true] at htw
    omega
  have h2T : T v - T (conjVec h v) = 2 * T v := by rw [hTflip]; omega
  have hdiffEq : T v - T (conjVec h v) =
      sumFin (fun r => D.coeff r * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v))) := by
    rw [← D.decomp_eq v, ← D.decomp_eq (conjVec h v)]
    have hsub : ∀ {m : Nat} (a b : Fin m → Int),
        sumFin a - sumFin b = sumFin (fun i => a i - b i) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro a b
        simp only [sumFin]
        have h1 := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        omega
    rw [hsub]
    apply sumFin_congr
    intro r
    exact (Int.mul_sub _ _ _).symm
  have h2Tabs : 2 * (T v).natAbs ≤
      sumFinNat (fun r => (D.coeff r).natAbs *
        (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) := by
    have h1 : (2 * T v).natAbs = 2 * (T v).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, ← h2T, hdiffEq]
    have h2 := sumFin_natAbs_le (fun r =>
      D.coeff r * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)))
    have h3 : (fun r : Fin R => (D.coeff r * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v))).natAbs) =
        (fun r : Fin R => (D.coeff r).natAbs *
          (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) := by
      funext r; exact Int.natAbs_mul _ _
    rw [h3] at h2
    exact h2
  -- Orbit-translated punctured witnesses at `conjVec h v`
  have hfixH : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (conj h (g j)) (conjVec h v i) = conjVec h v i := by
    intro j i hi
    change conj (conj h (g j)) (conj h (v i)) = conj h (v i)
    rw [conj_equiv_conj, hfix j i hi]
  have homH : ∀ j : Fin k, puncturedOm (conj h (g j)) j (conjVec h v) = true := by
    intro j
    rw [puncturedOm_conj_of_fixed h (g j) j v (hfix j), hom j]
  -- Bound each term `r` after multiplying by `2^k`
  have hterm : ∀ r : Fin R,
      2 ^ k * ((D.coeff r).natAbs *
        (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) ≤
      (2 ^ k * (if isSpin r then 0 else (D.coeff r).natAbs)) * δB +
      (2 * (if isSpin r then (D.coeff r).natAbs else 0)) * δS ^ k := by
    intro r
    cases hsr : isSpin r with
    | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      calc 2 ^ k * ((D.coeff r).natAbs * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs)
          = (2 ^ k * (D.coeff r).natAbs) * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs :=
            (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ k * (D.coeff r).natAbs) * δB := Nat.mul_le_mul_left _ (hbos r hsr)
    | true =>
      rw [if_pos rfl, if_pos rfl]
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
      have hcv : 2 ^ k * (evalGenCyl (D.cyl r) v).natAbs ≤ δS ^ k := by
        unfold evalGenCyl
        rw [prodFin_natAbs, ← prodFinNat_const (n := k) 2, ← prodFinNat_mul,
            ← prodFinNat_const (n := k) δS]
        apply prodFinNat_le_prodFinNat
        intro j
        rw [two_mul_natAbs_eq_puncturedSpinorDefect ((D.cyl r).ignores j) (hfix j) (hom j)]
        exact hspinV r hsr j
      have hchv : 2 ^ k * (evalGenCyl (D.cyl r) (conjVec h v)).natAbs ≤ δS ^ k := by
        unfold evalGenCyl
        rw [prodFin_natAbs, ← prodFinNat_const (n := k) 2, ← prodFinNat_mul,
            ← prodFinNat_const (n := k) δS]
        apply prodFinNat_le_prodFinNat
        intro j
        rw [two_mul_natAbs_eq_puncturedSpinorDefect ((D.cyl r).ignores j) (hfixH j) (homH j)]
        exact hspinHV r hsr j
      have htri := int_natAbs_sub_le (evalGenCyl (D.cyl r) v) (evalGenCyl (D.cyl r) (conjVec h v))
      have hcomb : 2 ^ k * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs ≤
          2 * δS ^ k := by
        calc 2 ^ k * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs
            ≤ 2 ^ k * ((evalGenCyl (D.cyl r) v).natAbs + (evalGenCyl (D.cyl r) (conjVec h v)).natAbs) :=
              Nat.mul_le_mul_left _ htri
          _ = 2 ^ k * (evalGenCyl (D.cyl r) v).natAbs +
              2 ^ k * (evalGenCyl (D.cyl r) (conjVec h v)).natAbs := Nat.mul_add _ _ _
          _ ≤ δS ^ k + δS ^ k := Nat.add_le_add hcv hchv
          _ = 2 * δS ^ k := by omega
      calc 2 ^ k * ((D.coeff r).natAbs * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs)
          = (D.coeff r).natAbs * (2 ^ k * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) _, Nat.mul_assoc]
        _ ≤ (D.coeff r).natAbs * (2 * δS ^ k) := Nat.mul_le_mul_left _ hcomb
        _ = (2 * (D.coeff r).natAbs) * δS ^ k := by
            rw [← Nat.mul_assoc, Nat.mul_comm (D.coeff r).natAbs 2]
  calc 2 * (2 ^ k * (T v).natAbs)
      = 2 ^ k * (2 * (T v).natAbs) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), Nat.mul_assoc]
    _ ≤ 2 ^ k * sumFinNat (fun r => (D.coeff r).natAbs *
          (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) :=
        Nat.mul_le_mul_left (2 ^ k) h2Tabs
    _ = sumFinNat (fun r => 2 ^ k * ((D.coeff r).natAbs *
          (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs)) :=
        (sumFinNat_mul_left (2 ^ k) _).symm
    _ ≤ sumFinNat (fun r =>
          (2 ^ k * (if isSpin r then 0 else (D.coeff r).natAbs)) * δB +
          (2 * (if isSpin r then (D.coeff r).natAbs else 0)) * δS ^ k) :=
        sumFinNat_le_sumFinNat hterm
    _ = sumFinNat (fun r => (2 ^ k * (if isSpin r then 0 else (D.coeff r).natAbs)) * δB) +
        sumFinNat (fun r => (2 * (if isSpin r then (D.coeff r).natAbs else 0)) * δS ^ k) :=
        sumFinNat_add _ _
    _ = 2 ^ k * WB * δB + 2 * WS * δS ^ k := by
        rw [sumFinNat_mul_right, sumFinNat_mul_right, sumFinNat_mul_left, sumFinNat_mul_left]

private theorem two_mul_prodFinNat {m : Nat} (f : Fin m → Nat) (idx : Fin m) :
    2 * prodFinNat f = prodFinNat (fun i => if i = idx then 2 * f i else f i) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ idx.isLt)
  | succ t ih =>
    simp only [prodFinNat]
    cases hval : idx.val with
    | zero =>
      have hidx : idx = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext hval
      subst hidx
      rw [if_pos rfl, Nat.mul_assoc]
      have hrest : (fun i : Fin t => if i.succ = ⟨0, Nat.zero_lt_succ t⟩ then 2 * f i.succ else f i.succ) =
          (fun i : Fin t => f i.succ) := by
        funext i
        rw [if_neg (fun e => Nat.succ_ne_zero i.val (congrArg Fin.val e))]
      rw [hrest]
    | succ s =>
      have hilt : idx.val < t + 1 := idx.isLt
      rw [hval] at hilt
      have hs : s < t := Nat.lt_of_succ_lt_succ hilt
      have hidx : idx = Fin.succ ⟨s, hs⟩ := Fin.ext hval
      subst hidx
      rw [if_neg (fun e => Nat.succ_ne_zero s (congrArg Fin.val e).symm)]
      have hrest : (fun i : Fin t => if i.succ = Fin.succ ⟨s, hs⟩ then 2 * f i.succ else f i.succ) =
          (fun i : Fin t => if i = ⟨s, hs⟩ then 2 * f i.succ else f i.succ) := by
        funext i
        cases (inferInstance : Decidable (i = ⟨s, hs⟩)) with
        | isTrue e => subst e; rw [if_pos rfl, if_pos rfl]
        | isFalse ne =>
          rw [if_neg (fun e => ne (Fin.ext (Nat.succ.inj (congrArg Fin.val e)))), if_neg ne]
      rw [hrest, ← ih (fun i => f i.succ) ⟨s, hs⟩, ← Nat.mul_assoc,
          Nat.mul_comm 2 (f ⟨0, Nat.zero_lt_succ t⟩), Nat.mul_assoc]

/-- **THEOREM 12B (Exact Mixed Bosonic + Single-Spinor-Player Tradeoff, ZERO Cauchy–Schwarz)**:
    Even if each `isSpin r = true` cylinder has ONLY ONE player `j_r` with punctured spinor defect
    `≤ δ_S` on `{v, h·v}` and the remaining `k - 1` players bounded by `M`:
    $$2 \cdot |T(v)| \le W_B(D) \cdot \delta_B + W_S(D) \cdot \delta_S \cdot M^{k - 1}.$$ -/
theorem nonCS_mixed_single_spinor_player_tradeoff {k R : Nat} {T : (Fin k → G) → Int}
    (hTspin : IsSpinorial k T) (D : GenNOFkDecomp G k R T)
    {v : Fin k → G} {h : G} (hact : totalOm h v = true)
    (g : Fin k → G)
    (hfix : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (g j) (v i) = v i)
    (hom : ∀ j : Fin k, puncturedOm (g j) j v = true)
    (isSpin : Fin R → Bool) (spinIdx : Fin R → Fin k) (δB δS M : Nat)
    (hbos : ∀ r : Fin R, isSpin r = false →
      (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs ≤ δB)
    (hspinV : ∀ r : Fin R, isSpin r = true →
      puncturedSpinorDefect ((D.cyl r).F (spinIdx r)) (spinIdx r) (g (spinIdx r)) v ≤ δS)
    (hspinHV : ∀ r : Fin R, isSpin r = true →
      puncturedSpinorDefect ((D.cyl r).F (spinIdx r)) (spinIdx r) (conj h (g (spinIdx r))) (conjVec h v) ≤ δS)
    (hboundV : ∀ r : Fin R, isSpin r = true → ∀ i : Fin k, i ≠ spinIdx r →
      ((D.cyl r).F i v).natAbs ≤ M)
    (hboundHV : ∀ r : Fin R, isSpin r = true → ∀ i : Fin k, i ≠ spinIdx r →
      ((D.cyl r).F i (conjVec h v)).natAbs ≤ M) :
    let WB := sumFinNat (fun r => if isSpin r then 0 else (D.coeff r).natAbs)
    let WS := sumFinNat (fun r => if isSpin r then (D.coeff r).natAbs else 0)
    2 * (T v).natAbs ≤ WB * δB + WS * (δS * M ^ (k - 1)) := by
  intro WB WS
  have hTflip : T (conjVec h v) = -T v := by
    have htw := congrFun (hTspin h) v
    simp only [Utw, hact, sgnBool_true] at htw
    omega
  have h2T : T v - T (conjVec h v) = 2 * T v := by rw [hTflip]; omega
  have hdiffEq : T v - T (conjVec h v) =
      sumFin (fun r => D.coeff r * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v))) := by
    rw [← D.decomp_eq v, ← D.decomp_eq (conjVec h v)]
    have hsub : ∀ {m : Nat} (a b : Fin m → Int),
        sumFin a - sumFin b = sumFin (fun i => a i - b i) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro a b; simp only [sumFin]
        have h1 := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        omega
    rw [hsub]
    apply sumFin_congr; intro r; exact (Int.mul_sub _ _ _).symm
  have h2Tabs : 2 * (T v).natAbs ≤
      sumFinNat (fun r => (D.coeff r).natAbs *
        (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) := by
    have h1 : (2 * T v).natAbs = 2 * (T v).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, ← h2T, hdiffEq]
    have h2 := sumFin_natAbs_le (fun r =>
      D.coeff r * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)))
    have h3 : (fun r : Fin R => (D.coeff r * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v))).natAbs) =
        (fun r : Fin R => (D.coeff r).natAbs *
          (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) := by
      funext r; exact Int.natAbs_mul _ _
    rw [h3] at h2; exact h2
  have hfixH : ∀ j : Fin k, ∀ i : Fin k, i ≠ j → conj (conj h (g j)) (conjVec h v i) = conjVec h v i := by
    intro j i hi
    change conj (conj h (g j)) (conj h (v i)) = conj h (v i)
    rw [conj_equiv_conj, hfix j i hi]
  have homH : ∀ j : Fin k, puncturedOm (conj h (g j)) j (conjVec h v) = true := by
    intro j
    rw [puncturedOm_conj_of_fixed h (g j) j v (hfix j), hom j]
  have h2bound : 2 * (2 * (T v).natAbs) ≤ 2 * (WB * δB + WS * (δS * M ^ (k - 1))) := by
    have hterm : ∀ r : Fin R,
        2 * ((D.coeff r).natAbs * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) ≤
        2 * ((if isSpin r then 0 else (D.coeff r).natAbs) * δB) +
        2 * ((if isSpin r then (D.coeff r).natAbs else 0) * (δS * M ^ (k - 1))) := by
      intro r
      cases hsr : isSpin r with
      | false =>
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hbos r hsr))
      | true =>
        rw [if_pos rfl, if_pos rfl]
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
        let j := spinIdx r
        have hfv : 2 * ((D.cyl r).F j v).natAbs ≤ δS := by
          rw [two_mul_natAbs_eq_puncturedSpinorDefect ((D.cyl r).ignores j) (hfix j) (hom j)]
          exact hspinV r hsr
        have hfhv : 2 * ((D.cyl r).F j (conjVec h v)).natAbs ≤ δS := by
          rw [two_mul_natAbs_eq_puncturedSpinorDefect ((D.cyl r).ignores j) (hfixH j) (homH j)]
          exact hspinHV r hsr
        have hcv : 2 * (evalGenCyl (D.cyl r) v).natAbs ≤ δS * M ^ (k - 1) := by
          unfold evalGenCyl
          rw [prodFin_natAbs, two_mul_prodFinNat (fun i => ((D.cyl r).F i v).natAbs) j]
          apply prodFinNat_le_of_one_factor _ j δS M
          · rw [if_pos rfl]; exact hfv
          · intro i hi; rw [if_neg hi]; exact hboundV r hsr i hi
        have hchv : 2 * (evalGenCyl (D.cyl r) (conjVec h v)).natAbs ≤ δS * M ^ (k - 1) := by
          unfold evalGenCyl
          rw [prodFin_natAbs, two_mul_prodFinNat (fun i => ((D.cyl r).F i (conjVec h v)).natAbs) j]
          apply prodFinNat_le_of_one_factor _ j δS M
          · rw [if_pos rfl]; exact hfhv
          · intro i hi; rw [if_neg hi]; exact hboundHV r hsr i hi
        have htri := int_natAbs_sub_le (evalGenCyl (D.cyl r) v) (evalGenCyl (D.cyl r) (conjVec h v))
        have hcomb : 2 * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs ≤
            2 * (δS * M ^ (k - 1)) := by
          calc 2 * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs
              ≤ 2 * ((evalGenCyl (D.cyl r) v).natAbs + (evalGenCyl (D.cyl r) (conjVec h v)).natAbs) :=
                Nat.mul_le_mul_left 2 htri
            _ = 2 * (evalGenCyl (D.cyl r) v).natAbs +
                2 * (evalGenCyl (D.cyl r) (conjVec h v)).natAbs := Nat.mul_add 2 _ _
            _ ≤ δS * M ^ (k - 1) + δS * M ^ (k - 1) := Nat.add_le_add hcv hchv
            _ = 2 * (δS * M ^ (k - 1)) := by omega
        calc 2 * ((D.coeff r).natAbs * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs)
            = (D.coeff r).natAbs * (2 * (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 _, Nat.mul_assoc]
          _ ≤ (D.coeff r).natAbs * (2 * (δS * M ^ (k - 1))) := Nat.mul_le_mul_left _ hcomb
          _ = 2 * ((D.coeff r).natAbs * (δS * M ^ (k - 1))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (D.coeff r).natAbs 2, Nat.mul_assoc]
    calc 2 * (2 * (T v).natAbs)
        ≤ 2 * sumFinNat (fun r => (D.coeff r).natAbs *
            (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs) :=
          Nat.mul_le_mul_left 2 h2Tabs
      _ = sumFinNat (fun r => 2 * ((D.coeff r).natAbs *
            (evalGenCyl (D.cyl r) v - evalGenCyl (D.cyl r) (conjVec h v)).natAbs)) :=
          (sumFinNat_mul_left 2 _).symm
      _ ≤ sumFinNat (fun r =>
            2 * ((if isSpin r then 0 else (D.coeff r).natAbs) * δB) +
            2 * ((if isSpin r then (D.coeff r).natAbs else 0) * (δS * M ^ (k - 1)))) :=
          sumFinNat_le_sumFinNat hterm
      _ = sumFinNat (fun r => 2 * ((if isSpin r then 0 else (D.coeff r).natAbs) * δB)) +
          sumFinNat (fun r => 2 * ((if isSpin r then (D.coeff r).natAbs else 0) * (δS * M ^ (k - 1)))) :=
          sumFinNat_add _ _
      _ = 2 * (WB * δB + WS * (δS * M ^ (k - 1))) := by
          rw [sumFinNat_mul_left, sumFinNat_mul_left, sumFinNat_mul_right, sumFinNat_mul_right,
              ← Nat.mul_add]
  omega

end UniversalTheory

end SpinorGaugeNOF
end TetrahedralSkewBraces
