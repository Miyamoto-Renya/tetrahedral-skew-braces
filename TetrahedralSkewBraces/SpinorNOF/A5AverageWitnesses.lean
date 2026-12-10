import TetrahedralSkewBraces.SpinorNOF.A5NonCSWitnesses
import TetrahedralSkewBraces.SpinorNOF.AverageNOF

/-!
# Explicit $A_5 = \mathrm{PSL}(2, 5)$ Global Multi-Orbit Average-Case, Sparsity & Symmetry-Free Landmarks

This module instantiates the Average-Case, $\ell_0$-Sparsity, and Symmetry-Free Reynolds-Fourier
Non-Cauchy–Schwarz theory (`SpinorAverageNOF`) on the non-solvable alternating group
$A_5 = \mathrm{PSL}(2, 5)$ across **ALL $(3^{k-1} + (-1)^k)/4$ pairwise disjoint Klein-4 4D spinor orbits**
simultaneously — for **EVERY $k \ge 2$**!

## Core Construction: Global Multi-Orbit 4D Spinor State $\Phi_k \in \mathcal{A}_1^{\mathrm{spin}}(A_5, k)$

We constructively enumerate the canonical Klein-4 section
$$\mathcal{U}_k^{(0)} = \{ t \in \{0, 1, 2\}^k : t_0 = 0 \text{ and } p_0(t) = p_1(t) = p_2(t) \}$$
via a 4-parity-class recursion (`v4ParityLists`), proving:
1. Exact cardinality $4 \cdot |\mathcal{U}_k^{(0)}| = 3^{k-1} + (-1)^k$ (`cardU0_closed_form`),
2. Pairwise distinctness (`listU0_nodup`) and **5-line pairwise $A_5$-orbit disjointness** (`a5_u0Vec_orbits_disjoint`),
3. The global multi-orbit 4D spinor state $\Phi_k := \sum_{u \in \mathcal{U}_k^{(0)}} \Psi_u \in \mathcal{A}_1^{\mathrm{spin}}(A_5, k)$
   evaluates to **exact constant $4 \neq 0$** at EVERY SINGLE ONE of the $N_k = (3^{k-1} + (-1)^k)/4$
   canonical section tuples (`a5MultiOrbitState_eval_four`).

## Five Kernel-Verified Landmarks (Zero Cauchy–Schwarz, Zero $1/2^k$ Loss, Zero Pointwise Bound)

1. **Landmark 1 (`a5_nonEquiv_reynolds_and_bosShadow_all_k`)**:
   Symmetry-free vanishing of `playerSpinProj`, canonical gauge-breaking decomposition, and
   exact annihilation of `bosShadowCyl` under `anomalyDiff hActA5` for EVERY arbitrary (unbounded,
   non-equivariant!) $k$-party NOF cylinder across all $N_k$ orbits.
2. **Landmark 2 (`a5_global_multi_orbit_avg_lk_exp_k_all_k`, `a5_global_multi_orbit_avg_2powk_all_k`)**:
   For EVERY $k = m + 2 \ge 2$ and ANY completely arbitrary (non-equivariant!) $k$-party NOF
   decomposition $D$ of $M^k \cdot \Phi_k$ whose **global $\ell_k$-mean defect** across all
   $N_k = (3^{k-1} + (-1)^k)/4$ disjoint orbits is $\le \bar{\delta}$ (ZERO pointwise bound!):
   $$4 \cdot (2 M)^k \le W(D) \cdot \bar{\delta}^k \qquad \bigl(M = 2,\; \bar{\delta} = 2 \implies 4 \cdot 2^k \le W(D)\bigr).$$
3. **Landmark 3 (`a5_global_multi_orbit_unbounded_sparsity_exp_rank`)**:
   For EVERY $k = m + 2 \ge 2$ and ANY completely arbitrary **UNBOUNDED** rank-$R$ NOF decomposition
   of $\Phi_k$ (ZERO amplitude bound, ZERO $\ell_1$ weight bound!) where each cylinder has at least
   one player breaking gauge symmetry on $\le s$ of the $N_k$ orbits:
   $$3^{k-1} + (-1)^k \le 4 \cdot R \cdot s \qquad \bigl(R = \Omega(3^k / s)\bigr).$$
4. **Landmark 4 (`a5_global_multi_orbit_avg_mixed_tradeoff_all_odd_k`)**:
   For EVERY odd $k = 2m + 3 \ge 3$ and ANY completely arbitrary decomposition of $\Phi_{2m+3}$
   partitioned into average-bosonic ($\bar{\delta}_B$) and $\ell_k$-average-spinorial ($\bar{\delta}_S$)
   cylinders across all $N_{2m+3} = (3^{2m+2} - 1)/4$ disjoint orbits (ZERO pointwise bound on either!):
   $$8 \cdot 2^{2m+3} \le 2^{2m+3} \cdot W_B(D) \cdot \bar{\delta}_B + 2 \cdot W_S(D) \cdot \bar{\delta}_S^{2m+3}.$$
5. **Landmark 5 (`a5_global_multi_orbit_dag_vanishes_all_orbits`)**:
   For EVERY odd $k = 2m + 3 \ge 3$ and ANY non-linear `GaugeNOFDAG` of ANY size $N$ (with
   unrestricted repeated squaring + DAG reuse), every odd-parity root vanishes simultaneously at
   ALL $N_{2m+3} = (3^{2m+2} - 1)/4$ disjoint orbits where $\Phi_{2m+3} = 4 \neq 0$.

**Pure Lean 4.16.0 core only**: zero Mathlib, zero `sorry`, zero custom axioms,
zero `Classical.choice`, zero `native_decide`.
-/

namespace TetrahedralSkewBraces
namespace A5AverageNonCSWitnesses

open SpinorSuperAlgebra
open A5SpinorWitnesses
open HigherSpinorNOF
open SpinorGaugeNOF
open A5NonCSWitnesses
open SpinorAverageNOF

/-! ## Part 1: Constructive Exact Enumeration of the Canonical Disjoint-Orbit Section `𝒰_k^{(0)}` -/

/-- Prepend a letter `c : Fin 3` to a tuple `t : Fin n → Fin 3`. -/
def consFin3 (c : Fin 3) {n : Nat} (t : Fin n → Fin 3) : Fin (n + 1) → Fin 3 :=
  fun j =>
    match h : j.val with
    | 0 => c
    | k + 1 => t ⟨k, by
        have hj := j.isLt; rw [h] at hj; exact Nat.lt_of_succ_lt_succ hj⟩

theorem consFin3_zero (c : Fin 3) {n : Nat} (t : Fin n → Fin 3) :
    consFin3 c t ⟨0, Nat.zero_lt_succ n⟩ = c := rfl

theorem consFin3_succ (c : Fin 3) {n : Nat} (t : Fin n → Fin 3) (i : Fin n) :
    consFin3 c t ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = t i := rfl

theorem consFin3_inj {n : Nat} {c1 c2 : Fin 3} {t1 t2 : Fin n → Fin 3}
    (h : consFin3 c1 t1 = consFin3 c2 t2) : c1 = c2 ∧ t1 = t2 := by
  constructor
  · exact congrFun h ⟨0, Nat.zero_lt_succ n⟩
  · funext i
    exact congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem parityCount_consFin3 (c : Fin 3) {n : Nat} (t : Fin n → Fin 3) (a : Fin 3) :
    parityCount (consFin3 c t) a = xor (c == a) (parityCount t a) := by
  unfold parityCount
  rw [xorFin_cons]
  rfl

/-- Constructive `List.Nodup` preservation under injective `map` (zero Mathlib, zero `Classical.choice`). -/
private theorem list_nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hnd.1 ((hinj y x hfy) ▸ hy)

/-- Constructive `List.Nodup` preservation under disjoint `append`. -/
private theorem list_nodup_append_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx.2 (fun a ha => hdisj a (List.mem_cons_of_mem x ha))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj x (List.mem_cons_self x rest) h2

/-- Disjointness of `map (consFin3 c1)` and `map (consFin3 c2)` when `c1 ≠ c2`. -/
private theorem list_disj_consFin3 {n : Nat} {c1 c2 : Fin 3} (hne : c1 ≠ c2)
    (xs ys : List (Fin n → Fin 3)) :
    ∀ t, t ∈ xs.map (consFin3 c1) → t ∉ ys.map (consFin3 c2) := by
  intro t h1 h2
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨u, _, hu⟩
  rcases h2 with ⟨w, _, hw⟩
  have heq : consFin3 c1 u = consFin3 c2 w := hu.trans hw.symm
  exact hne (consFin3_inj heq).1

/-- 4-parity-class constructive list generator `(L_eq, L_c0, L_c1, L_c2)` partitioning `{0, 1, 2}^n`:
    - `L_eq`: equal parities `(p0 = p1 = p2)`,
    - `L_c0`: `0` is odd-one-out (`p0 ≠ p1 ∧ p1 = p2`),
    - `L_c1`: `1` is odd-one-out (`p1 ≠ p2 ∧ p2 = p0`),
    - `L_c2`: `2` is odd-one-out (`p2 ≠ p0 ∧ p0 = p1`). -/
def v4ParityLists : (n : Nat) →
    List (Fin n → Fin 3) × List (Fin n → Fin 3) × List (Fin n → Fin 3) × List (Fin n → Fin 3)
  | 0 => ([fun j => False.elim (Nat.not_lt_zero _ j.isLt)], [], [], [])
  | n + 1 =>
    let (leq, lc0, lc1, lc2) := v4ParityLists n
    let f0 : Fin 3 := ⟨0, by omega⟩
    let f1 : Fin 3 := ⟨1, by omega⟩
    let f2 : Fin 3 := ⟨2, by omega⟩
    ( lc0.map (consFin3 f0) ++ lc1.map (consFin3 f1) ++ lc2.map (consFin3 f2),
      leq.map (consFin3 f0) ++ lc1.map (consFin3 f2) ++ lc2.map (consFin3 f1),
      leq.map (consFin3 f1) ++ lc0.map (consFin3 f2) ++ lc2.map (consFin3 f0),
      leq.map (consFin3 f2) ++ lc0.map (consFin3 f1) ++ lc1.map (consFin3 f0) )

/-- Exact closed-form lengths of all 4 parity classes for ALL `n : Nat`! -/
theorem v4ParityLists_lengths (n : Nat) :
    let (leq, lc0, lc1, lc2) := v4ParityLists n
    lc0.length = lc1.length ∧
    lc1.length = lc2.length ∧
    4 * (leq.length : Int) = intPow 3 n + 3 * intPow (-1) n ∧
    4 * (lc0.length : Int) = intPow 3 n - intPow (-1) n := by
  induction n with
  | zero =>
    simp [v4ParityLists, intPow]
  | succ m ih =>
    rcases ih with ⟨h01, h12, hEq, hC0⟩
    simp only [v4ParityLists, List.length_append, List.length_map]
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · change 4 * ((_ + _ + _ : Nat) : Int) = intPow 3 m * 3 + 3 * (intPow (-1) m * (-1))
      omega
    · change 4 * ((_ + _ + _ : Nat) : Int) = intPow 3 m * 3 - intPow (-1) m * (-1)
      omega

/-- Exact parity soundness of all 4 classes in `v4ParityLists n`. -/
theorem v4ParityLists_sound (n : Nat) :
    let (leq, lc0, lc1, lc2) := v4ParityLists n
    (∀ t ∈ leq, parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩ ∧
                parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) ∧
    (∀ t ∈ lc0, parityCount t ⟨0, by omega⟩ ≠ parityCount t ⟨1, by omega⟩ ∧
                parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩) ∧
    (∀ t ∈ lc1, parityCount t ⟨1, by omega⟩ ≠ parityCount t ⟨2, by omega⟩ ∧
                parityCount t ⟨2, by omega⟩ = parityCount t ⟨0, by omega⟩) ∧
    (∀ t ∈ lc2, parityCount t ⟨2, by omega⟩ ≠ parityCount t ⟨0, by omega⟩ ∧
                parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [v4ParityLists, List.mem_singleton] at ht
      subst ht; exact ⟨rfl, rfl⟩
    · intro t ht; cases ht
    · intro t ht; cases ht
    · intro t ht; cases ht
  | succ m ih =>
    rcases ih with ⟨heq, hc0, hc1, hc2⟩
    let p := v4ParityLists m
    change (∀ t ∈ p.2.1.map (consFin3 ⟨0, by omega⟩) ++ p.2.2.1.map (consFin3 ⟨1, by omega⟩) ++ p.2.2.2.map (consFin3 ⟨2, by omega⟩), _) ∧
           (∀ t ∈ p.1.map (consFin3 ⟨0, by omega⟩) ++ p.2.2.1.map (consFin3 ⟨2, by omega⟩) ++ p.2.2.2.map (consFin3 ⟨1, by omega⟩), _) ∧
           (∀ t ∈ p.1.map (consFin3 ⟨1, by omega⟩) ++ p.2.1.map (consFin3 ⟨2, by omega⟩) ++ p.2.2.2.map (consFin3 ⟨0, by omega⟩), _) ∧
           (∀ t ∈ p.1.map (consFin3 ⟨2, by omega⟩) ++ p.2.1.map (consFin3 ⟨1, by omega⟩) ++ p.2.2.1.map (consFin3 ⟨0, by omega⟩), _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [List.mem_append, List.mem_append] at ht
      rcases ht with (h | h) | h
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc0 u hu with ⟨h01, h12⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h01 h12 <;>
          first | exact ⟨rfl, rfl⟩ | exact False.elim (h01 rfl) | exact False.elim (Bool.noConfusion h12)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc1 u hu with ⟨h12, h20⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h12 h20 <;>
          first | exact ⟨rfl, rfl⟩ | exact False.elim (h12 rfl) | exact False.elim (Bool.noConfusion h20)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc2 u hu with ⟨h20, h01⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h20 h01 <;>
          first | exact ⟨rfl, rfl⟩ | exact False.elim (h20 rfl) | exact False.elim (Bool.noConfusion h01)
    · intro t ht
      rw [List.mem_append, List.mem_append] at ht
      rcases ht with (h | h) | h
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases heq u hu with ⟨h01, h12⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h01 h12 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (Bool.noConfusion h01) | exact False.elim (Bool.noConfusion h12)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc1 u hu with ⟨h12, h20⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h12 h20 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (h12 rfl) | exact False.elim (Bool.noConfusion h20)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc2 u hu with ⟨h20, h01⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h20 h01 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (h20 rfl) | exact False.elim (Bool.noConfusion h01)
    · intro t ht
      rw [List.mem_append, List.mem_append] at ht
      rcases ht with (h | h) | h
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases heq u hu with ⟨h01, h12⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h01 h12 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (Bool.noConfusion h01) | exact False.elim (Bool.noConfusion h12)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc0 u hu with ⟨h01, h12⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h01 h12 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (h01 rfl) | exact False.elim (Bool.noConfusion h12)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc2 u hu with ⟨h20, h01⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h20 h01 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (h20 rfl) | exact False.elim (Bool.noConfusion h01)
    · intro t ht
      rw [List.mem_append, List.mem_append] at ht
      rcases ht with (h | h) | h
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases heq u hu with ⟨h01, h12⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h01 h12 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (Bool.noConfusion h01) | exact False.elim (Bool.noConfusion h12)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc0 u hu with ⟨h01, h12⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h01 h12 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (h01 rfl) | exact False.elim (Bool.noConfusion h12)
      · rw [List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩
        rcases hc1 u hu with ⟨h12, h20⟩
        simp only [parityCount_consFin3]
        cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
          cases hp2 : parityCount u ⟨2, by omega⟩ <;>
          simp only [hp0, hp1, hp2] at h12 h20 <;>
          first | exact ⟨by decide, rfl⟩ | exact False.elim (h12 rfl) | exact False.elim (Bool.noConfusion h20)

/-- Exact `Nodup` (no duplicates) for all 4 lists in `v4ParityLists n`. -/
theorem v4ParityLists_nodup (n : Nat) :
    let (leq, lc0, lc1, lc2) := v4ParityLists n
    leq.Nodup ∧ lc0.Nodup ∧ lc1.Nodup ∧ lc2.Nodup := by
  induction n with
  | zero =>
    change ([fun j : Fin 0 => False.elim (Nat.not_lt_zero _ j.isLt)]).Nodup ∧
           ([] : List (Fin 0 → Fin 3)).Nodup ∧
           ([] : List (Fin 0 → Fin 3)).Nodup ∧
           ([] : List (Fin 0 → Fin 3)).Nodup
    refine ⟨?_, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
    rw [List.nodup_cons]
    exact ⟨(fun h => by cases h), List.nodup_nil⟩
  | succ m ih =>
    rcases ih with ⟨ndEq, nd0, nd1, nd2⟩
    let p := v4ParityLists m
    have htri : ∀ (a b c : Fin 3) (xs ys zs : List (Fin m → Fin 3)),
        a ≠ b → a ≠ c → b ≠ c → xs.Nodup → ys.Nodup → zs.Nodup →
        (xs.map (consFin3 a) ++ ys.map (consFin3 b) ++ zs.map (consFin3 c)).Nodup := by
      intro a b c xs ys zs hab hac hbc hnx hny hnz
      have ha : (xs.map (consFin3 a)).Nodup := list_nodup_map_inj (fun _ _ h => (consFin3_inj h).2) hnx
      have hb : (ys.map (consFin3 b)).Nodup := list_nodup_map_inj (fun _ _ h => (consFin3_inj h).2) hny
      have hc : (zs.map (consFin3 c)).Nodup := list_nodup_map_inj (fun _ _ h => (consFin3_inj h).2) hnz
      have hab_nd : (xs.map (consFin3 a) ++ ys.map (consFin3 b)).Nodup :=
        list_nodup_append_disj ha hb (list_disj_consFin3 hab xs ys)
      refine list_nodup_append_disj hab_nd hc ?_
      intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht1 | ht2
      · exact list_disj_consFin3 hac xs zs t ht1
      · exact list_disj_consFin3 hbc ys zs t ht2
    exact ⟨htri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ p.2.1 p.2.2.1 p.2.2.2
             (by decide) (by decide) (by decide) nd0 nd1 nd2,
           htri ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ p.1 p.2.2.1 p.2.2.2
             (by decide) (by decide) (by decide) ndEq nd1 nd2,
           htri ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ p.1 p.2.1 p.2.2.2
             (by decide) (by decide) (by decide) ndEq nd0 nd2,
           htri ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ p.1 p.2.1 p.2.2.1
             (by decide) (by decide) (by decide) ndEq nd0 nd1⟩

/-- The canonical disjoint-orbit section `𝒰_{m+2}^{(0)} = {t ∈ {0,1,2}^{m+2} : t 0 = 0 ∧ p0 = p1 = p2}`. -/
def listU0 (m : Nat) : List (Fin (m + 2) → Fin 3) :=
  (v4ParityLists (m + 1)).2.1.map (consFin3 ⟨0, by omega⟩)

/-- Exact number of pairwise disjoint Klein-4 4D spinor orbits in `𝒰_{m+2}^{(0)}`:
    `N_k = (3^{k - 1} + (-1)^k) / 4`. -/
def cardU0 (m : Nat) : Nat := (listU0 m).length

theorem cardU0_closed_form (m : Nat) :
    4 * (cardU0 m : Int) = intPow 3 (m + 1) + intPow (-1) (m + 2) := by
  unfold cardU0 listU0
  rw [List.length_map]
  have h := (v4ParityLists_lengths (m + 1)).2.2.2
  change 4 * ((v4ParityLists (m + 1)).2.1.length : Int) = intPow 3 (m + 1) - intPow (-1) (m + 1) at h
  have hpow : intPow (-1) (m + 2) = -intPow (-1) (m + 1) := by
    change intPow (-1) (m + 1) * (-1) = -intPow (-1) (m + 1); omega
  omega

private theorem intPow_neg_one_bounds (t : Nat) : -1 ≤ intPow (-1) t ∧ intPow (-1) t ≤ 1 := by
  induction t with
  | zero => exact ⟨by decide, by decide⟩
  | succ s ih =>
    rcases ih with ⟨hlo, hhi⟩
    change -1 ≤ intPow (-1) s * (-1) ∧ intPow (-1) s * (-1) ≤ 1
    constructor <;> omega

theorem cardU0_pos (m : Nat) : 0 < cardU0 m := by
  have h := cardU0_closed_form m
  have h3 : 3 ≤ intPow 3 (m + 1) := by
    clear h
    induction m with
    | zero => decide
    | succ r ih => change 3 ≤ intPow 3 (r + 1) * 3; omega
  have h1 : -1 ≤ intPow (-1) (m + 2) := (intPow_neg_one_bounds (m + 2)).1
  cases hcard : cardU0 m with
  | zero =>
    rw [hcard] at h
    change (0 : Int) = intPow 3 (m + 1) + intPow (-1) (m + 2) at h
    omega
  | succ _ => exact Nat.zero_lt_succ _

theorem listU0_nodup (m : Nat) : (listU0 m).Nodup :=
  list_nodup_map_inj (fun _ _ h => (consFin3_inj h).2) (v4ParityLists_nodup (m + 1)).2.1

/-- Indexed family of all `cardU0 m = (3^{m+1} + (-1)^{m+2}) / 4` canonical section tuples. -/
def u0Tuple (m : Nat) (t : Fin (cardU0 m)) : Fin (m + 2) → Fin 3 :=
  (listU0 m).get t

/-- Helper: `xs.Nodup → xs.get i = xs.get j → i = j` (constructive, zero Mathlib). -/
private theorem list_get_inj_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Fin xs.length} (h : xs.get i = xs.get j) : i = j := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    cases hi : i.val with
    | zero =>
      cases hj : j.val with
      | zero => exact Fin.ext (hi.trans hj.symm)
      | succ b =>
        have hjlt : j.val < rest.length + 1 := j.isLt
        rw [hj] at hjlt
        have hb : b < rest.length := Nat.lt_of_succ_lt_succ hjlt
        have hi0 : i = ⟨0, Nat.zero_lt_succ rest.length⟩ := Fin.ext hi
        have hjb : j = ⟨b + 1, Nat.succ_lt_succ hb⟩ := Fin.ext hj
        rw [hi0, hjb] at h
        change x = rest.get ⟨b, hb⟩ at h
        have hmem : x ∈ rest := by rw [h]; exact List.get_mem rest ⟨b, hb⟩
        exact False.elim (hnd.1 hmem)
    | succ a =>
      have hilt : i.val < rest.length + 1 := i.isLt
      rw [hi] at hilt
      have ha : a < rest.length := Nat.lt_of_succ_lt_succ hilt
      cases hj : j.val with
      | zero =>
        have hia : i = ⟨a + 1, Nat.succ_lt_succ ha⟩ := Fin.ext hi
        have hj0 : j = ⟨0, Nat.zero_lt_succ rest.length⟩ := Fin.ext hj
        rw [hia, hj0] at h
        change rest.get ⟨a, ha⟩ = x at h
        have hmem : x ∈ rest := by rw [← h]; exact List.get_mem rest ⟨a, ha⟩
        exact False.elim (hnd.1 hmem)
      | succ b =>
        have hjlt : j.val < rest.length + 1 := j.isLt
        rw [hj] at hjlt
        have hb : b < rest.length := Nat.lt_of_succ_lt_succ hjlt
        have hia : i = ⟨a + 1, Nat.succ_lt_succ ha⟩ := Fin.ext hi
        have hjb : j = ⟨b + 1, Nat.succ_lt_succ hb⟩ := Fin.ext hj
        rw [hia, hjb] at h
        have hab := ih hnd.2 (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) h
        exact Fin.ext (by rw [hi, hj]; exact congrArg Nat.succ (congrArg Fin.val hab))

theorem u0Tuple_inj (m : Nat) {s t : Fin (cardU0 m)} (h : u0Tuple m s = u0Tuple m t) : s = t :=
  list_get_inj_of_nodup (listU0_nodup m) h

theorem u0Tuple_head (m : Nat) (t : Fin (cardU0 m)) :
    u0Tuple m t ⟨0, Nat.zero_lt_succ (m + 1)⟩ = ⟨0, by omega⟩ := by
  have hmem : u0Tuple m t ∈ listU0 m := List.get_mem (listU0 m) t
  unfold listU0 at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨u, _, hu⟩
  rw [← hu]
  rfl

theorem u0Tuple_equal_parities (m : Nat) (t : Fin (cardU0 m)) :
    parityCount (u0Tuple m t) ⟨0, by omega⟩ = parityCount (u0Tuple m t) ⟨1, by omega⟩ ∧
    parityCount (u0Tuple m t) ⟨1, by omega⟩ = parityCount (u0Tuple m t) ⟨2, by omega⟩ := by
  have hmem : u0Tuple m t ∈ listU0 m := List.get_mem (listU0 m) t
  unfold listU0 at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨u, hu, heq⟩
  rw [← heq]
  rcases (v4ParityLists_sound (m + 1)).2.1 u hu with ⟨h01, h12⟩
  simp only [parityCount_consFin3]
  cases hp0 : parityCount u ⟨0, by omega⟩ <;> cases hp1 : parityCount u ⟨1, by omega⟩ <;>
    cases hp2 : parityCount u ⟨2, by omega⟩ <;>
    simp only [hp0, hp1, hp2] at h01 h12 <;>
    first | exact ⟨rfl, rfl⟩ | exact False.elim (h01 rfl) | exact False.elim (Bool.noConfusion h12)

/-! ## Part 2: Global Multi-Orbit 4D Spinor State `Φ_k ∈ 𝒜_1^spin(A₅, k)` -/

/-- `A₅`-valued embedding of the `cardU0 m` canonical section tuples. -/
def u0Vec (m : Nat) (t : Fin (cardU0 m)) : Fin (m + 2) → A5 :=
  fun j => v4Elts (u0Tuple m t j)

theorem v4Elts_inj {a b : Fin 3} (h : v4Elts a = v4Elts b) : a = b := by
  revert a b; decide

/-- **5-Line Pairwise $A_5$-Orbit Disjointness Theorem (`∀ k = m + 2 ≥ 2`)**:
    ALL `N_k = (3^{k-1} + (-1)^k) / 4` tuples in `u0Vec m` lie in **100% pairwise disjoint**
    $A_5$-orbits! -/
theorem a5_u0Vec_orbits_disjoint (m : Nat) (s t : Fin (cardU0 m)) (g : A5)
    (h : conjVec g (u0Vec m t) = u0Vec m s) : s = t := by
  have h0 : conj g (v4Elts ⟨0, by omega⟩) = v4Elts ⟨0, by omega⟩ := by
    have h0' := congrFun h ⟨0, Nat.zero_lt_succ (m + 1)⟩
    unfold u0Vec conjVec at h0'
    dsimp only at h0'
    rw [u0Tuple_head m t, u0Tuple_head m s] at h0'
    exact h0'
  have hiv : isInV4 g = true := by
    rw [← a5_centralizer_v4Elts_beq g ⟨0, by omega⟩, h0]
    exact beq_self_eq_true _
  have hfix : conjVec g (u0Vec m t) = u0Vec m t :=
    (a5_v4_conjVec_fix_iff (u0Tuple m t) g).mpr hiv
  have hvec : u0Vec m s = u0Vec m t := h.symm.trans hfix
  apply u0Tuple_inj m
  funext j
  exact v4Elts_inj (congrFun hvec j)

/-- **Global Multi-Orbit 4D Spinor State `Φ_k ∈ 𝒜_1^spin(A₅, k)`** supported on ALL
    `N_k = (3^{k-1} + (-1)^k) / 4` pairwise disjoint Klein-4 orbits! -/
def a5MultiOrbitState (m : Nat) : (Fin (m + 2) → A5) → Int :=
  multiOrbitSpinorState (G := A5) (u0Vec m)

theorem a5MultiOrbitState_isSpinorial (m : Nat) :
    IsSpinorial (m + 2) (a5MultiOrbitState m) :=
  multiOrbitSpinorState_isSpinorial (G := A5) (u0Vec m)

/-- At EVERY SINGLE ONE of the `N_k = (3^{k-1} + (-1)^k)/4` disjoint orbits, `Φ_k(u_t) = 4 ≠ 0`! -/
theorem a5MultiOrbitState_eval_four (m : Nat) (t : Fin (cardU0 m)) :
    a5MultiOrbitState m (u0Vec m t) = 4 := by
  unfold a5MultiOrbitState
  rw [multiOrbitSpinorState_eval_at_base (u0Vec m) (a5_u0Vec_orbits_disjoint m) t]
  rcases u0Tuple_equal_parities m t with ⟨heq01, heq12⟩
  exact a5_v4_orbit_state_eval_four (u0Tuple m t) heq01 heq12

theorem a5MultiOrbitState_total_mass (m : Nat) :
    sumFin (fun t : Fin (cardU0 m) => a5MultiOrbitState m (u0Vec m t)) = 4 * (cardU0 m : Int) := by
  have hconst : (fun t : Fin (cardU0 m) => a5MultiOrbitState m (u0Vec m t)) = (fun _ => (4 : Int)) := by
    funext t; exact a5MultiOrbitState_eval_four m t
  rw [hconst, sumFin_const, Int.mul_comm]

theorem a5MultiOrbitState_total_mass_natAbs (m : Nat) :
    (sumFin (fun t : Fin (cardU0 m) => a5MultiOrbitState m (u0Vec m t))).natAbs = 4 * cardU0 m := by
  rw [a5MultiOrbitState_total_mass]
  have hcast : (4 : Int) * (cardU0 m : Int) = ((4 * cardU0 m : Nat) : Int) := (Int.ofNat_mul 4 (cardU0 m)).symm
  rw [hcast]; rfl

/-! ## Part 3: Five Kernel-Verified Average-Case, Sparsity & Symmetry-Free Landmarks on `A₅` -/

/-- **LANDMARK 1 (Symmetry-Free Reynolds-Spinor Vanishing & Bosonic-Shadow Annihilation, ALL `k ≥ 2`)**:
    For EVERY `k = m + 2 ≥ 2`, EVERY canonical section orbit `t : Fin (cardU0 m)`, EVERY player `j`,
    and EVERY **COMPLETELY ARBITRARY (ZERO SYMMETRY! UNBOUNDED!)** `k`-party NOF cylinder `C`:
    1. `playerSpinProj j (C.F j) (u0Vec m t) = 0` (spinorial Fourier projection vanishes identically!),
    2. Canonical gauge-breaking decomposition `60 * C.F j = Π^{bos}(C.F j) + R` where `R` has
       both zero bosonic and zero spinorial projection,
    3. `anomalyDiff hActA5 (bosShadowCyl C) (u0Vec m t) = 0` (the all-bosonic shadow is 100%
       annihilated by `Δ_{hActA5}`, whereas for odd `k = 2m + 3`, `Δ_{hActA5}(Φ_k)(u_t) = 8`)! -/
theorem a5_nonEquiv_reynolds_and_bosShadow_all_k (m : Nat) (t : Fin (cardU0 m))
    (j : Fin (m + 2)) (C : GenNOFkCylinder A5 (m + 2)) :
    playerSpinProj j (C.F j) (u0Vec m t) = 0 ∧
    (60 * C.F j (u0Vec m t) = playerBosProj (C.F j) (u0Vec m t) + playerGaugeResidual (C.F j) (u0Vec m t) ∧
     playerBosProj (playerGaugeResidual (C.F j)) (u0Vec m t) = 0 ∧
     playerSpinProj j (playerGaugeResidual (C.F j)) (u0Vec m t) = 0) ∧
    anomalyDiff hActA5 (bosShadowCyl C) (u0Vec m t) = 0 := by
  rcases u0Tuple_equal_parities m t with ⟨heq01, heq12⟩
  have hobs : IsPuncturedObstructedAt (G := A5) (m + 2) j (u0Vec m t) :=
    a5_v4_unobstructed_allPuncturedObstructed (u0Tuple m t) heq01 heq12 j
  refine ⟨nonEquiv_player_reynolds_spinor_vanishes (C.ignores j) hobs,
          nonEquiv_player_canonical_decomp (C.ignores j) hobs,
          nonEquiv_bosShadow_anomalyDiff_vanishes C hActA5 (u0Vec m t)⟩

/-- **LANDMARK 2A (Global $\ell_k$-Average Non-CS $+k$-Exponent Amplification, ALL `k ≥ 2`, ZERO Pointwise Bound!)**:
    For EVERY `k = m + 2 ≥ 2` (BOTH even and odd `k`!), EVERY scale `M`, average defect `δ`, rank `R`,
    and EVERY **COMPLETELY ARBITRARY (NON-EQUIVARIANT!)** `k`-party NOF decomposition `D` of
    `M^k · Φ_k` whose global $\ell_k$-mean defect across ALL `N_k = (3^{k-1} + (-1)^k)/4` disjoint
    orbits is `≤ δ` (players may cheat arbitrarily wildly on individual orbits!):
    $$4 \cdot (2 M)^k \le W(D) \cdot \delta^k.$$ -/
theorem a5_global_multi_orbit_avg_lk_exp_k_all_k (m M δ R : Nat)
    (D : GenNOFkDecomp A5 (m + 2) R (fun x => (M ^ (m + 2) : Int) * a5MultiOrbitState m x))
    (havg : ∀ r : Fin R,
      cylLkDefectSum (D.cyl r) (u0Vec m) (fun t j => v4PuncturedWitness (u0Tuple m t) j) ≤
      (m + 2) * (cardU0 m * δ ^ (m + 2))) :
    4 * (2 * M) ^ (m + 2) ≤ genDecompWeight D * δ ^ (m + 2) := by
  have hkpos : 0 < m + 2 := Nat.zero_lt_succ (m + 1)
  have h := nonCS_avg_lk_mean_scaled_exp_k (G := A5) hkpos M D (u0Vec m)
    (fun t j => v4PuncturedWitness (u0Tuple m t) j)
    (fun t j i _ => v4PuncturedWitness_fix (u0Tuple m t) j i)
    (fun t j => by
      rcases u0Tuple_equal_parities m t with ⟨heq01, heq12⟩
      exact v4PuncturedWitness_om (u0Tuple m t) heq01 heq12 j)
    δ havg
  rw [a5MultiOrbitState_total_mass_natAbs] at h
  have hrearrL : (2 * M) ^ (m + 2) * (4 * cardU0 m) = (4 * (2 * M) ^ (m + 2)) * cardU0 m := by
    rw [← Nat.mul_assoc, Nat.mul_comm ((2 * M) ^ (m + 2)) 4]
  have hrearrR : genDecompWeight D * (cardU0 m * δ ^ (m + 2)) =
      (genDecompWeight D * δ ^ (m + 2)) * cardU0 m := by
    rw [← Nat.mul_assoc, Nat.mul_comm (genDecompWeight D * cardU0 m) (δ ^ (m + 2)),
        ← Nat.mul_assoc, Nat.mul_comm (δ ^ (m + 2)) (genDecompWeight D)]
  rw [hrearrL, hrearrR] at h
  exact nat_le_of_mul_le_mul_right' h (cardU0_pos m)

/-- Concrete corollary of Landmark 2A at `M = 2, δ = 2` (50% global $\ell_k$-average gauge-symmetry
    violation allowed — wild pointwise cheating permitted!):
    **`4 * 2^k ≤ W(D)` FOR EVERY `k = m + 2 ≥ 2`!** -/
theorem a5_global_multi_orbit_avg_2powk_all_k (m R : Nat)
    (D : GenNOFkDecomp A5 (m + 2) R (fun x => ((2 : Int) ^ (m + 2)) * a5MultiOrbitState m x))
    (havg : ∀ r : Fin R,
      cylLkDefectSum (D.cyl r) (u0Vec m) (fun t j => v4PuncturedWitness (u0Tuple m t) j) ≤
      (m + 2) * (cardU0 m * 2 ^ (m + 2))) :
    4 * 2 ^ (m + 2) ≤ genDecompWeight D := by
  have h := a5_global_multi_orbit_avg_lk_exp_k_all_k m 2 2 R D havg
  have h4 : (2 * 2) ^ (m + 2) = 2 ^ (m + 2) * 2 ^ (m + 2) := Nat.mul_pow 2 2 (m + 2)
  rw [h4, ← Nat.mul_assoc] at h
  exact nat_le_of_mul_le_mul_right' h (nat_pow_pos (by omega) (m + 2))

/-- **LANDMARK 3 (Unbounded $\ell_0$-Sparsity Exponential Rank Lower Bound, ALL `k ≥ 2`, ZERO Amplitude Bound!)**:
    For EVERY `k = m + 2 ≥ 2` and EVERY **COMPLETELY ARBITRARY UNBOUNDED** `k`-party NOF
    decomposition `D` of `Φ_k` of rank `R` (coefficients and player amplitudes can be arbitrarily
    huge — ZERO amplitude bound, ZERO $\ell_1$ weight bound!):
    if each cylinder `r` has at least one player `jWitness r` breaking 4D spinor-gauge symmetry on
    at most `s` of the `N_k = (3^{k-1} + (-1)^k)/4` disjoint orbits, then:
    $$3^{k-1} + (-1)^k \le 4 \cdot R \cdot s.$$
    Hence any polynomial-sparsity protocol requires **exponential unbounded NOF rank $R = \Omega(3^k / s)$**! -/
theorem a5_global_multi_orbit_unbounded_sparsity_exp_rank (m R s : Nat)
    (D : GenNOFkDecomp A5 (m + 2) R (a5MultiOrbitState m))
    (jWitness : Fin R → Fin (m + 2))
    (hsparse : ∀ r : Fin R,
      countSpinorViolations ((D.cyl r).F (jWitness r)) (jWitness r)
        (u0Vec m) (fun t j => v4PuncturedWitness (u0Tuple m t) j) ≤ s) :
    intPow 3 (m + 1) + intPow (-1) (m + 2) ≤ 4 * ((R * s : Nat) : Int) := by
  have hrank : cardU0 m ≤ R * s :=
    nonCS_unbounded_sparsity_rank_lower_bound (G := A5) D (u0Vec m)
      (fun t j => v4PuncturedWitness (u0Tuple m t) j)
      (fun t j i _ => v4PuncturedWitness_fix (u0Tuple m t) j i)
      (fun t j => by
        rcases u0Tuple_equal_parities m t with ⟨heq01, heq12⟩
        exact v4PuncturedWitness_om (u0Tuple m t) heq01 heq12 j)
      (fun t => by rw [a5MultiOrbitState_eval_four m t]; decide)
      jWitness hsparse
  rw [← cardU0_closed_form m]
  have hcast : (cardU0 m : Int) ≤ ((R * s : Nat) : Int) := Int.ofNat_le.mpr hrank
  omega

/-- **LANDMARK 4 (Global Average Mixed Bosonic + $\ell_k$-Spinorial Tradeoff, ALL Odd `k ≥ 3`, ZERO Pointwise Bound!)**:
    For EVERY odd `k = 2 * m + 3 ≥ 3`, across ALL `N_{2m+3} = (3^{2m+2} - 1)/4` disjoint orbits
    simultaneously, ANY completely arbitrary (non-equivariant!) `k`-party NOF decomposition `D` of
    `Φ_{2m+3}` partitioned arbitrarily via `isSpin : Fin R → Bool` into average-bosonic (`δB`) and
    $\ell_k$-average-spinorial (`δS`) cylinders (ZERO pointwise bound on EITHER type!) satisfies:
    $$8 \cdot 2^{2m+3} \le 2^{2m+3} \cdot W_B(D) \cdot \delta_B + 2 \cdot W_S(D) \cdot \delta_S^{2m+3}.$$ -/
theorem a5_global_multi_orbit_avg_mixed_tradeoff_all_odd_k (m R δB δS : Nat)
    (D : GenNOFkDecomp A5 (2 * m + 3) R (a5MultiOrbitState (2 * m + 1)))
    (isSpin : Fin R → Bool)
    (hbos : ∀ r : Fin R, isSpin r = false →
      sumFinNat (fun t : Fin (cardU0 (2 * m + 1)) =>
        (evalGenCyl (D.cyl r) (u0Vec (2 * m + 1) t) -
         evalGenCyl (D.cyl r) (conjVec hActA5 (u0Vec (2 * m + 1) t))).natAbs) ≤
      cardU0 (2 * m + 1) * δB)
    (hspinV : ∀ r : Fin R, isSpin r = true →
      cylLkDefectSum (D.cyl r) (u0Vec (2 * m + 1))
        (fun t j => v4PuncturedWitness (u0Tuple (2 * m + 1) t) j) ≤
      (2 * m + 3) * (cardU0 (2 * m + 1) * δS ^ (2 * m + 3)))
    (hspinHV : ∀ r : Fin R, isSpin r = true →
      cylLkDefectSum (D.cyl r) (fun t => conjVec hActA5 (u0Vec (2 * m + 1) t))
        (fun t j => conj hActA5 (v4PuncturedWitness (u0Tuple (2 * m + 1) t) j)) ≤
      (2 * m + 3) * (cardU0 (2 * m + 1) * δS ^ (2 * m + 3))) :
    let WB := sumFinNat (fun r => if isSpin r then 0 else (D.coeff r).natAbs)
    let WS := sumFinNat (fun r => if isSpin r then (D.coeff r).natAbs else 0)
    8 * 2 ^ (2 * m + 3) ≤ 2 ^ (2 * m + 3) * WB * δB + 2 * WS * δS ^ (2 * m + 3) := by
  intro WB WS
  have hkpos : 0 < 2 * m + 3 := Nat.zero_lt_succ (2 * m + 2)
  have h := nonCS_avg_mixed_bosonic_spinorial_tradeoff (G := A5) hkpos
    (a5MultiOrbitState_isSpinorial (2 * m + 1)) D (u0Vec (2 * m + 1)) (fun _ => hActA5)
    (fun t => a5_v4_odd_totalOm_hActA5 (m + 1) (u0Tuple (2 * m + 1) t))
    (fun t j => v4PuncturedWitness (u0Tuple (2 * m + 1) t) j)
    (fun t j i _ => v4PuncturedWitness_fix (u0Tuple (2 * m + 1) t) j i)
    (fun t j => by
      rcases u0Tuple_equal_parities (2 * m + 1) t with ⟨heq01, heq12⟩
      exact v4PuncturedWitness_om (u0Tuple (2 * m + 1) t) heq01 heq12 j)
    isSpin δB δS hbos hspinV hspinHV
  dsimp only at h
  have hmass := a5MultiOrbitState_total_mass_natAbs (2 * m + 1)
  have hlhs : (8 * 2 ^ (2 * m + 3)) * cardU0 (2 * m + 1) =
      2 * (2 ^ (2 * m + 3) *
        (sumFin (fun t : Fin (cardU0 (2 * m + 1)) =>
          a5MultiOrbitState (2 * m + 1) (u0Vec (2 * m + 1) t))).natAbs) := by
    rw [hmass]
    calc (8 * 2 ^ (2 * m + 3)) * cardU0 (2 * m + 1)
        = (2 * (4 * 2 ^ (2 * m + 3))) * cardU0 (2 * m + 1) := by
          rw [← Nat.mul_assoc]
      _ = 2 * ((2 ^ (2 * m + 3) * 4) * cardU0 (2 * m + 1)) := by
          rw [Nat.mul_comm 4 (2 ^ (2 * m + 3)), Nat.mul_assoc]
      _ = 2 * (2 ^ (2 * m + 3) * (4 * cardU0 (2 * m + 1))) := by
          rw [Nat.mul_assoc (2 ^ (2 * m + 3))]
  have hrhs :
      2 ^ (2 * m + 3) * (cardU0 (2 * m + 1) * WB * δB) +
      2 * (cardU0 (2 * m + 1) * WS * δS ^ (2 * m + 3)) =
      (2 ^ (2 * m + 3) * WB * δB + 2 * WS * δS ^ (2 * m + 3)) * cardU0 (2 * m + 1) := by
    have ha : 2 ^ (2 * m + 3) * (cardU0 (2 * m + 1) * WB * δB) =
        (2 ^ (2 * m + 3) * WB * δB) * cardU0 (2 * m + 1) := by
      calc 2 ^ (2 * m + 3) * (cardU0 (2 * m + 1) * WB * δB)
          = 2 ^ (2 * m + 3) * (WB * δB * cardU0 (2 * m + 1)) := by
            congr 1
            rw [Nat.mul_assoc, Nat.mul_comm (cardU0 (2 * m + 1))]
        _ = (2 ^ (2 * m + 3) * WB * δB) * cardU0 (2 * m + 1) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hb : 2 * (cardU0 (2 * m + 1) * WS * δS ^ (2 * m + 3)) =
        (2 * WS * δS ^ (2 * m + 3)) * cardU0 (2 * m + 1) := by
      calc 2 * (cardU0 (2 * m + 1) * WS * δS ^ (2 * m + 3))
          = 2 * (WS * δS ^ (2 * m + 3) * cardU0 (2 * m + 1)) := by
            congr 1
            rw [Nat.mul_assoc, Nat.mul_comm (cardU0 (2 * m + 1))]
        _ = (2 * WS * δS ^ (2 * m + 3)) * cardU0 (2 * m + 1) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [ha, hb, ← Nat.add_mul]
  have hcomb : (8 * 2 ^ (2 * m + 3)) * cardU0 (2 * m + 1) ≤
      (2 ^ (2 * m + 3) * WB * δB + 2 * WS * δS ^ (2 * m + 3)) * cardU0 (2 * m + 1) :=
    Nat.le_trans (Nat.le_of_eq hlhs) (Nat.le_trans h (Nat.le_of_eq hrhs))
  exact nat_le_of_mul_le_mul_right' hcomb (cardU0_pos (2 * m + 1))

/-- **LANDMARK 5 (Simultaneous Global Multi-Orbit Non-Linear Proof-DAG Vanishing, ALL Odd `k ≥ 3`)**:
    For EVERY odd `k = 2 * m + 3 ≥ 3`, EVERY DAG size `N`, and EVERY odd-parity non-linear proof
    DAG `D : GaugeNOFDAG A5 (2 * m + 3) N` (with unrestricted repeated squaring + DAG reuse):
    `D` vanishes simultaneously at **ALL `N_{2m+3} = (3^{2m+2} - 1)/4` disjoint orbits** where
    `a5MultiOrbitState (2 * m + 1)` takes value `4 ≠ 0`! -/
theorem a5_global_multi_orbit_dag_vanishes_all_orbits (m N : Nat)
    (D : GaugeNOFDAG A5 (2 * m + 3) N) (r : Fin N) (hpar : D.parity r = true) :
    4 * (cardU0 (2 * m + 1) : Int) = intPow 3 (2 * m + 2) - 1 ∧
    ∀ t : Fin (cardU0 (2 * m + 1)),
      a5MultiOrbitState (2 * m + 1) (u0Vec (2 * m + 1) t) = 4 ∧
      gaugeDagEval D r (u0Vec (2 * m + 1) t) = 0 := by
  constructor
  · have h := cardU0_closed_form (2 * m + 1)
    change 4 * (cardU0 (2 * m + 1) : Int) = intPow 3 (2 * m + 2) + intPow (-1) (2 * m + 3) at h
    have hodd : intPow (-1) (2 * m + 3) = -1 := by
      have hev : ∀ q : Nat, intPow (-1) (2 * q) = 1 := by
        intro q; induction q with
        | zero => rfl
        | succ s ih => change intPow (-1) (2 * s) * (-1) * (-1) = 1; rw [ih]; rfl
      change intPow (-1) (2 * (m + 1)) * (-1) = -1
      rw [hev (m + 1)]; rfl
    rw [hodd] at h; omega
  · intro t
    rcases u0Tuple_equal_parities (2 * m + 1) t with ⟨heq01, heq12⟩
    refine ⟨a5MultiOrbitState_eval_four (2 * m + 1) t, ?_⟩
    exact algDag_gaugeNOFk_vanishes D r hpar
      (a5_v4_unobstructed_allPuncturedObstructed (u0Tuple (2 * m + 1) t) heq01 heq12)
      (a5_v4_odd_globallyAnomalyActive (m + 1) (u0Tuple (2 * m + 1) t))

end A5AverageNonCSWitnesses
end TetrahedralSkewBraces
