import TetrahedralSkewBraces.SpinorNOF.SuperAlgebra

/-!
  TetrahedralSkewBraces/A5SpinorWitnesses.lean

  Kernel-Verified Landmark Theorems on the Non-Solvable 4D Spinor Extension
  `SL(2, 5) → PSL(2, 5) ≅ A₅` vs the Solvable Tetrahedral Quandle `Q₄ ⊂ A₄`,
  purely in Lean 4 core (no Mathlib, zero sorry, zero custom axioms,
  zero Classical.choice, zero native_decide).

  Concrete landmark results verified directly by the Lean 4.16.0 kernel:
  1. **Exact Algebraic Construction of `SL25` (order 120), `A5 = PSL25` (order 60),
     and `SpinorExtension A5`**:
     All group laws and both 4D spinor cocycle axioms (`om_one_left`, `om_mul_left`)
     are proved PURELY ALGEBRAICALLY (zero 60³ brute-force enumeration!), immediately
     unlocking `spinor_isTetrahedronCocycle`, `openMovie_boundary_anomaly`, `Utw_mul`,
     `transferOp_intertwines_Utw`, and `dag_odd_spin_backbone` on `A5`.
  2. **Exact `SL(2,5)` Trace Characterization (`sl25_trace_zero_iff_involution`)**:
     For all `M : SL25`, `M.tr = 0 ↔ M² = -I`, and `M.tr ≠ 0 ↔ (M.tr)⁴ = 1 (mod 5)`.
  3. **Theorem 1 (`a5_C15_all_obstructed`, `a5_C15_dag_spinor_vanishes`)**:
     All 15 involutions `C₁₅ ⊂ A₅` are spinor-obstructed via `Q₈ ≤ SL(2, 5)`, so
     EVERY spinorial state and EVERY odd-parity Non-Linear Proof DAG (of arbitrary
     size with unrestricted repeated squaring) vanishes identically on `C₁₅`.
  4. **Theorem 2 (`a5_V4_obstructed_count_universal`, `a5_V4_obstructed_dag_vanishes`)**:
     UNIVERSAL for ALL `m : Nat` (by exact induction): every `m`-tuple in a Klein-4
     subgroup `V₄ \ {1} = {v₀, v₁, v₂}` whose counts `(n₀, n₁, n₂)` do not share the
     same parity is spinor-obstructed (annihilated by EVERY odd-parity Non-Linear DAG!),
     and the exact count satisfies `4 * countObstructedV4 m = 3 * (3^m - (-1)^m)`
     (hence `4 * (5 * countObstructedV4 m) = 15 * (3^m - (-1)^m)` across the 5 disjoint
     Klein-4 subgroups of `A₅`).
  5. **Theorem 3 (`a5_three_movies_orthogonal_no_boolean_interpolant`)**:
     The three explicit 2-triple-point open 4D movies `M_A (C₁₅×C₂₀)`,
     `M_B (C₁₅×C₁₂ₐ)`, `M_C (C₂₀×C₁₂ₐ)` on `C₁₅²` have 100% full classical support
     (all 225/225 entries strictly positive, proving NO classical Boolean interpolant
     exists!) yet are pairwise EXACTLY ORTHOGONAL in our 4D spinor TQFT
     (`⟨M_A|M_B⟩ = ⟨M_B|M_C⟩ = ⟨M_C|M_A⟩ = 0`, with self-norms `720, 3600, 900`).
  6. **Theorem 4 (`a5_borromean_spinor_unsat`)**:
     Explicit Borromean triple `(a, b, c) ∈ C₁₅³` whose three pairwise 4D traces are
     all strictly SAT (`Z_tw(ab) = Z_tw(bc) = Z_tw(ca) = 5`), classical triple trace is
     SAT (`Z_0(abc) = 4`), yet the 4D spinorial triple trace vanishes identically (`Z_tw(abc) = 0`).
  7. **Theorem 5 (`solvable_Q4_vs_nonsolvable_A5_phase_transition`,
     `a5Braid_exp_nof_lower_bound`)**:
     - On solvable non-abelian `Q₄ ⊂ A₄` with its verified NON-COBOUNDARY quandle
       2-cocycle `q4Om`, the composed 2-triple-point 4D braid has `D₃ ≡ false` and is
       100% 3-party NOF-factorizable (`IsNOFFactorizable q4Braid`).
     - On non-solvable simple `A₅` (`C₁₅³`), the composed 2-triple-point 4D braid
       `a5Braid` satisfies `¬ IsNOFFactorizable a5Braid` (`D₃ ≠ 0` witness!),
       `cubeNormSum a5BraidSign + 2 ≤ 15⁶`, and therefore by our Universal Constructive
       Cauchy–Schwarz–Gowers Theorem satisfies an UNCONDITIONAL EXPONENTIAL 3-PARTY
       NOF-RANK LOWER BOUND for ALL `n : Nat`:
         `((15^6)^n) ≤ (nofWeight D)^8 * (15^6 - 2)^n`.
-/

namespace TetrahedralSkewBraces
namespace A5SpinorWitnesses

open SpinorSuperAlgebra

/-! ## Fast Pure-Kernel `Bool` Reflection (`rfl`, ZERO `native_decide`!) -/

/-- Pure `Bool` universal quantifier over `Fin n` (zero nested-lambda overhead in kernel WHNF). -/
def allFinAux (n : Nat) (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && allFinAux n p k (Nat.le_of_lt hk)

def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  allFinAux n p n (Nat.le_refl n)

theorem allFinAux_spec {n : Nat} {p : Fin n → Bool} :
    ∀ {k : Nat} (hk : k ≤ n), allFinAux n p k hk = true → ∀ (i : Fin n), i.val < k → p i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, h, i, hi => by
    simp only [allFinAux, Bool.and_eq_true] at h
    by_cases hik : i.val = k
    · have heq : i = ⟨k, hk⟩ := Fin.ext hik
      rw [heq]; exact h.1
    · exact allFinAux_spec (Nat.le_of_lt hk) h.2 i (by omega)

theorem allFin_spec {n : Nat} {p : Fin n → Bool} (h : allFin n p = true) (i : Fin n) : p i = true :=
  allFinAux_spec (Nat.le_refl n) h i i.isLt

/-! ## Part 1: Exact `𝔽₅` Arithmetic & `2 × 2` Matrices `SL(2, 5)` -/

@[inline] def f5Add (x y : Fin 5) : Fin 5 := ⟨(x.val + y.val) % 5, Nat.mod_lt _ (by omega)⟩
@[inline] def f5Sub (x y : Fin 5) : Fin 5 := ⟨(x.val + 5 - y.val) % 5, Nat.mod_lt _ (by omega)⟩
@[inline] def f5Mul (x y : Fin 5) : Fin 5 := ⟨(x.val * y.val) % 5, Nat.mod_lt _ (by omega)⟩
@[inline] def f5Neg (x : Fin 5) : Fin 5 := ⟨(5 - x.val) % 5, Nat.mod_lt _ (by omega)⟩
@[inline] def f5Pow4 (x : Fin 5) : Fin 5 := f5Mul (f5Mul x x) (f5Mul x x)

/-- `2 × 2` matrix over `𝔽₅`. -/
structure Mat2F5 where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  deriving DecidableEq, Repr

namespace Mat2F5

def one : Mat2F5 := ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩

def det (M : Mat2F5) : Fin 5 := f5Sub (f5Mul M.a M.d) (f5Mul M.b M.c)

def tr (M : Mat2F5) : Fin 5 := f5Add M.a M.d

def neg (M : Mat2F5) : Mat2F5 := ⟨f5Neg M.a, f5Neg M.b, f5Neg M.c, f5Neg M.d⟩

def mul (X Y : Mat2F5) : Mat2F5 :=
  ⟨f5Add (f5Mul X.a Y.a) (f5Mul X.b Y.c),
   f5Add (f5Mul X.a Y.b) (f5Mul X.b Y.d),
   f5Add (f5Mul X.c Y.a) (f5Mul X.d Y.c),
   f5Add (f5Mul X.c Y.b) (f5Mul X.d Y.d)⟩

def adj (M : Mat2F5) : Mat2F5 := ⟨M.d, f5Neg M.b, f5Neg M.c, M.a⟩

/-- Canonical sign choice on nonzero `Mat2F5`: first nonzero entry among `(a, b, c, d)` is in `{1, 2}`. -/
def isCanon (M : Mat2F5) : Bool :=
  if M.a.val ≠ 0 then M.a.val == 1 || M.a.val == 2
  else if M.b.val ≠ 0 then M.b.val == 1 || M.b.val == 2
  else if M.c.val ≠ 0 then M.c.val == 1 || M.c.val == 2
  else M.d.val == 1 || M.d.val == 2

private theorem f5_mul_assoc_entry (a1 b1 a2 b2 c2 d2 a3 c3 : Fin 5) :
    ((a1.val * a2.val % 5 + b1.val * c2.val % 5) % 5 * a3.val % 5 +
     (a1.val * b2.val % 5 + b1.val * d2.val % 5) % 5 * c3.val % 5) % 5 =
    (a1.val * ((a2.val * a3.val % 5 + b2.val * c3.val % 5) % 5) % 5 +
     b1.val * ((c2.val * a3.val % 5 + d2.val * c3.val % 5) % 5) % 5) % 5 := by
  have hL : ((a1.val * a2.val % 5 + b1.val * c2.val % 5) % 5 * a3.val % 5 +
      (a1.val * b2.val % 5 + b1.val * d2.val % 5) % 5 * c3.val % 5) % 5 =
      ((a1.val * a2.val + b1.val * c2.val) * a3.val + (a1.val * b2.val + b1.val * d2.val) * c3.val) % 5 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)]
  have hR : (a1.val * ((a2.val * a3.val % 5 + b2.val * c3.val % 5) % 5) % 5 +
      b1.val * ((c2.val * a3.val % 5 + d2.val * c3.val % 5) % 5) % 5) % 5 =
      (a1.val * (a2.val * a3.val + b2.val * c3.val) + b1.val * (c2.val * a3.val + d2.val * c3.val)) % 5 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 5)]
  rw [hL, hR]
  congr 1
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem mul_assoc (X Y Z : Mat2F5) : mul (mul X Y) Z = mul X (mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mul, f5Add, f5Mul, Mat2F5.mk.injEq, Fin.mk.injEq]
  exact ⟨f5_mul_assoc_entry _ _ _ _ _ _ _ _,
         f5_mul_assoc_entry _ _ _ _ _ _ _ _,
         f5_mul_assoc_entry _ _ _ _ _ _ _ _,
         f5_mul_assoc_entry _ _ _ _ _ _ _ _⟩

theorem one_mul (X : Mat2F5) : mul one X = X := by
  rcases X with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  simp only [mul, one, f5Add, f5Mul, Mat2F5.mk.injEq, Fin.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem mul_one (X : Mat2F5) : mul X one = X := by
  rcases X with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  simp only [mul, one, f5Add, f5Mul, Mat2F5.mk.injEq, Fin.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem neg_neg (X : Mat2F5) : neg (neg X) = X := by
  rcases X with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  simp only [neg, f5Neg, Mat2F5.mk.injEq, Fin.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem f5Neg_mul_left (a x : Fin 5) : f5Mul (f5Neg a) x = f5Neg (f5Mul a x) := by
  have hall : allFin 5 (fun a => allFin 5 (fun x => f5Mul (f5Neg a) x == f5Neg (f5Mul a x))) = true := rfl
  exact beq_iff_eq.mp (allFin_spec (allFin_spec hall a) x)

private theorem f5Neg_mul_right (a x : Fin 5) : f5Mul a (f5Neg x) = f5Neg (f5Mul a x) := by
  have hall : allFin 5 (fun a => allFin 5 (fun x => f5Mul a (f5Neg x) == f5Neg (f5Mul a x))) = true := rfl
  exact beq_iff_eq.mp (allFin_spec (allFin_spec hall a) x)

private theorem f5Neg_add (u v : Fin 5) : f5Add (f5Neg u) (f5Neg v) = f5Neg (f5Add u v) := by
  have hall : allFin 5 (fun u => allFin 5 (fun v => f5Add (f5Neg u) (f5Neg v) == f5Neg (f5Add u v))) = true := rfl
  exact beq_iff_eq.mp (allFin_spec (allFin_spec hall u) v)

private theorem f5Neg_mul_neg (a b : Fin 5) : f5Mul (f5Neg a) (f5Neg b) = f5Mul a b := by
  have hall : allFin 5 (fun a => allFin 5 (fun b => f5Mul (f5Neg a) (f5Neg b) == f5Mul a b)) = true := rfl
  exact beq_iff_eq.mp (allFin_spec (allFin_spec hall a) b)

private theorem f5Mul_comm (a b : Fin 5) : f5Mul a b = f5Mul b a := by
  apply Fin.ext; simp only [f5Mul, Nat.mul_comm]

theorem neg_mul (X Y : Mat2F5) : mul (neg X) Y = neg (mul X Y) := by
  cases X; cases Y
  simp only [mul, neg, f5Neg_mul_left, f5Neg_add]

theorem mul_neg (X Y : Mat2F5) : mul X (neg Y) = neg (mul X Y) := by
  cases X; cases Y
  simp only [mul, neg, f5Neg_mul_right, f5Neg_add]

theorem neg_adj (X : Mat2F5) : adj (neg X) = neg (adj X) := by
  rcases X with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  simp only [adj, neg, f5Neg, Mat2F5.mk.injEq, Fin.mk.injEq]

theorem det_one : det one = ⟨1, by omega⟩ := rfl

theorem det_neg (X : Mat2F5) : det (neg X) = det X := by
  cases X; simp only [det, neg, f5Neg_mul_neg]

theorem det_adj (X : Mat2F5) : det (adj X) = det X := by
  cases X; simp only [det, adj, f5Neg_mul_neg, f5Mul_comm]

private theorem nat_f5_sub_cast (u v : Nat) (hu : u < 5) (hv : v < 5) :
    (((u + 5 - v) % 5 : Nat) : Int) = ((u : Int) - (v : Int)) % 5 := by
  have hall : ∀ a b : Fin 5, (((a.val + 5 - b.val) % 5 : Nat) : Int) = ((a.val : Int) - (b.val : Int)) % 5 := by
    decide
  exact hall ⟨u, hu⟩ ⟨v, hv⟩

private theorem nat_f5_mul_cast (u v : Nat) :
    (((u * v) % 5 : Nat) : Int) = ((u : Int) * (v : Int)) % 5 := by
  rw [Int.ofNat_emod, Int.ofNat_mul]; rfl

private theorem nat_f5_add_cast (u v : Nat) :
    (((u + v) % 5 : Nat) : Int) = ((u : Int) + (v : Int)) % 5 := by
  rw [Int.ofNat_emod, Int.ofNat_add]; rfl

theorem det_mul (X Y : Mat2F5) : det (mul X Y) = f5Mul (det X) (det Y) := by
  rcases X with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  rcases Y with ⟨⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩, ⟨h, hh⟩⟩
  simp only [det, mul, f5Sub, f5Add, f5Mul, Fin.mk.injEq]
  have hint : ∀ (A B C D E F G H : Int),
      ((A * E + B * G) * (C * F + D * H) - (A * F + B * H) * (C * E + D * G)) =
      (A * D - B * C) * (E * H - F * G) := by
    intro A B C D E F G H
    have e1 : (A * E + B * G) * (C * F + D * H) = A * E * C * F + A * E * D * H + B * G * C * F + B * G * D * H := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; simp only [Int.mul_assoc]; omega
    have e2 : (A * F + B * H) * (C * E + D * G) = A * F * C * E + A * F * D * G + B * H * C * E + B * H * D * G := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; simp only [Int.mul_assoc]; omega
    have e3 : (A * D - B * C) * (E * H - F * G) = A * D * E * H - A * D * F * G - B * C * E * H + B * C * F * G := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; simp only [Int.mul_assoc]; omega
    have m1 : A * E * C * F = A * F * C * E := by
      calc A * E * C * F = A * (E * (C * F)) := by simp only [Int.mul_assoc]
        _ = A * (F * (C * E)) := by
              congr 1
              calc E * (C * F) = (E * C) * F := (Int.mul_assoc _ _ _).symm
                _ = F * (E * C) := Int.mul_comm _ _
                _ = F * (C * E) := by rw [Int.mul_comm E C]
        _ = A * F * C * E := by simp only [Int.mul_assoc]
    have m2 : A * E * D * H = A * D * E * H := by
      calc A * E * D * H = (A * (E * D)) * H := by simp only [Int.mul_assoc]
        _ = (A * (D * E)) * H := by rw [Int.mul_comm E D]
        _ = A * D * E * H := by simp only [Int.mul_assoc]
    have m3 : B * G * C * F = B * C * F * G := by
      calc B * G * C * F = B * (G * (C * F)) := by simp only [Int.mul_assoc]
        _ = B * ((C * F) * G) := by rw [Int.mul_comm G (C * F)]
        _ = B * C * F * G := by simp only [Int.mul_assoc]
    have m4 : B * G * D * H = B * H * D * G := by
      calc B * G * D * H = B * (G * (D * H)) := by simp only [Int.mul_assoc]
        _ = B * ((D * H) * G) := by rw [Int.mul_comm G (D * H)]
        _ = B * ((H * D) * G) := by rw [Int.mul_comm D H]
        _ = B * H * D * G := by simp only [Int.mul_assoc]
    have m5 : A * F * D * G = A * D * F * G := by
      calc A * F * D * G = (A * (F * D)) * G := by simp only [Int.mul_assoc]
        _ = (A * (D * F)) * G := by rw [Int.mul_comm F D]
        _ = A * D * F * G := by simp only [Int.mul_assoc]
    have m6 : B * H * C * E = B * C * E * H := by
      calc B * H * C * E = B * (H * (C * E)) := by simp only [Int.mul_assoc]
        _ = B * ((C * E) * H) := by rw [Int.mul_comm H (C * E)]
        _ = B * C * E * H := by simp only [Int.mul_assoc]
    rw [e1, e2, e3, m1, m2, m3, m4, m5, m6]; omega
  have hadd2 : ∀ x1 y1 x2 y2 : Nat,
      (((x1 * y1 % 5 + x2 * y2 % 5) % 5 : Nat) : Int) = ((x1 : Int) * y1 + (x2 : Int) * y2) % 5 := by
    intro x1 y1 x2 y2
    rw [nat_f5_add_cast, nat_f5_mul_cast, nat_f5_mul_cast, ← Int.add_emod]
  have hsub2 : ∀ x1 y1 x2 y2 : Nat,
      (((x1 * y1 % 5 + 5 - x2 * y2 % 5) % 5 : Nat) : Int) = ((x1 : Int) * y1 - (x2 : Int) * y2) % 5 := by
    intro x1 y1 x2 y2
    rw [nat_f5_sub_cast _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
        nat_f5_mul_cast, nat_f5_mul_cast, ← Int.sub_emod]
  let U : Nat := (a * e % 5 + b * g % 5) % 5
  let V : Nat := (c * f % 5 + d * h % 5) % 5
  let W : Nat := (a * f % 5 + b * h % 5) % 5
  let Z : Nat := (c * e % 5 + d * g % 5) % 5
  have hl : (((U * V % 5 + 5 - W * Z % 5) % 5 : Nat) : Int) =
      (((a : Int) * e + b * g) * (c * f + d * h) - ((a : Int) * f + b * h) * (c * e + d * g)) % 5 := by
    rw [hsub2 U V W Z]
    have hU : (U : Int) = ((a : Int) * e + b * g) % 5 := hadd2 a e b g
    have hV : (V : Int) = ((c : Int) * f + d * h) % 5 := hadd2 c f d h
    have hW : (W : Int) = ((a : Int) * f + b * h) % 5 := hadd2 a f b h
    have hZ : (Z : Int) = ((c : Int) * e + d * g) % 5 := hadd2 c e d g
    rw [Int.sub_emod, Int.mul_emod (U : Int) (V : Int), Int.mul_emod (W : Int) (Z : Int),
        hU, hV, hW, hZ, Int.emod_emod, Int.emod_emod, Int.emod_emod, Int.emod_emod,
        ← Int.mul_emod, ← Int.mul_emod, ← Int.sub_emod]
  have hr : ((((a * d % 5 + 5 - b * c % 5) % 5 * ((e * h % 5 + 5 - f * g % 5) % 5)) % 5 : Nat) : Int) =
      (((a : Int) * d - b * c) * ((e : Int) * h - f * g)) % 5 := by
    rw [nat_f5_mul_cast, hsub2 a d b c, hsub2 e h f g, ← Int.mul_emod]
  have heq : (((U * V % 5 + 5 - W * Z % 5) % 5 : Nat) : Int) =
      ((((a * d % 5 + 5 - b * c % 5) % 5 * ((e * h % 5 + 5 - f * g % 5) % 5)) % 5 : Nat) : Int) := by
    rw [hl, hr, hint]
  exact Int.ofNat.inj heq

private theorem f5Add_neg_eq_sub (u v : Fin 5) : f5Add u (f5Neg v) = f5Sub u v := by
  have hall : allFin 5 (fun u => allFin 5 (fun v => f5Add u (f5Neg v) == f5Sub u v)) = true := rfl
  exact beq_iff_eq.mp (allFin_spec (allFin_spec hall u) v)

private theorem f5Add_comm (u v : Fin 5) : f5Add u v = f5Add v u := by
  apply Fin.ext; simp only [f5Add, Nat.add_comm]

private def f5_0 : Fin 5 := ⟨0, by omega⟩
private def f5_1 : Fin 5 := ⟨1, by omega⟩

private theorem f5Sub_self (u : Fin 5) : f5Sub u u = f5_0 := by
  have hall : allFin 5 (fun u => f5Sub u u == f5_0) = true := rfl
  exact beq_iff_eq.mp (allFin_spec hall u)

theorem mul_adj_of_det_one (X : Mat2F5) (hdet : det X = ⟨1, by omega⟩) : mul X (adj X) = one := by
  cases X with | mk a b c d =>
  simp only [mul, adj, one, f5Neg_mul_right, f5Add_neg_eq_sub, Mat2F5.mk.injEq]
  simp only [det] at hdet
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [f5Add_comm, f5Add_neg_eq_sub, f5Mul_comm b a, f5Sub_self]; rfl
  · rw [f5Mul_comm c d, f5Sub_self]; rfl
  · rw [f5Add_comm, f5Add_neg_eq_sub, f5Mul_comm d a, f5Mul_comm c b]; exact hdet

theorem adj_mul_of_det_one (X : Mat2F5) (hdet : det X = ⟨1, by omega⟩) : mul (adj X) X = one := by
  cases X with | mk a b c d =>
  simp only [mul, adj, one, f5Neg_mul_left, f5Add_neg_eq_sub, Mat2F5.mk.injEq]
  simp only [det] at hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f5Mul_comm d a]; exact hdet
  · rw [f5Mul_comm d b, f5Sub_self]; rfl
  · rw [f5Add_comm, f5Add_neg_eq_sub, f5Mul_comm a c, f5Sub_self]; rfl
  · rw [f5Add_comm, f5Add_neg_eq_sub, f5Mul_comm c b]; exact hdet

private theorem f5_nz_neg_canon (x : Fin 5) :
    x.val ≠ 0 → (((f5Neg x).val == 1 || (f5Neg x).val == 2) = !(x.val == 1 || x.val == 2)) := by
  have hall : allFin 5 (fun x => (x.val == 0) || (((f5Neg x).val == 1 || (f5Neg x).val == 2) == !(x.val == 1 || x.val == 2))) = true := rfl
  intro hnz
  have h := allFin_spec hall x
  have hz : (x.val == 0) = false := beq_false_of_ne hnz
  rw [hz, Bool.false_or] at h
  exact beq_iff_eq.mp h

theorem isCanon_neg_of_det_one (X : Mat2F5) (hdet : det X = ⟨1, by omega⟩) :
    isCanon (neg X) = !(isCanon X) := by
  rcases X with ⟨a, b, c, d⟩
  unfold isCanon neg
  dsimp only
  have hnz_neg : ∀ x : Fin 5, ((f5Neg x).val ≠ 0 ↔ x.val ≠ 0) := by
    intro x; revert x; decide
  cases (inferInstance : Decidable (a.val ≠ 0)) with
  | isTrue ha =>
    have ha' := (hnz_neg a).2 ha
    rw [if_pos ha', if_pos ha]; exact f5_nz_neg_canon a ha
  | isFalse ha =>
    have ha' : ¬((f5Neg a).val ≠ 0) := fun h => ha ((hnz_neg a).1 h)
    rw [if_neg ha', if_neg ha]
    cases (inferInstance : Decidable (b.val ≠ 0)) with
    | isTrue hb =>
      have hb' := (hnz_neg b).2 hb
      rw [if_pos hb', if_pos hb]; exact f5_nz_neg_canon b hb
    | isFalse hb =>
      have hb' : ¬((f5Neg b).val ≠ 0) := fun h => hb ((hnz_neg b).1 h)
      rw [if_neg hb', if_neg hb]
      cases (inferInstance : Decidable (c.val ≠ 0)) with
      | isTrue hc =>
        have hc' := (hnz_neg c).2 hc
        rw [if_pos hc', if_pos hc]; exact f5_nz_neg_canon c hc
      | isFalse hc =>
        have hc' : ¬((f5Neg c).val ≠ 0) := fun h => hc ((hnz_neg c).1 h)
        rw [if_neg hc', if_neg hc]
        have hd : d.val ≠ 0 := by
          have ha0 : a.val = 0 := by
            cases h0 : a.val with | zero => rfl | succ _ => exact absurd (by rw [h0]; exact Nat.succ_ne_zero _) ha
          have hb0 : b.val = 0 := by
            cases h0 : b.val with | zero => rfl | succ _ => exact absurd (by rw [h0]; exact Nat.succ_ne_zero _) hb
          intro hd0
          simp [det, f5Sub, f5Mul, ha0, hb0, hd0] at hdet
        exact f5_nz_neg_canon d hd

private theorem trace_zero_iff_aux (a b c d : Fin 5) :
    det ⟨a, b, c, d⟩ = f5_1 →
    (tr ⟨a, b, c, d⟩ = f5_0 ↔ mul ⟨a, b, c, d⟩ ⟨a, b, c, d⟩ = neg one) := by
  intro hdet
  have hCH : mul ⟨a, b, c, d⟩ ⟨a, b, c, d⟩ =
      ⟨f5Sub (f5Mul (tr ⟨a, b, c, d⟩) a) f5_1,
       f5Mul (tr ⟨a, b, c, d⟩) b,
       f5Mul (tr ⟨a, b, c, d⟩) c,
       f5Sub (f5Mul (tr ⟨a, b, c, d⟩) d) f5_1⟩ := by
    have h1 : ∀ u v : Fin 5, f5Add (f5Mul u u) (f5Sub (f5Mul u v) f5_1) = f5Sub (f5Mul (f5Add u v) u) f5_1 := by
      have hall : allFin 5 (fun u => allFin 5 (fun v =>
          f5Add (f5Mul u u) (f5Sub (f5Mul u v) f5_1) == f5Sub (f5Mul (f5Add u v) u) f5_1)) = true := rfl
      intro u v; exact beq_iff_eq.mp (allFin_spec (allFin_spec hall u) v)
    have h2 : ∀ u v w : Fin 5, f5Add (f5Mul u w) (f5Mul w v) = f5Mul (f5Add u v) w := by
      have hall : allFin 5 (fun u => allFin 5 (fun v => allFin 5 (fun w =>
          f5Add (f5Mul u w) (f5Mul w v) == f5Mul (f5Add u v) w))) = true := rfl
      intro u v w; exact beq_iff_eq.mp (allFin_spec (allFin_spec (allFin_spec hall u) v) w)
    have h3 : ∀ u v w : Fin 5, f5Add (f5Mul w u) (f5Mul v w) = f5Mul (f5Add u v) w := by
      intro u v w; rw [f5Mul_comm w u, f5Mul_comm v w]; exact h2 u v w
    have hbc : f5Mul b c = f5Sub (f5Mul a d) f5_1 := by
      simp only [det] at hdet
      have hs : ∀ x y : Fin 5, f5Sub x y = f5_1 → y = f5Sub x f5_1 := by
        have hall : allFin 5 (fun x => allFin 5 (fun y =>
            !(f5Sub x y == f5_1) || (y == f5Sub x f5_1))) = true := rfl
        intro x y hxy
        have h := allFin_spec (allFin_spec hall x) y
        simp only [hxy, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
        exact h
      exact hs _ _ hdet
    simp only [mul, tr, Mat2F5.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbc]; exact h1 a d
    · exact h2 a d b
    · exact h3 a d c
    · rw [f5Mul_comm c b, hbc, f5Add_comm, f5Mul_comm a d, f5Add_comm a d]; exact h1 d a
  rw [hCH]
  have h0mul : ∀ x : Fin 5, f5Mul f5_0 x = f5_0 := by
    intro x; apply Fin.ext; simp [f5Mul, f5_0]
  constructor
  · intro ht; rw [ht, h0mul, h0mul, h0mul, h0mul]
    simp [neg, one, f5_0, f5_1, f5Sub, f5Neg]
  · intro hm
    simp only [neg, one, Mat2F5.mk.injEq] at hm
    rcases hm with ⟨h1, h2, h3, h4⟩
    have hmul0 : ∀ t x : Fin 5, t ≠ f5_0 → f5Mul t x = f5_0 → x = f5_0 := by
      have hall : allFin 5 (fun t => allFin 5 (fun x =>
          (t == f5_0) || !(f5Mul t x == f5_0) || (x == f5_0))) = true := rfl
      intro t x ht htx
      have h := allFin_spec (allFin_spec hall t) x
      have htf : (t == f5_0) = false := beq_false_of_ne ht
      rw [htf, htx] at h
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
      exact h
    have hsub1 : ∀ x : Fin 5, f5Sub x f5_1 = f5Neg f5_1 → x = f5_0 := by
      have hall : allFin 5 (fun x => !(f5Sub x f5_1 == f5Neg f5_1) || (x == f5_0)) = true := rfl
      intro x hx
      have h := allFin_spec hall x
      simp only [hx, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
      exact h
    by_cases ht : tr ⟨a, b, c, d⟩ = f5_0
    · exact ht
    · have ha0 := hmul0 _ a ht (hsub1 _ h1)
      have hb0 := hmul0 _ b ht h2
      rw [ha0, hb0] at hdet
      have hbad : det ⟨f5_0, f5_0, c, d⟩ = f5_0 := by
        apply Fin.ext; simp [det, f5Mul, f5Sub, f5_0]
      rw [hbad] at hdet
      exact absurd (congrArg Fin.val hdet) (by decide)

private theorem f5_fermat_aux (x : Fin 5) :
    x ≠ ⟨0, by omega⟩ ↔ f5Pow4 x = ⟨1, by omega⟩ := by
  revert x; decide

/-- **Exact `𝔽₅` Trace Characterization of Involutions in `SL(2, 5)`**:
    For every `M ∈ SL(2, 5)`, `tr(M) = 0 ↔ M² = -I`, and `tr(M) ≠ 0 ↔ (tr(M))⁴ = 1`. -/
theorem trace_zero_iff_sq_neg_one (M : Mat2F5) (hdet : det M = ⟨1, by omega⟩) :
    (tr M = ⟨0, by omega⟩ ↔ mul M M = neg one) ∧
    (tr M ≠ ⟨0, by omega⟩ ↔ f5Pow4 (tr M) = ⟨1, by omega⟩) := by
  rcases M with ⟨a, b, c, d⟩
  exact ⟨trace_zero_iff_aux a b c d hdet, f5_fermat_aux (tr ⟨a, b, c, d⟩)⟩

end Mat2F5

/-! ## Part 2: `SL(2, 5)` (Order 120), `A5 = PSL(2, 5)` (Order 60), and `SpinorExtension A5` -/

/-- The special linear group `SL(2, 5)` of order 120. -/
abbrev SL25 := { M : Mat2F5 // M.det = ⟨1, by omega⟩ }

namespace SL25

def one : SL25 := ⟨Mat2F5.one, Mat2F5.det_one⟩
def neg (X : SL25) : SL25 := ⟨X.val.neg, by rw [Mat2F5.det_neg, X.property]⟩
def mul (X Y : SL25) : SL25 :=
  ⟨X.val.mul Y.val, by rw [Mat2F5.det_mul, X.property, Y.property]; rfl⟩
def inv (X : SL25) : SL25 := ⟨X.val.adj, by rw [Mat2F5.det_adj, X.property]⟩

theorem mul_assoc (X Y Z : SL25) : mul (mul X Y) Z = mul X (mul Y Z) :=
  Subtype.ext (Mat2F5.mul_assoc X.val Y.val Z.val)
theorem one_mul (X : SL25) : mul one X = X := Subtype.ext (Mat2F5.one_mul X.val)
theorem mul_one (X : SL25) : mul X one = X := Subtype.ext (Mat2F5.mul_one X.val)
theorem inv_mul (X : SL25) : mul (inv X) X = one :=
  Subtype.ext (Mat2F5.adj_mul_of_det_one X.val X.property)
theorem mul_inv (X : SL25) : mul X (inv X) = one :=
  Subtype.ext (Mat2F5.mul_adj_of_det_one X.val X.property)
theorem neg_neg (X : SL25) : neg (neg X) = X := Subtype.ext (Mat2F5.neg_neg X.val)
theorem neg_mul (X Y : SL25) : mul (neg X) Y = neg (mul X Y) :=
  Subtype.ext (Mat2F5.neg_mul X.val Y.val)
theorem mul_neg (X Y : SL25) : mul X (neg Y) = neg (mul X Y) :=
  Subtype.ext (Mat2F5.mul_neg X.val Y.val)
theorem neg_inv (X : SL25) : inv (neg X) = neg (inv X) :=
  Subtype.ext (Mat2F5.neg_adj X.val)
theorem isCanon_neg (X : SL25) : X.val.neg.isCanon = !X.val.isCanon :=
  Mat2F5.isCanon_neg_of_det_one X.val X.property

theorem inv_mul_eq (X Y : SL25) : inv (mul X Y) = mul (inv Y) (inv X) := by
  have h : mul (mul X Y) (mul (inv Y) (inv X)) = one := by
    rw [mul_assoc, ← mul_assoc Y, mul_inv, one_mul, mul_inv]
  calc inv (mul X Y)
      = mul (inv (mul X Y)) one := (mul_one _).symm
    _ = mul (inv (mul X Y)) (mul (mul X Y) (mul (inv Y) (inv X))) := by rw [← h]
    _ = mul (mul (inv (mul X Y)) (mul X Y)) (mul (inv Y) (inv X)) := (mul_assoc _ _ _).symm
    _ = mul (inv Y) (inv X) := by rw [inv_mul, one_mul]

/-- Signed action `(-1)^b * X` in `SL(2, 5)`. -/
def smulSign (b : Bool) (X : SL25) : SL25 :=
  if b then neg X else X

theorem smulSign_false (X : SL25) : smulSign false X = X := rfl
theorem smulSign_true (X : SL25) : smulSign true X = neg X := rfl

theorem smulSign_smulSign (a b : Bool) (X : SL25) :
    smulSign a (smulSign b X) = smulSign (xor a b) X := by
  cases a <;> cases b <;> simp [smulSign, neg_neg]

theorem smulSign_mul_left (b : Bool) (X Y : SL25) :
    mul (smulSign b X) Y = smulSign b (mul X Y) := by
  cases b <;> simp [smulSign, neg_mul]

theorem smulSign_mul_right (b : Bool) (X Y : SL25) :
    mul X (smulSign b Y) = smulSign b (mul X Y) := by
  cases b <;> simp [smulSign, mul_neg]

theorem smulSign_inv (b : Bool) (X : SL25) :
    inv (smulSign b X) = smulSign b (inv X) := by
  cases b <;> simp [smulSign, neg_inv]

/-- Conjugation by `±G` is independent of the sign of `G`! -/
theorem conj_smulSign_left (b : Bool) (G X : SL25) :
    mul (mul (inv (smulSign b G)) X) (smulSign b G) = mul (mul (inv G) X) G := by
  cases b
  · rfl
  · change mul (mul (inv (neg G)) X) (neg G) = mul (mul (inv G) X) G
    rw [neg_inv, neg_mul (inv G) X, neg_mul, mul_neg, neg_neg]

theorem conj_smulSign_right (b : Bool) (G X : SL25) :
    mul (mul (inv G) (smulSign b X)) G = smulSign b (mul (mul (inv G) X) G) := by
  cases b <;> simp [smulSign, mul_neg, neg_mul]

theorem isCanon_smulSign (b : Bool) (X : SL25) :
    (smulSign b X).val.isCanon = xor b X.val.isCanon := by
  cases b
  · simp [smulSign]
  · simp [smulSign, neg, isCanon_neg]

end SL25

/-- The simple alternating group `A₅ ≅ PSL(2, 5)` of order 60, realized via the canonical
    section `s : A₅ → SL(2, 5)` picking the unique matrix with `isCanon = true`. -/
abbrev A5 := { X : SL25 // X.val.isCanon = true }

namespace A5

def canon (X : SL25) : A5 :=
  if h : X.val.isCanon = true then ⟨X, h⟩
  else ⟨SL25.neg X, by
    have hf : X.val.isCanon = false := by cases h' : X.val.isCanon <;> simp_all
    change X.val.neg.isCanon = true
    rw [SL25.isCanon_neg, hf]; rfl⟩

/-- Sign defect `signOf X = !(X.val.isCanon)`: `X = smulSign (signOf X) (canon X).val`. -/
def signOf (X : SL25) : Bool := !(X.val.isCanon)

theorem eq_smulSign_canon (X : SL25) : X = SL25.smulSign (signOf X) (canon X).val := by
  unfold signOf canon
  by_cases h : X.val.isCanon = true
  · rw [dif_pos h, h]; rfl
  · have hf : X.val.isCanon = false := by cases hc : X.val.isCanon <;> simp_all
    rw [dif_neg h, hf]; exact (SL25.neg_neg X).symm

theorem canon_smulSign (b : Bool) (X : SL25) : canon (SL25.smulSign b X) = canon X := by
  cases b
  · rfl
  · unfold canon
    by_cases h : X.val.isCanon = true
    · have hn : (SL25.smulSign true X).val.isCanon = false := by
        change X.val.neg.isCanon = false; rw [SL25.isCanon_neg, h]; rfl
      have hnt : ¬ ((SL25.smulSign true X).val.isCanon = true) := by rw [hn]; decide
      rw [dif_neg hnt, dif_pos h]
      apply Subtype.ext; exact SL25.neg_neg X
    · have hf : X.val.isCanon = false := by cases hc : X.val.isCanon <;> simp_all
      have hn : (SL25.smulSign true X).val.isCanon = true := by
        change X.val.neg.isCanon = true; rw [SL25.isCanon_neg, hf]; rfl
      rw [dif_pos hn, dif_neg h]
      apply Subtype.ext; rfl

theorem canon_val_eq (x : A5) : canon x.val = x := by
  unfold canon; simp [x.property]

def one : A5 := ⟨SL25.one, rfl⟩
def mul (x y : A5) : A5 := canon (SL25.mul x.val y.val)
def inv (x : A5) : A5 := canon (SL25.inv x.val)

/-- Exact 4D Schur-cover conjugation anomaly `ω_{SL(2,5)}(g, x) ∈ Bool`:
    `s(g)⁻¹ s(x) s(g) = (-1)^{om g x} s(g⁻¹ x g)`. -/
def om (g x : A5) : Bool := signOf (SL25.mul (SL25.mul (SL25.inv g.val) x.val) g.val)

theorem mul_assoc (x y z : A5) : mul (mul x y) z = mul x (mul y z) := by
  unfold mul
  have h1 := eq_smulSign_canon (SL25.mul x.val y.val)
  have h2 := eq_smulSign_canon (SL25.mul y.val z.val)
  calc canon (SL25.mul (canon (SL25.mul x.val y.val)).val z.val)
      = canon (SL25.smulSign (signOf (SL25.mul x.val y.val))
          (SL25.mul (canon (SL25.mul x.val y.val)).val z.val)) := (canon_smulSign _ _).symm
    _ = canon (SL25.mul (SL25.mul x.val y.val) z.val) := by
          rw [← SL25.smulSign_mul_left, ← h1]
    _ = canon (SL25.mul x.val (SL25.mul y.val z.val)) := by rw [SL25.mul_assoc]
    _ = canon (SL25.smulSign (signOf (SL25.mul y.val z.val))
          (SL25.mul x.val (canon (SL25.mul y.val z.val)).val)) := by
          rw [← SL25.smulSign_mul_right, ← h2]
    _ = canon (SL25.mul x.val (canon (SL25.mul y.val z.val)).val) := canon_smulSign _ _

theorem one_mul (x : A5) : mul one x = x := by
  unfold mul one; rw [SL25.one_mul]; exact canon_val_eq x

theorem mul_one (x : A5) : mul x one = x := by
  unfold mul one; rw [SL25.mul_one]; exact canon_val_eq x

theorem inv_mul (x : A5) : mul (inv x) x = one := by
  unfold mul inv
  have h := eq_smulSign_canon (SL25.inv x.val)
  calc canon (SL25.mul (canon (SL25.inv x.val)).val x.val)
      = canon (SL25.smulSign (signOf (SL25.inv x.val)) (SL25.mul (canon (SL25.inv x.val)).val x.val)) :=
          (canon_smulSign _ _).symm
    _ = canon (SL25.mul (SL25.inv x.val) x.val) := by rw [← SL25.smulSign_mul_left, ← h]
    _ = canon SL25.one := by rw [SL25.inv_mul]
    _ = one := rfl

theorem mul_inv (x : A5) : mul x (inv x) = one := by
  unfold mul inv
  have h := eq_smulSign_canon (SL25.inv x.val)
  calc canon (SL25.mul x.val (canon (SL25.inv x.val)).val)
      = canon (SL25.smulSign (signOf (SL25.inv x.val)) (SL25.mul x.val (canon (SL25.inv x.val)).val)) :=
          (canon_smulSign _ _).symm
    _ = canon (SL25.mul x.val (SL25.inv x.val)) := by rw [← SL25.smulSign_mul_right, ← h]
    _ = canon SL25.one := by rw [SL25.mul_inv]
    _ = one := rfl

/-- Exact algebraic proof of `om_one_left` (zero enumeration!). -/
theorem om_one_left (x : A5) : om one x = false := by
  unfold om one signOf
  have hinv : SL25.inv SL25.one = SL25.one := by
    apply Subtype.ext; rfl
  rw [hinv, SL25.one_mul, SL25.mul_one, x.property]
  rfl

/-- Exact algebraic proof of `om_mul_left` for `SL(2, 5) → A₅` (zero 60³ enumeration!). -/
theorem om_mul_left (g1 g2 x : A5) :
    om (mul g1 g2) x = xor (om g1 x) (om g2 (mul (mul (inv g1) x) g1)) := by
  -- Step 1: Identify `mul (mul (inv g1) x) g1 = canon (g1⁻¹ x g1)`
  have hconj_eq : mul (mul (inv g1) x) g1 = canon (SL25.mul (SL25.mul (SL25.inv g1.val) x.val) g1.val) := by
    unfold mul inv
    have hi := eq_smulSign_canon (SL25.inv g1.val)
    have h1 : canon (SL25.mul (canon (SL25.inv g1.val)).val x.val) = canon (SL25.mul (SL25.inv g1.val) x.val) := by
      calc canon (SL25.mul (canon (SL25.inv g1.val)).val x.val)
          = canon (SL25.smulSign (signOf (SL25.inv g1.val)) (SL25.mul (canon (SL25.inv g1.val)).val x.val)) :=
              (canon_smulSign _ _).symm
        _ = canon (SL25.mul (SL25.inv g1.val) x.val) := by rw [← SL25.smulSign_mul_left, ← hi]
    rw [h1]
    have h2 := eq_smulSign_canon (SL25.mul (SL25.inv g1.val) x.val)
    calc canon (SL25.mul (canon (SL25.mul (SL25.inv g1.val) x.val)).val g1.val)
        = canon (SL25.smulSign (signOf (SL25.mul (SL25.inv g1.val) x.val))
            (SL25.mul (canon (SL25.mul (SL25.inv g1.val) x.val)).val g1.val)) :=
            (canon_smulSign _ _).symm
      _ = canon (SL25.mul (SL25.mul (SL25.inv g1.val) x.val) g1.val) := by
            rw [← SL25.smulSign_mul_left, ← h2]
  rw [hconj_eq]
  -- Step 2: Evaluate `s(g1*g2)⁻¹ s(x) s(g1*g2)` in SL(2,5) directly!
  let c1 := SL25.mul (SL25.mul (SL25.inv g1.val) x.val) g1.val
  let c12 := SL25.mul (SL25.mul (SL25.inv (mul g1 g2).val) x.val) (mul g1 g2).val
  let c2 := SL25.mul (SL25.mul (SL25.inv g2.val) (canon c1).val) g2.val
  have hmul_sign := eq_smulSign_canon (SL25.mul g1.val g2.val)
  have hc12_eq : c12 = SL25.smulSign (om g1 x) c2 := by
    have h1 : c12 = SL25.mul (SL25.mul (SL25.inv (SL25.mul g1.val g2.val)) x.val) (SL25.mul g1.val g2.val) := by
      dsimp only [c12, mul]
      calc SL25.mul (SL25.mul (SL25.inv (canon (SL25.mul g1.val g2.val)).val) x.val) (canon (SL25.mul g1.val g2.val)).val
          = SL25.mul (SL25.mul (SL25.inv (SL25.smulSign (signOf (SL25.mul g1.val g2.val)) (canon (SL25.mul g1.val g2.val)).val)) x.val)
              (SL25.smulSign (signOf (SL25.mul g1.val g2.val)) (canon (SL25.mul g1.val g2.val)).val) :=
              (SL25.conj_smulSign_left _ _ _).symm
        _ = SL25.mul (SL25.mul (SL25.inv (SL25.mul g1.val g2.val)) x.val) (SL25.mul g1.val g2.val) := by
              rw [← hmul_sign]
    have h2 : SL25.mul (SL25.mul (SL25.inv (SL25.mul g1.val g2.val)) x.val) (SL25.mul g1.val g2.val) =
        SL25.mul (SL25.mul (SL25.inv g2.val) c1) g2.val := by
      dsimp only [c1]
      rw [SL25.inv_mul_eq, SL25.mul_assoc, SL25.mul_assoc, SL25.mul_assoc, SL25.mul_assoc, SL25.mul_assoc]
    rw [h1, h2]
    have hc1 := eq_smulSign_canon c1
    change SL25.mul (SL25.mul (SL25.inv g2.val) c1) g2.val = SL25.smulSign (signOf c1) c2
    calc SL25.mul (SL25.mul (SL25.inv g2.val) c1) g2.val
        = SL25.mul (SL25.mul (SL25.inv g2.val) (SL25.smulSign (signOf c1) (canon c1).val)) g2.val := by
            rw [← hc1]
      _ = SL25.smulSign (signOf c1) c2 := SL25.conj_smulSign_right (signOf c1) g2.val (canon c1).val
  -- Step 3: Read off `signOf` of both sides!
  change signOf c12 = xor (om g1 x) (signOf c2)
  rw [hc12_eq]
  unfold signOf
  rw [SL25.isCanon_smulSign]
  cases om g1 x <;> cases c2.val.isCanon <;> rfl

/-- **Exact `SpinorExtension A5` Instance** (zero enumeration, 100% algebraic proof!).
    Immediately unlocks ALL universal theorems of `SpinorSuperAlgebra.lean` on `A5`! -/
instance instSpinorExtensionA5 : SpinorExtension A5 where
  one := A5.one
  mul := A5.mul
  inv := A5.inv
  mul_assoc := A5.mul_assoc
  one_mul := A5.one_mul
  mul_one := A5.mul_one
  inv_mul_cancel := A5.inv_mul
  mul_inv_cancel := A5.mul_inv
  om := A5.om
  om_one_left := A5.om_one_left
  om_mul_left := A5.om_mul_left

/-- **Immediate Corollary**: `(spinorT A5, spinorOmega A5)` satisfies the exact 4D Zamolodchikov
    Tetrahedron Equation and 4D Tetrahedron 3-Cocycle Equation! -/
theorem a5_isTetrahedronCocycle :
    IsTetrahedronCocycle (spinorT (G := A5)) (spinorOmega (G := A5)) :=
  spinor_isTetrahedronCocycle (G := A5)

/-- **Immediate Corollary**: EVERY open 4D movie over `(A5, ω_{SL(2,5)})` satisfies the
    exact 3+1D Boundary Anomaly Law! -/
theorem a5_openMovie_boundary_anomaly {L : Nat} (M : Movie L) (g : A5) (st : Fin L → A5) :
    xor (evalMovie (spinorT (G := A5)) spinorTinv spinorOmega M (conjVec g st)).2
        (evalMovie (spinorT (G := A5)) spinorTinv spinorOmega M st).2 =
    xor (totalOm g (evalMovie (spinorT (G := A5)) spinorTinv spinorOmega M st).1)
        (totalOm g st) :=
  openMovie_boundary_anomaly M g st

end A5

/-! ## Part 3: Concrete Finite Enumeration of `A5` (60), `C15` (15), `C20` (20), `C12a` (12) -/

/-- Helper: construct a specific element of `A5` from `Fin 5` entries with kernel check. -/
def mkA5 (a b c d : Nat) (ha : a < 5 := by omega) (hb : b < 5 := by omega)
    (hc : c < 5 := by omega) (hd : d < 5 := by omega)
    (hdet : (Mat2F5.mk ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).det = ⟨1, by omega⟩ := by rfl)
    (hcan : (Mat2F5.mk ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).isCanon = true := by rfl) : A5 :=
  ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩, hdet⟩, hcan⟩

/-- All 15 involutions `C₁₅ = {x ∈ A₅ : tr(x) = 0}`. -/
def listC15 : List A5 :=
  [mkA5 0 1 4 0, mkA5 0 2 2 0, mkA5 1 1 3 4, mkA5 1 2 4 4, mkA5 1 3 1 4,
   mkA5 1 4 2 4, mkA5 2 0 0 3, mkA5 2 0 1 3, mkA5 2 0 2 3, mkA5 2 0 3 3,
   mkA5 2 0 4 3, mkA5 2 1 0 3, mkA5 2 2 0 3, mkA5 2 3 0 3, mkA5 2 4 0 3]

/-- All 20 elements of order 3 (`C₂₀ = {x ∈ A₅ : tr(x) ∈ {1, 4}}`). -/
def listC20 : List A5 :=
  [mkA5 0 1 4 1, mkA5 0 1 4 4, mkA5 0 2 2 1, mkA5 0 2 2 4, mkA5 1 1 2 3,
   mkA5 1 1 4 0, mkA5 1 2 1 3, mkA5 1 2 2 0, mkA5 1 3 3 0, mkA5 1 3 4 3,
   mkA5 1 4 1 0, mkA5 1 4 3 3, mkA5 2 1 2 4, mkA5 2 1 3 2, mkA5 2 2 1 4,
   mkA5 2 2 4 2, mkA5 2 3 1 2, mkA5 2 3 4 4, mkA5 2 4 2 2, mkA5 2 4 3 4]

/-- Generator of conjugacy class `C₁₂ₐ` (order 5 in `A5`): `[[1, 1], [0, 1]]`. -/
def genC12a : A5 := mkA5 1 1 0 1

/-- All 12 elements of conjugacy class `C₁₂ₐ` (conjugates of `genC12a`). -/
def listC12a : List A5 :=
  [mkA5 0 1 4 2, mkA5 0 1 4 3, mkA5 1 0 1 1, mkA5 1 0 4 1, mkA5 1 1 0 1,
   mkA5 1 1 1 2, mkA5 1 4 0 1, mkA5 1 4 4 2, mkA5 2 1 1 1, mkA5 2 1 4 0,
   mkA5 2 4 1 0, mkA5 2 4 4 1]

/-- All 12 elements of the Galois-conjugate order-5 conjugacy class `C₁₂_b`. -/
def listC12b : List A5 :=
  [mkA5 0 2 2 2, mkA5 0 2 2 3, mkA5 1 0 2 1, mkA5 1 0 3 1, mkA5 1 2 0 1,
   mkA5 1 2 3 2, mkA5 1 3 0 1, mkA5 1 3 2 2, mkA5 2 2 2 0, mkA5 2 2 3 1,
   mkA5 2 3 2 1, mkA5 2 3 3 0]

/-- All 60 elements of `A5 = PSL(2, 5)`, partitioned into its 5 conjugacy classes
    `{1} ⊔ C₁₅ ⊔ C₂₀ ⊔ C₁₂ₐ ⊔ C₁₂_b`. -/
def allA5 : List A5 :=
  A5.one :: (listC15 ++ listC20 ++ listC12a ++ listC12b)

/-- Exact completeness & pairwise distinctness of our 60-element `A5` partition
    and its 5 conjugacy classes, verified directly by the Lean 4 kernel! -/
theorem card_allA5 : allA5.length = 60 := rfl
theorem card_listC15 : listC15.length = 15 := rfl
theorem card_listC20 : listC20.length = 20 := rfl
theorem card_listC12a : listC12a.length = 12 := rfl
theorem card_listC12b : listC12b.length = 12 := rfl

/-- Fast raw `Mat2F5` conjugation (zero subtype/proof-term overhead during kernel evaluation!). -/
def rawConj (g x : Mat2F5) : Mat2F5 :=
  Mat2F5.mul (Mat2F5.mul g.adj x) g

def rawCanon (M : Mat2F5) : Mat2F5 :=
  if M.isCanon then M else M.neg

theorem conj_val_eq_raw (g x : A5) :
    (conj g x).val.val = rawCanon (rawConj g.val.val x.val.val) := by
  have h1 : conj g x = A5.canon (SL25.mul (SL25.mul (SL25.inv g.val) x.val) g.val) := by
    change A5.mul (A5.mul (A5.inv g) x) g = _
    unfold A5.mul A5.inv
    have hi := A5.eq_smulSign_canon (SL25.inv g.val)
    have ha : A5.canon (SL25.mul (A5.canon (SL25.inv g.val)).val x.val) = A5.canon (SL25.mul (SL25.inv g.val) x.val) := by
      calc A5.canon (SL25.mul (A5.canon (SL25.inv g.val)).val x.val)
          = A5.canon (SL25.smulSign (A5.signOf (SL25.inv g.val)) (SL25.mul (A5.canon (SL25.inv g.val)).val x.val)) :=
              (A5.canon_smulSign _ _).symm
        _ = A5.canon (SL25.mul (SL25.inv g.val) x.val) := by rw [← SL25.smulSign_mul_left, ← hi]
    rw [ha]
    have h2 := A5.eq_smulSign_canon (SL25.mul (SL25.inv g.val) x.val)
    calc A5.canon (SL25.mul (A5.canon (SL25.mul (SL25.inv g.val) x.val)).val g.val)
        = A5.canon (SL25.smulSign (A5.signOf (SL25.mul (SL25.inv g.val) x.val))
            (SL25.mul (A5.canon (SL25.mul (SL25.inv g.val) x.val)).val g.val)) :=
            (A5.canon_smulSign _ _).symm
      _ = A5.canon (SL25.mul (SL25.mul (SL25.inv g.val) x.val) g.val) := by
            rw [← SL25.smulSign_mul_left, ← h2]
  rw [h1]
  unfold A5.canon rawCanon rawConj
  by_cases h : (SL25.mul (SL25.mul (SL25.inv g.val) x.val) g.val).val.isCanon = true
  · rw [dif_pos h]
    have h' : (Mat2F5.mul (Mat2F5.mul g.val.val.adj x.val.val) g.val.val).isCanon = true := h
    rw [if_pos h']; rfl
  · have hf : (Mat2F5.mul (Mat2F5.mul g.val.val.adj x.val.val) g.val.val).isCanon = false := by
      cases hc : (SL25.mul (SL25.mul (SL25.inv g.val) x.val) g.val).val.isCanon <;> simp_all [SL25.mul, SL25.inv]
    rw [dif_neg h]
    have hnt : ¬ ((Mat2F5.mul (Mat2F5.mul g.val.val.adj x.val.val) g.val.val).isCanon = true) := by
      rw [hf]; decide
    rw [if_neg hnt]; rfl

theorem om_eq_raw (g x : A5) :
    SpinorExtension.om g x = !(rawConj g.val.val x.val.val).isCanon := rfl

private def allA5Raw : List Mat2F5 := allA5.map (fun x => x.val.val)

private def listNodupBool : List Mat2F5 → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && listNodupBool xs

private theorem listNodupBool_sound : ∀ l : List Mat2F5, listNodupBool l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons ?_ (listNodupBool_sound xs h.2)
    intro y hy heq
    subst heq
    have hany : xs.any (fun z => z == x) = true := List.any_eq_true.mpr ⟨x, hy, beq_self_eq_true x⟩
    rw [hany] at h; cases h.1

private theorem mem_allA5_of_raw {M : Mat2F5} (hdet : M.det = ⟨1, by omega⟩) (hcan : M.isCanon = true)
    (hraw : allA5Raw.any (fun y => y == M) = true) : (⟨⟨M, hdet⟩, hcan⟩ : A5) ∈ allA5 := by
  have h : ∀ (l : List A5), (l.map (fun x => x.val.val)).any (fun y => y == M) = true →
      (⟨⟨M, hdet⟩, hcan⟩ : A5) ∈ l := by
    intro l
    induction l with
    | nil => intro h0; cases h0
    | cons u us ih =>
      simp only [List.map_cons, List.any_cons, Bool.or_eq_true, beq_iff_eq]
      rintro (heq | htl)
      · have hu : (⟨⟨M, hdet⟩, hcan⟩ : A5) = u := Subtype.ext (Subtype.ext heq.symm)
        rw [hu]; exact List.Mem.head _
      · exact List.Mem.tail _ (ih htl)
  exact h allA5 hraw

theorem allA5_nodup : allA5.Nodup := by
  have hraw : allA5Raw.Nodup := listNodupBool_sound allA5Raw rfl
  have hinj : ∀ (l : List A5), (l.map (fun x => x.val.val)).Nodup → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.Pairwise.nil
    | cons x xs ih =>
      intro hnd
      cases hnd with
      | cons hhd htl =>
        refine List.Pairwise.cons ?_ (ih htl)
        intro y hy heq
        subst heq
        exact hhd x.val.val (List.mem_map_of_mem (f := fun u : A5 => u.val.val) hy) rfl
  exact hinj allA5 hraw

theorem allA5_complete (x : A5) : x ∈ allA5 := by
  rcases x with ⟨⟨⟨a, b, c, d⟩, hdet⟩, hcan⟩
  have hall : allFin 5 (fun a => allFin 5 (fun b => allFin 5 (fun c => allFin 5 (fun d =>
      let M : Mat2F5 := ⟨a, b, c, d⟩
      !(M.det == ⟨1, by omega⟩ && M.isCanon) || allA5Raw.any (fun y => y == M))))) = true := rfl
  have h := allFin_spec (allFin_spec (allFin_spec (allFin_spec hall a) b) c) d
  dsimp only at h
  simp only [hdet, hcan, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
  exact mem_allA5_of_raw hdet hcan h

theorem listC12a_all_conj_gen : ∀ x ∈ listC12a, ∃ g ∈ allA5, conj g genC12a = x := by
  have hchk : listC12a.all (fun x => allA5.any (fun g => rawCanon (rawConj g.val.val genC12a.val.val) == x.val.val)) = true := rfl
  intro x hx
  have h1 := List.all_eq_true.mp hchk x hx
  obtain ⟨g, hg, heq⟩ := List.any_eq_true.mp h1
  exact ⟨g, hg, Subtype.ext (Subtype.ext (by rw [conj_val_eq_raw]; exact beq_iff_eq.mp heq))⟩

theorem listC20_all_trace_1_or_4 :
    ∀ x ∈ listC20, x.val.val.tr = ⟨1, by omega⟩ ∨ x.val.val.tr = ⟨4, by omega⟩ := by
  have hchk : listC20.all (fun x => x.val.val.tr == ⟨1, by omega⟩ || x.val.val.tr == ⟨4, by omega⟩) = true := rfl
  intro x hx
  have h1 := List.all_eq_true.mp hchk x hx
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  exact h1

/-- Indexed access `Fin 15 → A5` to the 15 involutions `C₁₅`. -/
def c15Vec (i : Fin 15) : A5 :=
  listC15.get ⟨i.val, i.isLt⟩

theorem c15Vec_trace_zero (i : Fin 15) : (c15Vec i).val.val.tr = ⟨0, by omega⟩ := by
  revert i; decide

/-- Explicit `Q₈` spinor-obstruction witness `j : Fin 15` commuting with `i` with `om j i = true`. -/
def c15ObsWitness (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨7, by omega⟩ | 3 => ⟨9, by omega⟩
  | 4 => ⟨8, by omega⟩ | 5 => ⟨10, by omega⟩ | 6 => ⟨0, by omega⟩ | 7 => ⟨2, by omega⟩
  | 8 => ⟨4, by omega⟩ | 9 => ⟨3, by omega⟩ | 10 => ⟨5, by omega⟩ | 11 => ⟨4, by omega⟩
  | 12 => ⟨2, by omega⟩ | 13 => ⟨5, by omega⟩ | _ => ⟨3, by omega⟩

private theorem c15ObsWitness_spec (i : Fin 15) :
    rawCanon (rawConj (c15Vec (c15ObsWitness i)).val.val (c15Vec i).val.val) = (c15Vec i).val.val ∧
    (rawConj (c15Vec (c15ObsWitness i)).val.val (c15Vec i).val.val).isCanon = false := by
  have hall : allFin 15 (fun i =>
      (rawCanon (rawConj (c15Vec (c15ObsWitness i)).val.val (c15Vec i).val.val) == (c15Vec i).val.val) &&
      !(rawConj (c15Vec (c15ObsWitness i)).val.val (c15Vec i).val.val).isCanon) = true := rfl
  have h := allFin_spec hall i
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact h

/-- **LANDMARK THEOREM 1 (`a5_C15_all_obstructed`, `a5_C15_dag_spinor_vanishes`)**:
    Every single one of the 15 involutions `C₁₅ ⊂ A₅` is spinor-obstructed via `Q₈ ≤ SL(2,5)`.
    Therefore EVERY spinorial state and EVERY odd-parity Non-Linear Proof DAG of ANY size `N`
    (with unrestricted repeated squaring!) vanishes identically on ALL of `C₁₅`. -/
theorem a5_C15_all_obstructed (i : Fin 15) :
    IsObstructedTuple (G := A5) 1 (fun _ => c15Vec i) := by
  have hspec := c15ObsWitness_spec i
  refine ⟨c15Vec (c15ObsWitness i), ?_, ?_⟩
  · funext k
    change conj (c15Vec (c15ObsWitness i)) (c15Vec i) = c15Vec i
    apply Subtype.ext; apply Subtype.ext
    rw [conj_val_eq_raw]; exact hspec.1
  · change xor false (SpinorExtension.om (c15Vec (c15ObsWitness i)) (c15Vec i)) = true
    rw [om_eq_raw, hspec.2]
    rfl

theorem a5_C15_dag_spinor_vanishes {N : Nat} (D : GradedDAG A5 1 N) (r : Fin N)
    (hr : D.parity r = true) (i : Fin 15) :
    dagEval D r (fun _ => c15Vec i) = 0 :=
  dag_spinor_vanishes_on_obstructed D r hr (a5_C15_all_obstructed i)

/-! ## Part 4: Universal `∀ m : Nat` Exact Klein-4 Spinor-Obstruction Classification -/

/-- Explicit Klein-4 subgroup `V₄ \ {1} = {v₀, v₁, v₂} ⊂ C₁₅` (lifting to `Q₈ ≤ SL(2, 5)`). -/
def v4Elts : Fin 3 → A5
  | ⟨0, _⟩ => mkA5 0 1 4 0
  | ⟨1, _⟩ => mkA5 0 2 2 0
  | ⟨2, _⟩ => mkA5 2 0 0 3

theorem v4Elts_comm (i j : Fin 3) : conj (v4Elts i) (v4Elts j) = v4Elts j := by
  revert i j; decide

theorem v4Elts_om_ne (i j : Fin 3) : SpinorExtension.om (v4Elts i) (v4Elts j) = (i != j) := by
  revert i j; decide

/-- Parity of occurrences of `a : Fin 3` in a tuple `t : Fin m → Fin 3`. -/
def parityCount {m : Nat} (t : Fin m → Fin 3) (a : Fin 3) : Bool :=
  xorFin (fun j => t j == a)

private theorem v4_fin3_xor_aux (a b c t : Fin 3) :
    a ≠ b → a ≠ c → b ≠ c → (a != t) = xor (t == b) (t == c) := by
  revert a b c t; decide

/-- Exact relation between `totalOm (v4Elts a)` and `parityCount`:
    `totalOm (v4Elts a) = parityCount b ⊕ parityCount c` for the other two elements `b, c`. -/
theorem v4_totalOm_eq_xor_other {m : Nat} (t : Fin m → Fin 3) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    totalOm (v4Elts a) (fun j => v4Elts (t j)) = xor (parityCount t b) (parityCount t c) := by
  unfold totalOm parityCount
  rw [← xorFin_xor]
  congr 1; funext j
  rw [v4Elts_om_ne]
  exact v4_fin3_xor_aux a b c (t j) hab hac hbc

/-- **LANDMARK THEOREM 2A (Universal `∀ m` Klein-4 Spinor Obstruction & Non-Linear DAG Vanishing)**:
    For ANY `m : Nat` and ANY tuple `t : Fin m → Fin 3` in `V₄ \ {1}`, if its three
    element-count parities `(p₀, p₁, p₂)` are NOT all equal, then `(v4Elts ∘ t)` is
    spinor-obstructed — hence EVERY odd-parity Non-Linear Proof DAG of ANY size `N`
    vanishes identically at `(v4Elts ∘ t)`! -/
theorem a5_V4_tuple_obstructed_of_mixed_parity {m : Nat} (t : Fin m → Fin 3)
    (hmix : ¬ (parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩ ∧
               parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩)) :
    IsObstructedTuple (G := A5) m (fun j => v4Elts (t j)) := by
  have h012 : ∀ a : Fin 3, conjVec (v4Elts a) (fun j => v4Elts (t j)) = (fun j => v4Elts (t j)) := by
    intro a; funext j; exact v4Elts_comm a (t j)
  have h0 := v4_totalOm_eq_xor_other t ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) (by decide)
  have h1 := v4_totalOm_eq_xor_other t ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) (by decide)
  by_cases h12 : parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩
  · have h01 : parityCount t ⟨0, by omega⟩ ≠ parityCount t ⟨1, by omega⟩ := fun h => hmix ⟨h, h12⟩
    refine ⟨v4Elts ⟨1, by omega⟩, h012 ⟨1, by omega⟩, ?_⟩
    rw [h1, ← h12]
    cases hp0 : parityCount t ⟨0, by omega⟩ <;> cases hp1 : parityCount t ⟨1, by omega⟩
    · rw [hp0, hp1] at h01; exact False.elim (h01 rfl)
    · rfl
    · rfl
    · rw [hp0, hp1] at h01; exact False.elim (h01 rfl)
  · refine ⟨v4Elts ⟨0, by omega⟩, h012 ⟨0, by omega⟩, ?_⟩
    rw [h0]
    cases hp1 : parityCount t ⟨1, by omega⟩ <;> cases hp2 : parityCount t ⟨2, by omega⟩
    · rw [hp1, hp2] at h12; exact False.elim (h12 rfl)
    · rfl
    · rfl
    · rw [hp1, hp2] at h12; exact False.elim (h12 rfl)

theorem a5_V4_obstructed_dag_vanishes {m N : Nat} (D : GradedDAG A5 m N) (r : Fin N)
    (hr : D.parity r = true) (t : Fin m → Fin 3)
    (hmix : ¬ (parityCount t ⟨0, by omega⟩ = parityCount t ⟨1, by omega⟩ ∧
               parityCount t ⟨1, by omega⟩ = parityCount t ⟨2, by omega⟩)) :
    dagEval D r (fun j => v4Elts (t j)) = 0 :=
  dag_spinor_vanishes_on_obstructed D r hr (a5_V4_tuple_obstructed_of_mixed_parity t hmix)

/-- Exact recurrence for `(unobstructed, obstructed)` counts among all `3^m` tuples in `{0, 1, 2}^m`:
    - Unobstructed (`p₀ = p₁ = p₂`): at step `m+1`, appending ANY of `{0,1,2}` to an unobstructed
      tuple breaks equal parity (3 transitions to obstructed), while an obstructed tuple has a
      UNIQUE odd-one-out letter that restores equal parity (1 transition to unobstructed, 2 stay obstructed)!
    Thus: `U(0) = 1, O(0) = 0`, `U(m+1) = O(m)`, `O(m+1) = 3 * U(m) + 2 * O(m)`! -/
def v4UnobstructedCount : Nat → Int
  | 0 => 1
  | m + 1 => v4ObstructedCount m
where
  v4ObstructedCount : Nat → Int
  | 0 => 0
  | m + 1 => 3 * v4UnobstructedCount m + 2 * v4ObstructedCount m

/-- Exact closed-form universal theorem for ALL `m : Nat`!
    `4 * O(m) = 3 * (3^m - (-1)^m)` and `U(m) + O(m) = 3^m`.
    Across the 5 disjoint Klein-4 subgroups of `A₅`, this accounts for
    `4 * (5 * O(m)) = 15 * (3^m - (-1)^m)` spinor-obstructed `m`-tuples (and `(3^m - (-1)^m)/4` killed orbits)! -/
theorem a5_V4_obstructed_count_universal (m : Nat) :
    4 * v4UnobstructedCount.v4ObstructedCount m = 3 * (intPow 3 m - intPow (-1) m) ∧
    4 * v4UnobstructedCount m = intPow 3 m + 3 * intPow (-1) m := by
  induction m with
  | zero =>
    simp [v4UnobstructedCount, v4UnobstructedCount.v4ObstructedCount, intPow]
  | succ k ih =>
    rcases ih with ⟨hO, hU⟩
    change 4 * (3 * v4UnobstructedCount k + 2 * v4UnobstructedCount.v4ObstructedCount k) =
           3 * (intPow 3 k * 3 - intPow (-1) k * (-1)) ∧
           4 * v4UnobstructedCount.v4ObstructedCount k =
           intPow 3 k * 3 + 3 * (intPow (-1) k * (-1))
    constructor <;> omega

/-! ## Part 5: 3-Way Mutual 4D Orthogonality with 100% Full Classical Support (No Boolean Interpolant!) -/

/-- Single-loop 4D spinor-weighted conjugation operator `O_tw(C)[i, j]` on `C₁₅ × C₁₅`. -/
def classOpTw (C : List A5) (i j : Fin 15) : Int :=
  C.foldl (fun acc v =>
    if conj v (c15Vec i) == c15Vec j then acc + sgnBool (SpinorExtension.om v (c15Vec i)) else acc) 0

/-- Single-loop untwisted classical conjugation operator `O_cl(C)[i, j]` on `C₁₅ × C₁₅`. -/
def classOpCl (C : List A5) (i j : Fin 15) : Int :=
  C.foldl (fun acc v =>
    if conj v (c15Vec i) == c15Vec j then acc + 1 else acc) 0

/-- Precomputed exact 15×15 tables for `C₁₅`, `C₂₀`, `C₁₂ₐ` (for blazing fast pure-kernel `rfl`!). -/
def opC15Tw : Fin 15 → Fin 15 → Int := classOpTw listC15
def opC20Tw : Fin 15 → Fin 15 → Int := classOpTw listC20
def opC12aTw : Fin 15 → Fin 15 → Int := classOpTw listC12a
def opC15Cl : Fin 15 → Fin 15 → Int := classOpCl listC15
def opC20Cl : Fin 15 → Fin 15 → Int := classOpCl listC20
def opC12aCl : Fin 15 → Fin 15 → Int := classOpCl listC12a

/-- 2-triple-point open 4D movie state on `C₁₅²` via exact composition of two internal loops `C₁`, `C₂`. -/
def matMul15 (A B : Fin 15 → Fin 15 → Int) (i j : Fin 15) : Int :=
  sumFin (fun k : Fin 15 => A i k * B k j)

/-- Exact 4D inner product `⟨Ψ₁ | Ψ₂⟩` on `C₁₅²`. -/
def inner15 (A B : Fin 15 → Fin 15 → Int) : Int :=
  sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => A i j * B i j))

/-- The three explicit 2-triple-point open 4D movie boundary states on `C₁₅²`:
    - `movieA_tw` (`C₁₅ × C₂₀`): pure `5`-channel
    - `movieB_tw` (`C₁₅ × C₁₂ₐ`): pure spinor-born golden-ratio `(3 ⊕ 3')`-channel
    - `movieC_tw` (`C₂₀ × C₁₂ₐ`): pure `4`-channel -/
def movieA_tw : Fin 15 → Fin 15 → Int := matMul15 opC15Tw opC20Tw
def movieB_tw : Fin 15 → Fin 15 → Int := matMul15 opC15Tw opC12aTw
def movieC_tw : Fin 15 → Fin 15 → Int := matMul15 opC20Tw opC12aTw

def movieA_cl : Fin 15 → Fin 15 → Int := matMul15 opC15Cl opC20Cl
def movieB_cl : Fin 15 → Fin 15 → Int := matMul15 opC15Cl opC12aCl
def movieC_cl : Fin 15 → Fin 15 → Int := matMul15 opC20Cl opC12aCl

/-- Exact lookup helper for a `15 × 15` integer matrix represented as a list of rows. -/
private def matLookup15 (rows : List (List Int)) (i j : Fin 15) : Int :=
  (rows.getD i.val []).getD j.val 0

private def twC15Rows : List (List Int) :=
  [[-1, 0, -1, -1, 1, 1, 0, 1, -1, 1, -1, -1, 1, -1, 1],
   [0, -1, 1, -1, 1, -1, 0, -1, -1, 1, 1, -1, -1, 1, 1],
   [-1, 1, -1, -1, -1, 1, -1, 0, 1, -1, 1, -1, 0, 1, 1],
   [-1, -1, -1, -1, 1, -1, -1, 1, 1, 0, -1, 1, -1, 1, 0],
   [1, 1, -1, 1, -1, -1, -1, -1, 0, 1, 1, 0, 1, -1, 1],
   [1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 0, 1, 1, 0, -1],
   [0, 0, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, -1, 0, 1, -1, 1, 1, -1, 1, 1, 1, -1, 0, 1, -1],
   [-1, -1, 1, 1, 0, -1, 1, 1, -1, 1, 1, 0, -1, -1, 1],
   [1, 1, -1, 0, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 0],
   [-1, 1, 1, -1, 1, 0, 1, 1, 1, 1, -1, -1, 1, 0, -1],
   [-1, -1, -1, 1, 0, 1, 1, -1, 0, 1, -1, -1, 1, 1, 1],
   [1, -1, 0, -1, 1, 1, 1, 0, -1, -1, 1, 1, -1, 1, 1],
   [-1, 1, 1, 1, -1, 0, 1, 1, -1, -1, 0, 1, 1, -1, 1],
   [1, 1, 1, 0, 1, -1, 1, -1, 1, 0, -1, 1, 1, 1, -1]]

private def twC20Rows : List (List Int) :=
  [[0, 0, 1, 1, -1, -1, 0, 1, 1, -1, -1, -1, -1, 1, 1],
   [0, 0, -1, 1, -1, 1, 0, 1, -1, 1, -1, 1, -1, 1, -1],
   [1, -1, 0, 1, 1, 1, -1, 0, 1, 1, -1, 1, 0, -1, 1],
   [1, 1, 1, 0, 1, 1, -1, 1, -1, 0, 1, -1, 1, 1, 0],
   [-1, -1, 1, 1, 0, 1, -1, 1, 0, -1, 1, 0, 1, 1, -1],
   [-1, 1, 1, 1, 1, 0, -1, -1, 1, 1, 0, 1, -1, 0, 1],
   [0, 0, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1],
   [1, 1, 0, 1, 1, -1, -1, 0, -1, -1, -1, -1, 0, 1, 1],
   [1, -1, 1, -1, 0, 1, -1, -1, 0, -1, -1, 0, 1, -1, 1],
   [-1, 1, 1, 0, -1, 1, -1, -1, -1, 0, -1, 1, -1, 1, 0],
   [-1, -1, -1, 1, 1, 0, -1, -1, -1, -1, 0, 1, 1, 0, -1],
   [-1, 1, 1, -1, 0, 1, -1, -1, 0, 1, 1, 0, -1, -1, -1],
   [-1, -1, 0, 1, 1, -1, -1, 0, 1, -1, 1, -1, 0, -1, -1],
   [1, 1, -1, 1, 1, 0, -1, 1, -1, 1, 0, -1, -1, 0, -1],
   [1, -1, 1, 0, -1, 1, -1, 1, 1, 0, -1, -1, -1, -1, 0]]

private def twC12aRows : List (List Int) :=
  [[0, 0, 1, 1, -1, -1, 0, -1, -1, 1, 1, 1, 1, -1, -1],
   [0, 0, 1, -1, 1, -1, 0, 1, 1, -1, -1, 1, 1, -1, -1],
   [1, 1, 0, 1, -1, -1, 1, 0, -1, -1, 1, 1, 0, -1, -1],
   [1, -1, 1, 0, -1, -1, 1, -1, -1, 0, 1, 1, -1, -1, 0],
   [-1, 1, -1, -1, 0, 1, 1, 1, 0, -1, -1, 0, -1, -1, 1],
   [-1, -1, -1, -1, 1, 0, 1, 1, -1, -1, 0, -1, -1, 0, 1],
   [0, 0, 1, 1, 1, 1, 0, 1, -1, -1, 1, 1, -1, -1, 1],
   [-1, 1, 0, -1, 1, 1, 1, 0, 1, -1, -1, 1, 0, -1, -1],
   [-1, 1, -1, -1, 0, -1, -1, 1, 0, 1, -1, 0, 1, 1, -1],
   [1, -1, -1, 0, -1, -1, -1, -1, 1, 0, 1, -1, 1, 1, 0],
   [1, -1, 1, 1, -1, 0, 1, -1, -1, 1, 0, -1, -1, 0, 1],
   [1, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, 0, 1, -1, -1],
   [1, 1, 0, -1, -1, -1, -1, 0, 1, 1, -1, 1, 0, 1, -1],
   [-1, -1, -1, -1, -1, 0, -1, -1, 1, 1, 0, -1, 1, 0, 1],
   [-1, -1, -1, 0, 1, 1, 1, -1, -1, 0, 1, -1, -1, 1, 0]]

private def clC15Rows : List (List Int) :=
  [[3, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 3, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 3, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 1, 3, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0],
   [1, 1, 1, 1, 3, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1],
   [1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 1, 1, 0, 1, 1, 1, 3, 1, 1, 0, 1, 1, 1],
   [1, 1, 1, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0],
   [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 3, 1, 1, 0, 1],
   [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 3, 1, 1, 1],
   [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 3, 1, 1],
   [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 3, 1],
   [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 3]]

private def clC20Rows : List (List Int) :=
  [[0, 4, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1],
   [4, 0, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 0, 1, 1, 1, 1, 4, 1, 1, 1, 1, 4, 1, 1],
   [1, 1, 1, 0, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 4],
   [1, 1, 1, 1, 0, 1, 1, 1, 4, 1, 1, 4, 1, 1, 1],
   [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 4, 1, 1, 4, 1],
   [4, 4, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 4, 1, 1, 1, 1, 0, 1, 1, 1, 1, 4, 1, 1],
   [1, 1, 1, 1, 4, 1, 1, 1, 0, 1, 1, 4, 1, 1, 1],
   [1, 1, 1, 4, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 4],
   [1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 0, 1, 1, 4, 1],
   [1, 1, 1, 1, 4, 1, 1, 1, 4, 1, 1, 0, 1, 1, 1],
   [1, 1, 4, 1, 1, 1, 1, 4, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 4, 1, 1, 0, 1],
   [1, 1, 1, 4, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 0]]

private def clC12aRows : List (List Int) :=
  [[0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0],
   [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1],
   [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1],
   [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0],
   [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1],
   [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1],
   [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1],
   [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1],
   [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0]]

/-- Fast raw-matrix single-loop operators (zero subtype overhead during kernel reduction!). -/
def classOpTwRaw (C : List A5) (i j : Fin 15) : Int :=
  C.foldl (fun acc v =>
    if rawCanon (rawConj v.val.val (c15Vec i).val.val) == (c15Vec j).val.val
    then acc + sgnBool (!(rawConj v.val.val (c15Vec i).val.val).isCanon) else acc) 0

def classOpClRaw (C : List A5) (i j : Fin 15) : Int :=
  C.foldl (fun acc v =>
    if rawCanon (rawConj v.val.val (c15Vec i).val.val) == (c15Vec j).val.val
    then acc + 1 else acc) 0

private theorem classOpTw_eq_raw (C : List A5) (i j : Fin 15) :
    classOpTw C i j = classOpTwRaw C i j := by
  unfold classOpTw classOpTwRaw
  have h : ∀ (l : List A5) (acc : Int),
      l.foldl (fun a v => if conj v (c15Vec i) == c15Vec j then a + sgnBool (SpinorExtension.om v (c15Vec i)) else a) acc =
      l.foldl (fun a v => if rawCanon (rawConj v.val.val (c15Vec i).val.val) == (c15Vec j).val.val
                          then a + sgnBool (!(rawConj v.val.val (c15Vec i).val.val).isCanon) else a) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons v vs ih =>
      intro acc
      simp only [List.foldl]
      have hbeq : (conj v (c15Vec i) == c15Vec j) = (rawCanon (rawConj v.val.val (c15Vec i).val.val) == (c15Vec j).val.val) := by
        by_cases h1 : conj v (c15Vec i) = c15Vec j
        · have h2 : rawCanon (rawConj v.val.val (c15Vec i).val.val) = (c15Vec j).val.val := by
            rw [← conj_val_eq_raw, h1]
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : rawCanon (rawConj v.val.val (c15Vec i).val.val) ≠ (c15Vec j).val.val := by
            intro heq; apply h1; apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; exact heq
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [hbeq, om_eq_raw]
      exact ih _
  exact h C 0

private theorem classOpCl_eq_raw (C : List A5) (i j : Fin 15) :
    classOpCl C i j = classOpClRaw C i j := by
  unfold classOpCl classOpClRaw
  have h : ∀ (l : List A5) (acc : Int),
      l.foldl (fun a v => if conj v (c15Vec i) == c15Vec j then a + 1 else a) acc =
      l.foldl (fun a v => if rawCanon (rawConj v.val.val (c15Vec i).val.val) == (c15Vec j).val.val
                          then a + 1 else a) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons v vs ih =>
      intro acc
      simp only [List.foldl]
      have hbeq : (conj v (c15Vec i) == c15Vec j) = (rawCanon (rawConj v.val.val (c15Vec i).val.val) == (c15Vec j).val.val) := by
        by_cases h1 : conj v (c15Vec i) = c15Vec j
        · have h2 : rawCanon (rawConj v.val.val (c15Vec i).val.val) = (c15Vec j).val.val := by
            rw [← conj_val_eq_raw, h1]
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : rawCanon (rawConj v.val.val (c15Vec i).val.val) ≠ (c15Vec j).val.val := by
            intro heq; apply h1; apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; exact heq
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [hbeq]
      exact ih _
  exact h C 0

/-- Single-pass row accumulator: updates all matching slots in `row` for one `target` and weight `w`. -/
private def addRowEntry (row : List Int) (c15 : List Mat2F5) (target : Mat2F5) (w : Int) : List Int :=
  match row, c15 with
  | r :: rs, u :: us => (if target == u then r + w else r) :: addRowEntry rs us target w
  | _, _ => []

private theorem addRowEntry_getD :
    ∀ (row : List Int) (c15 : List Mat2F5) (target : Mat2F5) (w : Int) (j : Nat),
      row.length = c15.length → j < c15.length →
      (addRowEntry row c15 target w).getD j 0 =
        if target == c15.getD j Mat2F5.one then row.getD j 0 + w else row.getD j 0
  | [], [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, hlen, _ => absurd hlen (Nat.succ_ne_zero _)
  | [], _ :: _, _, _, _, hlen, _ => absurd hlen.symm (Nat.succ_ne_zero _)
  | r :: rs, u :: us, target, w, 0, _, _ => rfl
  | r :: rs, u :: us, target, w, j + 1, hlen, hj => by
    simp only [addRowEntry, List.getD_cons_succ]
    exact addRowEntry_getD rs us target w j (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hj)

private theorem addRowEntry_len :
    ∀ (row : List Int) (c15 : List Mat2F5) (target : Mat2F5) (w : Int),
      row.length = c15.length → (addRowEntry row c15 target w).length = c15.length
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => absurd h (Nat.succ_ne_zero _)
  | [], _ :: _, _, _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: rs, _ :: us, target, w, h => by
    simp only [addRowEntry, List.length_cons]
    exact congrArg Nat.succ (addRowEntry_len rs us target w (Nat.succ.inj h))

private def zeroRow15 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

@[inline] private def mkRaw (a b c d : Nat) (ha : a < 5 := by omega) (hb : b < 5 := by omega)
    (hc : c < 5 := by omega) (hd : d < 5 := by omega) : Mat2F5 :=
  ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩

private def rawC15List : List Mat2F5 :=
  [mkRaw 0 1 4 0, mkRaw 0 2 2 0, mkRaw 1 1 3 4, mkRaw 1 2 4 4, mkRaw 1 3 1 4,
   mkRaw 1 4 2 4, mkRaw 2 0 0 3, mkRaw 2 0 1 3, mkRaw 2 0 2 3, mkRaw 2 0 3 3,
   mkRaw 2 0 4 3, mkRaw 2 1 0 3, mkRaw 2 2 0 3, mkRaw 2 3 0 3, mkRaw 2 4 0 3]

private def rawC20List : List Mat2F5 :=
  [mkRaw 0 1 4 1, mkRaw 0 1 4 4, mkRaw 0 2 2 1, mkRaw 0 2 2 4, mkRaw 1 1 2 3,
   mkRaw 1 1 4 0, mkRaw 1 2 1 3, mkRaw 1 2 2 0, mkRaw 1 3 3 0, mkRaw 1 3 4 3,
   mkRaw 1 4 1 0, mkRaw 1 4 3 3, mkRaw 2 1 2 4, mkRaw 2 1 3 2, mkRaw 2 2 1 4,
   mkRaw 2 2 4 2, mkRaw 2 3 1 2, mkRaw 2 3 4 4, mkRaw 2 4 2 2, mkRaw 2 4 3 4]

private def rawC12aList : List Mat2F5 :=
  [mkRaw 0 1 4 2, mkRaw 0 1 4 3, mkRaw 1 0 1 1, mkRaw 1 0 4 1, mkRaw 1 1 0 1,
   mkRaw 1 1 1 2, mkRaw 1 4 0 1, mkRaw 1 4 4 2, mkRaw 2 1 1 1, mkRaw 2 1 4 0,
   mkRaw 2 4 1 0, mkRaw 2 4 4 1]

private theorem rawC15List_getD (j : Fin 15) :
    rawC15List.getD j.val Mat2F5.one = (c15Vec j).val.val := by
  have h : allFin 15 (fun j => rawC15List.getD j.val Mat2F5.one == (c15Vec j).val.val) = true := rfl
  exact beq_iff_eq.mp (allFin_spec h j)

/-- Row-wise single-pass computation of `classOpTwRaw` (computes `rawConj` ONCE per `(i, v)`!). -/
private def computeRowTw (rawC : List Mat2F5) (ui : Mat2F5) : List Int :=
  rawC.foldl (fun row v =>
    match rawConj v ui with
    | ⟨a, b, c, d⟩ =>
      let rc : Mat2F5 := ⟨a, b, c, d⟩
      match rawCanon rc with
      | ⟨ta, tb, tc, td⟩ => addRowEntry row rawC15List ⟨ta, tb, tc, td⟩ (sgnBool (!rc.isCanon))) zeroRow15

private def computeRowCl (rawC : List Mat2F5) (ui : Mat2F5) : List Int :=
  rawC.foldl (fun row v =>
    match rawCanon (rawConj v ui) with
    | ⟨ta, tb, tc, td⟩ => addRowEntry row rawC15List ⟨ta, tb, tc, td⟩ 1) zeroRow15

private theorem classOpTwRaw_eq_tbl (C : List A5) (rawC : List Mat2F5) (rows : List (List Int))
    (hmap : C.map (fun x => x.val.val) = rawC)
    (h : allFin 15 (fun i => computeRowTw rawC (rawC15List.getD i.val Mat2F5.one) == rows.getD i.val []) = true) :
    classOpTw C = matLookup15 rows := by
  have hfold : ∀ (l : List A5) (ui : Mat2F5) (row : List Int) (j : Fin 15),
      row.length = rawC15List.length →
      ((l.map (fun x => x.val.val)).foldl (fun r v =>
        match rawConj v ui with
        | ⟨a, b, c, d⟩ =>
          let rc : Mat2F5 := ⟨a, b, c, d⟩
          match rawCanon rc with
          | ⟨ta, tb, tc, td⟩ => addRowEntry r rawC15List ⟨ta, tb, tc, td⟩ (sgnBool (!rc.isCanon))) row).getD j.val 0 =
      l.foldl (fun a v =>
        if rawCanon (rawConj v.val.val ui) == rawC15List.getD j.val Mat2F5.one
        then a + sgnBool (!(rawConj v.val.val ui).isCanon) else a) (row.getD j.val 0) := by
    intro l ui
    induction l with
    | nil => intro row j _; rfl
    | cons v vs ih =>
      intro row j hlen
      simp only [List.map_cons, List.foldl]
      have hlen' : (addRowEntry row rawC15List (rawCanon (rawConj v.val.val ui)) (sgnBool (!(rawConj v.val.val ui).isCanon))).length = rawC15List.length :=
        addRowEntry_len row rawC15List _ _ hlen
      have hget : (addRowEntry row rawC15List (rawCanon (rawConj v.val.val ui)) (sgnBool (!(rawConj v.val.val ui).isCanon))).getD j.val 0 =
          if rawCanon (rawConj v.val.val ui) == rawC15List.getD j.val Mat2F5.one
          then row.getD j.val 0 + sgnBool (!(rawConj v.val.val ui).isCanon) else row.getD j.val 0 :=
        addRowEntry_getD row rawC15List _ _ j.val hlen j.isLt
      exact (ih _ j hlen').trans (by rw [hget])
  funext i j
  rw [classOpTw_eq_raw, classOpTwRaw]
  have hrow : computeRowTw rawC (rawC15List.getD i.val Mat2F5.one) = rows.getD i.val [] := beq_iff_eq.mp (allFin_spec h i)
  rw [rawC15List_getD i] at hrow
  have hz : zeroRow15.getD j.val 0 = 0 := by
    have hzall : allFin 15 (fun k => zeroRow15.getD k.val 0 == 0) = true := rfl
    exact beq_iff_eq.mp (allFin_spec hzall j)
  have h1 := hfold C (c15Vec i).val.val zeroRow15 j rfl
  rw [hmap, hz, rawC15List_getD j] at h1
  unfold matLookup15
  rw [← hrow]
  exact h1.symm

private theorem classOpClRaw_eq_tbl (C : List A5) (rawC : List Mat2F5) (rows : List (List Int))
    (hmap : C.map (fun x => x.val.val) = rawC)
    (h : allFin 15 (fun i => computeRowCl rawC (rawC15List.getD i.val Mat2F5.one) == rows.getD i.val []) = true) :
    classOpCl C = matLookup15 rows := by
  have hfold : ∀ (l : List A5) (ui : Mat2F5) (row : List Int) (j : Fin 15),
      row.length = rawC15List.length →
      ((l.map (fun x => x.val.val)).foldl (fun r v =>
        match rawCanon (rawConj v ui) with
        | ⟨ta, tb, tc, td⟩ => addRowEntry r rawC15List ⟨ta, tb, tc, td⟩ 1) row).getD j.val 0 =
      l.foldl (fun a v =>
        if rawCanon (rawConj v.val.val ui) == rawC15List.getD j.val Mat2F5.one
        then a + 1 else a) (row.getD j.val 0) := by
    intro l ui
    induction l with
    | nil => intro row j _; rfl
    | cons v vs ih =>
      intro row j hlen
      simp only [List.map_cons, List.foldl]
      have hlen' : (addRowEntry row rawC15List (rawCanon (rawConj v.val.val ui)) 1).length = rawC15List.length :=
        addRowEntry_len row rawC15List _ _ hlen
      have hget : (addRowEntry row rawC15List (rawCanon (rawConj v.val.val ui)) 1).getD j.val 0 =
          if rawCanon (rawConj v.val.val ui) == rawC15List.getD j.val Mat2F5.one
          then row.getD j.val 0 + 1 else row.getD j.val 0 :=
        addRowEntry_getD row rawC15List _ _ j.val hlen j.isLt
      exact (ih _ j hlen').trans (by rw [hget])
  funext i j
  rw [classOpCl_eq_raw, classOpClRaw]
  have hrow : computeRowCl rawC (rawC15List.getD i.val Mat2F5.one) = rows.getD i.val [] := beq_iff_eq.mp (allFin_spec h i)
  rw [rawC15List_getD i] at hrow
  have hz : zeroRow15.getD j.val 0 = 0 := by
    have hzall : allFin 15 (fun k => zeroRow15.getD k.val 0 == 0) = true := rfl
    exact beq_iff_eq.mp (allFin_spec hzall j)
  have h1 := hfold C (c15Vec i).val.val zeroRow15 j rfl
  rw [hmap, hz, rawC15List_getD j] at h1
  unfold matLookup15
  rw [← hrow]
  exact h1.symm

/-- Kernel-verified exact equalities between the genuine group-theoretic 4D single-loop
    operators `classOpTw` / `classOpCl` and their fast `15 × 15` integer tables! -/
private theorem opC15Tw_eq : opC15Tw = matLookup15 twC15Rows :=
  classOpTwRaw_eq_tbl listC15 rawC15List twC15Rows rfl rfl
private theorem opC20Tw_eq : opC20Tw = matLookup15 twC20Rows :=
  classOpTwRaw_eq_tbl listC20 rawC20List twC20Rows rfl rfl
private theorem opC12aTw_eq : opC12aTw = matLookup15 twC12aRows :=
  classOpTwRaw_eq_tbl listC12a rawC12aList twC12aRows rfl rfl
private theorem opC15Cl_eq : opC15Cl = matLookup15 clC15Rows :=
  classOpClRaw_eq_tbl listC15 rawC15List clC15Rows rfl rfl
private theorem opC20Cl_eq : opC20Cl = matLookup15 clC20Rows :=
  classOpClRaw_eq_tbl listC20 rawC20List clC20Rows rfl rfl
private theorem opC12aCl_eq : opC12aCl = matLookup15 clC12aRows :=
  classOpClRaw_eq_tbl listC12a rawC12aList clC12aRows rfl rfl

private def movATwRows : List (List Int) :=
  [[-4, 0, 2, 2, -2, -2, 0, 0, 2, -2, 0, 0, -2, 2, 0],
   [0, -4, -2, 2, -2, 2, 0, 2, 0, 0, -2, 2, 0, 0, -2],
   [2, -2, -4, 2, 2, 0, 0, 0, 0, 2, -2, 2, 0, -2, 0],
   [2, 2, 2, -4, 0, 2, 0, 0, -2, 0, 2, -2, 2, 0, 0],
   [-2, -2, 2, 0, -4, 2, 0, 2, 0, -2, 0, 0, 0, 2, -2],
   [-2, 2, 0, 2, 2, -4, 0, -2, 2, 0, 0, 0, -2, 0, 2],
   [0, 0, 0, 0, 0, 0, -4, -2, -2, -2, -2, -2, -2, -2, -2],
   [0, 2, 0, 0, 2, -2, -2, -4, -2, -2, -2, 0, 0, 0, 2],
   [2, 0, 0, -2, 0, 2, -2, -2, -4, -2, -2, 0, 2, 0, 0],
   [-2, 0, 2, 0, -2, 0, -2, -2, -2, -4, -2, 0, 0, 2, 0],
   [0, -2, -2, 2, 0, 0, -2, -2, -2, -2, -4, 2, 0, 0, 0],
   [0, 2, 2, -2, 0, 0, -2, 0, 0, 0, 2, -4, -2, -2, -2],
   [-2, 0, 0, 2, 0, -2, -2, 0, 2, 0, 0, -2, -4, -2, -2],
   [2, 0, -2, 0, 2, 0, -2, 0, 0, 2, 0, -2, -2, -4, -2],
   [0, -2, 0, 0, -2, 2, -2, 2, 0, 0, 0, -2, -2, -2, -4]]

private def movBTwRows : List (List Int) :=
  [[-4, 0, -6, -6, 6, 6, 0, 2, 4, -4, -2, -2, -4, 4, 2],
   [0, -4, -4, 4, -4, 4, 0, -6, -2, 2, 6, -6, -2, 2, 6],
   [-6, -4, -4, -6, 4, 2, -2, 0, 2, 4, -4, -6, 0, 6, 2],
   [-6, 4, -6, -4, 2, 4, -2, 2, 6, 0, -6, -4, 4, 2, 0],
   [6, -4, 4, 2, -4, -6, -2, -6, 0, 6, 2, 0, 2, 4, -4],
   [6, 4, 2, 4, -6, -4, -2, -4, 4, 2, 0, 2, 6, 0, -6],
   [0, 0, -2, -2, -2, -2, -4, -4, 6, 6, -4, -4, 6, 6, -4],
   [2, -6, 0, 2, -6, -4, -4, -4, -4, 6, 6, -2, 0, 2, 4],
   [4, -2, 2, 6, 0, 4, 6, -4, -4, -4, 6, 0, -6, -2, 2],
   [-4, 2, 4, 0, 6, 2, 6, 6, -4, -4, -4, 2, -2, -6, 0],
   [-2, 6, -4, -6, 2, 0, -4, 6, 6, -4, -4, 4, 2, 0, -2],
   [-2, -6, -6, -4, 0, 2, -4, -2, 0, 2, 4, -4, -4, 6, 6],
   [-4, -2, 0, 4, 2, 6, 6, 0, -6, -2, 2, -4, -4, -4, 6],
   [4, 2, 6, 2, 4, 0, 6, 2, -2, -6, 0, 6, -4, -4, -4],
   [2, 6, 2, 0, -4, -6, -4, 4, 2, 0, -2, 6, 6, -4, -4]]

private def movCTwRows : List (List Int) :=
  [[-4, 0, -1, -1, 1, 1, 0, -3, -1, 1, 3, 3, 1, -1, -3],
   [0, -4, 1, -1, 1, -1, 0, -1, 3, -3, 1, -1, 3, -3, 1],
   [-1, 1, -4, -1, -1, -3, 3, 0, -3, -1, 1, -1, 0, 1, -3],
   [-1, -1, -1, -4, -3, -1, 3, -3, 1, 0, -1, 1, -1, -3, 0],
   [1, 1, -1, -3, -4, -1, 3, -1, 0, 1, -3, 0, -3, -1, 1],
   [1, -1, -3, -1, -1, -4, 3, 1, -1, -3, 0, -3, 1, 0, -1],
   [0, 0, 3, 3, 3, 3, -4, 1, 1, 1, 1, 1, 1, 1, 1],
   [-3, -1, 0, -3, -1, 1, 1, -4, 1, 1, 1, 3, 0, -3, -1],
   [-1, 3, -3, 1, 0, -1, 1, 1, -4, 1, 1, 0, -1, 3, -3],
   [1, -3, -1, 0, 1, -3, 1, 1, 1, -4, 1, -3, 3, -1, 0],
   [3, 1, 1, -1, -3, 0, 1, 1, 1, 1, -4, -1, -3, 0, 3],
   [3, -1, -1, 1, 0, -3, 1, 3, 0, -3, -1, -4, 1, 1, 1],
   [1, 3, 0, -1, -3, 1, 1, 0, -1, 3, -3, 1, -4, 1, 1],
   [-1, -3, 1, -3, -1, 0, 1, -3, 3, -1, 0, 1, 1, -4, 1],
   [-3, 1, -3, 0, 1, -1, 1, -1, -3, 0, 3, 1, 1, 1, -4]]

private def movAClRows : List (List Int) :=
  [[12, 24, 20, 20, 20, 20, 24, 20, 20, 20, 20, 20, 20, 20, 20],
   [24, 12, 20, 20, 20, 20, 24, 20, 20, 20, 20, 20, 20, 20, 20],
   [20, 20, 12, 20, 20, 20, 20, 24, 20, 20, 20, 20, 24, 20, 20],
   [20, 20, 20, 12, 20, 20, 20, 20, 20, 24, 20, 20, 20, 20, 24],
   [20, 20, 20, 20, 12, 20, 20, 20, 24, 20, 20, 24, 20, 20, 20],
   [20, 20, 20, 20, 20, 12, 20, 20, 20, 20, 24, 20, 20, 24, 20],
   [24, 24, 20, 20, 20, 20, 12, 20, 20, 20, 20, 20, 20, 20, 20],
   [20, 20, 24, 20, 20, 20, 20, 12, 20, 20, 20, 20, 24, 20, 20],
   [20, 20, 20, 20, 24, 20, 20, 20, 12, 20, 20, 24, 20, 20, 20],
   [20, 20, 20, 24, 20, 20, 20, 20, 20, 12, 20, 20, 20, 20, 24],
   [20, 20, 20, 20, 20, 24, 20, 20, 20, 20, 12, 20, 20, 24, 20],
   [20, 20, 20, 20, 24, 20, 20, 20, 24, 20, 20, 12, 20, 20, 20],
   [20, 20, 24, 20, 20, 20, 20, 24, 20, 20, 20, 20, 12, 20, 20],
   [20, 20, 20, 20, 20, 24, 20, 20, 20, 20, 24, 20, 20, 12, 20],
   [20, 20, 20, 24, 20, 20, 20, 20, 20, 24, 20, 20, 20, 20, 12]]

private def movCClRows : List (List Int) :=
  [[12, 12, 17, 17, 17, 17, 12, 17, 17, 17, 17, 17, 17, 17, 17],
   [12, 12, 17, 17, 17, 17, 12, 17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 12, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12, 17, 17],
   [17, 17, 17, 12, 17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12],
   [17, 17, 17, 17, 12, 17, 17, 17, 12, 17, 17, 12, 17, 17, 17],
   [17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12, 17, 17, 12, 17],
   [12, 12, 17, 17, 17, 17, 12, 17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 12, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12, 17, 17],
   [17, 17, 17, 17, 12, 17, 17, 17, 12, 17, 17, 12, 17, 17, 17],
   [17, 17, 17, 12, 17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12],
   [17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12, 17, 17, 12, 17],
   [17, 17, 17, 17, 12, 17, 17, 17, 12, 17, 17, 12, 17, 17, 17],
   [17, 17, 12, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12, 17, 17],
   [17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12, 17, 17, 12, 17],
   [17, 17, 17, 12, 17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 12]]

private theorem sumFin_cons {n : Nat} (f : Fin (n + 1) → Int) :
    sumFin f = f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun k : Fin n => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    change sumFin (fun k : Fin (m + 1) => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
           f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + (sumFin (fun k : Fin m => f ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    rw [ih (fun k : Fin (m + 1) => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩), Int.add_assoc]

private def dotN : Nat → List Int → List Int → Int
  | 0, _, _ => 0
  | n + 1, x :: xs, y :: ys => x * y + dotN n xs ys
  | _ + 1, _, _ => 0

private theorem sumFin_eq_dotN :
    ∀ (n : Nat) (l1 l2 : List Int), l1.length = n → l2.length = n →
      sumFin (fun k : Fin n => l1.getD k.val 0 * l2.getD k.val 0) = dotN n l1 l2
  | 0, [], [], _, _ => rfl
  | 0, _ :: _, _, h1, _ => absurd h1 (Nat.succ_ne_zero _)
  | 0, [], _ :: _, _, h2 => absurd h2 (Nat.succ_ne_zero _)
  | _ + 1, [], _, h1, _ => absurd h1.symm (Nat.succ_ne_zero _)
  | _ + 1, _ :: _, [], _, h2 => absurd h2.symm (Nat.succ_ne_zero _)
  | n + 1, x :: xs, y :: ys, h1, h2 => by
    rw [sumFin_cons]
    simp only [dotN, List.getD_cons_zero, List.getD_cons_succ]
    exact congrArg (x * y + ·) (sumFin_eq_dotN n xs ys (Nat.succ.inj h1) (Nat.succ.inj h2))

private def sumDotRows : Nat → List (List Int) → List (List Int) → Int
  | 0, _, _ => 0
  | n + 1, r1 :: rs1, r2 :: rs2 => dotN 15 r1 r2 + sumDotRows n rs1 rs2
  | _ + 1, _, _ => 0

private theorem inner15_eq_sumDotRows (A B : List (List Int))
    (hA : A.length = 15) (hB : B.length = 15)
    (hAr : allFin 15 (fun i => (A.getD i.val []).length == 15) = true)
    (hBr : allFin 15 (fun i => (B.getD i.val []).length == 15) = true) :
    inner15 (matLookup15 A) (matLookup15 B) = sumDotRows 15 A B := by
  have hstep : ∀ (n : Nat) (l1 l2 : List (List Int)),
      l1.length = n → l2.length = n →
      (∀ i : Fin n, (l1.getD i.val []).length = 15) →
      (∀ i : Fin n, (l2.getD i.val []).length = 15) →
      sumFin (fun i : Fin n => sumFin (fun j : Fin 15 => (l1.getD i.val []).getD j.val 0 * (l2.getD i.val []).getD j.val 0)) =
      sumDotRows n l1 l2 := by
    intro n
    induction n with
    | zero =>
      intro l1 l2 h1 h2 _ _
      rfl
    | succ m ih =>
      intro l1 l2 h1 h2 hr1 hr2
      cases l1 with
      | nil => exact absurd h1.symm (Nat.succ_ne_zero _)
      | cons r1 rs1 =>
        cases l2 with
        | nil => exact absurd h2.symm (Nat.succ_ne_zero _)
        | cons r2 rs2 =>
          rw [sumFin_cons]
          simp only [sumDotRows, List.getD_cons_zero, List.getD_cons_succ]
          have hd : sumFin (fun j : Fin 15 => r1.getD j.val 0 * r2.getD j.val 0) = dotN 15 r1 r2 :=
            sumFin_eq_dotN 15 r1 r2 (hr1 ⟨0, Nat.zero_lt_succ m⟩) (hr2 ⟨0, Nat.zero_lt_succ m⟩)
          rw [hd]
          exact congrArg (dotN 15 r1 r2 + ·)
            (ih rs1 rs2 (Nat.succ.inj h1) (Nat.succ.inj h2)
              (fun i => hr1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
              (fun i => hr2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  exact hstep 15 A B hA hB
    (fun i => beq_iff_eq.mp (allFin_spec hAr i))
    (fun i => beq_iff_eq.mp (allFin_spec hBr i))

private theorem matMul15_eq_of_symm (A B C : List (List Int))
    (hAr : allFin 15 (fun i => (A.getD i.val []).length == 15) = true)
    (hBr : allFin 15 (fun i => (B.getD i.val []).length == 15) = true)
    (hBs : allFin 15 (fun k => allFin 15 (fun j => matLookup15 B k j == matLookup15 B j k)) = true)
    (hC : allFin 15 (fun i => allFin 15 (fun j => dotN 15 (A.getD i.val []) (B.getD j.val []) == matLookup15 C i j)) = true) :
    matMul15 (matLookup15 A) (matLookup15 B) = matLookup15 C := by
  funext i j
  unfold matMul15
  have hsym : ∀ k : Fin 15, matLookup15 B k j = (B.getD j.val []).getD k.val 0 :=
    fun k => beq_iff_eq.mp (allFin_spec (allFin_spec hBs k) j)
  have h1 : sumFin (fun k : Fin 15 => matLookup15 A i k * matLookup15 B k j) =
      sumFin (fun k : Fin 15 => (A.getD i.val []).getD k.val 0 * (B.getD j.val []).getD k.val 0) :=
    sumFin_congr (fun k => by rw [hsym k]; rfl)
  rw [h1, sumFin_eq_dotN 15 (A.getD i.val []) (B.getD j.val [])
    (beq_iff_eq.mp (allFin_spec hAr i)) (beq_iff_eq.mp (allFin_spec hBr j))]
  exact beq_iff_eq.mp (allFin_spec (allFin_spec hC i) j)

private def movBClRows : List (List Int) :=
  List.replicate 15 (List.replicate 15 (12 : Int))

private theorem movieA_tw_eq : movieA_tw = matLookup15 movATwRows := by
  unfold movieA_tw; rw [opC15Tw_eq, opC20Tw_eq]
  exact matMul15_eq_of_symm twC15Rows twC20Rows movATwRows rfl rfl rfl rfl

private theorem movieB_tw_eq : movieB_tw = matLookup15 movBTwRows := by
  unfold movieB_tw; rw [opC15Tw_eq, opC12aTw_eq]
  exact matMul15_eq_of_symm twC15Rows twC12aRows movBTwRows rfl rfl rfl rfl

private theorem movieC_tw_eq : movieC_tw = matLookup15 movCTwRows := by
  unfold movieC_tw; rw [opC20Tw_eq, opC12aTw_eq]
  exact matMul15_eq_of_symm twC20Rows twC12aRows movCTwRows rfl rfl rfl rfl

private theorem movieA_cl_eq : movieA_cl = matLookup15 movAClRows := by
  unfold movieA_cl; rw [opC15Cl_eq, opC20Cl_eq]
  exact matMul15_eq_of_symm clC15Rows clC20Rows movAClRows rfl rfl rfl rfl

private theorem movieB_cl_eq : movieB_cl = matLookup15 movBClRows := by
  unfold movieB_cl; rw [opC15Cl_eq, opC12aCl_eq]
  exact matMul15_eq_of_symm clC15Rows clC12aRows movBClRows rfl rfl rfl rfl

private theorem movieC_cl_eq : movieC_cl = matLookup15 movCClRows := by
  unfold movieC_cl; rw [opC20Cl_eq, opC12aCl_eq]
  exact matMul15_eq_of_symm clC20Rows clC12aRows movCClRows rfl rfl rfl rfl

/-- **LANDMARK THEOREM 3 (3-Way Mutual 4D Orthogonality with 100% Full Classical Support!)**:
    All three 2-triple-point open 4D movies have:
    - Strictly positive classical support on ALL 225/225 entries of `C₁₅²` (with `movieB_cl ≡ 12` constant!),
    - Massive classical overlaps (`54,000`, `72,000`, `43,200`),
    - Exact 3-way mutual 4D TQFT orthogonality (`⟨M_A|M_B⟩ = ⟨M_B|M_C⟩ = ⟨M_C|M_A⟩ = 0`)
      with nonzero self-norms (`720`, `3600`, `900`),
    - **Corollary**: NO classical Boolean interpolant separating `M_A` and `M_B` exists! -/
theorem a5_three_movies_4d_orthogonal :
    inner15 movieA_tw movieA_tw = 720 ∧
    inner15 movieB_tw movieB_tw = 3600 ∧
    inner15 movieC_tw movieC_tw = 900 ∧
    inner15 movieA_tw movieB_tw = 0 ∧
    inner15 movieB_tw movieC_tw = 0 ∧
    inner15 movieC_tw movieA_tw = 0 := by
  rw [movieA_tw_eq, movieB_tw_eq, movieC_tw_eq]
  rw [inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem a5_three_movies_full_classical_support :
    (∀ i j : Fin 15, 0 < movieA_cl i j) ∧
    (∀ i j : Fin 15, movieB_cl i j = 12) ∧
    (∀ i j : Fin 15, 0 < movieC_cl i j) ∧
    inner15 movieA_cl movieB_cl = 54000 ∧
    inner15 movieB_cl movieC_cl = 43200 ∧
    inner15 movieC_cl movieA_cl = 72000 := by
  rw [movieA_cl_eq, movieB_cl_eq, movieC_cl_eq]
  have hA : allFin 15 (fun i => allFin 15 (fun j => decide (0 < matLookup15 movAClRows i j))) = true := rfl
  have hB : allFin 15 (fun i => allFin 15 (fun j => matLookup15 movBClRows i j == 12)) = true := rfl
  have hC : allFin 15 (fun i => allFin 15 (fun j => decide (0 < matLookup15 movCClRows i j))) = true := rfl
  rw [inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl,
      inner15_eq_sumDotRows _ _ rfl rfl rfl rfl]
  exact ⟨fun i j => of_decide_eq_true (allFin_spec (allFin_spec hA i) j),
         fun i j => beq_iff_eq.mp (allFin_spec (allFin_spec hB i) j),
         fun i j => of_decide_eq_true (allFin_spec (allFin_spec hC i) j),
         rfl, rfl, rfl⟩

theorem a5_no_boolean_interpolant_yet_4d_orthogonal :
    (¬ ∃ I : Fin 15 → Fin 15 → Bool,
        (∀ i j, 0 < movieA_cl i j → I i j = true) ∧
        (∀ i j, 0 < movieB_cl i j → I i j = false)) ∧
    inner15 movieA_tw movieB_tw = 0 ∧
    inner15 movieA_tw movieA_tw = 720 ∧
    inner15 movieB_tw movieB_tw = 3600 := by
  have hcl := a5_three_movies_full_classical_support
  have h4d := a5_three_movies_4d_orthogonal
  refine ⟨?_, h4d.2.2.2.1, h4d.1, h4d.2.1⟩
  rintro ⟨I, hA, hB⟩
  have h1 := hA ⟨0, by omega⟩ ⟨0, by omega⟩ (hcl.1 ⟨0, by omega⟩ ⟨0, by omega⟩)
  have h2 := hB ⟨0, by omega⟩ ⟨0, by omega⟩ (by rw [hcl.2.1]; omega)
  rw [h1] at h2; cases h2

/-! ## Part 6: Borromean 4D Spinorial UNSAT Witness (`a, b, c ∈ C₁₅³`) -/

/-- Exact 4D-twisted trace `Tr(U_tw(g))` over all 60 elements of `A5`. -/
def trUtwA5 (g : A5) : Int :=
  allA5.foldl (fun acc u =>
    if conj g u == u then acc + sgnBool (SpinorExtension.om g u) else acc) 0

/-- Exact classical untwisted trace `Tr(U_0(g))` over all 60 elements of `A5`. -/
def trU0A5 (g : A5) : Int :=
  allA5.foldl (fun acc u =>
    if conj g u == u then acc + 1 else acc) 0

private def trUtwRaw (g : Mat2F5) : Int :=
  allA5.foldl (fun acc u =>
    if rawCanon (rawConj g u.val.val) == u.val.val
    then acc + sgnBool (!(rawConj g u.val.val).isCanon) else acc) 0

private def trU0Raw (g : Mat2F5) : Int :=
  allA5.foldl (fun acc u =>
    if rawCanon (rawConj g u.val.val) == u.val.val then acc + 1 else acc) 0

private theorem trUtwA5_eq_raw (g : A5) : trUtwA5 g = trUtwRaw g.val.val := by
  unfold trUtwA5 trUtwRaw
  have h : ∀ (l : List A5) (acc : Int),
      l.foldl (fun a u => if conj g u == u then a + sgnBool (SpinorExtension.om g u) else a) acc =
      l.foldl (fun a u => if rawCanon (rawConj g.val.val u.val.val) == u.val.val
                          then a + sgnBool (!(rawConj g.val.val u.val.val).isCanon) else a) acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons u us ih =>
      intro acc; simp only [List.foldl]
      have hbeq : (conj g u == u) = (rawCanon (rawConj g.val.val u.val.val) == u.val.val) := by
        by_cases h1 : conj g u = u
        · have h2 : rawCanon (rawConj g.val.val u.val.val) = u.val.val := by rw [← conj_val_eq_raw, h1]
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : rawCanon (rawConj g.val.val u.val.val) ≠ u.val.val := by
            intro heq; apply h1; apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; exact heq
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [hbeq, om_eq_raw]; exact ih _
  exact h allA5 0

private theorem trU0A5_eq_raw (g : A5) : trU0A5 g = trU0Raw g.val.val := by
  unfold trU0A5 trU0Raw
  have h : ∀ (l : List A5) (acc : Int),
      l.foldl (fun a u => if conj g u == u then a + 1 else a) acc =
      l.foldl (fun a u => if rawCanon (rawConj g.val.val u.val.val) == u.val.val then a + 1 else a) acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons u us ih =>
      intro acc; simp only [List.foldl]
      have hbeq : (conj g u == u) = (rawCanon (rawConj g.val.val u.val.val) == u.val.val) := by
        by_cases h1 : conj g u = u
        · have h2 : rawCanon (rawConj g.val.val u.val.val) = u.val.val := by rw [← conj_val_eq_raw, h1]
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : rawCanon (rawConj g.val.val u.val.val) ≠ u.val.val := by
            intro heq; apply h1; apply Subtype.ext; apply Subtype.ext; rw [conj_val_eq_raw]; exact heq
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [hbeq]; exact ih _
  exact h allA5 0

private theorem mul_val_eq_raw (x y : A5) :
    (A5.mul x y).val.val = rawCanon (Mat2F5.mul x.val.val y.val.val) := by
  unfold A5.mul A5.canon rawCanon
  by_cases h : (SL25.mul x.val y.val).val.isCanon = true
  · rw [dif_pos h]
    have h' : (Mat2F5.mul x.val.val y.val.val).isCanon = true := h
    rw [if_pos h']; rfl
  · have hf : (Mat2F5.mul x.val.val y.val.val).isCanon = false := by
      cases hc : (Mat2F5.mul x.val.val y.val.val).isCanon <;> simp_all [SL25.mul]
    rw [dif_neg h]
    have hnt : ¬ ((Mat2F5.mul x.val.val y.val.val).isCanon = true) := by rw [hf]; decide
    rw [if_neg hnt]; rfl

def borrA : A5 := mkA5 0 1 4 0
def borrB : A5 := mkA5 1 1 3 4
def borrC : A5 := mkA5 1 3 1 4

/-- **LANDMARK THEOREM 4 (Borromean 4D Spinorial UNSAT Witness)**:
    The triple `(borrA, borrB, borrC) ∈ C₁₅³` satisfies:
    - All three elements are involutions (`tr = 0`),
    - ALL THREE pairwise 4D gluings are SAT (`trUtw(ab) = trUtw(bc) = trUtw(ca) = 5 ≠ 0`),
    - The classical untwisted triple gluing is SAT (`trU0(abc) = 4 ≠ 0`),
    - The 4D spinorial triple gluing is EXACTLY ZERO (`trUtw(abc) = 0`) purely via `Q₈` interference! -/
theorem a5_borromean_spinor_unsat :
    borrA.val.val.tr = ⟨0, by omega⟩ ∧
    borrB.val.val.tr = ⟨0, by omega⟩ ∧
    borrC.val.val.tr = ⟨0, by omega⟩ ∧
    trUtwA5 (A5.mul borrA borrB) = 5 ∧
    trUtwA5 (A5.mul borrB borrC) = 5 ∧
    trUtwA5 (A5.mul borrC borrA) = 5 ∧
    trU0A5 (A5.mul (A5.mul borrA borrB) borrC) = 4 ∧
    trUtwA5 (A5.mul (A5.mul borrA borrB) borrC) = 0 := by
  rw [trUtwA5_eq_raw, trUtwA5_eq_raw, trUtwA5_eq_raw, trU0A5_eq_raw, trUtwA5_eq_raw]
  rw [mul_val_eq_raw, mul_val_eq_raw, mul_val_eq_raw, mul_val_eq_raw, mul_val_eq_raw]
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Part 7: The Sharp Solvable (`Q₄ ⊂ A₄`) vs Non-Solvable (`A₅`) 4D `U³`-Phase Transition
    & Universal Exponential 3-Party NOF-Rank Lower Bound (`∀ n : Nat`)! -/

/-- Conjugation table of the 4-element solvable tetrahedral quandle `Q₄` (3-cycles of `A₄`). -/
def q4Conj (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by omega⟩ | 0, 1 => ⟨3, by omega⟩ | 0, 2 => ⟨1, by omega⟩ | 0, 3 => ⟨2, by omega⟩
  | 1, 0 => ⟨2, by omega⟩ | 1, 1 => ⟨1, by omega⟩ | 1, 2 => ⟨3, by omega⟩ | 1, 3 => ⟨0, by omega⟩
  | 2, 0 => ⟨3, by omega⟩ | 2, 1 => ⟨0, by omega⟩ | 2, 2 => ⟨2, by omega⟩ | 2, 3 => ⟨1, by omega⟩
  | _, 0 => ⟨1, by omega⟩ | _, 1 => ⟨2, by omega⟩ | _, 2 => ⟨0, by omega⟩ | _, _ => ⟨3, by omega⟩

/-- Nontrivial quandle 2-cocycle `q4Om ∈ Z²_Q(Q₄, 𝔽₂) \ B²_Q(Q₄, 𝔽₂)`. -/
def q4Om (x y : Fin 4) : Bool :=
  (x != y) && (x.val != 3) && (y.val != 3)

/-- Composed 2-triple-point 4D braid phase on solvable `Q₄`. -/
def q4Braid (x y z : Fin 4) : Bool :=
  xor (q4Om x y) (q4Om (q4Conj x y) z)

theorem q4Om_isQuandleCocycle :
    (∀ a : Fin 4, q4Om a a = false) ∧
    (∀ g x y : Fin 4,
      xor (q4Om g y) (q4Om (q4Conj g x) (q4Conj g y)) =
      xor (q4Om x y) (q4Om g (q4Conj x y))) := by
  refine ⟨by decide, by decide⟩

/-- Composed 2-triple-point 4D braid phase on non-solvable `A₅` (`C₁₅³`). -/
def a5Braid (x y z : Fin 15) : Bool :=
  xor (SpinorExtension.om (c15Vec x) (c15Vec y))
      (SpinorExtension.om (conj (c15Vec x) (c15Vec y)) (c15Vec z))

private def a5BraidRaw (x y z : Fin 15) : Bool :=
  xor (!(rawConj (c15Vec x).val.val (c15Vec y).val.val).isCanon)
      (!(rawConj (rawCanon (rawConj (c15Vec x).val.val (c15Vec y).val.val)) (c15Vec z).val.val).isCanon)

private theorem a5Braid_eq_raw : a5Braid = a5BraidRaw := by
  funext x y z
  unfold a5Braid a5BraidRaw
  rw [om_eq_raw, om_eq_raw, conj_val_eq_raw]

/-- Sign tensor `Φ_{A₅}(x, y, z) = (-1)^{a5Braid x y z} ∈ {-1, +1}` on `C₁₅³`. -/
def a5BraidSign (x y z : Fin 15) : Int :=
  sgnBool (a5Braid x y z)

theorem a5Braid_D3_witness :
    D3 a5Braid ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ = true := by
  rw [a5Braid_eq_raw]; decide

/-- **LANDMARK THEOREM 5A (Solvable `Q₄` Collapses Completely to NOF Rank 1)**:
    Even though `q4Om` is a genuine non-coboundary quandle 2-cocycle (`q4Om_not_coboundary`),
    its composed 2-triple-point 4D braid phase has `D₃ ≡ false` identically, hence is
    100% 3-party NOF-factorizable! -/
theorem q4Om_not_coboundary (f : Fin 4 → Bool) :
    ∃ x y : Fin 4, q4Om x y ≠ xor (f (q4Conj x y)) (f y) := by
  have h1 : q4Om 0 1 = true := rfl
  have h2 : q4Om 0 2 = true := rfl
  have h3 : q4Om 1 2 = true := rfl
  have c1 : q4Conj 0 1 = 3 := rfl
  have c2 : q4Conj 0 2 = 1 := rfl
  have c3 : q4Conj 1 2 = 3 := rfl
  cases hf1 : f 1 <;> cases hf2 : f 2 <;> cases hf3 : f 3
  · exact ⟨0, 1, by rw [h1, c1, hf3, hf1]; decide⟩
  · exact ⟨0, 2, by rw [h2, c2, hf1, hf2]; decide⟩
  · exact ⟨0, 1, by rw [h1, c1, hf3, hf1]; decide⟩
  · exact ⟨1, 2, by rw [h3, c3, hf3, hf2]; decide⟩
  · exact ⟨1, 2, by rw [h3, c3, hf3, hf2]; decide⟩
  · exact ⟨0, 1, by rw [h1, c1, hf3, hf1]; decide⟩
  · exact ⟨0, 2, by rw [h2, c2, hf1, hf2]; decide⟩
  · exact ⟨0, 1, by rw [h1, c1, hf3, hf1]; decide⟩

theorem q4Braid_nof_factorizable : IsNOFFactorizable q4Braid := by
  let z0 : Fin 4 := ⟨0, by omega⟩
  let fA : Fin 4 → Fin 4 → Bool := fun y z =>
    xor (q4Braid z0 y z) (xor (q4Braid z0 y z0) (xor (q4Braid z0 z0 z) (q4Braid z0 z0 z0)))
  let fB : Fin 4 → Fin 4 → Bool := fun x z => xor (q4Braid x z0 z) (q4Braid x z0 z0)
  let fC : Fin 4 → Fin 4 → Bool := fun x y => q4Braid x y z0
  refine ⟨fA, fB, fC, ?_⟩
  have hall : allFin 4 (fun x => allFin 4 (fun y => allFin 4 (fun z =>
      q4Braid x y z == xor (xor (fA y z) (fB x z)) (fC x y)))) = true := rfl
  intro x y z
  exact beq_iff_eq.mp (allFin_spec (allFin_spec (allFin_spec hall x) y) z)

theorem q4Braid_D3_zero :
    ∀ x0 x1 y0 y1 z0 z1 : Fin 4, D3 q4Braid x0 x1 y0 y1 z0 z1 = false :=
  (nof_factorizable_iff_D3_zero ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ q4Braid).1 q4Braid_nof_factorizable

/-- **LANDMARK THEOREM 5B (Non-Solvable `A₅` Breaks NOF Factorizability & Forces an
    Unconditional Exponential 3-Party NOF-Rank Lower Bound for ALL `n : Nat`!)**:
    1. `¬ IsNOFFactorizable a5Braid`
    2. `cubeNormSum a5BraidSign + 2 ≤ 15^6`
    3. For EVERY `n : Nat`, EVERY `R : Nat`, and EVERY 3-party NOF cylinder decomposition `D`
       of `a5BraidSign^{⊗ n}`:
         `(15^6)^n ≤ (nofWeight D)^8 * (15^6 - 2)^n`. -/
theorem a5Braid_not_nof_factorizable : ¬ IsNOFFactorizable a5Braid := by
  intro hfac
  have hD3 := (nof_factorizable_iff_D3_zero ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ a5Braid).1 hfac
  have hw := a5Braid_D3_witness
  rw [hD3] at hw
  cases hw

theorem a5Braid_cubeNormSum_lt :
    cubeNormSum a5BraidSign + 2 ≤ ((15 : Int) * 15 * 15) * ((15 : Int) * 15 * 15) :=
  D3_nonzero_implies_cubeNormSum_lt a5Braid a5Braid_D3_witness

theorem a5Braid_exp_nof_lower_bound (n R : Nat) (D : NOFDecomp (tensorPow3 a5BraidSign n) R) :
    intPow (11390625 : Int) n ≤ intPow (nofWeight D) 8 * intPow (11390623 : Int) n := by
  have hbase := nof_decomp_exp_lower_bound (Φ := a5BraidSign)
    (fun x y z => sgnBool_mul_self (a5Braid x y z)) n R D
  have hlt : cubeNormSum a5BraidSign ≤ 11390623 := by
    have h := a5Braid_cubeNormSum_lt
    omega
  have hpow : intPow (cubeNormSum a5BraidSign) n ≤ intPow (11390623 : Int) n :=
    intPow_le_intPow (cubeNormSum_nonneg a5BraidSign) hlt n
  have hWnn : 0 ≤ intPow (nofWeight D) 8 :=
    intPow_nonneg (sumFin_nonneg (fun _ => Int.ofNat_nonneg _)) 8
  exact Int.le_trans hbase (Int.mul_le_mul_of_nonneg_left hpow hWnn)

/-- **LANDMARK THEOREM 5C (Combined Solvable vs Non-Solvable 4D Phase Transition)**:
    Bundles the exact separation: solvable non-abelian `Q₄` collapses (`IsNOFFactorizable`)
    despite non-trivial `H²_Q(Q₄, 𝔽₂)`, whereas non-solvable simple `A₅` breaks NOF
    factorizability and triggers an exponential 3-party NOF-rank lower bound for all `n`. -/
theorem solvable_Q4_vs_nonsolvable_A5_phase_transition :
    (∀ f : Fin 4 → Bool, ∃ x y : Fin 4, q4Om x y ≠ xor (f (q4Conj x y)) (f y)) ∧
    IsNOFFactorizable q4Braid ∧
    (¬ IsNOFFactorizable a5Braid) ∧
    (∀ (n R : Nat) (D : NOFDecomp (tensorPow3 a5BraidSign n) R),
      intPow (11390625 : Int) n ≤ intPow (nofWeight D) 8 * intPow (11390623 : Int) n) :=
  ⟨q4Om_not_coboundary, q4Braid_nof_factorizable, a5Braid_not_nof_factorizable, a5Braid_exp_nof_lower_bound⟩

end A5SpinorWitnesses
end TetrahedralSkewBraces
