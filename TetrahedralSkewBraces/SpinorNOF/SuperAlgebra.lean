import TetrahedralSkewBraces.Topology4D.SurfaceInvariants

/-!
  TetrahedralSkewBraces/SpinorSuperAlgebra.lean

  Universal 4D Spinor-Boson Boundary Super-Algebras, Non-Linear Proof-DAG
  Odd-Spin Backbone Theorems, and Constructive 3-Body Gowers-U³ / NOF
  Exponential Lower-Bound Theory, purely in Lean 4 core
  (no Mathlib, zero sorry, zero custom axioms, zero Classical.choice,
  zero native_decide).

  Main universal theorems proved here:
  1. **Universal 4D Open-Movie Boundary Anomaly (`openMovie_boundary_anomaly`)**:
     For ANY group `G` equipped with a central-extension spinor anomaly
     `SpinorExtension G`, its conjugation Tetrahedron map `spinorT G` and
     3-cochain `spinorOmega G` universally satisfy `IsTetrahedronCocycle`
     (`spinor_isTetrahedronCocycle`), and EVERY open 4D braided-surface movie
     `M : Movie L` obeys the exact 3+1D boundary anomaly law:
       `w_M(g⁻¹ s g) ⊕ w_M(s) = ⨁_j (ω(g, z_j) ⊕ ω(g, s_j))`.
  2. **Exact Spinor Representation & Pointwise Annihilation (`Utw_mul`,
     `transferOp_intertwines_Utw`, `spinorial_vanishes_at_obstructed`)**:
     `U_tw(g)` is an exact linear group action intertwined by every open 4D
     movie, and EVERY spinorial state vanishes identically at every
     spinor-obstructed tuple (`∃ h ∈ ⋂ Z_G(s_j), ⨁_j ω(h, s_j) = true`).
  3. **ℤ/2-Graded Boson-Spinor Boundary Super-Algebra & Non-Linear Proof-DAG
     Odd-Spin Backbone Theorem (`dag_soundness_grading`, `dag_odd_spin_backbone`,
     `dag_bosonic_only_never_spinorial`, `dag_spinor_vanishes_on_obstructed`,
     `mixed_hadamard_spinor_linear`)**:
     Under arbitrary non-linear Hadamard multiplication `⊙` (including
     unrestricted repeated squaring `u ↦ u ⊙ u` and full DAG lemma reuse),
     `𝒜_0^bos ⊕ 𝒜_1^spin` forms an exact ℤ/2-graded super-algebra whose
     spinor component is strictly linear in spinors and annihilates pure
     spinor squaring. Every non-linear Proof DAG deriving a spinorial target
     must carry a directed Odd-Spin Backbone and must vanish at every
     spinor-obstructed tuple.
  4. **Constructive Integer 3-Body Gowers-U³ & Exponential NOF-Rank Lower Bound
     (`nof_factorizable_iff_D3_zero`, `abelian_braid_nof_factorizable`,
     `D3_nonzero_implies_cubeNormSum_lt`, `nof_cylinder_cauchy_schwarz_gowers`,
     `cubeNormSum_tensor`, `nof_decomp_exp_lower_bound`)**:
     Proved purely in constructive `Int` (zero real analysis, zero axioms):
     any non-NOF-factorizable `±1` phase `Φ` (`D₃(Φ) ≠ 0`) forces an explicit
     exponential 3-party NOF-rank lower bound on `Φ^{⊗ n}` for ALL `n : Nat`.
-/

namespace TetrahedralSkewBraces
namespace SpinorSuperAlgebra

/-! ## Part 1: `Bool` XOR Abelian Group & `Fin L` XOR Folding Helpers -/

instance instAbGroupOpsBool : AbGroupOps Bool where
  azero := false
  aadd := xor
  aneg := id
  aadd_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  aadd_comm a b := by cases a <;> cases b <;> rfl
  azero_add a := by cases a <;> rfl
  aadd_neg a := by cases a <;> rfl

/-- Strong induction on `Nat` purely in Lean 4 core. -/
private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  have hall : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
    | succ k ih =>
      intro n hn
      exact h n (fun m hm => ih m (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hn)))
  intro n
  exact hall (n + 1) n (Nat.lt_succ_self n)

/-- Sign homomorphism `(-1)^b : Bool → Int`. -/
def sgnBool (b : Bool) : Int :=
  if b then -1 else 1

theorem sgnBool_false : sgnBool false = 1 := rfl
theorem sgnBool_true : sgnBool true = -1 := rfl

theorem sgnBool_xor (a b : Bool) : sgnBool (xor a b) = sgnBool a * sgnBool b := by
  cases a <;> cases b <;> rfl

theorem sgnBool_mul_self (a : Bool) : sgnBool a * sgnBool a = 1 := by
  cases a <;> rfl

theorem xor_self_cancel (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_assoc4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Fold `xor` over `f 0, f 1, ..., f (n-1)`. -/
def xorRange (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (xorRange f n) (f n)

/-- Fold `xor` over `f : Fin L → Bool`. -/
def xorFin {L : Nat} (f : Fin L → Bool) : Bool :=
  xorRange (fun i => if h : i < L then f ⟨i, h⟩ else false) L

theorem xorRange_congr {f g : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : xorRange f n = xorRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem xorRange_xor (f g : Nat → Bool) (n : Nat) :
    xorRange (fun i => xor (f i) (g i)) n = xor (xorRange f n) (xorRange g n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih]
    exact xor_assoc4 _ _ _ _

theorem xorFin_xor {L : Nat} (f g : Fin L → Bool) :
    xorFin (fun j => xor (f j) (g j)) = xor (xorFin f) (xorFin g) := by
  unfold xorFin
  rw [← xorRange_xor]
  apply xorRange_congr
  intro i hi
  simp [hi]

theorem xorFin_false {L : Nat} : xorFin (L := L) (fun _ => false) = false := by
  unfold xorFin
  have h : ∀ n, xorRange (fun _ => false) n = false := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp [xorRange, ih]
  rw [xorRange_congr (g := fun _ => false) (fun i _ => by split <;> rfl)]
  exact h L

theorem xorRange_point_diff {f g : Nat → Bool} {n p : Nat} (hp : p < n)
    (hother : ∀ i, i < n → i ≠ p → f i = g i) :
    xor (xorRange f n) (xorRange g n) = xor (f p) (g p) := by
  induction n with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [xorRange]
    cases (inferInstance : Decidable (p = k)) with
    | isTrue hpk =>
      subst hpk
      have heq : xorRange f p = xorRange g p :=
        xorRange_congr (fun i hi => hother i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [heq, xor_assoc4, xor_self_cancel, Bool.false_xor]
    | isFalse hpk =>
      have hp' : p < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hp) hpk
      have hfk : f k = g k := hother k (Nat.lt_succ_self k) (fun h => hpk h.symm)
      rw [hfk, xor_assoc4, xor_self_cancel, Bool.xor_false]
      exact ih hp' (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)

theorem xorRange_upd2_diff {f g : Nat → Bool} {n p : Nat} (hp : p + 1 < n)
    (hother : ∀ i, i < n → i ≠ p → i ≠ p + 1 → f i = g i) :
    xor (xorRange f n) (xorRange g n) = xor (xor (f p) (f (p + 1))) (xor (g p) (g (p + 1))) := by
  let h : Nat → Bool := fun i => if i = p then f p else g i
  have h1 : xor (xorRange f n) (xorRange h n) = xor (f (p + 1)) (g (p + 1)) := by
    have := xorRange_point_diff (f := f) (g := h) (n := n) (p := p + 1) hp (by
      intro i hi hne
      dsimp only [h]
      cases (inferInstance : Decidable (i = p)) with
      | isTrue hip => rw [if_pos hip, hip]
      | isFalse hip => rw [if_neg hip]; exact hother i hi hip hne)
    dsimp only [h] at this
    rw [if_neg (Nat.succ_ne_self p)] at this
    exact this
  have h2 : xor (xorRange h n) (xorRange g n) = xor (f p) (g p) := by
    have := xorRange_point_diff (f := h) (g := g) (n := n) (p := p) (Nat.lt_of_succ_lt hp) (by
      intro i _ hne
      dsimp only [h]; rw [if_neg hne])
    dsimp only [h] at this
    rw [if_pos rfl] at this
    exact this
  have hcomb : xor (xorRange f n) (xorRange g n) =
      xor (xor (xorRange f n) (xorRange h n)) (xor (xorRange h n) (xorRange g n)) := by
    cases xorRange f n <;> cases xorRange h n <;> cases xorRange g n <;> rfl
  rw [hcomb, h1, h2]
  cases f p <;> cases f (p + 1) <;> cases g p <;> cases g (p + 1) <;> rfl

theorem xorRange_upd3_diff {f g : Nat → Bool} {n p : Nat} (hp : p + 2 < n)
    (hother : ∀ i, i < n → i ≠ p → i ≠ p + 1 → i ≠ p + 2 → f i = g i) :
    xor (xorRange f n) (xorRange g n) =
    xor (xor (xor (f p) (f (p + 1))) (f (p + 2)))
        (xor (xor (g p) (g (p + 1))) (g (p + 2))) := by
  let h : Nat → Bool := fun i => if i = p + 2 then f (p + 2) else g i
  have h1 : xor (xorRange f n) (xorRange h n) =
      xor (xor (f p) (f (p + 1))) (xor (g p) (g (p + 1))) := by
    have := xorRange_upd2_diff (f := f) (g := h) (n := n) (p := p) (Nat.lt_of_succ_lt hp) (by
      intro i hi h0 h1
      dsimp only [h]
      cases (inferInstance : Decidable (i = p + 2)) with
      | isTrue h2 => rw [if_pos h2, h2]
      | isFalse h2 => rw [if_neg h2]; exact hother i hi h0 h1 h2)
    have hp0 : p ≠ p + 2 := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self p) (Nat.lt_succ_self (p + 1)))
    have hp1 : p + 1 ≠ p + 2 := Nat.ne_of_lt (Nat.lt_succ_self (p + 1))
    dsimp only [h] at this
    rw [if_neg hp0, if_neg hp1] at this
    exact this
  have h2 : xor (xorRange h n) (xorRange g n) = xor (f (p + 2)) (g (p + 2)) := by
    have := xorRange_point_diff (f := h) (g := g) (n := n) (p := p + 2) hp (by
      intro i _ hne
      dsimp only [h]; rw [if_neg hne])
    dsimp only [h] at this
    rw [if_pos rfl] at this
    exact this
  have hcomb : xor (xorRange f n) (xorRange g n) =
      xor (xor (xorRange f n) (xorRange h n)) (xor (xorRange h n) (xorRange g n)) := by
    cases xorRange f n <;> cases xorRange h n <;> cases xorRange g n <;> rfl
  rw [hcomb, h1, h2]
  cases f p <;> cases f (p + 1) <;> cases f (p + 2) <;>
    cases g p <;> cases g (p + 1) <;> cases g (p + 2) <;> rfl

private theorem xorRange_split (f : Nat → Bool) (a b : Nat) :
    xorRange f (a + b) = xor (xorRange f a) (xorRange (fun i => f (a + i)) b) := by
  induction b with
  | zero => simp [xorRange]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [xorRange, ih]
    cases xorRange f a <;> cases xorRange (fun i => f (a + i)) k <;> cases f (a + k) <;> rfl

theorem xorFin_rot {L : Nat} (f : Fin L → Bool) (k : Nat) :
    xorFin (fun j : Fin L =>
      f ⟨(j.val + k) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩) =
    xorFin f := by
  cases L with
  | zero => rfl
  | succ m =>
    let L' := m + 1
    have hLpos : 0 < L' := Nat.succ_pos m
    let r := k % L'
    have hr : r < L' := Nat.mod_lt k hLpos
    let g : Nat → Bool := fun i => if h : i < L' then f ⟨i, h⟩ else false
    let grot : Nat → Bool := fun i =>
      if h : i < L' then
        f ⟨(i + k) % L', Nat.mod_lt _ hLpos⟩
      else false
    change xorRange grot L' = xorRange g L'
    have hlen : (L' - r) + r = L' := Nat.sub_add_cancel (Nat.le_of_lt hr)
    have hlen2 : r + (L' - r) = L' := by omega
    -- Split grot at (L' - r) and g at r
    have hL : xorRange grot L' =
        xor (xorRange grot (L' - r)) (xorRange (fun i => grot ((L' - r) + i)) r) := by
      have hsp := xorRange_split grot (L' - r) r
      rw [hlen] at hsp
      exact hsp
    have hR : xorRange g L' =
        xor (xorRange g r) (xorRange (fun i => g (r + i)) (L' - r)) := by
      have hsp := xorRange_split g r (L' - r)
      rw [hlen2] at hsp
      exact hsp
    rw [hL, hR]
    have hpart1 : xorRange grot (L' - r) = xorRange (fun i => g (r + i)) (L' - r) := by
      apply xorRange_congr
      intro i hi
      have hiL : i < L' := by omega
      have hriL : r + i < L' := by omega
      have hmod : (i + k) % L' = r + i := by
        have hk : k = L' * (k / L') + r := (Nat.div_add_mod k L').symm
        calc (i + k) % L'
            = (i + (L' * (k / L') + r)) % L' := by rw [← hk]
          _ = ((r + i) + L' * (k / L')) % L' := by congr 1; omega
          _ = (r + i) % L' := Nat.add_mul_mod_self_left (r + i) L' (k / L')
          _ = r + i := Nat.mod_eq_of_lt hriL
      simp only [grot, g, hiL, hriL, dite_true, hmod]
    have hpart2 : xorRange (fun i => grot ((L' - r) + i)) r = xorRange g r := by
      apply xorRange_congr
      intro i hi
      have hiL : i < L' := by omega
      have hsiL : (L' - r) + i < L' := by omega
      have hmod : ((L' - r) + i + k) % L' = i := by
        have hk : k = L' * (k / L') + r := (Nat.div_add_mod k L').symm
        calc ((L' - r) + i + k) % L'
            = ((L' - r) + i + (L' * (k / L') + r)) % L' := by rw [← hk]
          _ = (i + L' * (k / L' + 1)) % L' := by
                congr 1
                have : L' * (k / L' + 1) = L' * (k / L') + L' := Nat.mul_succ L' (k / L')
                omega
          _ = i % L' := Nat.add_mul_mod_self_left i L' (k / L' + 1)
          _ = i := Nat.mod_eq_of_lt hiL
      simp only [grot, g, hiL, hsiL, dite_true, hmod]
    rw [hpart1, hpart2, Bool.xor_comm]

/-! ## Part 2: `SpinorExtension G` & Universal 4D Boundary Anomaly Theorem -/

/-- A **4D Spinor Extension** on a group `G` consists of a group structure together
    with a `Bool`-valued conjugation anomaly `om : G → G → Bool` arising from a
    central `ℤ/2`-extension `1 → ℤ/2 → G̃ → G → 1` via `s(g)⁻¹ s(x) s(g) = (-1)^{om g x} s(g⁻¹ x g)`.
    Only TWO cocycle axioms (`om_one_left`, `om_mul_left`) are required; the 4D
    Zamolodchikov Tetrahedron 3-Cocycle Equation and Open-Movie Boundary Anomaly
    follow universally. -/
class SpinorExtension (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one
  om : G → G → Bool
  om_one_left : ∀ x : G, om one x = false
  om_mul_left : ∀ g1 g2 x : G,
    om (mul g1 g2) x = xor (om g1 x) (om g2 (mul (mul (inv g1) x) g1))

section SpinorTheory

variable {G : Type u} [SpinorExtension G]

/-- Right conjugation action `conj g x := g⁻¹ x g`. -/
def conj (g x : G) : G :=
  SpinorExtension.mul (SpinorExtension.mul (SpinorExtension.inv g) x) g

theorem inv_mul_cancel_left (a b : G) :
    SpinorExtension.mul (SpinorExtension.inv a) (SpinorExtension.mul a b) = b := by
  rw [← SpinorExtension.mul_assoc, SpinorExtension.inv_mul_cancel, SpinorExtension.one_mul]

theorem mul_inv_cancel_left (a b : G) :
    SpinorExtension.mul a (SpinorExtension.mul (SpinorExtension.inv a) b) = b := by
  rw [← SpinorExtension.mul_assoc, SpinorExtension.mul_inv_cancel, SpinorExtension.one_mul]

theorem inv_mul_eq (a b : G) :
    SpinorExtension.inv (SpinorExtension.mul a b) =
    SpinorExtension.mul (SpinorExtension.inv b) (SpinorExtension.inv a) := by
  have h : SpinorExtension.mul (SpinorExtension.mul a b)
      (SpinorExtension.mul (SpinorExtension.inv b) (SpinorExtension.inv a)) =
      SpinorExtension.one := by
    rw [SpinorExtension.mul_assoc, ← SpinorExtension.mul_assoc b,
        SpinorExtension.mul_inv_cancel, SpinorExtension.one_mul, SpinorExtension.mul_inv_cancel]
  calc SpinorExtension.inv (SpinorExtension.mul a b)
      = SpinorExtension.mul (SpinorExtension.inv (SpinorExtension.mul a b))
          SpinorExtension.one := (SpinorExtension.mul_one _).symm
    _ = SpinorExtension.mul (SpinorExtension.inv (SpinorExtension.mul a b))
          (SpinorExtension.mul (SpinorExtension.mul a b)
            (SpinorExtension.mul (SpinorExtension.inv b) (SpinorExtension.inv a))) := by rw [← h]
    _ = SpinorExtension.mul (SpinorExtension.inv b) (SpinorExtension.inv a) :=
          inv_mul_cancel_left _ _

theorem inv_inv_eq (a : G) : SpinorExtension.inv (SpinorExtension.inv a) = a := by
  calc SpinorExtension.inv (SpinorExtension.inv a)
      = SpinorExtension.mul (SpinorExtension.inv (SpinorExtension.inv a))
          (SpinorExtension.mul (SpinorExtension.inv a) a) := by
            rw [SpinorExtension.inv_mul_cancel, SpinorExtension.mul_one]
    _ = a := inv_mul_cancel_left _ _

theorem conj_one (x : G) : conj SpinorExtension.one x = x := by
  unfold conj
  have h1 : SpinorExtension.inv (SpinorExtension.one (G := G)) = SpinorExtension.one := by
    calc SpinorExtension.inv (SpinorExtension.one (G := G))
        = SpinorExtension.mul (SpinorExtension.inv SpinorExtension.one) SpinorExtension.one :=
            (SpinorExtension.mul_one _).symm
      _ = SpinorExtension.one := SpinorExtension.inv_mul_cancel _
  rw [h1, SpinorExtension.one_mul, SpinorExtension.mul_one]

theorem conj_mul (g1 g2 x : G) :
    conj (SpinorExtension.mul g1 g2) x = conj g2 (conj g1 x) := by
  unfold conj
  rw [inv_mul_eq, SpinorExtension.mul_assoc, SpinorExtension.mul_assoc,
      SpinorExtension.mul_assoc, SpinorExtension.mul_assoc, SpinorExtension.mul_assoc]

theorem conj_inv_cancel (g x : G) : conj (SpinorExtension.inv g) (conj g x) = x := by
  rw [← conj_mul, SpinorExtension.mul_inv_cancel, conj_one]

theorem conj_cancel_inv (g x : G) : conj g (conj (SpinorExtension.inv g) x) = x := by
  rw [← conj_mul, SpinorExtension.inv_mul_cancel, conj_one]

theorem conj_equiv_conj (g x y : G) :
    conj (conj g x) (conj g y) = conj g (conj x y) := by
  rw [← conj_mul, ← conj_mul]
  have h : SpinorExtension.mul g (conj g x) = SpinorExtension.mul x g := by
    unfold conj
    rw [← SpinorExtension.mul_assoc, ← SpinorExtension.mul_assoc,
        SpinorExtension.mul_inv_cancel, SpinorExtension.one_mul]
  rw [h]

/-- **Core 2-Line Cocycle Identity**: follows from `om_mul_left` alone via `x g = g (g⁻¹ x g)`. -/
theorem om_conj_cocycle (g x y : G) :
    xor (SpinorExtension.om g y) (SpinorExtension.om (conj g x) (conj g y)) =
    xor (SpinorExtension.om x y) (SpinorExtension.om g (conj x y)) := by
  have hmul : SpinorExtension.mul g (conj g x) = SpinorExtension.mul x g := by
    unfold conj
    rw [← SpinorExtension.mul_assoc, ← SpinorExtension.mul_assoc,
        SpinorExtension.mul_inv_cancel, SpinorExtension.one_mul]
  have h1 := SpinorExtension.om_mul_left g (conj g x) y
  have h2 := SpinorExtension.om_mul_left x g y
  rw [hmul] at h1
  exact h1.symm.trans h2

/-- Conjugation Tetrahedron map `T(x, y, z) = (x, x⁻¹ y x, z)`. -/
def spinorT (t : G × G × G) : G × G × G :=
  (t.1, conj t.1 t.2.1, t.2.2)

/-- Inverse conjugation Tetrahedron map `T⁻¹(u, v, w) = (u, u v u⁻¹, w)`. -/
def spinorTinv (t : G × G × G) : G × G × G :=
  (t.1, conj (SpinorExtension.inv t.1) t.2.1, t.2.2)

/-- 3-cochain `ω(x, y, z) = om x y : Bool`. -/
def spinorOmega (t : G × G × G) : Bool :=
  SpinorExtension.om t.1 t.2.1

theorem spinorT_Tinv (t : G × G × G) : spinorT (spinorTinv t) = t := by
  rcases t with ⟨u, v, w⟩
  simp only [spinorT, spinorTinv, conj_cancel_inv]

theorem spinorTinv_T (t : G × G × G) : spinorTinv (spinorT t) = t := by
  rcases t with ⟨x, y, z⟩
  simp only [spinorT, spinorTinv, conj_inv_cancel]

/-- **Universal Tetrahedron Equation** for `spinorT`. -/
theorem spinor_satisfies_TE : SatisfiesTetrahedronEq (spinorT (G := G)) := by
  intro s
  simp only [apply123, apply145, apply246, apply356, spinorT]
  congr 1
  exact conj_equiv_conj s.x1 s.x2 s.x4

/-- **Universal 4D Tetrahedron 3-Cocycle Theorem** for ANY `SpinorExtension G`:
    `spinorOmega` universally satisfies `IsTetrahedronCocycle (spinorT G) (spinorOmega G)`. -/
theorem spinor_isTetrahedronCocycle :
    IsTetrahedronCocycle (spinorT (G := G)) (spinorOmega (G := G)) := by
  intro s
  unfold teWeightLHS teWeightRHS
  change xor (xor (xor (SpinorExtension.om s.x1 s.x2) (SpinorExtension.om s.x1 s.x4))
                  (SpinorExtension.om (conj s.x1 s.x2) (conj s.x1 s.x4)))
             (SpinorExtension.om s.x3 s.x5) =
         xor (xor (xor (SpinorExtension.om s.x3 s.x5) (SpinorExtension.om s.x2 s.x4))
                  (SpinorExtension.om s.x1 (conj s.x2 s.x4)))
             (SpinorExtension.om s.x1 s.x2)
  have hc := om_conj_cocycle s.x1 s.x2 s.x4
  have hrew : xor (xor (SpinorExtension.om s.x1 s.x2) (SpinorExtension.om s.x1 s.x4))
                  (SpinorExtension.om (conj s.x1 s.x2) (conj s.x1 s.x4)) =
              xor (SpinorExtension.om s.x1 s.x2)
                  (xor (SpinorExtension.om s.x1 s.x4)
                       (SpinorExtension.om (conj s.x1 s.x2) (conj s.x1 s.x4))) := by
    cases SpinorExtension.om s.x1 s.x2 <;> cases SpinorExtension.om s.x1 s.x4 <;>
      cases SpinorExtension.om (conj s.x1 s.x2) (conj s.x1 s.x4) <;> rfl
  rw [hrew, hc]
  cases SpinorExtension.om s.x1 s.x2 <;> cases SpinorExtension.om s.x2 s.x4 <;>
    cases SpinorExtension.om s.x1 (conj s.x2 s.x4) <;> cases SpinorExtension.om s.x3 s.x5 <;> rfl

/-- Global conjugation on an `L`-strand coloring `st : Fin L → G`. -/
def conjVec {L : Nat} (g : G) (st : Fin L → G) : Fin L → G :=
  fun j => conj g (st j)

/-- Total boundary anomaly `⨁_{j : Fin L} om g (st j)`. -/
def totalOm {L : Nat} (g : G) (st : Fin L → G) : Bool :=
  xorFin (fun j => SpinorExtension.om g (st j))

theorem conjVec_one {L : Nat} (st : Fin L → G) : conjVec SpinorExtension.one st = st := by
  funext j; exact conj_one (st j)

theorem conjVec_mul {L : Nat} (g1 g2 : G) (st : Fin L → G) :
    conjVec (SpinorExtension.mul g1 g2) st = conjVec g2 (conjVec g1 st) := by
  funext j; exact conj_mul g1 g2 (st j)

theorem totalOm_one {L : Nat} (st : Fin L → G) : totalOm SpinorExtension.one st = false := by
  unfold totalOm
  have h : (fun j => SpinorExtension.om SpinorExtension.one (st j)) = (fun _ => false) := by
    funext j; exact SpinorExtension.om_one_left (st j)
  rw [h]; exact xorFin_false

theorem totalOm_mul {L : Nat} (g1 g2 : G) (st : Fin L → G) :
    totalOm (SpinorExtension.mul g1 g2) st =
    xor (totalOm g1 st) (totalOm g2 (conjVec g1 st)) := by
  unfold totalOm conjVec
  have h : (fun j => SpinorExtension.om (SpinorExtension.mul g1 g2) (st j)) =
      (fun j => xor (SpinorExtension.om g1 (st j)) (SpinorExtension.om g2 (conj g1 (st j)))) := by
    funext j; exact SpinorExtension.om_mul_left g1 g2 (st j)
  rw [h]; exact xorFin_xor _ _

private theorem upd3_conjVec {L : Nat} (g : G) (st : Fin L → G) (p : Nat) (a b c : G) :
    upd3 (conjVec g st) p (conj g a) (conj g b) (conj g c) =
    conjVec g (upd3 st p a b c) := by
  funext j
  unfold upd3 conjVec
  dsimp only
  cases (inferInstance : Decidable (j.val = p)) with
  | isTrue h0 => rw [if_pos h0, if_pos h0]
  | isFalse h0 =>
    rw [if_neg h0, if_neg h0]
    cases (inferInstance : Decidable (j.val = p + 1)) with
    | isTrue h1 => rw [if_pos h1, if_pos h1]
    | isFalse h1 =>
      rw [if_neg h1, if_neg h1]
      cases (inferInstance : Decidable (j.val = p + 2)) with
      | isTrue h2 => rw [if_pos h2, if_pos h2]
      | isFalse h2 => rw [if_neg h2, if_neg h2]

private theorem upd2_conjVec {L : Nat} (g : G) (st : Fin L → G) (p : Nat) (a b : G) :
    upd2 (conjVec g st) p (conj g a) (conj g b) =
    conjVec g (upd2 st p a b) := by
  funext j
  unfold upd2 conjVec
  dsimp only
  cases (inferInstance : Decidable (j.val = p)) with
  | isTrue h0 => rw [if_pos h0, if_pos h0]
  | isFalse h0 =>
    rw [if_neg h0, if_neg h0]
    cases (inferInstance : Decidable (j.val = p + 1)) with
    | isTrue h1 => rw [if_pos h1, if_pos h1]
    | isFalse h1 => rw [if_neg h1, if_neg h1]

theorem evalStep_conj_equiv {L : Nat} (m : Move2Braid L) (g : G) (st : Fin L → G) :
    (evalStep (spinorT (G := G)) spinorTinv spinorOmega m (conjVec g st)).1 =
    conjVec g (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1 := by
  cases m with
  | r3 p hp =>
    simp only [evalStep, spinorT, conjVec]
    rw [conj_equiv_conj]
    exact upd3_conjVec g st p (st ⟨p + 2, by omega⟩) (conj (st ⟨p, by omega⟩) (st ⟨p + 1, by omega⟩)) (st ⟨p, by omega⟩)
  | r3inv p hp =>
    simp only [evalStep, spinorTinv, conjVec]
    have hinv : conj (SpinorExtension.inv (conj g (st ⟨p + 2, by omega⟩))) (conj g (st ⟨p + 1, by omega⟩)) =
        conj g (conj (SpinorExtension.inv (st ⟨p + 2, by omega⟩)) (st ⟨p + 1, by omega⟩)) := by
      have h1 : SpinorExtension.inv (conj g (st ⟨p + 2, by omega⟩)) =
          conj g (SpinorExtension.inv (st ⟨p + 2, by omega⟩)) := by
        unfold conj
        rw [inv_mul_eq, inv_mul_eq, inv_inv_eq, SpinorExtension.mul_assoc]
      rw [h1, conj_equiv_conj]
    rw [hinv]
    exact upd3_conjVec g st p (st ⟨p + 2, by omega⟩)
      (conj (SpinorExtension.inv (st ⟨p + 2, by omega⟩)) (st ⟨p + 1, by omega⟩))
      (st ⟨p, by omega⟩)
  | swap p hp =>
    simp only [evalStep, conjVec]
    exact upd2_conjVec g st p (st ⟨p + 1, by omega⟩) (st ⟨p, by omega⟩)
  | rot k =>
    funext j; rfl

private theorem upd3_at0 {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b c : α) (hp : p < L) :
    upd3 st p a b c ⟨p, hp⟩ = a := by
  unfold upd3; dsimp only; rw [if_pos rfl]

private theorem upd3_at1 {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b c : α) (hp : p + 1 < L) :
    upd3 st p a b c ⟨p + 1, hp⟩ = b := by
  unfold upd3; dsimp only; rw [if_neg (Nat.succ_ne_self p), if_pos rfl]

private theorem upd3_at2 {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b c : α) (hp : p + 2 < L) :
    upd3 st p a b c ⟨p + 2, hp⟩ = c := by
  unfold upd3; dsimp only
  rw [if_neg (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self p) (Nat.lt_succ_self (p + 1)))),
      if_neg (Nat.succ_ne_self (p + 1)), if_pos rfl]

private theorem upd3_other {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b c : α) (j : Fin L)
    (h0 : j.val ≠ p) (h1 : j.val ≠ p + 1) (h2 : j.val ≠ p + 2) :
    upd3 st p a b c j = st j := by
  unfold upd3; rw [if_neg h0, if_neg h1, if_neg h2]

private theorem upd2_at0 {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b : α) (hp : p < L) :
    upd2 st p a b ⟨p, hp⟩ = a := by
  unfold upd2; dsimp only; rw [if_pos rfl]

private theorem upd2_at1 {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b : α) (hp : p + 1 < L) :
    upd2 st p a b ⟨p + 1, hp⟩ = b := by
  unfold upd2; dsimp only; rw [if_neg (Nat.succ_ne_self p), if_pos rfl]

private theorem upd2_other {α : Type u} {L : Nat} (st : Fin L → α) (p : Nat) (a b : α) (j : Fin L)
    (h0 : j.val ≠ p) (h1 : j.val ≠ p + 1) :
    upd2 st p a b j = st j := by
  unfold upd2; rw [if_neg h0, if_neg h1]

theorem evalStep_boundary_anomaly {L : Nat} (m : Move2Braid L) (g : G) (st : Fin L → G) :
    xor (evalStep (spinorT (G := G)) spinorTinv spinorOmega m (conjVec g st)).2
        (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).2 =
    xor (totalOm g (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1)
        (totalOm g st) := by
  cases m with
  | r3 p hp =>
    simp only [evalStep, spinorT, spinorOmega, conjVec, totalOm, xorFin]
    have hdiff := xorRange_upd3_diff
      (f := fun i => if h : i < L then SpinorExtension.om g (upd3 st p (st ⟨p + 2, by omega⟩)
          (conj (st ⟨p, by omega⟩) (st ⟨p + 1, by omega⟩)) (st ⟨p, by omega⟩) ⟨i, h⟩) else false)
      (g := fun i => if h : i < L then SpinorExtension.om g (st ⟨i, h⟩) else false)
      (n := L) (p := p) hp (by
        intro i hi h0 h1 h2
        dsimp only; rw [dif_pos hi, dif_pos hi, upd3_other st p _ _ _ ⟨i, hi⟩ h0 h1 h2])
    rw [hdiff]
    have hp0 : p < L := by omega
    have hp1 : p + 1 < L := by omega
    have hp2 : p + 2 < L := by omega
    have hu0 := upd3_at0 st p (st ⟨p + 2, hp2⟩) (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)) (st ⟨p, hp0⟩) hp0
    have hu1 := upd3_at1 st p (st ⟨p + 2, hp2⟩) (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)) (st ⟨p, hp0⟩) hp1
    have hu2 := upd3_at2 st p (st ⟨p + 2, hp2⟩) (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)) (st ⟨p, hp0⟩) hp2
    simp only [hp0, hp1, hp2, dite_true, hu0, hu1, hu2]
    have hc := om_conj_cocycle g (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)
    -- Target: om (conj g x) (conj g y) ⊕ om x y = ((om g z ⊕ om g (conj x y)) ⊕ om g x) ⊕ ((om g x ⊕ om g y) ⊕ om g z)
    have hcancel :
        xor (xor (xor (SpinorExtension.om g (st ⟨p + 2, hp2⟩))
                      (SpinorExtension.om g (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩))))
                 (SpinorExtension.om g (st ⟨p, hp0⟩)))
            (xor (xor (SpinorExtension.om g (st ⟨p, hp0⟩))
                      (SpinorExtension.om g (st ⟨p + 1, hp1⟩)))
                 (SpinorExtension.om g (st ⟨p + 2, hp2⟩))) =
        xor (SpinorExtension.om g (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)))
            (SpinorExtension.om g (st ⟨p + 1, hp1⟩)) := by
      cases SpinorExtension.om g (st ⟨p, hp0⟩) <;>
        cases SpinorExtension.om g (st ⟨p + 1, hp1⟩) <;>
        cases SpinorExtension.om g (st ⟨p + 2, hp2⟩) <;>
        cases SpinorExtension.om g (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)) <;> rfl
    rw [hcancel]
    -- From hc: om g y ⊕ om (conj g x) (conj g y) = om x y ⊕ om g (conj x y)
    -- Therefore om (conj g x) (conj g y) ⊕ om x y = om g (conj x y) ⊕ om g y
    revert hc
    cases SpinorExtension.om g (st ⟨p + 1, hp1⟩) <;>
      cases SpinorExtension.om (conj g (st ⟨p, hp0⟩)) (conj g (st ⟨p + 1, hp1⟩)) <;>
      cases SpinorExtension.om (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩) <;>
      cases SpinorExtension.om g (conj (st ⟨p, hp0⟩) (st ⟨p + 1, hp1⟩)) <;> decide
  | r3inv p hp =>
    have hp0 : p < L := by omega
    have hp1 : p + 1 < L := by omega
    have hp2 : p + 2 < L := by omega
    let u := st ⟨p + 2, hp2⟩
    let v := st ⟨p + 1, hp1⟩
    let w := st ⟨p, hp0⟩
    let y := conj (SpinorExtension.inv u) v
    have hy : conj u y = v := conj_cancel_inv u v
    have hinv_conj : conj (SpinorExtension.inv (conj g u)) (conj g v) = conj g y := by
      have h1 : SpinorExtension.inv (conj g u) = conj g (SpinorExtension.inv u) := by
        unfold conj
        rw [inv_mul_eq, inv_mul_eq, inv_inv_eq, SpinorExtension.mul_assoc]
      rw [h1, conj_equiv_conj]
    change xor (SpinorExtension.om (conj g u) (conj (SpinorExtension.inv (conj g u)) (conj g v)))
               (SpinorExtension.om u y) =
      xor (xorRange (fun i => if h : i < L then SpinorExtension.om g (upd3 st p u y w ⟨i, h⟩) else false) L)
          (xorRange (fun i => if h : i < L then SpinorExtension.om g (st ⟨i, h⟩) else false) L)
    rw [hinv_conj]
    have hdiff := xorRange_upd3_diff
      (f := fun i => if h : i < L then SpinorExtension.om g (upd3 st p u y w ⟨i, h⟩) else false)
      (g := fun i => if h : i < L then SpinorExtension.om g (st ⟨i, h⟩) else false)
      (n := L) (p := p) hp (by
        intro i hi h0 h1 h2
        dsimp only; rw [dif_pos hi, dif_pos hi, upd3_other st p u y w ⟨i, hi⟩ h0 h1 h2])
    rw [hdiff]
    have hu0 := upd3_at0 st p u y w hp0
    have hu1 := upd3_at1 st p u y w hp1
    have hu2 := upd3_at2 st p u y w hp2
    simp only [hp0, hp1, hp2, dite_true, hu0, hu1, hu2]
    change xor (SpinorExtension.om (conj g u) (conj g y)) (SpinorExtension.om u y) =
      xor (xor (xor (SpinorExtension.om g u) (SpinorExtension.om g y)) (SpinorExtension.om g w))
          (xor (xor (SpinorExtension.om g w) (SpinorExtension.om g v)) (SpinorExtension.om g u))
    have hc := om_conj_cocycle g u y
    rw [hy] at hc
    revert hc
    cases SpinorExtension.om g u <;> cases SpinorExtension.om g y <;>
      cases SpinorExtension.om g w <;> cases SpinorExtension.om g v <;>
      cases SpinorExtension.om (conj g u) (conj g y) <;> cases SpinorExtension.om u y <;> decide
  | swap p hp =>
    simp only [evalStep, AbGroupOps.azero, xor_self_cancel, totalOm, xorFin]
    have hp0 : p < L := by omega
    have hp1 : p + 1 < L := by omega
    have hdiff := xorRange_upd2_diff
      (f := fun i => if h : i < L then SpinorExtension.om g (upd2 st p (st ⟨p + 1, hp1⟩) (st ⟨p, hp0⟩) ⟨i, h⟩) else false)
      (g := fun i => if h : i < L then SpinorExtension.om g (st ⟨i, h⟩) else false)
      (n := L) (p := p) hp (by
        intro i hi h0 h1
        dsimp only; rw [dif_pos hi, dif_pos hi, upd2_other st p _ _ ⟨i, hi⟩ h0 h1])
    rw [hdiff]
    have hu0 := upd2_at0 st p (st ⟨p + 1, hp1⟩) (st ⟨p, hp0⟩) hp0
    have hu1 := upd2_at1 st p (st ⟨p + 1, hp1⟩) (st ⟨p, hp0⟩) hp1
    simp only [hp0, hp1, dite_true, hu0, hu1]
    cases SpinorExtension.om g (st ⟨p, hp0⟩) <;> cases SpinorExtension.om g (st ⟨p + 1, hp1⟩) <;> rfl
  | rot k =>
    change xor false false =
      xor (xorFin (fun j : Fin L => (fun j' : Fin L => SpinorExtension.om g (st j'))
            ⟨(j.val + k) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))
          (xorFin (fun j' : Fin L => SpinorExtension.om g (st j')))
    rw [xorFin_rot (fun j' : Fin L => SpinorExtension.om g (st j')) k]
    exact (xor_self_cancel _).symm

/-- **Universal Equivariance of Open 4D Movies** under global conjugation. -/
theorem evalMovie_conj_equiv {L : Nat} (M : Movie L) (g : G) (st : Fin L → G) :
    (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).1 =
    conjVec g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1 := by
  induction M generalizing st with
  | nil => rfl
  | cons m ms ih =>
    simp only [evalMovie]
    rw [evalStep_conj_equiv m g st, ih]

/-- **THEOREM 1 (Universal 3+1D Open-Movie Boundary Anomaly Law)**:
    For EVERY `SpinorExtension G`, EVERY strand count `L`, EVERY open 4D movie `M : Movie L`,
    EVERY coloring `st : Fin L → G`, and EVERY global gauge `g : G`:
      `w_M(g⁻¹ s g) ⊕ w_M(s) = totalOm g (M(s)) ⊕ totalOm g s`. -/
theorem openMovie_boundary_anomaly {L : Nat} (M : Movie L) (g : G) (st : Fin L → G) :
    xor (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2
        (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 =
    xor (totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1)
        (totalOm g st) := by
  induction M generalizing st with
  | nil =>
    change xor false false = xor (totalOm g st) (totalOm g st)
    exact (xor_self_cancel _).symm
  | cons m ms ih =>
    change xor (xor (evalStep (spinorT (G := G)) spinorTinv spinorOmega m (conjVec g st)).2
                    (evalMovie (spinorT (G := G)) spinorTinv spinorOmega ms
                      (evalStep (spinorT (G := G)) spinorTinv spinorOmega m (conjVec g st)).1).2)
               (xor (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).2
                    (evalMovie (spinorT (G := G)) spinorTinv spinorOmega ms
                      (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1).2) =
           xor (totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega ms
                      (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1).1)
               (totalOm g st)
    rw [evalStep_conj_equiv m g st]
    have hstep := evalStep_boundary_anomaly m g st
    have htail := ih (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1
    rw [xor_assoc4, hstep, htail]
    cases totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega ms
        (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1).1 <;>
      cases totalOm g (evalStep (spinorT (G := G)) spinorTinv spinorOmega m st).1 <;>
      cases totalOm g st <;> rfl

/-- **Corollary (Closed-Loop Gauge Invariance)**: whenever `M` closes up on `st` (`M(st) = st`),
    its 4D Boltzmann weight is strictly invariant under global conjugation. -/
theorem closedLoop_weight_conj_invariant {L : Nat} (M : Movie L) (g : G) (st : Fin L → G)
    (hclosed : (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1 = st) :
    (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2 =
    (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 := by
  have h := openMovie_boundary_anomaly M g st
  rw [hclosed, xor_self_cancel] at h
  revert h
  cases (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2 <;>
    cases (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 <;> decide

/-! ## Part 3: The Exact Linear Spinor Action `U_tw` & ℤ/2-Graded Boundary Super-Algebra -/

/-- Untwisted (bosonic) global conjugation action `U_0(g) f(s) = f(g⁻¹ s g)`. -/
def U0 {L : Nat} (g : G) (f : (Fin L → G) → Int) : (Fin L → G) → Int :=
  fun st => f (conjVec g st)

/-- 4D-twisted (spinorial) global conjugation action `U_tw(g) f(s) = (-1)^{totalOm g s} f(g⁻¹ s g)`. -/
def Utw {L : Nat} (g : G) (f : (Fin L → G) → Int) : (Fin L → G) → Int :=
  fun st => sgnBool (totalOm g st) * f (conjVec g st)

/-- Open 4D movie transfer operator `(Z_tw(M) f)(s) = (-1)^{w_M(s)} f(M(s))`. -/
def transferOp {L : Nat} (M : Movie L) (f : (Fin L → G) → Int) : (Fin L → G) → Int :=
  fun st =>
    let r := evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st
    sgnBool r.2 * f r.1

/-- **Exact Linear Representation Law**: `U_tw(1) = id` and `U_tw(g₁ g₂) = U_tw(g₁) ∘ U_tw(g₂)`. -/
theorem Utw_one {L : Nat} (f : (Fin L → G) → Int) :
    Utw (G := G) SpinorExtension.one f = f := by
  funext st
  simp only [Utw, totalOm_one, sgnBool_false, conjVec_one, Int.one_mul]

theorem Utw_mul {L : Nat} (g1 g2 : G) (f : (Fin L → G) → Int) :
    Utw (G := G) (SpinorExtension.mul g1 g2) f = Utw g1 (Utw g2 f) := by
  funext st
  simp only [Utw, totalOm_mul, sgnBool_xor, conjVec_mul, Int.mul_assoc]

/-- **Universal Intertwining Theorem**: EVERY open 4D movie transfer operator `Z_tw(M)`
    strictly commutes with `U_tw(g)` for ALL `g : G` and ALL `M : Movie L`. -/
theorem transferOp_intertwines_Utw {L : Nat} (M : Movie L) (g : G) (f : (Fin L → G) → Int) :
    transferOp M (Utw g f) = Utw g (transferOp M f) := by
  funext st
  simp only [transferOp, Utw]
  rw [evalMovie_conj_equiv M g st]
  have hanom := openMovie_boundary_anomaly M g st
  have hsign : sgnBool (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 *
      sgnBool (totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1) =
      sgnBool (totalOm g st) *
      sgnBool (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2 := by
    rw [← sgnBool_xor, ← sgnBool_xor]
    congr 1
    revert hanom
    cases (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2 <;>
      cases (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 <;>
      cases totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1 <;>
      cases totalOm g st <;> decide
  calc sgnBool (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 *
        (sgnBool (totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1) *
          f (conjVec g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1))
      = (sgnBool (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).2 *
          sgnBool (totalOm g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1)) *
          f (conjVec g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1) :=
          (Int.mul_assoc _ _ _).symm
    _ = (sgnBool (totalOm g st) *
          sgnBool (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2) *
          f (conjVec g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1) := by
          rw [hsign]
    _ = sgnBool (totalOm g st) *
        (sgnBool (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M (conjVec g st)).2 *
          f (conjVec g (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1)) :=
          Int.mul_assoc _ _ _

/-- Even (bosonic) sector `𝒜_0^bos`: untwisted `U_0`-invariant boundary states. -/
def IsBosonic (L : Nat) (f : (Fin L → G) → Int) : Prop :=
  ∀ g : G, U0 g f = f

/-- Odd (spinorial) sector `𝒜_1^spin`: 4D-twisted `U_tw`-invariant boundary states. -/
def IsSpinorial (L : Nat) (f : (Fin L → G) → Int) : Prop :=
  ∀ g : G, Utw g f = f

/-- Non-linear Hadamard (pointwise) product `f ⊙ g` (IPS / Frege multiplication). -/
def hadamard {L : Nat} (f h : (Fin L → G) → Int) : (Fin L → G) → Int :=
  fun st => f st * h st

/-- Linear combination `c₁ f + c₂ h`. -/
def linComb {L : Nat} (c1 c2 : Int) (f h : (Fin L → G) → Int) : (Fin L → G) → Int :=
  fun st => c1 * f st + c2 * h st

theorem linComb_bos {L : Nat} (c1 c2 : Int) {f h : (Fin L → G) → Int}
    (hf : IsBosonic L f) (hh : IsBosonic L h) : IsBosonic L (linComb c1 c2 f h) := by
  intro g; funext st
  have h1 := congrFun (hf g) st
  have h2 := congrFun (hh g) st
  simp only [U0, linComb] at h1 h2 ⊢
  rw [h1, h2]

theorem linComb_spin {L : Nat} (c1 c2 : Int) {f h : (Fin L → G) → Int}
    (hf : IsSpinorial L f) (hh : IsSpinorial L h) : IsSpinorial L (linComb c1 c2 f h) := by
  intro g; funext st
  have h1 := congrFun (hf g) st
  have h2 := congrFun (hh g) st
  simp only [Utw, linComb] at h1 h2 ⊢
  rw [Int.mul_add]
  have e1 : sgnBool (totalOm g st) * (c1 * f (conjVec g st)) = c1 * (sgnBool (totalOm g st) * f (conjVec g st)) := by
    rw [← Int.mul_assoc, Int.mul_comm (sgnBool _) c1, Int.mul_assoc]
  have e2 : sgnBool (totalOm g st) * (c2 * h (conjVec g st)) = c2 * (sgnBool (totalOm g st) * h (conjVec g st)) := by
    rw [← Int.mul_assoc, Int.mul_comm (sgnBool _) c2, Int.mul_assoc]
  rw [e1, e2, h1, h2]

/-- **Exact ℤ/2-Graded Super-Algebra Closure under Non-Linear Hadamard Product (`⊙`)**:
    `𝒜_0 ⊙ 𝒜_0 ⊆ 𝒜_0`, `𝒜_0 ⊙ 𝒜_1 ⊆ 𝒜_1`, `𝒜_1 ⊙ 𝒜_0 ⊆ 𝒜_1`, `𝒜_1 ⊙ 𝒜_1 ⊆ 𝒜_0`. -/
theorem hadamard_bos_bos {L : Nat} {f h : (Fin L → G) → Int}
    (hf : IsBosonic L f) (hh : IsBosonic L h) : IsBosonic L (hadamard f h) := by
  intro g; funext st
  have h1 := congrFun (hf g) st; have h2 := congrFun (hh g) st
  simp only [U0, hadamard] at h1 h2 ⊢; rw [h1, h2]

theorem hadamard_bos_spin {L : Nat} {f h : (Fin L → G) → Int}
    (hf : IsBosonic L f) (hh : IsSpinorial L h) : IsSpinorial L (hadamard f h) := by
  intro g; funext st
  have h1 := congrFun (hf g) st; have h2 := congrFun (hh g) st
  simp only [U0, Utw, hadamard] at h1 h2 ⊢
  calc sgnBool (totalOm g st) * (f (conjVec g st) * h (conjVec g st))
      = f (conjVec g st) * (sgnBool (totalOm g st) * h (conjVec g st)) := by
          rw [← Int.mul_assoc, Int.mul_comm (sgnBool _) (f _), Int.mul_assoc]
    _ = f st * h st := by rw [h1, h2]

theorem hadamard_spin_bos {L : Nat} {f h : (Fin L → G) → Int}
    (hf : IsSpinorial L f) (hh : IsBosonic L h) : IsSpinorial L (hadamard f h) := by
  intro g; funext st
  have h1 := congrFun (hf g) st; have h2 := congrFun (hh g) st
  simp only [U0, Utw, hadamard] at h1 h2 ⊢
  rw [← Int.mul_assoc, h1, h2]

theorem hadamard_spin_spin {L : Nat} {f h : (Fin L → G) → Int}
    (hf : IsSpinorial L f) (hh : IsSpinorial L h) : IsBosonic L (hadamard f h) := by
  intro g; funext st
  have h1 := congrFun (hf g) st; have h2 := congrFun (hh g) st
  simp only [U0, Utw, hadamard] at h1 h2 ⊢
  let sg := sgnBool (totalOm g st)
  let fv := f (conjVec g st)
  let hv := h (conjVec g st)
  calc fv * hv
      = (sg * sg) * (fv * hv) := by rw [sgnBool_mul_self, Int.one_mul]
    _ = sg * (sg * (fv * hv)) := Int.mul_assoc _ _ _
    _ = sg * ((sg * fv) * hv) := by rw [← Int.mul_assoc sg fv hv]
    _ = sg * ((fv * sg) * hv) := by rw [Int.mul_comm sg fv]
    _ = sg * (fv * (sg * hv)) := by rw [Int.mul_assoc fv sg hv]
    _ = (sg * fv) * (sg * hv) := (Int.mul_assoc _ _ _).symm
    _ = f st * h st := by rw [h1, h2]

/-- Open 4D movies preserve the spinorial sector `𝒜_1^spin`. -/
theorem transferOp_preserves_spinorial {L : Nat} (M : Movie L) {f : (Fin L → G) → Int}
    (hf : IsSpinorial L f) : IsSpinorial L (transferOp M f) := by
  intro g
  rw [← transferOp_intertwines_Utw, hf g]

/-- Untwisted open 4D movie transfer preserves the bosonic sector `𝒜_0^bos`. -/
def transferOpUntwisted {L : Nat} (M : Movie L) (f : (Fin L → G) → Int) : (Fin L → G) → Int :=
  fun st => f (evalMovie (spinorT (G := G)) spinorTinv spinorOmega M st).1

theorem transferOpUntwisted_preserves_bosonic {L : Nat} (M : Movie L) {f : (Fin L → G) → Int}
    (hf : IsBosonic L f) : IsBosonic L (transferOpUntwisted M f) := by
  intro g; funext st
  simp only [U0, transferOpUntwisted]
  rw [evalMovie_conj_equiv M g st]
  exact congrFun (hf g) _

/-- **Universal Spinor-Linearity of Non-Linear Multiplication**:
    For any mixed states `u = u₀ + u₁`, `w = w₀ + w₁` in `𝒜_0^bos ⊕ 𝒜_1^spin`,
    their non-linear Hadamard product splits into a bosonic part `u₀⊙w₀ + u₁⊙w₁`
    and a spinorial part `u₀⊙w₁ + u₁⊙w₀` which is STRICTLY LINEAR in spinors
    (and pure spinor squaring `u₁ ⊙ u₁` is 100% bosonic). -/
theorem mixed_hadamard_spinor_linear {L : Nat} {u0 u1 w0 w1 : (Fin L → G) → Int}
    (hu0 : IsBosonic L u0) (hu1 : IsSpinorial L u1)
    (hw0 : IsBosonic L w0) (hw1 : IsSpinorial L w1) :
    let bosPart := linComb 1 1 (hadamard u0 w0) (hadamard u1 w1)
    let spinPart := linComb 1 1 (hadamard u0 w1) (hadamard u1 w0)
    IsBosonic L bosPart ∧ IsSpinorial L spinPart ∧
    hadamard (linComb 1 1 u0 u1) (linComb 1 1 w0 w1) = linComb 1 1 bosPart spinPart := by
  refine ⟨linComb_bos 1 1 (hadamard_bos_bos hu0 hw0) (hadamard_spin_spin hu1 hw1),
          linComb_spin 1 1 (hadamard_bos_spin hu0 hw1) (hadamard_spin_bos hu1 hw0), ?_⟩
  funext st
  simp only [hadamard, linComb, Int.one_mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- A tuple `st : Fin L → G` is **spinor-obstructed** if there exists a common
    centralizer `h ∈ ⋂_j Z_G(st j)` with ODD total anomaly `totalOm h st = true`. -/
def IsObstructedTuple (L : Nat) (st : Fin L → G) : Prop :=
  ∃ h : G, conjVec h st = st ∧ totalOm h st = true

/-- **Universal Pointwise Spinor-Annihilation Theorem**:
    EVERY spinorial state `f ∈ 𝒜_1^spin` vanishes identically at EVERY
    spinor-obstructed tuple `st`. -/
theorem spinorial_vanishes_at_obstructed {L : Nat} {f : (Fin L → G) → Int}
    (hf : IsSpinorial L f) {st : Fin L → G} (hobs : IsObstructedTuple L st) :
    f st = 0 := by
  rcases hobs with ⟨h, hfix, hanom⟩
  have heq := congrFun (hf h) st
  simp only [Utw, hfix, hanom, sgnBool_true] at heq
  omega

/-- **Exact Boson-Spinor Disjointness** at every obstructed tuple. -/
theorem bosonic_and_spinorial_zero_at_obstructed {L : Nat} {f : (Fin L → G) → Int}
    (_hb : IsBosonic L f) (hs : IsSpinorial L f) {st : Fin L → G}
    (hobs : IsObstructedTuple L st) : f st = 0 :=
  spinorial_vanishes_at_obstructed hs hobs

/-! ## Part 4: Universal Non-Linear Proof-DAG & Odd-Spin Backbone Theorem -/

/-- A gate at index `k` in a **Non-Linear 4D Cobordism Proof DAG** on `L` strands.
    Crucially, `had i1 i2` allows **unrestricted non-linear Hadamard multiplication**
    and **repeated squaring** (`i1 = i2`) with full DAG lemma reuse across all earlier nodes `< k`. -/
inductive DAGGate (G : Type u) [SpinorExtension G] (L : Nat) (k : Nat) where
  | leafBos  (f : (Fin L → G) → Int) (hf : IsBosonic L f) : DAGGate G L k
  | leafSpin (f : (Fin L → G) → Int) (hf : IsSpinorial L f) : DAGGate G L k
  | add      (c1 c2 : Int) (i1 i2 : Fin k) : DAGGate G L k
  | had      (i1 i2 : Fin k) : DAGGate G L k
  | movie    (M : Movie L) (i1 : Fin k) : DAGGate G L k

/-- A well-typed `ℤ/2`-graded Non-Linear 4D Proof DAG of size `N`. -/
structure GradedDAG (G : Type u) [SpinorExtension G] (L : Nat) (N : Nat) where
  gate   : (i : Fin N) → DAGGate G L i.val
  parity : Fin N → Bool
  valid  : ∀ i : Fin N, match gate i with
    | .leafBos _ _ => parity i = false
    | .leafSpin _ _ => parity i = true
    | .add _ _ i1 i2 =>
        let j1 : Fin N := ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩
        let j2 : Fin N := ⟨i2.val, Nat.lt_trans i2.isLt i.isLt⟩
        parity j1 = parity i ∧ parity j2 = parity i
    | .had i1 i2 =>
        let j1 : Fin N := ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩
        let j2 : Fin N := ⟨i2.val, Nat.lt_trans i2.isLt i.isLt⟩
        parity i = xor (parity j1) (parity j2)
    | .movie _ i1 =>
        let j1 : Fin N := ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩
        parity i = parity j1

/-- Semantic evaluation of node `i` in a `GradedDAG` (by well-founded recursion on `i.val`). -/
def dagEvalAt {L N : Nat} (D : GradedDAG G L N) : (i : Nat) → (hi : i < N) → (Fin L → G) → Int
  | i, hi =>
    match D.gate ⟨i, hi⟩ with
    | .leafBos f _ => f
    | .leafSpin f _ => f
    | .add c1 c2 i1 i2 =>
        linComb c1 c2 (dagEvalAt D i1.val (Nat.lt_trans i1.isLt hi))
                      (dagEvalAt D i2.val (Nat.lt_trans i2.isLt hi))
    | .had i1 i2 =>
        hadamard (dagEvalAt D i1.val (Nat.lt_trans i1.isLt hi))
                 (dagEvalAt D i2.val (Nat.lt_trans i2.isLt hi))
    | .movie M i1 =>
        if D.parity ⟨i, hi⟩ then
          transferOp M (dagEvalAt D i1.val (Nat.lt_trans i1.isLt hi))
        else
          transferOpUntwisted M (dagEvalAt D i1.val (Nat.lt_trans i1.isLt hi))
termination_by i => i

/-- Evaluate node `i : Fin N` in `D`. -/
def dagEval {L N : Nat} (D : GradedDAG G L N) (i : Fin N) : (Fin L → G) → Int :=
  dagEvalAt D i.val i.isLt

private theorem dag_soundness_aux {L N : Nat} (D : GradedDAG G L N) :
    ∀ (i : Nat) (hi : i < N),
      (D.parity ⟨i, hi⟩ = false → IsBosonic L (dagEvalAt D i hi)) ∧
      (D.parity ⟨i, hi⟩ = true  → IsSpinorial L (dagEvalAt D i hi)) := by
  refine nat_strong_ind (fun k ih => ?_)
  intro hk
  have hval := D.valid ⟨k, hk⟩
  unfold dagEvalAt
  cases hg : D.gate ⟨k, hk⟩ with
  | leafBos f hf =>
    rw [hg] at hval; dsimp only at hval ⊢
    exact ⟨fun _ => hf, fun ht => by rw [hval] at ht; cases ht⟩
  | leafSpin f hf =>
    rw [hg] at hval; dsimp only at hval ⊢
    exact ⟨fun hf0 => (by rw [hval] at hf0; cases hf0), fun _ => hf⟩
  | add c1 c2 i1 i2 =>
    rw [hg] at hval; dsimp only at hval ⊢
    rcases hval with ⟨hp1, hp2⟩
    have h1 := ih i1.val i1.isLt (Nat.lt_trans i1.isLt hk)
    have h2 := ih i2.val i2.isLt (Nat.lt_trans i2.isLt hk)
    constructor
    · intro hf0
      exact linComb_bos c1 c2 (h1.1 (hp1.trans hf0)) (h2.1 (hp2.trans hf0))
    · intro ht
      exact linComb_spin c1 c2 (h1.2 (hp1.trans ht)) (h2.2 (hp2.trans ht))
  | had i1 i2 =>
    rw [hg] at hval; dsimp only at hval ⊢
    have h1 := ih i1.val i1.isLt (Nat.lt_trans i1.isLt hk)
    have h2 := ih i2.val i2.isLt (Nat.lt_trans i2.isLt hk)
    constructor
    · intro hf0
      rw [hf0] at hval
      cases hp1 : D.parity ⟨i1.val, Nat.lt_trans i1.isLt hk⟩ <;>
        cases hp2 : D.parity ⟨i2.val, Nat.lt_trans i2.isLt hk⟩
      · exact hadamard_bos_bos (h1.1 hp1) (h2.1 hp2)
      · rw [hp1, hp2] at hval; cases hval
      · rw [hp1, hp2] at hval; cases hval
      · exact hadamard_spin_spin (h1.2 hp1) (h2.2 hp2)
    · intro ht
      rw [ht] at hval
      cases hp1 : D.parity ⟨i1.val, Nat.lt_trans i1.isLt hk⟩ <;>
        cases hp2 : D.parity ⟨i2.val, Nat.lt_trans i2.isLt hk⟩
      · rw [hp1, hp2] at hval; cases hval
      · exact hadamard_bos_spin (h1.1 hp1) (h2.2 hp2)
      · exact hadamard_spin_bos (h1.2 hp1) (h2.1 hp2)
      · rw [hp1, hp2] at hval; cases hval
  | movie M i1 =>
    rw [hg] at hval; dsimp only at hval ⊢
    have h1 := ih i1.val i1.isLt (Nat.lt_trans i1.isLt hk)
    constructor
    · intro hf0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      exact transferOpUntwisted_preserves_bosonic M (h1.1 (hval.symm.trans hf0))
    · intro ht
      simp only [ht, ↓reduceIte]
      exact transferOp_preserves_spinorial M (h1.2 (hval.symm.trans ht))

/-- **THEOREM 2A (Non-Linear Proof-DAG Grading Soundness)**:
    For ANY non-linear DAG `D` of ANY size `N` (with unrestricted repeated squaring),
    even-parity nodes evaluate into `𝒜_0^bos` and odd-parity nodes into `𝒜_1^spin`. -/
theorem dag_soundness_grading {L N : Nat} (D : GradedDAG G L N) (i : Fin N) :
    (D.parity i = false → IsBosonic L (dagEval D i)) ∧
    (D.parity i = true  → IsSpinorial L (dagEval D i)) :=
  dag_soundness_aux D i.val i.isLt

/-- Predicate: a DAG uses ONLY bosonic (classical/untwisted) axioms. -/
def BosonicLeavesOnly {L N : Nat} (D : GradedDAG G L N) : Prop :=
  ∀ i : Fin N, match D.gate i with
    | .leafSpin _ _ => False
    | _ => True

/-- **THEOREM 2B (Zero Bosonic Reachability)**:
    NO non-linear Proof DAG of ANY size `N` built solely from bosonic axioms can
    ever produce an odd-parity (spinorial) node. -/
theorem dag_bosonic_only_never_spinorial {L N : Nat} (D : GradedDAG G L N)
    (hbos : BosonicLeavesOnly D) (i : Fin N) : D.parity i = false := by
  have haux : ∀ (k : Nat) (hk : k < N), D.parity ⟨k, hk⟩ = false := by
    refine nat_strong_ind (fun m ih => ?_)
    intro hm
    have hval := D.valid ⟨m, hm⟩
    have hbl := hbos ⟨m, hm⟩
    cases hg : D.gate ⟨m, hm⟩ with
    | leafBos _ _ => rw [hg] at hval; dsimp only at hval; exact hval
    | leafSpin _ _ => rw [hg] at hbl; exact False.elim hbl
    | add _ _ i1 _ =>
      rw [hg] at hval; dsimp only at hval
      exact hval.1.symm.trans (ih i1.val i1.isLt (Nat.lt_trans i1.isLt hm))
    | had i1 i2 =>
      rw [hg] at hval; dsimp only at hval
      rw [hval, ih i1.val i1.isLt (Nat.lt_trans i1.isLt hm),
          ih i2.val i2.isLt (Nat.lt_trans i2.isLt hm)]
      rfl
    | movie _ i1 =>
      rw [hg] at hval; dsimp only at hval
      exact hval.trans (ih i1.val i1.isLt (Nat.lt_trans i1.isLt hm))
  exact haux i.val i.isLt

/-- A directed **Odd-Spin Backbone** from a spinorial axiom leaf to node `r` inside a
    non-linear Proof DAG `D`: every node along the backbone has odd parity (`true`),
    and at every non-linear multiplication gate `had` along the backbone, the sibling
    input is strictly bosonic (`false`) — so pure-spinor squaring never enters the backbone. -/
inductive OddSpinBackbone {L N : Nat} (D : GradedDAG G L N) : Fin N → Prop where
  | leaf (i : Fin N) (f : (Fin L → G) → Int) (hf : IsSpinorial L f)
      (hg : D.gate i = .leafSpin f hf) : OddSpinBackbone D i
  | addLeft (i : Fin N) (c1 c2 : Int) (i1 i2 : Fin i.val)
      (hg : D.gate i = .add c1 c2 i1 i2)
      (hsub : OddSpinBackbone D ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩) : OddSpinBackbone D i
  | hadLeft (i : Fin N) (i1 i2 : Fin i.val)
      (hg : D.gate i = .had i1 i2)
      (hsub : OddSpinBackbone D ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩)
      (hsib : D.parity ⟨i2.val, Nat.lt_trans i2.isLt i.isLt⟩ = false) : OddSpinBackbone D i
  | hadRight (i : Fin N) (i1 i2 : Fin i.val)
      (hg : D.gate i = .had i1 i2)
      (hsib : D.parity ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩ = false)
      (hsub : OddSpinBackbone D ⟨i2.val, Nat.lt_trans i2.isLt i.isLt⟩) : OddSpinBackbone D i
  | movieStep (i : Fin N) (M : Movie L) (i1 : Fin i.val)
      (hg : D.gate i = .movie M i1)
      (hsub : OddSpinBackbone D ⟨i1.val, Nat.lt_trans i1.isLt i.isLt⟩) : OddSpinBackbone D i

/-- **THEOREM 2C (Non-Linear Proof-DAG Odd-Spin Backbone Theorem)**:
    Every spinorial-parity node `r` in ANY non-linear 4D Proof DAG `D` (of arbitrary
    size and depth, with arbitrary repeated squaring) admits an `OddSpinBackbone D r`. -/
theorem dag_odd_spin_backbone {L N : Nat} (D : GradedDAG G L N) (r : Fin N)
    (hr : D.parity r = true) : OddSpinBackbone D r := by
  have haux : ∀ (k : Nat) (hk : k < N), D.parity ⟨k, hk⟩ = true → OddSpinBackbone D ⟨k, hk⟩ := by
    refine nat_strong_ind (fun m ih => ?_)
    intro hm hpm
    have hval := D.valid ⟨m, hm⟩
    cases hg : D.gate ⟨m, hm⟩ with
    | leafBos _ _ =>
      rw [hg] at hval; dsimp only at hval; rw [hval] at hpm; cases hpm
    | leafSpin f hf =>
      exact .leaf ⟨m, hm⟩ f hf hg
    | add c1 c2 i1 i2 =>
      rw [hg] at hval; dsimp only at hval
      exact .addLeft ⟨m, hm⟩ c1 c2 i1 i2 hg
        (ih i1.val i1.isLt (Nat.lt_trans i1.isLt hm) (hval.1.trans hpm))
    | had i1 i2 =>
      rw [hg] at hval; dsimp only at hval
      rw [hpm] at hval
      cases hp1 : D.parity ⟨i1.val, Nat.lt_trans i1.isLt hm⟩ <;>
        cases hp2 : D.parity ⟨i2.val, Nat.lt_trans i2.isLt hm⟩
      · rw [hp1, hp2] at hval; cases hval
      · exact .hadRight ⟨m, hm⟩ i1 i2 hg hp1
          (ih i2.val i2.isLt (Nat.lt_trans i2.isLt hm) hp2)
      · exact .hadLeft ⟨m, hm⟩ i1 i2 hg
          (ih i1.val i1.isLt (Nat.lt_trans i1.isLt hm) hp1) hp2
      · rw [hp1, hp2] at hval; cases hval
    | movie M i1 =>
      rw [hg] at hval; dsimp only at hval
      exact .movieStep ⟨m, hm⟩ M i1 hg
        (ih i1.val i1.isLt (Nat.lt_trans i1.isLt hm) (hval.symm.trans hpm))
  exact haux r.val r.isLt hr

/-- **THEOREM 2D (Non-Linear DAG Spinor-Obstruction Soundness)**:
    For ANY non-linear Proof DAG `D` of ANY size `N` (even with unrestricted bosonic
    repeated squaring), any spinorial-parity node vanishes identically at EVERY
    spinor-obstructed tuple `st`. -/
theorem dag_spinor_vanishes_on_obstructed {L N : Nat} (D : GradedDAG G L N) (r : Fin N)
    (hr : D.parity r = true) {st : Fin L → G} (hobs : IsObstructedTuple L st) :
    dagEval D r st = 0 :=
  spinorial_vanishes_at_obstructed ((dag_soundness_grading D r).2 hr) hobs

end SpinorTheory

/-! ## Part 5: Constructive Integer 3-Body Gowers-U³ & Exponential NOF-Rank Lower Bound -/

section GowersNOF

/-- Discrete 3rd-order Gowers cube derivative `D₃(φ)` of a 3-variable `Bool` phase `φ`. -/
def D3 {X Y Z : Type u} (φ : X → Y → Z → Bool)
    (x0 x1 : X) (y0 y1 : Y) (z0 z1 : Z) : Bool :=
  xor (xor (xor (φ x0 y0 z0) (φ x0 y0 z1)) (xor (φ x0 y1 z0) (φ x0 y1 z1)))
      (xor (xor (φ x1 y0 z0) (φ x1 y0 z1)) (xor (φ x1 y1 z0) (φ x1 y1 z1)))

/-- Predicate: `φ(x, y, z)` factors as a single 3-party NOF cylinder intersection
    `fA(y, z) ⊕ fB(x, z) ⊕ fC(x, y)`. -/
def IsNOFFactorizable {X Y Z : Type u} (φ : X → Y → Z → Bool) : Prop :=
  ∃ (fA : Y → Z → Bool) (fB : X → Z → Bool) (fC : X → Y → Bool),
    ∀ x y z, φ x y z = xor (xor (fA y z) (fB x z)) (fC x y)

private theorem bool8_D3_recover (a b c d e f g h : Bool)
    (h0 : xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) = false) :
    a = xor (xor (xor e (xor f (xor g h))) (xor c d)) b := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> cases h0 <;> rfl

/-- **THEOREM 3A (Universal 3-Party NOF Factorization Equivalence)**:
    For ANY non-empty types `X, Y, Z` and ANY 3-variable phase `φ : X → Y → Z → Bool`,
    `IsNOFFactorizable φ ↔ ∀ x0 x1 y0 y1 z0 z1, D3 φ x0 x1 y0 y1 z0 z1 = false`. -/
theorem nof_factorizable_iff_D3_zero {X Y Z : Type u}
    (xBase : X) (yBase : Y) (zBase : Z) (φ : X → Y → Z → Bool) :
    IsNOFFactorizable φ ↔ ∀ x0 x1 y0 y1 z0 z1, D3 φ x0 x1 y0 y1 z0 z1 = false := by
  constructor
  · rintro ⟨fA, fB, fC, hφ⟩ x0 x1 y0 y1 z0 z1
    unfold D3
    simp only [hφ]
    cases fA y0 z0 <;> cases fA y0 z1 <;> cases fA y1 z0 <;> cases fA y1 z1 <;>
      cases fB x0 z0 <;> cases fB x0 z1 <;> cases fB x1 z0 <;> cases fB x1 z1 <;>
      cases fC x0 y0 <;> cases fC x0 y1 <;> cases fC x1 y0 <;> cases fC x1 y1 <;> rfl
  · intro hD3
    refine ⟨fun y z => xor (φ xBase y z) (xor (φ xBase y zBase) (xor (φ xBase yBase z) (φ xBase yBase zBase))),
            fun x z => xor (φ x yBase z) (φ x yBase zBase),
            fun x y => φ x y zBase, ?_⟩
    intro x y z
    exact bool8_D3_recover (φ x y z) (φ x y zBase) (φ x yBase z) (φ x yBase zBase)
      (φ xBase y z) (φ xBase y zBase) (φ xBase yBase z) (φ xBase yBase zBase)
      (hD3 x xBase y yBase z zBase)

/-- **THEOREM 3B (Universal Abelian Collapse)**:
    Whenever conjugation is trivial (`∀ x y, conjOp x y = y`), ANY 2-triple-point
    composed 4D braid phase `φ(x, y, z) = om x y ⊕ om (conjOp x y) z` is
    100% 3-party NOF-factorizable (`IsNOFFactorizable`). -/
theorem abelian_braid_nof_factorizable {G : Type u} (om : G → G → Bool)
    (conjOp : G → G → G) (hab : ∀ x y, conjOp x y = y) :
    IsNOFFactorizable (fun x y z => xor (om x y) (om (conjOp x y) z)) := by
  refine ⟨fun y z => om y z, fun _ _ => false, fun x y => om x y, ?_⟩
  intro x y z
  dsimp only
  rw [hab x y]
  cases om x y <;> cases om y z <;> rfl

/-! ### Constructive Integer Summation & Cauchy–Schwarz over `Fin n` -/

/-- Exact integer sum `∑_{i : Fin n} f i`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_zero {n : Nat} : sumFin (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_const {n : Nat} (c : Int) : sumFin (n := n) (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    have hnat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact Int.add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact Int.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using this

theorem sumFin_sq_expand {n : Nat} (f : Fin n → Int) :
    sumFin f * sumFin f = sumFin (fun i => sumFin (fun j => f i * f j)) := by
  calc sumFin f * sumFin f
      = sumFin (fun i => f i * sumFin f) := (sumFin_mul_right f (sumFin f)).symm
    _ = sumFin (fun i => sumFin (fun j => f i * f j)) := by
          apply sumFin_congr; intro i; exact (sumFin_mul_left (f i) f).symm

/-- **Constructive Integer Cauchy–Schwarz Inequality** over `Fin n`:
    `(∑_i a_i b_i)^2 ≤ (∑_i a_i^2) * (∑_i b_i^2)`. -/
theorem cauchy_schwarz_fin {n : Nat} (a b : Fin n → Int) :
    sumFin (fun i => a i * b i) * sumFin (fun i => a i * b i) ≤
    sumFin (fun i => a i * a i) * sumFin (fun i => b i * b i) := by
  have hnonneg : 0 ≤ sumFin (fun i => sumFin (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => sq_nonneg _))
  have hexp : sumFin (fun i => sumFin (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumFin (fun i => a i * a i) * sumFin (fun j => b j * b j) -
           sumFin (fun i => a i * b i) * sumFin (fun j => a j * b j)) := by
    have hpt : ∀ i j : Fin n,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) +
        (-(2 * ((a i * b i) * (a j * b j)))) := by
      intro i j
      have h1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
        calc (a i * b j) * (a i * b j)
            = a i * (b j * (a i * b j)) := Int.mul_assoc _ _ _
          _ = a i * ((a i * b j) * b j) := by rw [Int.mul_comm (b j) (a i * b j)]
          _ = a i * (a i * (b j * b j)) := by rw [Int.mul_assoc]
          _ = (a i * a i) * (b j * b j) := (Int.mul_assoc _ _ _).symm
      have h2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
        calc (a j * b i) * (a j * b i)
            = a j * (b i * (a j * b i)) := Int.mul_assoc _ _ _
          _ = a j * ((a j * b i) * b i) := by rw [Int.mul_comm (b i) (a j * b i)]
          _ = a j * (a j * (b i * b i)) := by rw [Int.mul_assoc]
          _ = (a j * a j) * (b i * b i) := (Int.mul_assoc _ _ _).symm
      have h3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
        calc (a i * b j) * (a j * b i)
            = a i * (b j * (a j * b i)) := Int.mul_assoc _ _ _
          _ = a i * (b j * (b i * a j)) := by rw [Int.mul_comm (a j) (b i)]
          _ = a i * ((b j * b i) * a j) := by rw [← Int.mul_assoc (b j)]
          _ = a i * ((b i * b j) * a j) := by rw [Int.mul_comm (b j) (b i)]
          _ = a i * (b i * (b j * a j)) := by rw [Int.mul_assoc (b i)]
          _ = (a i * b i) * (b j * a j) := (Int.mul_assoc _ _ _).symm
          _ = (a i * b i) * (a j * b j) := by rw [Int.mul_comm (b j) (a j)]
      have h4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
        rw [Int.mul_comm, h3]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4]
      omega
    have hsum1 : sumFin (fun i => sumFin (fun j => (a i * a i) * (b j * b j))) =
        sumFin (fun i => a i * a i) * sumFin (fun j => b j * b j) := by
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro i; exact sumFin_mul_left _ _
    have hsum2 : sumFin (fun i => sumFin (fun j => (a j * a j) * (b i * b i))) =
        sumFin (fun i => a i * a i) * sumFin (fun j => b j * b j) := by
      rw [sumFin_swap]
      exact hsum1
    have hsum3 : sumFin (fun i => sumFin (fun j => -(2 * ((a i * b i) * (a j * b j))))) =
        -(2 * (sumFin (fun i => a i * b i) * sumFin (fun j => a j * b j))) := by
      have hneg : ∀ i j : Fin n, -(2 * ((a i * b i) * (a j * b j))) = (-2) * ((a i * b i) * (a j * b j)) := by
        intro i j; omega
      have h3a : sumFin (fun i => sumFin (fun j => -(2 * ((a i * b i) * (a j * b j))))) =
          (-2) * sumFin (fun i => sumFin (fun j => (a i * b i) * (a j * b j))) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        exact hneg i j
      rw [h3a, ← sumFin_sq_expand]
      omega
    have hsum12 : sumFin (fun i => sumFin (fun j =>
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) +
        (-(2 * ((a i * b i) * (a j * b j)))))) =
        (sumFin (fun i => sumFin (fun j => (a i * a i) * (b j * b j))) +
         sumFin (fun i => sumFin (fun j => (a j * a j) * (b i * b i)))) +
        sumFin (fun i => sumFin (fun j => -(2 * ((a i * b i) * (a j * b j))))) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i
      rw [← sumFin_add, ← sumFin_add]
    calc sumFin (fun i => sumFin (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)))
        = sumFin (fun i => sumFin (fun j =>
            ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) +
            (-(2 * ((a i * b i) * (a j * b j)))))) := by
              apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact hpt i j
      _ = (sumFin (fun i => sumFin (fun j => (a i * a i) * (b j * b j))) +
           sumFin (fun i => sumFin (fun j => (a j * a j) * (b i * b i)))) +
          sumFin (fun i => sumFin (fun j => -(2 * ((a i * b i) * (a j * b j))))) := hsum12
      _ = 2 * (sumFin (fun i => a i * a i) * sumFin (fun j => b j * b j) -
               sumFin (fun i => a i * b i) * sumFin (fun j => a j * b j)) := by
            rw [hsum1, hsum2, hsum3]; omega
  rw [hexp] at hnonneg
  omega

private theorem nat_lt_of_mul_lt_mul_right {a b n : Nat} (h : a * n < b * n) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => absurd h (Nat.not_lt_of_le (Nat.mul_le_mul_right n hge))

private theorem nat_div_lt_of_lt_mul_constructive {k m n : Nat} (h : k < m * n) : k / n < m := by
  have h1 : n * (k / n) ≤ k := Nat.le.intro (Nat.div_add_mod k n)
  have h2 : (k / n) * n < m * n :=
    Nat.lt_of_le_of_lt (Nat.mul_comm n (k / n) ▸ h1) h
  exact nat_lt_of_mul_lt_mul_right h2

/-- Safe first coordinate `k / n : Fin m` of a product index `k : Fin (m * n)`. -/
def finFst {m n : Nat} (k : Fin (m * n)) : Fin m :=
  ⟨k.val / n, nat_div_lt_of_lt_mul_constructive k.isLt⟩

/-- Safe second coordinate `k % n : Fin n` of a product index `k : Fin (m * n)`. -/
def finSnd {m n : Nat} (k : Fin (m * n)) : Fin n :=
  ⟨k.val % n, Nat.mod_lt k.val (Nat.pos_of_ne_zero (by
    intro hn; subst hn; simp at k; exact Nat.not_lt_zero _ k.isLt))⟩

/-- Bijection `Fin m × Fin n ≃ Fin (m * n)` via `finFst` and `finSnd`. -/
theorem sumFin2_eq_sumFinProd {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i : Fin m => sumFin (fun j : Fin n => f i j)) =
    sumFin (fun k : Fin (m * n) => f (finFst k) (finSnd k)) := by
  cases n with
  | zero =>
    have hm0 : m * 0 = 0 := Nat.mul_zero m
    have hL : sumFin (fun i : Fin m => sumFin (fun j : Fin 0 => f i j)) = 0 := by
      have h0 : (fun i : Fin m => sumFin (fun j : Fin 0 => f i j)) = (fun _ => 0) := by
        funext i; rfl
      rw [h0]; exact sumFin_zero
    have hR : sumFin (fun k : Fin (m * 0) => f (finFst k) (finSnd k)) = 0 := by
      have hcast : ∀ (a : Nat) (ha : a = 0) (g : Fin a → Int), sumFin g = 0 := by
        intro a ha g; subst ha; rfl
      exact hcast (m * 0) hm0 _
    rw [hL, hR]
  | succ n' =>
    let N := n' + 1
    have hNpos : 0 < N := Nat.succ_pos n'
    induction m with
    | zero =>
      have hcast : ∀ (a : Nat) (ha : a = 0) (g : Fin a → Int), sumFin g = 0 := by
        intro a ha g; subst ha; rfl
      change 0 = sumFin (fun k : Fin (0 * N) => f (finFst k) (finSnd k))
      exact (hcast (0 * N) (Nat.zero_mul N) _).symm
    | succ m' ih =>
      have hsplit : ∀ (p q : Nat) (g : Fin (p + q) → Int),
          sumFin g =
          sumFin (fun i : Fin p => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
          sumFin (fun j : Fin q => g ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) := by
        intro p q
        induction q with
        | zero => intro g; simp [sumFin]
        | succ q' ihq =>
          intro g
          have h1 := ihq (fun t : Fin (p + q') => g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
          change sumFin (fun t : Fin (p + q') => g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) +
                 g ⟨p + q', Nat.lt_succ_self _⟩ = _
          rw [h1]
          simp only [sumFin]
          omega
      have hcast : ∀ (a b : Nat) (hab : a = b) (g1 : Fin a → Int) (g2 : Fin b → Int),
          (∀ (x : Nat) (h1 : x < a) (h2 : x < b), g1 ⟨x, h1⟩ = g2 ⟨x, h2⟩) →
          sumFin g1 = sumFin g2 := by
        intro a b hab g1 g2 heq
        subst hab
        exact sumFin_congr (fun i => heq i.val i.isLt i.isLt)
      change sumFin (fun i : Fin m' => sumFin (fun j : Fin N => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
             sumFin (fun j : Fin N => f ⟨m', Nat.lt_succ_self m'⟩ j) =
             sumFin (fun k : Fin ((m' + 1) * N) => f (finFst k) (finSnd k))
      rw [hcast ((m' + 1) * N) (m' * N + N) (Nat.succ_mul m' N) _
          (fun k : Fin (m' * N + N) =>
            f (finFst ⟨k.val, (Nat.succ_mul m' N).symm ▸ k.isLt⟩)
              (finSnd ⟨k.val, (Nat.succ_mul m' N).symm ▸ k.isLt⟩))
          (fun _ _ _ => rfl)]
      rw [hsplit (m' * N) N]
      congr 1
      · rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
        apply sumFin_congr; intro k
        rfl
      · apply sumFin_congr
        intro j
        have hdiv : (m' * N + j.val) / N = m' := by
          rw [Nat.mul_comm m' N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (m' * N + j.val) % N = j.val := by
          rw [Nat.mul_comm m' N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [finFst, finSnd]
        congr 1
        · exact Fin.ext hdiv.symm
        · exact Fin.ext hmod.symm

/-- Cauchy–Schwarz over a 2D sum `Fin m × Fin n`. -/
theorem cauchy_schwarz_fin2 {m n : Nat} (a b : Fin m → Fin n → Int) :
    (sumFin (fun i => sumFin (fun j => a i j * b i j))) *
    (sumFin (fun i => sumFin (fun j => a i j * b i j))) ≤
    (sumFin (fun i => sumFin (fun j => a i j * a i j))) *
    (sumFin (fun i => sumFin (fun j => b i j * b i j))) := by
  rw [sumFin2_eq_sumFinProd (fun i j => a i j * b i j),
      sumFin2_eq_sumFinProd (fun i j => a i j * a i j),
      sumFin2_eq_sumFinProd (fun i j => b i j * b i j)]
  exact cauchy_schwarz_fin _ _

/-- Exact 3-party Gowers cube-norm sum `𝒩_{□₃}(Φ)` over `Fin nx × Fin ny × Fin nz`:
    `∑_{x₀,x₁,y₀,y₁} (∑_z Φ(x₀,y₀,z)Φ(x₁,y₀,z)Φ(x₀,y₁,z)Φ(x₁,y₁,z))²`. -/
def cubeNormSum {nx ny nz : Nat} (Φ : Fin nx → Fin ny → Fin nz → Int) : Int :=
  sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 =>
    let s := sumFin (fun z => Φ x0 y0 z * Φ x1 y0 z * Φ x0 y1 z * Φ x1 y1 z)
    s * s))))

theorem cubeNormSum_nonneg {nx ny nz : Nat} (Φ : Fin nx → Fin ny → Fin nz → Int) :
    0 ≤ cubeNormSum Φ :=
  sumFin_nonneg fun _ => sumFin_nonneg fun _ => sumFin_nonneg fun _ => sumFin_nonneg fun _ => sq_nonneg _

/-- Equivalent 6-fold expanded form of `cubeNormSum Φ` as a sum over all `n_x² n_y² n_z²` cubes. -/
theorem cubeNormSum_eq_sum6 {nx ny nz : Nat} (Φ : Fin nx → Fin ny → Fin nz → Int) :
    cubeNormSum Φ =
    sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 =>
      sumFin (fun z0 => sumFin (fun z1 =>
        (Φ x0 y0 z0 * Φ x1 y0 z0 * Φ x0 y1 z0 * Φ x1 y1 z0) *
        (Φ x0 y0 z1 * Φ x1 y0 z1 * Φ x0 y1 z1 * Φ x1 y1 z1))))))) := by
  unfold cubeNormSum
  apply sumFin_congr; intro x0
  apply sumFin_congr; intro x1
  apply sumFin_congr; intro y0
  apply sumFin_congr; intro y1
  exact sumFin_sq_expand _

/-- For a `Bool` phase `φ`, `cubeNormSum (sgnBool ∘ φ)` equals `∑_{cubes} sgnBool (D3 φ ...)`. -/
theorem cubeNormSum_bool_eq_D3 {nx ny nz : Nat} (φ : Fin nx → Fin ny → Fin nz → Bool) :
    cubeNormSum (fun x y z => sgnBool (φ x y z)) =
    sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 =>
      sumFin (fun z0 => sumFin (fun z1 => sgnBool (D3 φ x0 x1 y0 y1 z0 z1))))))) := by
  rw [cubeNormSum_eq_sum6]
  apply sumFin_congr; intro x0
  apply sumFin_congr; intro x1
  apply sumFin_congr; intro y0
  apply sumFin_congr; intro y1
  apply sumFin_congr; intro z0
  apply sumFin_congr; intro z1
  unfold D3
  cases φ x0 y0 z0 <;> cases φ x0 y0 z1 <;> cases φ x0 y1 z0 <;> cases φ x0 y1 z1 <;>
    cases φ x1 y0 z0 <;> cases φ x1 y0 z1 <;> cases φ x1 y1 z0 <;> cases φ x1 y1 z1 <;> rfl

/-- Helper: if `f ≤ 1` everywhere and `f p = -1` at one point, `sumFin f + 2 ≤ n`. -/
private theorem sumFin_le_sub_two {n : Nat} {f : Fin n → Int} (hle : ∀ i, f i ≤ 1)
    {p : Fin n} (hp : f p = -1) : sumFin f + 2 ≤ (n : Int) := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    simp only [sumFin]
    have hnat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hnat]
    by_cases hpk : p.val = k
    · have hpeq : p = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hpk
      rw [hpeq] at hp
      have hrest : sumFin (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ (k : Int) := by
        have := sumFin_le_sumFin (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (g := fun _ : Fin k => (1 : Int)) (fun i => hle _)
        rw [sumFin_const, Int.mul_one] at this; exact this
      omega
    · have hp' : p.val < k := by omega
      have hsub := ih (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hle _) (p := ⟨p.val, hp'⟩) hp
      have hlast := hle ⟨k, Nat.lt_succ_self k⟩
      omega

/-- **THEOREM 3C (Strict Cube-Norm Gap from a Single `D₃ ≠ 0` Witness)**:
    If a 3-variable `Bool` phase `φ` has EVEN ONE 6-tuple with `D3 φ x0 x1 y0 y1 z0 z1 = true`,
    then `cubeNormSum (sgnBool ∘ φ) + 2 ≤ (nx * ny * nz)^2` — strictly below the trivial ceiling! -/
theorem D3_nonzero_implies_cubeNormSum_lt {nx ny nz : Nat}
    (φ : Fin nx → Fin ny → Fin nz → Bool)
    {x0 x1 : Fin nx} {y0 y1 : Fin ny} {z0 z1 : Fin nz}
    (hw : D3 φ x0 x1 y0 y1 z0 z1 = true) :
    cubeNormSum (fun x y z => sgnBool (φ x y z)) + 2 ≤
    ((nx : Int) * (ny : Int) * (nz : Int)) * ((nx : Int) * (ny : Int) * (nz : Int)) := by
  rw [cubeNormSum_bool_eq_D3]
  have hbound : ∀ (n : Nat) (f : Fin n → Int) (B : Int), (∀ i, f i ≤ B) → sumFin f ≤ (n : Int) * B := by
    intro n f B h
    have := sumFin_le_sumFin (f := f) (g := fun _ => B) h
    rw [sumFin_const] at this; exact this
  have hstep : ∀ (n : Nat) (f : Fin n → Int) (B : Int) (p : Fin n),
      (∀ i, f i ≤ B) → f p + 2 ≤ B → sumFin f + 2 ≤ (n : Int) * B := by
    intro n f B p hle hp
    induction n with
    | zero => exact Fin.elim0 p
    | succ k ih =>
      simp only [sumFin]
      have hnat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hnat, Int.add_mul, Int.one_mul]
      by_cases hpk : p.val = k
      · have hpeq : p = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hpk
        rw [hpeq] at hp
        have hr := hbound k (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) B (fun i => hle _)
        omega
      · have hp' : p.val < k := by omega
        have hr := ih (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨p.val, hp'⟩
          (fun i => hle _) hp
        have hlast := hle ⟨k, Nat.lt_succ_self k⟩
        omega
  have hle0 : ∀ a0 a1 b0 b1 c0 c1, sgnBool (D3 φ a0 a1 b0 b1 c0 c1) ≤ 1 := by
    intro a0 a1 b0 b1 c0 c1; cases D3 φ a0 a1 b0 b1 c0 c1 <;> decide
  have h1 : sumFin (fun c1 => sgnBool (D3 φ x0 x1 y0 y1 z0 c1)) + 2 ≤ (nz : Int) :=
    sumFin_le_sub_two (hle0 x0 x1 y0 y1 z0) (by rw [hw]; rfl)
  have hle1 : ∀ a0 a1 b0 b1 c0, sumFin (fun c1 => sgnBool (D3 φ a0 a1 b0 b1 c0 c1)) ≤ (nz : Int) := by
    intro a0 a1 b0 b1 c0
    have := hbound nz (fun c1 => sgnBool (D3 φ a0 a1 b0 b1 c0 c1)) 1 (hle0 a0 a1 b0 b1 c0)
    simpa [Int.mul_one] using this
  have h2 := hstep nz (fun c0 => sumFin (fun c1 => sgnBool (D3 φ x0 x1 y0 y1 c0 c1))) (nz : Int) z0 (hle1 x0 x1 y0 y1) h1
  have hle2 : ∀ a0 a1 b0 b1, sumFin (fun c0 => sumFin (fun c1 => sgnBool (D3 φ a0 a1 b0 b1 c0 c1))) ≤ (nz : Int) * (nz : Int) :=
    fun a0 a1 b0 b1 => hbound nz _ (nz : Int) (hle1 a0 a1 b0 b1)
  have h3 := hstep ny _ ((nz : Int) * (nz : Int)) y1 (hle2 x0 x1 y0) h2
  have hle3 : ∀ a0 a1 b0, sumFin (fun b1 => sumFin (fun c0 => sumFin (fun c1 => sgnBool (D3 φ a0 a1 b0 b1 c0 c1)))) ≤ (ny : Int) * ((nz : Int) * (nz : Int)) :=
    fun a0 a1 b0 => hbound ny _ _ (hle2 a0 a1 b0)
  have h4 := hstep ny _ ((ny : Int) * ((nz : Int) * (nz : Int))) y0 (hle3 x0 x1) h3
  have hle4 : ∀ a0 a1, sumFin (fun b0 => sumFin (fun b1 => sumFin (fun c0 => sumFin (fun c1 => sgnBool (D3 φ a0 a1 b0 b1 c0 c1))))) ≤ (ny : Int) * ((ny : Int) * ((nz : Int) * (nz : Int))) :=
    fun a0 a1 => hbound ny _ _ (hle3 a0 a1)
  have h5 := hstep nx _ ((ny : Int) * ((ny : Int) * ((nz : Int) * (nz : Int)))) x1 (hle4 x0) h4
  have hle5 : ∀ a0, sumFin (fun a1 => sumFin (fun b0 => sumFin (fun b1 => sumFin (fun c0 => sumFin (fun c1 => sgnBool (D3 φ a0 a1 b0 b1 c0 c1)))))) ≤ (nx : Int) * ((ny : Int) * ((ny : Int) * ((nz : Int) * (nz : Int)))) :=
    fun a0 => hbound nx _ _ (hle4 a0)
  have h6 := hstep nx _ ((nx : Int) * ((ny : Int) * ((ny : Int) * ((nz : Int) * (nz : Int))))) x0 hle5 h5
  have heq : (nx : Int) * ((nx : Int) * ((ny : Int) * ((ny : Int) * ((nz : Int) * (nz : Int))))) =
      ((nx : Int) * (ny : Int) * (nz : Int)) * ((nx : Int) * (ny : Int) * (nz : Int)) := by
    let a : Int := nx; let b : Int := ny; let c : Int := nz
    have hm2 : ∀ u v : Int, (u * u) * (v * v) = (u * v) * (u * v) := by
      intro u v
      calc (u * u) * (v * v)
          = u * (u * (v * v)) := Int.mul_assoc _ _ _
        _ = u * ((u * v) * v) := by rw [← Int.mul_assoc u v v]
        _ = u * ((v * u) * v) := by rw [Int.mul_comm u v]
        _ = u * (v * (u * v)) := by rw [Int.mul_assoc v u v]
        _ = (u * v) * (u * v) := (Int.mul_assoc _ _ _).symm
    calc a * (a * (b * (b * (c * c))))
        = (a * a) * ((b * b) * (c * c)) := by rw [← Int.mul_assoc a a, ← Int.mul_assoc b b]
      _ = ((a * a) * (b * b)) * (c * c) := (Int.mul_assoc _ _ _).symm
      _ = ((a * b) * (a * b)) * (c * c) := by rw [hm2 a b]
      _ = (a * b * c) * (a * b * c) := hm2 (a * b) c
  rw [← heq]; exact h6

/-- Helper: integer power `x^k`. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow x k * x

theorem intPow_nonneg {x : Int} (hx : 0 ≤ x) (k : Nat) : 0 ≤ intPow x k := by
  induction k with
  | zero => change (0 : Int) ≤ 1; omega
  | succ m ih => exact Int.mul_nonneg ih hx

theorem intPow_mul (x y : Int) (k : Nat) : intPow (x * y) k = intPow x k * intPow y k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [intPow, ih]
    calc (intPow x m * intPow y m) * (x * y)
        = intPow x m * (intPow y m * (x * y)) := Int.mul_assoc _ _ _
      _ = intPow x m * ((intPow y m * x) * y) := by rw [← Int.mul_assoc (intPow y m)]
      _ = intPow x m * ((x * intPow y m) * y) := by rw [Int.mul_comm (intPow y m) x]
      _ = intPow x m * (x * (intPow y m * y)) := by rw [Int.mul_assoc x]
      _ = (intPow x m * x) * (intPow y m * y) := (Int.mul_assoc _ _ _).symm

theorem intPow_add (x : Int) (a b : Nat) : intPow x (a + b) = intPow x a * intPow x b := by
  induction b with
  | zero => simp [intPow]
  | succ m ih => rw [Nat.add_succ]; simp only [intPow, ih, Int.mul_assoc]

theorem intPow_le_intPow {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) (k : Nat) :
    intPow x k ≤ intPow y k := by
  induction k with
  | zero => exact Int.le_refl 1
  | succ m ih =>
    simp only [intPow]
    have hy : 0 ≤ y := Int.le_trans hx hxy
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih hx)
      (Int.mul_le_mul_of_nonneg_left hxy (intPow_nonneg hy m))

/-- Helper: `(a * b) ≤ (c * d)` for non-negative `a ≤ c` and `b ≤ d`. -/
private theorem mul_le_mul_nn {a b c d : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    a * b ≤ c * d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hac hb)
    (Int.mul_le_mul_of_nonneg_left hbd (Int.le_trans ha hac))

/-- **THEOREM 3D (Constructive Integer Cauchy–Schwarz–Gowers Inequality — ZERO Real Analysis!)**:
    For ANY finite dimensions `nx, ny, nz`, ANY integer tensor `Φ`, and ANY 3-party NOF
    cylinder `fA(y,z) * fB(x,z) * fC(x,y)` with `fA², fB², fC² ≤ 1`:
      `(∑_{x,y,z} Φ(x,y,z) fA(y,z) fB(x,z) fC(x,y))^8 ≤ (nx * ny * nz)^6 * cubeNormSum Φ`. -/
theorem nof_cylinder_cauchy_schwarz_gowers {nx ny nz : Nat}
    (Φ : Fin nx → Fin ny → Fin nz → Int)
    (fA : Fin ny → Fin nz → Int) (hfA : ∀ y z, fA y z * fA y z ≤ 1)
    (fB : Fin nx → Fin nz → Int) (hfB : ∀ x z, fB x z * fB x z ≤ 1)
    (fC : Fin nx → Fin ny → Int) (hfC : ∀ x y, fC x y * fC x y ≤ 1) :
    let S := sumFin (fun x => sumFin (fun y => sumFin (fun z =>
      Φ x y z * fA y z * fB x z * fC x y)))
    intPow S 8 ≤ intPow ((nx : Int) * (ny : Int) * (nz : Int)) 6 * cubeNormSum Φ := by
  intro S
  -- Step 1: Eliminate fA(y, z) via Cauchy–Schwarz on (y, z)
  let G1 : Fin ny → Fin nz → Int := fun y z =>
    sumFin (fun x => Φ x y z * fB x z * fC x y)
  have hS_eq : S = sumFin (fun y => sumFin (fun z => fA y z * G1 y z)) := by
    change sumFin (fun x => sumFin (fun y => sumFin (fun z => Φ x y z * fA y z * fB x z * fC x y))) = _
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    rw [sumFin_swap]
    apply sumFin_congr; intro z
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro x
    calc Φ x y z * fA y z * fB x z * fC x y
        = (fA y z * Φ x y z) * fB x z * fC x y := by rw [Int.mul_comm (Φ x y z) (fA y z)]
      _ = fA y z * (Φ x y z * fB x z * fC x y) := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  have hsumA : sumFin (fun y => sumFin (fun z => fA y z * fA y z)) ≤ (ny : Int) * (nz : Int) := by
    have h1 := sumFin_le_sumFin (f := fun y => sumFin (fun z => fA y z * fA y z))
      (g := fun _ => (nz : Int)) (fun y => by
        have := sumFin_le_sumFin (f := fun z => fA y z * fA y z) (g := fun _ => (1 : Int)) (hfA y)
        rw [sumFin_const, Int.mul_one] at this; exact this)
    rw [sumFin_const] at h1; exact h1
  let Q1 : Int := sumFin (fun y => sumFin (fun z => G1 y z * G1 y z))
  have hQ1_nn : 0 ≤ Q1 := sumFin_nonneg fun _ => sumFin_nonneg fun _ => sq_nonneg _
  have hStep1 : S * S ≤ ((ny : Int) * (nz : Int)) * Q1 := by
    rw [hS_eq]
    exact Int.le_trans (cauchy_schwarz_fin2 fA G1) (Int.mul_le_mul_of_nonneg_right hsumA hQ1_nn)
  -- Expand Q1 over (x0, x1) and pull out fB(x0,z)*fB(x1,z)
  let G2 : Fin nx → Fin nx → Fin nz → Int := fun x0 x1 z =>
    sumFin (fun y => Φ x0 y z * Φ x1 y z * fC x0 y * fC x1 y)
  have hQ1_eq : Q1 = sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z =>
      (fB x0 z * fB x1 z) * G2 x0 x1 z))) := by
    have h0 : Q1 = sumFin (fun y => sumFin (fun z =>
        sumFin (fun x0 => sumFin (fun x1 =>
          (Φ x0 y z * fB x0 z * fC x0 y) * (Φ x1 y z * fB x1 z * fC x1 y))))) := by
      unfold Q1; apply sumFin_congr; intro y; apply sumFin_congr; intro z; exact sumFin_sq_expand _
    rw [h0]
    -- Reorder sums: y, z, x0, x1 -> x0, x1, z, y
    have hsw1 : ∀ y, sumFin (fun z => sumFin (fun x0 => sumFin (fun x1 =>
        (Φ x0 y z * fB x0 z * fC x0 y) * (Φ x1 y z * fB x1 z * fC x1 y)))) =
        sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z =>
          (Φ x0 y z * fB x0 z * fC x0 y) * (Φ x1 y z * fB x1 z * fC x1 y)))) := by
      intro y
      rw [sumFin_swap]
      apply sumFin_congr; intro x0
      exact sumFin_swap _
    rw [sumFin_congr hsw1]
    rw [sumFin_swap]
    apply sumFin_congr; intro x0
    rw [sumFin_swap]
    apply sumFin_congr; intro x1
    rw [sumFin_swap]
    apply sumFin_congr; intro z
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro y
    -- Algebra: (Φ0 * B0 * C0) * (Φ1 * B1 * C1) = (B0 * B1) * (Φ0 * Φ1 * C0 * C1)
    let p0 := Φ x0 y z; let p1 := Φ x1 y z
    let b0 := fB x0 z; let b1 := fB x1 z
    let c0 := fC x0 y; let c1 := fC x1 y
    calc (p0 * b0 * c0) * (p1 * b1 * c1)
        = ((p0 * b0) * c0) * ((p1 * b1) * c1) := rfl
      _ = ((b0 * p0) * c0) * ((b1 * p1) * c1) := by rw [Int.mul_comm p0 b0, Int.mul_comm p1 b1]
      _ = (b0 * (p0 * c0)) * (b1 * (p1 * c1)) := by rw [Int.mul_assoc b0, Int.mul_assoc b1]
      _ = b0 * ((p0 * c0) * (b1 * (p1 * c1))) := Int.mul_assoc _ _ _
      _ = b0 * (b1 * ((p0 * c0) * (p1 * c1))) := by
            rw [← Int.mul_assoc (p0 * c0), Int.mul_comm (p0 * c0) b1, Int.mul_assoc b1]
      _ = (b0 * b1) * ((p0 * c0) * (p1 * c1)) := (Int.mul_assoc _ _ _).symm
      _ = (b0 * b1) * (p0 * p1 * c0 * c1) := by
            congr 1
            calc (p0 * c0) * (p1 * c1)
                = p0 * (c0 * (p1 * c1)) := Int.mul_assoc _ _ _
              _ = p0 * ((c0 * p1) * c1) := by rw [← Int.mul_assoc c0]
              _ = p0 * ((p1 * c0) * c1) := by rw [Int.mul_comm c0 p1]
              _ = ((p0 * p1) * c0) * c1 := by rw [← Int.mul_assoc p0, ← Int.mul_assoc p0]
  -- Step 2: Eliminate fB(x0, z) * fB(x1, z) via Cauchy–Schwarz on ((x0, x1), z)
  let Q2 : Int := sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z => G2 x0 x1 z * G2 x0 x1 z)))
  have hQ2_nn : 0 ≤ Q2 := sumFin_nonneg fun _ => sumFin_nonneg fun _ => sumFin_nonneg fun _ => sq_nonneg _
  have hStep2 : Q1 * Q1 ≤ ((nx : Int) * (nx : Int) * (nz : Int)) * Q2 := by
    rw [hQ1_eq]
    have hcs : (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z => (fB x0 z * fB x1 z) * G2 x0 x1 z)))) *
               (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z => (fB x0 z * fB x1 z) * G2 x0 x1 z)))) ≤
               (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z => (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z))))) * Q2 := by
      -- Flatten (x0, x1) into Fin (nx * nx) using sumFin2_eq_sumFinProd!
      rw [sumFin2_eq_sumFinProd (fun x0 x1 => sumFin (fun z => (fB x0 z * fB x1 z) * G2 x0 x1 z)),
          sumFin2_eq_sumFinProd (fun x0 x1 => sumFin (fun z => (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z)))]
      unfold Q2
      rw [sumFin2_eq_sumFinProd (fun x0 x1 => sumFin (fun z => G2 x0 x1 z * G2 x0 x1 z))]
      exact cauchy_schwarz_fin2 _ _
    have hsumB : sumFin (fun x0 => sumFin (fun x1 => sumFin (fun z =>
        (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z)))) ≤ (nx : Int) * (nx : Int) * (nz : Int) := by
      have hptB : ∀ x0 x1 z, (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z) ≤ 1 := by
        intro x0 x1 z
        have h1 : (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z) = (fB x0 z * fB x0 z) * (fB x1 z * fB x1 z) := by
          calc (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z)
              = fB x0 z * (fB x1 z * (fB x0 z * fB x1 z)) := Int.mul_assoc _ _ _
            _ = fB x0 z * ((fB x1 z * fB x0 z) * fB x1 z) := by rw [← Int.mul_assoc (fB x1 z)]
            _ = fB x0 z * ((fB x0 z * fB x1 z) * fB x1 z) := by rw [Int.mul_comm (fB x1 z) (fB x0 z)]
            _ = (fB x0 z * fB x0 z) * (fB x1 z * fB x1 z) := by rw [Int.mul_assoc (fB x0 z), ← Int.mul_assoc]
        rw [h1]
        have := mul_le_mul_nn (sq_nonneg (fB x0 z)) (sq_nonneg (fB x1 z)) (hfB x0 z) (hfB x1 z)
        simpa using this
      have h1 : ∀ x0 x1, sumFin (fun z => (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z)) ≤ (nz : Int) := by
        intro x0 x1
        have := sumFin_le_sumFin (g := fun _ : Fin nz => (1 : Int)) (hptB x0 x1)
        rw [sumFin_const, Int.mul_one] at this; exact this
      have h2 : ∀ x0, sumFin (fun x1 => sumFin (fun z => (fB x0 z * fB x1 z) * (fB x0 z * fB x1 z))) ≤ (nx : Int) * (nz : Int) := by
        intro x0
        have := sumFin_le_sumFin (g := fun _ : Fin nx => (nz : Int)) (h1 x0)
        rw [sumFin_const] at this; exact this
      have h3 := sumFin_le_sumFin (g := fun _ : Fin nx => (nx : Int) * (nz : Int)) h2
      rw [sumFin_const, ← Int.mul_assoc] at h3; exact h3
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hsumB hQ2_nn)
  -- Expand Q2 over (y0, y1) and pull out fC(x0,y0)fC(x1,y0)fC(x0,y1)fC(x1,y1)
  let G3 : Fin nx → Fin nx → Fin ny → Fin ny → Int := fun x0 x1 y0 y1 =>
    sumFin (fun z => Φ x0 y0 z * Φ x1 y0 z * Φ x0 y1 z * Φ x1 y1 z)
  let F3 : Fin nx → Fin nx → Fin ny → Fin ny → Int := fun x0 x1 y0 y1 =>
    fC x0 y0 * fC x1 y0 * fC x0 y1 * fC x1 y1
  have hQ2_eq : Q2 = sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 =>
      F3 x0 x1 y0 y1 * G3 x0 x1 y0 y1)))) := by
    unfold Q2
    apply sumFin_congr; intro x0
    apply sumFin_congr; intro x1
    have h0 : sumFin (fun z => G2 x0 x1 z * G2 x0 x1 z) =
        sumFin (fun z => sumFin (fun y0 => sumFin (fun y1 =>
          (Φ x0 y0 z * Φ x1 y0 z * fC x0 y0 * fC x1 y0) *
          (Φ x0 y1 z * Φ x1 y1 z * fC x0 y1 * fC x1 y1)))) := by
      apply sumFin_congr; intro z; exact sumFin_sq_expand _
    rw [h0, sumFin_swap]
    apply sumFin_congr; intro y0
    rw [sumFin_swap]
    apply sumFin_congr; intro y1
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro z
    let p00 := Φ x0 y0 z; let p10 := Φ x1 y0 z; let p01 := Φ x0 y1 z; let p11 := Φ x1 y1 z
    let c00 := fC x0 y0; let c10 := fC x1 y0; let c01 := fC x0 y1; let c11 := fC x1 y1
    change (p00 * p10 * c00 * c10) * (p01 * p11 * c01 * c11) =
           (c00 * c10 * c01 * c11) * (p00 * p10 * p01 * p11)
    let P0 := p00 * p10; let P1 := p01 * p11
    let C0 := c00 * c10; let C1 := c01 * c11
    have hL : p00 * p10 * c00 * c10 = P0 * C0 := Int.mul_assoc P0 c00 c10
    have hR : p01 * p11 * c01 * c11 = P1 * C1 := Int.mul_assoc P1 c01 c11
    have hC : c00 * c10 * c01 * c11 = C0 * C1 := Int.mul_assoc C0 c01 c11
    have hP : p00 * p10 * p01 * p11 = P0 * P1 := Int.mul_assoc P0 p01 p11
    rw [hL, hR, hC, hP]
    calc (P0 * C0) * (P1 * C1)
        = (C0 * P0) * (C1 * P1) := by rw [Int.mul_comm P0 C0, Int.mul_comm P1 C1]
      _ = C0 * (P0 * (C1 * P1)) := Int.mul_assoc _ _ _
      _ = C0 * ((P0 * C1) * P1) := by rw [← Int.mul_assoc P0]
      _ = C0 * ((C1 * P0) * P1) := by rw [Int.mul_comm P0 C1]
      _ = (C0 * C1) * (P0 * P1) := by rw [Int.mul_assoc C1, ← Int.mul_assoc]
  -- Step 3: Eliminate F3 via Cauchy–Schwarz on ((x0, x1), (y0, y1))
  have hStep3 : Q2 * Q2 ≤ ((nx : Int) * (nx : Int) * ((ny : Int) * (ny : Int))) * cubeNormSum Φ := by
    rw [hQ2_eq]
    have hcs : (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 => F3 x0 x1 y0 y1 * G3 x0 x1 y0 y1))))) *
               (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 => F3 x0 x1 y0 y1 * G3 x0 x1 y0 y1))))) ≤
               (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 => F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1))))) *
               cubeNormSum Φ := by
      have hflat : ∀ (H : Fin nx → Fin nx → Fin ny → Fin ny → Int),
          sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 => H x0 x1 y0 y1)))) =
          sumFin (fun p : Fin (nx * nx) => sumFin (fun q : Fin (ny * ny) =>
            H (finFst p) (finSnd p) (finFst q) (finSnd q))) := by
        intro H
        rw [sumFin2_eq_sumFinProd (fun x0 x1 => sumFin (fun y0 => sumFin (fun y1 => H x0 x1 y0 y1)))]
        apply sumFin_congr; intro p
        exact sumFin2_eq_sumFinProd _
      rw [hflat (fun x0 x1 y0 y1 => F3 x0 x1 y0 y1 * G3 x0 x1 y0 y1),
          hflat (fun x0 x1 y0 y1 => F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1)]
      change _ ≤ _ * (sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 => G3 x0 x1 y0 y1 * G3 x0 x1 y0 y1)))))
      rw [hflat (fun x0 x1 y0 y1 => G3 x0 x1 y0 y1 * G3 x0 x1 y0 y1)]
      exact cauchy_schwarz_fin2 _ _
    have hsumC : sumFin (fun x0 => sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 =>
        F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1)))) ≤ (nx : Int) * (nx : Int) * ((ny : Int) * (ny : Int)) := by
      have hptC : ∀ x0 x1 y0 y1, F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1 ≤ 1 := by
        intro x0 x1 y0 y1
        have hsq2 : ∀ u v : Int, u * u ≤ 1 → v * v ≤ 1 → (u * v) * (u * v) ≤ 1 := by
          intro u v hu hv
          have heq : (u * v) * (u * v) = (u * u) * (v * v) := by
            calc (u * v) * (u * v)
                = u * (v * (u * v)) := Int.mul_assoc _ _ _
              _ = u * ((v * u) * v) := by rw [← Int.mul_assoc v]
              _ = u * ((u * v) * v) := by rw [Int.mul_comm v u]
              _ = (u * u) * (v * v) := by rw [Int.mul_assoc u, ← Int.mul_assoc]
          rw [heq]
          simpa using mul_le_mul_nn (sq_nonneg u) (sq_nonneg v) hu hv
        exact hsq2 _ _ (hsq2 _ _ (hsq2 _ _ (hfC x0 y0) (hfC x1 y0)) (hfC x0 y1)) (hfC x1 y1)
      have h1 : ∀ x0 x1 y0, sumFin (fun y1 => F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1) ≤ (ny : Int) := by
        intro x0 x1 y0
        have := sumFin_le_sumFin (g := fun _ : Fin ny => (1 : Int)) (hptC x0 x1 y0)
        rw [sumFin_const, Int.mul_one] at this; exact this
      have h2 : ∀ x0 x1, sumFin (fun y0 => sumFin (fun y1 => F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1)) ≤ (ny : Int) * (ny : Int) := by
        intro x0 x1
        have := sumFin_le_sumFin (g := fun _ : Fin ny => (ny : Int)) (h1 x0 x1)
        rw [sumFin_const] at this; exact this
      have h3 : ∀ x0, sumFin (fun x1 => sumFin (fun y0 => sumFin (fun y1 => F3 x0 x1 y0 y1 * F3 x0 x1 y0 y1))) ≤ (nx : Int) * ((ny : Int) * (ny : Int)) := by
        intro x0
        have := sumFin_le_sumFin (g := fun _ : Fin nx => (ny : Int) * (ny : Int)) (h2 x0)
        rw [sumFin_const] at this; exact this
      have h4 := sumFin_le_sumFin (g := fun _ : Fin nx => (nx : Int) * ((ny : Int) * (ny : Int))) h3
      rw [sumFin_const, ← Int.mul_assoc] at h4; exact h4
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hsumC (cubeNormSum_nonneg Φ))
  -- Combine Steps 1, 2, 3: S^8 = ((S^2)^2)^2 <= (ny*nz)^4 * (nx^2*nz)^2 * (nx^2*ny^2) * cubeNormSum Φ
  have hS2_nn : 0 ≤ S * S := sq_nonneg S
  have hS4 : (S * S) * (S * S) ≤
      (((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * (Q1 * Q1) := by
    have h := mul_le_mul_nn hS2_nn hS2_nn hStep1 hStep1
    have hr : (((ny : Int) * (nz : Int)) * Q1) * (((ny : Int) * (nz : Int)) * Q1) =
        (((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * (Q1 * Q1) := by
      let u := (ny : Int) * (nz : Int)
      calc (u * Q1) * (u * Q1)
          = u * (Q1 * (u * Q1)) := Int.mul_assoc _ _ _
        _ = u * ((Q1 * u) * Q1) := by rw [← Int.mul_assoc Q1]
        _ = u * ((u * Q1) * Q1) := by rw [Int.mul_comm Q1 u]
        _ = (u * u) * (Q1 * Q1) := by rw [Int.mul_assoc u, ← Int.mul_assoc]
    rw [← hr]; exact h
  have hS4' : (S * S) * (S * S) ≤
      ((((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * ((nx : Int) * (nx : Int) * (nz : Int))) * Q2 := by
    have hnn : 0 ≤ ((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int)) := sq_nonneg _
    calc (S * S) * (S * S)
        ≤ (((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * (Q1 * Q1) := hS4
      _ ≤ (((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * (((nx : Int) * (nx : Int) * (nz : Int)) * Q2) :=
          Int.mul_le_mul_of_nonneg_left hStep2 hnn
      _ = ((((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * ((nx : Int) * (nx : Int) * (nz : Int))) * Q2 :=
          (Int.mul_assoc _ _ _).symm
  have hS4_nn : 0 ≤ (S * S) * (S * S) := sq_nonneg _
  let K : Int := (((ny : Int) * (nz : Int)) * ((ny : Int) * (nz : Int))) * ((nx : Int) * (nx : Int) * (nz : Int))
  have hS8_pre : ((S * S) * (S * S)) * ((S * S) * (S * S)) ≤
      (K * K) * (Q2 * Q2) := by
    have h := mul_le_mul_nn hS4_nn hS4_nn hS4' hS4'
    have hr : (K * Q2) * (K * Q2) = (K * K) * (Q2 * Q2) := by
      calc (K * Q2) * (K * Q2)
          = K * (Q2 * (K * Q2)) := Int.mul_assoc _ _ _
        _ = K * ((Q2 * K) * Q2) := by rw [← Int.mul_assoc Q2]
        _ = K * ((K * Q2) * Q2) := by rw [Int.mul_comm Q2 K]
        _ = (K * K) * (Q2 * Q2) := by rw [Int.mul_assoc K, ← Int.mul_assoc]
    rw [← hr]; exact h
  have hS8_final : ((S * S) * (S * S)) * ((S * S) * (S * S)) ≤
      ((K * K) * ((nx : Int) * (nx : Int) * ((ny : Int) * (ny : Int)))) * cubeNormSum Φ := by
    have hnnK : 0 ≤ K * K := sq_nonneg K
    calc ((S * S) * (S * S)) * ((S * S) * (S * S))
        ≤ (K * K) * (Q2 * Q2) := hS8_pre
      _ ≤ (K * K) * (((nx : Int) * (nx : Int) * ((ny : Int) * (ny : Int))) * cubeNormSum Φ) :=
          Int.mul_le_mul_of_nonneg_left hStep3 hnnK
      _ = ((K * K) * ((nx : Int) * (nx : Int) * ((ny : Int) * (ny : Int)))) * cubeNormSum Φ :=
          (Int.mul_assoc _ _ _).symm
  have hpow8 : intPow S 8 = ((S * S) * (S * S)) * ((S * S) * (S * S)) := by
    simp only [intPow, Int.one_mul]
    simp only [Int.mul_assoc]
  have hcoeff : (K * K) * ((nx : Int) * (nx : Int) * ((ny : Int) * (ny : Int))) =
      intPow ((nx : Int) * (ny : Int) * (nz : Int)) 6 := by
    let x : Int := nx; let y : Int := ny; let z : Int := nz
    have hpow6 : intPow (x * y * z) 6 = intPow x 6 * intPow y 6 * intPow z 6 := by
      rw [intPow_mul, intPow_mul]
    have hK : K = (x * x) * (y * y) * (z * z * z) := by
      change ((y * z) * (y * z)) * (x * x * z) = (x * x) * (y * y) * (z * z * z)
      have hyz : (y * z) * (y * z) = (y * y) * (z * z) := by
        calc (y * z) * (y * z)
            = y * (z * (y * z)) := Int.mul_assoc _ _ _
          _ = y * ((z * y) * z) := by rw [← Int.mul_assoc z]
          _ = y * ((y * z) * z) := by rw [Int.mul_comm z y]
          _ = (y * y) * (z * z) := by rw [Int.mul_assoc y, ← Int.mul_assoc]
      rw [hyz]
      calc ((y * y) * (z * z)) * ((x * x) * z)
          = ((x * x) * z) * ((y * y) * (z * z)) := Int.mul_comm _ _
        _ = (x * x) * (z * ((y * y) * (z * z))) := Int.mul_assoc _ _ _
        _ = (x * x) * ((z * (y * y)) * (z * z)) := by rw [← Int.mul_assoc z]
        _ = (x * x) * (((y * y) * z) * (z * z)) := by rw [Int.mul_comm z (y * y)]
        _ = (x * x) * ((y * y) * (z * (z * z))) := by rw [Int.mul_assoc (y * y)]
        _ = ((x * x) * (y * y)) * (z * (z * z)) := (Int.mul_assoc _ _ _).symm
        _ = ((x * x) * (y * y)) * (z * z * z) := by rw [← Int.mul_assoc z]
    change (K * K) * (x * x * (y * y)) = intPow (x * y * z) 6
    rw [hK, hpow6]
    have hx6 : intPow x 6 = (x * x) * (x * x) * (x * x) := by simp only [intPow, Int.one_mul, Int.mul_assoc]
    have hy6 : intPow y 6 = (y * y) * (y * y) * (y * y) := by simp only [intPow, Int.one_mul, Int.mul_assoc]
    have hz6 : intPow z 6 = (z * z * z) * (z * z * z) := by simp only [intPow, Int.one_mul, Int.mul_assoc]
    rw [hx6, hy6, hz6]
    let X2 := x * x; let Y2 := y * y; let Z3 := z * z * z
    change ((X2 * Y2 * Z3) * (X2 * Y2 * Z3)) * (X2 * Y2) =
           (X2 * X2 * X2) * (Y2 * Y2 * Y2) * (Z3 * Z3)
    have hm : ∀ a b c : Int, (a * b * c) * (a * b * c) = (a * a) * (b * b) * (c * c) := by
      intro a b c
      calc (a * b * c) * (a * b * c)
          = ((a * b) * c) * ((a * b) * c) := rfl
        _ = (a * b) * (c * ((a * b) * c)) := Int.mul_assoc _ _ _
        _ = (a * b) * ((c * (a * b)) * c) := by rw [← Int.mul_assoc c]
        _ = (a * b) * (((a * b) * c) * c) := by rw [Int.mul_comm c (a * b)]
        _ = ((a * b) * (a * b)) * (c * c) := by rw [Int.mul_assoc (a*b) c c, ← Int.mul_assoc]
        _ = ((a * a) * (b * b)) * (c * c) := by
              congr 1
              calc (a * b) * (a * b)
                  = a * (b * (a * b)) := Int.mul_assoc _ _ _
                _ = a * ((b * a) * b) := by rw [← Int.mul_assoc b]
                _ = a * ((a * b) * b) := by rw [Int.mul_comm b a]
                _ = (a * a) * (b * b) := by rw [Int.mul_assoc a, ← Int.mul_assoc]
    rw [hm X2 Y2 Z3]
    calc ((X2 * X2) * (Y2 * Y2) * (Z3 * Z3)) * (X2 * Y2)
        = ((X2 * X2) * (Y2 * Y2)) * ((Z3 * Z3) * (X2 * Y2)) := Int.mul_assoc _ _ _
      _ = ((X2 * X2) * (Y2 * Y2)) * ((X2 * Y2) * (Z3 * Z3)) := by rw [Int.mul_comm (Z3 * Z3)]
      _ = (((X2 * X2) * (Y2 * Y2)) * (X2 * Y2)) * (Z3 * Z3) := (Int.mul_assoc _ _ _).symm
      _ = ((X2 * X2 * X2) * (Y2 * Y2 * Y2)) * (Z3 * Z3) := by
            congr 1
            calc ((X2 * X2) * (Y2 * Y2)) * (X2 * Y2)
                = (X2 * X2) * ((Y2 * Y2) * (X2 * Y2)) := Int.mul_assoc _ _ _
              _ = (X2 * X2) * (((Y2 * Y2) * X2) * Y2) := by rw [← Int.mul_assoc (Y2 * Y2)]
              _ = (X2 * X2) * ((X2 * (Y2 * Y2)) * Y2) := by rw [Int.mul_comm (Y2 * Y2) X2]
              _ = (X2 * X2) * (X2 * ((Y2 * Y2) * Y2)) := by rw [Int.mul_assoc X2 (Y2 * Y2) Y2]
              _ = ((X2 * X2) * X2) * ((Y2 * Y2) * Y2) := (Int.mul_assoc _ _ _).symm
  rw [hpow8, ← hcoeff]
  exact hS8_final

/-- Tensor product of two 3-tensors `Φ₁ ⊗ Φ₂` on `Fin (nx1*nx2) × Fin (ny1*ny2) × Fin (nz1*nz2)`. -/
def tensorProd3 {nx1 ny1 nz1 nx2 ny2 nz2 : Nat}
    (Φ1 : Fin nx1 → Fin ny1 → Fin nz1 → Int)
    (Φ2 : Fin nx2 → Fin ny2 → Fin nz2 → Int) :
    Fin (nx1 * nx2) → Fin (ny1 * ny2) → Fin (nz1 * nz2) → Int :=
  fun x y z => Φ1 (finFst x) (finFst y) (finFst z) * Φ2 (finSnd x) (finSnd y) (finSnd z)

/-- Helper: `sumFin` over `Fin (m * n)` of a function factoring through `(finFst, finSnd)` splits into a double sum. -/
theorem sumFinProd_eq_sumFin2 {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun k : Fin (m * n) => f (finFst k) (finSnd k)) =
    sumFin (fun i : Fin m => sumFin (fun j : Fin n => f i j)) :=
  (sumFin2_eq_sumFinProd f).symm

/-- **THEOREM 3E (Exact Multiplicativity of `cubeNormSum` under Tensor Products)**:
    `cubeNormSum (Φ₁ ⊗ Φ₂) = cubeNormSum Φ₁ * cubeNormSum Φ₂`. -/
theorem cubeNormSum_tensor {nx1 ny1 nz1 nx2 ny2 nz2 : Nat}
    (Φ1 : Fin nx1 → Fin ny1 → Fin nz1 → Int)
    (Φ2 : Fin nx2 → Fin ny2 → Fin nz2 → Int) :
    cubeNormSum (tensorProd3 Φ1 Φ2) = cubeNormSum Φ1 * cubeNormSum Φ2 := by
  let S1 : Fin nx1 → Fin nx1 → Fin ny1 → Fin ny1 → Int := fun x01 x11 y01 y11 =>
    let s := sumFin (fun z1 => Φ1 x01 y01 z1 * Φ1 x11 y01 z1 * Φ1 x01 y11 z1 * Φ1 x11 y11 z1)
    s * s
  let S2 : Fin nx2 → Fin nx2 → Fin ny2 → Fin ny2 → Int := fun x02 x12 y02 y12 =>
    let s := sumFin (fun z2 => Φ2 x02 y02 z2 * Φ2 x12 y02 z2 * Φ2 x02 y12 z2 * Φ2 x12 y12 z2)
    s * s
  have hinner : ∀ (x0 x1 : Fin (nx1 * nx2)) (y0 y1 : Fin (ny1 * ny2)),
      (let s := sumFin (fun z : Fin (nz1 * nz2) =>
        tensorProd3 Φ1 Φ2 x0 y0 z * tensorProd3 Φ1 Φ2 x1 y0 z *
        tensorProd3 Φ1 Φ2 x0 y1 z * tensorProd3 Φ1 Φ2 x1 y1 z)
       s * s) =
      S1 (finFst x0) (finFst x1) (finFst y0) (finFst y1) *
      S2 (finSnd x0) (finSnd x1) (finSnd y0) (finSnd y1) := by
    intro x0 x1 y0 y1
    dsimp only [S1, S2]
    have hz : sumFin (fun z : Fin (nz1 * nz2) =>
        tensorProd3 Φ1 Φ2 x0 y0 z * tensorProd3 Φ1 Φ2 x1 y0 z *
        tensorProd3 Φ1 Φ2 x0 y1 z * tensorProd3 Φ1 Φ2 x1 y1 z) =
        sumFin (fun z1 => Φ1 (finFst x0) (finFst y0) z1 * Φ1 (finFst x1) (finFst y0) z1 *
                          Φ1 (finFst x0) (finFst y1) z1 * Φ1 (finFst x1) (finFst y1) z1) *
        sumFin (fun z2 => Φ2 (finSnd x0) (finSnd y0) z2 * Φ2 (finSnd x1) (finSnd y0) z2 *
                          Φ2 (finSnd x0) (finSnd y1) z2 * Φ2 (finSnd x1) (finSnd y1) z2) := by
      have hf : sumFin (fun z : Fin (nz1 * nz2) =>
          tensorProd3 Φ1 Φ2 x0 y0 z * tensorProd3 Φ1 Φ2 x1 y0 z *
          tensorProd3 Φ1 Φ2 x0 y1 z * tensorProd3 Φ1 Φ2 x1 y1 z) =
          sumFin (fun z1 : Fin nz1 => sumFin (fun z2 : Fin nz2 =>
            (Φ1 (finFst x0) (finFst y0) z1 * Φ2 (finSnd x0) (finSnd y0) z2) *
            (Φ1 (finFst x1) (finFst y0) z1 * Φ2 (finSnd x1) (finSnd y0) z2) *
            (Φ1 (finFst x0) (finFst y1) z1 * Φ2 (finSnd x0) (finSnd y1) z2) *
            (Φ1 (finFst x1) (finFst y1) z1 * Φ2 (finSnd x1) (finSnd y1) z2))) :=
        sumFinProd_eq_sumFin2 (fun z1 z2 =>
          (Φ1 (finFst x0) (finFst y0) z1 * Φ2 (finSnd x0) (finSnd y0) z2) *
          (Φ1 (finFst x1) (finFst y0) z1 * Φ2 (finSnd x1) (finSnd y0) z2) *
          (Φ1 (finFst x0) (finFst y1) z1 * Φ2 (finSnd x0) (finSnd y1) z2) *
          (Φ1 (finFst x1) (finFst y1) z1 * Φ2 (finSnd x1) (finSnd y1) z2))
      rw [hf, ← sumFin_mul_right]
      apply sumFin_congr; intro z1
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro z2
      have h2 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
        intro p q r s
        calc (p * q) * (r * s)
            = p * (q * (r * s)) := Int.mul_assoc _ _ _
          _ = p * ((q * r) * s) := by rw [← Int.mul_assoc q]
          _ = p * ((r * q) * s) := by rw [Int.mul_comm q r]
          _ = (p * r) * (q * s) := by rw [Int.mul_assoc r, ← Int.mul_assoc]
      let a1 := Φ1 (finFst x0) (finFst y0) z1; let a2 := Φ1 (finFst x1) (finFst y0) z1
      let a3 := Φ1 (finFst x0) (finFst y1) z1; let a4 := Φ1 (finFst x1) (finFst y1) z1
      let b1 := Φ2 (finSnd x0) (finSnd y0) z2; let b2 := Φ2 (finSnd x1) (finSnd y0) z2
      let b3 := Φ2 (finSnd x0) (finSnd y1) z2; let b4 := Φ2 (finSnd x1) (finSnd y1) z2
      calc (a1 * b1) * (a2 * b2) * (a3 * b3) * (a4 * b4)
          = ((a1 * a2) * (b1 * b2)) * (a3 * b3) * (a4 * b4) := by rw [h2 a1 b1 a2 b2]
        _ = ((a1 * a2 * a3) * (b1 * b2 * b3)) * (a4 * b4) := by rw [h2 (a1 * a2) (b1 * b2) a3 b3]
        _ = (a1 * a2 * a3 * a4) * (b1 * b2 * b3 * b4) := h2 (a1 * a2 * a3) (b1 * b2 * b3) a4 b4
    rw [hz]
    let u := sumFin (fun z1 => Φ1 (finFst x0) (finFst y0) z1 * Φ1 (finFst x1) (finFst y0) z1 *
                               Φ1 (finFst x0) (finFst y1) z1 * Φ1 (finFst x1) (finFst y1) z1)
    let v := sumFin (fun z2 => Φ2 (finSnd x0) (finSnd y0) z2 * Φ2 (finSnd x1) (finSnd y0) z2 *
                               Φ2 (finSnd x0) (finSnd y1) z2 * Φ2 (finSnd x1) (finSnd y1) z2)
    calc (u * v) * (u * v)
        = u * (v * (u * v)) := Int.mul_assoc _ _ _
      _ = u * ((v * u) * v) := by rw [← Int.mul_assoc v]
      _ = u * ((u * v) * v) := by rw [Int.mul_comm v u]
      _ = (u * u) * (v * v) := by rw [Int.mul_assoc u, ← Int.mul_assoc]
  have h1 : cubeNormSum (tensorProd3 Φ1 Φ2) =
      sumFin (fun x0 : Fin (nx1 * nx2) => sumFin (fun x1 : Fin (nx1 * nx2) =>
        sumFin (fun y0 : Fin (ny1 * ny2) => sumFin (fun y1 : Fin (ny1 * ny2) =>
          S1 (finFst x0) (finFst x1) (finFst y0) (finFst y1) *
          S2 (finSnd x0) (finSnd x1) (finSnd y0) (finSnd y1))))) := by
    unfold cubeNormSum
    apply sumFin_congr; intro x0
    apply sumFin_congr; intro x1
    apply sumFin_congr; intro y0
    apply sumFin_congr; intro y1
    exact hinner x0 x1 y0 y1
  rw [h1]
  -- Split each Fin (m*n) sum into double sum using sumFinProd_eq_sumFin2!
  have hy1 : ∀ (x0 x1 : Fin (nx1 * nx2)) (y0 : Fin (ny1 * ny2)),
      sumFin (fun y1 : Fin (ny1 * ny2) =>
        S1 (finFst x0) (finFst x1) (finFst y0) (finFst y1) *
        S2 (finSnd x0) (finSnd x1) (finSnd y0) (finSnd y1)) =
      sumFin (fun y11 : Fin ny1 => S1 (finFst x0) (finFst x1) (finFst y0) y11) *
      sumFin (fun y12 : Fin ny2 => S2 (finSnd x0) (finSnd x1) (finSnd y0) y12) := by
    intro x0 x1 y0
    rw [sumFinProd_eq_sumFin2 (fun y11 y12 =>
      S1 (finFst x0) (finFst x1) (finFst y0) y11 * S2 (finSnd x0) (finSnd x1) (finSnd y0) y12),
      ← sumFin_mul_right]
    apply sumFin_congr; intro y11; exact sumFin_mul_left _ _
  have hy0 : ∀ (x0 x1 : Fin (nx1 * nx2)),
      sumFin (fun y0 : Fin (ny1 * ny2) => sumFin (fun y1 : Fin (ny1 * ny2) =>
        S1 (finFst x0) (finFst x1) (finFst y0) (finFst y1) *
        S2 (finSnd x0) (finSnd x1) (finSnd y0) (finSnd y1))) =
      sumFin (fun y01 : Fin ny1 => sumFin (fun y11 : Fin ny1 => S1 (finFst x0) (finFst x1) y01 y11)) *
      sumFin (fun y02 : Fin ny2 => sumFin (fun y12 : Fin ny2 => S2 (finSnd x0) (finSnd x1) y02 y12)) := by
    intro x0 x1
    rw [sumFin_congr (hy1 x0 x1),
      sumFinProd_eq_sumFin2 (fun y01 y02 =>
        sumFin (fun y11 : Fin ny1 => S1 (finFst x0) (finFst x1) y01 y11) *
        sumFin (fun y12 : Fin ny2 => S2 (finSnd x0) (finSnd x1) y02 y12)),
      ← sumFin_mul_right]
    apply sumFin_congr; intro y01; exact sumFin_mul_left _ _
  have hx1 : ∀ (x0 : Fin (nx1 * nx2)),
      sumFin (fun x1 : Fin (nx1 * nx2) => sumFin (fun y0 : Fin (ny1 * ny2) => sumFin (fun y1 : Fin (ny1 * ny2) =>
        S1 (finFst x0) (finFst x1) (finFst y0) (finFst y1) *
        S2 (finSnd x0) (finSnd x1) (finSnd y0) (finSnd y1)))) =
      sumFin (fun x11 : Fin nx1 => sumFin (fun y01 : Fin ny1 => sumFin (fun y11 : Fin ny1 => S1 (finFst x0) x11 y01 y11))) *
      sumFin (fun x12 : Fin nx2 => sumFin (fun y02 : Fin ny2 => sumFin (fun y12 : Fin ny2 => S2 (finSnd x0) x12 y02 y12))) := by
    intro x0
    rw [sumFin_congr (hy0 x0),
      sumFinProd_eq_sumFin2 (fun x11 x12 =>
        sumFin (fun y01 : Fin ny1 => sumFin (fun y11 : Fin ny1 => S1 (finFst x0) x11 y01 y11)) *
        sumFin (fun y02 : Fin ny2 => sumFin (fun y12 : Fin ny2 => S2 (finSnd x0) x12 y02 y12))),
      ← sumFin_mul_right]
    apply sumFin_congr; intro x11; exact sumFin_mul_left _ _
  rw [sumFin_congr hx1,
    sumFinProd_eq_sumFin2 (fun x01 x02 =>
      sumFin (fun x11 : Fin nx1 => sumFin (fun y01 : Fin ny1 => sumFin (fun y11 : Fin ny1 => S1 x01 x11 y01 y11))) *
      sumFin (fun x12 : Fin nx2 => sumFin (fun y02 : Fin ny2 => sumFin (fun y12 : Fin ny2 => S2 x02 x12 y02 y12))))]
  rw [sumFin_congr (fun x01 => sumFin_mul_left _ _), sumFin_mul_right]
  rfl

/-- `n`-fold tensor power of a 3-tensor `Φ`. -/
def tensorPow3 {nx ny nz : Nat} (Φ : Fin nx → Fin ny → Fin nz → Int) :
    (n : Nat) → Fin (nx ^ n) → Fin (ny ^ n) → Fin (nz ^ n) → Int
  | 0 => fun _ _ _ => 1
  | n + 1 => fun x y z =>
      tensorProd3 (tensorPow3 Φ n) Φ
        ⟨x.val, by rw [← Nat.pow_succ]; exact x.isLt⟩
        ⟨y.val, by rw [← Nat.pow_succ]; exact y.isLt⟩
        ⟨z.val, by rw [← Nat.pow_succ]; exact z.isLt⟩

theorem cubeNormSum_tensorPow3 {nx ny nz : Nat}
    (Φ : Fin nx → Fin ny → Fin nz → Int) (n : Nat) :
    cubeNormSum (tensorPow3 Φ n) = intPow (cubeNormSum Φ) n := by
  induction n with
  | zero =>
    simp [cubeNormSum, tensorPow3, sumFin, intPow]
  | succ k ih =>
    have hcast : cubeNormSum (tensorPow3 Φ (k + 1)) = cubeNormSum (tensorProd3 (tensorPow3 Φ k) Φ) := rfl
    rw [hcast, cubeNormSum_tensor, ih]; rfl

theorem tensorPow3_sq_one {nx ny nz : Nat}
    {Φ : Fin nx → Fin ny → Fin nz → Int} (hpm : ∀ x y z, Φ x y z * Φ x y z = 1) (n : Nat) :
    ∀ x y z, tensorPow3 Φ n x y z * tensorPow3 Φ n x y z = 1 := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro x y z
    simp only [tensorPow3, tensorProd3]
    let x' : Fin (nx ^ k * nx) := ⟨x.val, by rw [← Nat.pow_succ]; exact x.isLt⟩
    let y' : Fin (ny ^ k * ny) := ⟨y.val, by rw [← Nat.pow_succ]; exact y.isLt⟩
    let z' : Fin (nz ^ k * nz) := ⟨z.val, by rw [← Nat.pow_succ]; exact z.isLt⟩
    let u := tensorPow3 Φ k (finFst x') (finFst y') (finFst z')
    let v := Φ (finSnd x') (finSnd y') (finSnd z')
    change (u * v) * (u * v) = 1
    calc (u * v) * (u * v)
        = (u * u) * (v * v) := by
            calc (u * v) * (u * v)
                = u * (v * (u * v)) := Int.mul_assoc _ _ _
              _ = u * ((v * u) * v) := by rw [← Int.mul_assoc v]
              _ = u * ((u * v) * v) := by rw [Int.mul_comm v u]
              _ = (u * u) * (v * v) := by rw [Int.mul_assoc u, ← Int.mul_assoc]
      _ = 1 * 1 := by rw [ih (finFst x') (finFst y') (finFst z'), hpm (finSnd x') (finSnd y') (finSnd z')]
      _ = 1 := rfl

/-- A 3-party NOF cylinder decomposition of `T` of length `R` with coefficients `c_r` and
    bounded factors `fA_r, fB_r, fC_r ∈ {-1, 0, 1}`. -/
structure NOFDecomp {nx ny nz : Nat} (T : Fin nx → Fin ny → Fin nz → Int) (R : Nat) where
  coeff : Fin R → Int
  fA : Fin R → Fin ny → Fin nz → Int
  fB : Fin R → Fin nx → Fin nz → Int
  fC : Fin R → Fin nx → Fin ny → Int
  hfA : ∀ r y z, fA r y z * fA r y z ≤ 1
  hfB : ∀ r x z, fB r x z * fB r x z ≤ 1
  hfC : ∀ r x y, fC r x y * fC r x y ≤ 1
  decomp : ∀ x y z, T x y z = sumFin (fun r : Fin R => coeff r * (fA r y z * fB r x z * fC r x y))

/-- Total L1 coefficient weight `∑_{r : Fin R} |coeff r|` of a NOF decomposition. -/
def nofWeight {nx ny nz R : Nat} {T : Fin nx → Fin ny → Fin nz → Int} (D : NOFDecomp T R) : Int :=
  sumFin (fun r => Int.ofNat (D.coeff r).natAbs)

private theorem int_le_natAbs (c : Int) : c ≤ Int.ofNat c.natAbs ∧ -c ≤ Int.ofNat c.natAbs := by
  cases c with
  | ofNat k =>
    have h : (Int.ofNat k).natAbs = k := rfl
    rw [h]
    have hk : 0 ≤ Int.ofNat k := Int.ofNat_nonneg k
    exact ⟨Int.le_refl _, by omega⟩
  | negSucc k =>
    have h : (Int.negSucc k).natAbs = k + 1 := rfl
    have hn : -Int.negSucc k = Int.ofNat (k + 1) := rfl
    rw [h, hn]
    have h0 : Int.negSucc k ≤ 0 := by omega
    exact ⟨Int.le_trans h0 (Int.ofNat_nonneg _), Int.le_refl _⟩

private theorem int_le_natAbs_mul (c s : Int) : c * s ≤ Int.ofNat c.natAbs * Int.ofNat s.natAbs := by
  have hc := int_le_natAbs c
  have hs := int_le_natAbs s
  cases Int.le_total 0 c with
  | inl hc0 =>
    cases Int.le_total 0 s with
    | inl hs0 => exact mul_le_mul_nn hc0 hs0 hc.1 hs.1
    | inr hs0 =>
      have h1 : c * s ≤ 0 := by
        have := Int.mul_nonneg hc0 (show 0 ≤ -s by omega)
        rw [Int.mul_neg] at this; omega
      have h2 : 0 ≤ Int.ofNat c.natAbs * Int.ofNat s.natAbs :=
        Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
      exact Int.le_trans h1 h2
  | inr hc0 =>
    cases Int.le_total 0 s with
    | inl hs0 =>
      have h1 : c * s ≤ 0 := by
        have := Int.mul_nonneg (show 0 ≤ -c by omega) hs0
        rw [Int.neg_mul] at this; omega
      have h2 : 0 ≤ Int.ofNat c.natAbs * Int.ofNat s.natAbs :=
        Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
      exact Int.le_trans h1 h2
    | inr hs0 =>
      have h1 : c * s = (-c) * (-s) := (Int.neg_mul_neg c s).symm
      rw [h1]
      exact mul_le_mul_nn (by omega) (by omega) hc.2 hs.2

private theorem intPow_natAbs_8 (s : Int) : intPow (Int.ofNat s.natAbs) 8 = intPow s 8 := by
  have h2 : Int.ofNat s.natAbs * Int.ofNat s.natAbs = s * s := by
    cases s with
    | ofNat k => rfl
    | negSucc k =>
      change (↑(k + 1) : Int) * ↑(k + 1) = Int.negSucc k * Int.negSucc k
      have : Int.negSucc k = -(↑(k + 1) : Int) := rfl
      rw [this, Int.neg_mul_neg]
  simp only [intPow, Int.one_mul]
  have h8 : ∀ u : Int, u * u * u * u * u * u * u * u = ((u * u) * (u * u)) * ((u * u) * (u * u)) := by
    intro u; simp only [Int.mul_assoc]
  rw [h8, h8, h2]

/-- **THEOREM 3F (Universal Exponential 3-Party NOF-Rank Lower Bound — Pure Constructive `Int`)**:
    For ANY `±1`-valued 3-tensor `Φ : Fin nx → Fin ny → Fin nz → Int`, ANY `n : Nat`,
    and ANY 3-party NOF cylinder decomposition `D` of `Φ^{⊗ n}`:
      `(nofWeight D)^8 * (cubeNormSum Φ)^n ≥ ((nx * ny * nz)^2)^n`.
    In particular, whenever `cubeNormSum Φ < (nx * ny * nz)^2` (guaranteed by ANY single
    `D₃(Φ) ≠ 0` witness via Theorem 3C), `nofWeight D` MUST grow **EXPONENTIALLY** in `n`! -/
theorem nof_decomp_exp_lower_bound {nx ny nz : Nat}
    {Φ : Fin nx → Fin ny → Fin nz → Int} (hpm : ∀ x y z, Φ x y z * Φ x y z = 1)
    (n R : Nat) (D : NOFDecomp (tensorPow3 Φ n) R) :
    intPow (((nx : Int) * (ny : Int) * (nz : Int)) * ((nx : Int) * (ny : Int) * (nz : Int))) n ≤
    intPow (nofWeight D) 8 * intPow (cubeNormSum Φ) n := by
  let N := nx ^ n
  let M := ny ^ n
  let K := nz ^ n
  let T := tensorPow3 Φ n
  have hTsq : ∀ x y z, T x y z * T x y z = 1 := tensorPow3_sq_one hpm n
  -- Compute <T, T> = N * M * K
  have hTT : sumFin (fun x => sumFin (fun y => sumFin (fun z => T x y z * T x y z))) =
      (N : Int) * (M : Int) * (K : Int) := by
    have h1 : ∀ x y, sumFin (fun z => T x y z * T x y z) = (K : Int) := by
      intro x y
      rw [sumFin_congr (fun z => hTsq x y z), sumFin_const, Int.mul_one]
    have h2 : ∀ x, sumFin (fun y => sumFin (fun z => T x y z * T x y z)) = (M : Int) * (K : Int) := by
      intro x; rw [sumFin_congr (h1 x), sumFin_const]
    rw [sumFin_congr h2, sumFin_const, ← Int.mul_assoc]
  -- Expand <T, T> via D.decomp
  let Sr : Fin R → Int := fun r =>
    sumFin (fun x => sumFin (fun y => sumFin (fun z =>
      T x y z * D.fA r y z * D.fB r x z * D.fC r x y)))
  have hTT_decomp : (N : Int) * (M : Int) * (K : Int) =
      sumFin (fun r => D.coeff r * Sr r) := by
    rw [← hTT]
    have hsub : ∀ x y z, T x y z * T x y z =
        sumFin (fun r => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y)) := by
      intro x y z
      have hd := D.decomp x y z
      calc T x y z * T x y z
          = T x y z * sumFin (fun r => D.coeff r * (D.fA r y z * D.fB r x z * D.fC r x y)) := by rw [← hd]
        _ = sumFin (fun r => T x y z * (D.coeff r * (D.fA r y z * D.fB r x z * D.fC r x y))) :=
              (sumFin_mul_left _ _).symm
        _ = sumFin (fun r => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y)) := by
              apply sumFin_congr; intro r
              calc T x y z * (D.coeff r * (D.fA r y z * D.fB r x z * D.fC r x y))
                  = D.coeff r * (T x y z * (D.fA r y z * D.fB r x z * D.fC r x y)) := by
                      rw [← Int.mul_assoc, Int.mul_comm (T x y z), Int.mul_assoc]
                _ = D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y) := by
                      congr 1; simp only [Int.mul_assoc]
    have he1 : sumFin (fun x => sumFin (fun y => sumFin (fun z => T x y z * T x y z))) =
        sumFin (fun x => sumFin (fun y => sumFin (fun z =>
          sumFin (fun r => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y))))) := by
      apply sumFin_congr; intro x; apply sumFin_congr; intro y; apply sumFin_congr; intro z; exact hsub x y z
    rw [he1]
    have hsw : ∀ x y, sumFin (fun z => sumFin (fun r => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y))) =
        sumFin (fun r => sumFin (fun z => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y))) :=
      fun x y => sumFin_swap _
    have he2 : sumFin (fun x => sumFin (fun y => sumFin (fun z =>
        sumFin (fun r => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y))))) =
        sumFin (fun x => sumFin (fun r => sumFin (fun y => sumFin (fun z =>
          D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y))))) := by
      apply sumFin_congr; intro x
      rw [sumFin_congr (hsw x), sumFin_swap]
    rw [he2, sumFin_swap]
    apply sumFin_congr; intro r
    have hpull1 : ∀ x y, sumFin (fun z => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y)) =
        D.coeff r * sumFin (fun z => T x y z * D.fA r y z * D.fB r x z * D.fC r x y) :=
      fun x y => sumFin_mul_left _ _
    have hpull2 : ∀ x, sumFin (fun y => sumFin (fun z => D.coeff r * (T x y z * D.fA r y z * D.fB r x z * D.fC r x y))) =
        D.coeff r * sumFin (fun y => sumFin (fun z => T x y z * D.fA r y z * D.fB r x z * D.fC r x y)) := by
      intro x; rw [sumFin_congr (hpull1 x), sumFin_mul_left]
    rw [sumFin_congr hpull2, sumFin_mul_left]
  -- Bound each |Sr r|^8 <= (N*M*K)^6 * cubeNormSum T
  let B : Int := intPow ((N : Int) * (M : Int) * (K : Int)) 6 * cubeNormSum T
  have hSr8 : ∀ r, intPow (Int.ofNat (Sr r).natAbs) 8 ≤ B := by
    intro r
    rw [intPow_natAbs_8]
    exact nof_cylinder_cauchy_schwarz_gowers T (D.fA r) (D.hfA r) (D.fB r) (D.hfB r) (D.fC r) (D.hfC r)
  have hmax : ∀ (m : Nat) (v : Fin m → Int), (∀ i, 0 ≤ v i) →
      ∃ M0 : Int, 0 ≤ M0 ∧ (∀ i, v i ≤ M0) ∧ (m = 0 → M0 = 0) ∧ (0 < m → ∃ i0, v i0 = M0) := by
    intro m
    induction m with
    | zero => intro v _; exact ⟨0, Int.le_refl 0, fun i => Fin.elim0 i, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ k ih =>
      intro v hv
      obtain ⟨M1, hM1nn, hM1le, hM1z, hM1ex⟩ := ih (fun i : Fin k => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hv _)
      let last := v ⟨k, Nat.lt_succ_self k⟩
      cases (inferInstance : Decidable (M1 ≤ last)) with
      | isTrue hle =>
        refine ⟨last, hv _, ?_, fun h => absurd h (Nat.succ_ne_zero k), fun _ => ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩⟩
        intro i
        cases (inferInstance : Decidable (i.val = k)) with
        | isTrue hik =>
          have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
          rw [hi]; exact Int.le_refl _
        | isFalse hik =>
          exact Int.le_trans (hM1le ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hik⟩) hle
      | isFalse hle =>
        refine ⟨M1, hM1nn, ?_, fun h => absurd h (Nat.succ_ne_zero k), ?_⟩
        · intro i
          cases (inferInstance : Decidable (i.val = k)) with
          | isTrue hik =>
            have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
            rw [hi]; exact Int.le_of_lt (Int.lt_of_not_ge hle)
          | isFalse hik =>
            exact hM1le ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hik⟩
        · intro _
          cases k with
          | zero =>
            have h0 := hM1z rfl
            have hnn := hv ⟨0, Nat.succ_pos 0⟩
            exact absurd (h0 ▸ hnn) hle
          | succ k' =>
            obtain ⟨i0, hi0⟩ := hM1ex (Nat.succ_pos k')
            exact ⟨⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩, hi0⟩
  obtain ⟨Smax, hSmax_nn, hSmax_le, hSmax_z, hSmax_ex⟩ :=
    hmax R (fun r => Int.ofNat (Sr r).natAbs) (fun r => Int.ofNat_nonneg _)
  have hNMK_le : (N : Int) * (M : Int) * (K : Int) ≤ nofWeight D * Smax := by
    rw [hTT_decomp]
    have h1 := sumFin_le_sumFin (f := fun r => D.coeff r * Sr r)
      (g := fun r => Int.ofNat (D.coeff r).natAbs * Smax) (fun r =>
        Int.le_trans (int_le_natAbs_mul (D.coeff r) (Sr r))
          (Int.mul_le_mul_of_nonneg_left (hSmax_le r) (Int.ofNat_nonneg _)))
    rw [sumFin_mul_right] at h1
    exact h1
  have hNMK_nn : 0 ≤ (N : Int) * (M : Int) * (K : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)) (Int.ofNat_nonneg _)
  have hpow8_le : intPow ((N : Int) * (M : Int) * (K : Int)) 8 ≤
      intPow (nofWeight D) 8 * intPow Smax 8 := by
    rw [← intPow_mul]
    exact intPow_le_intPow hNMK_nn hNMK_le 8
  have hSmax8_le : intPow Smax 8 ≤ B := by
    cases R with
    | zero =>
      rw [hSmax_z rfl]
      exact Int.mul_nonneg (intPow_nonneg hNMK_nn 6) (cubeNormSum_nonneg T)
    | succ R' =>
      obtain ⟨r0, hr0⟩ := hSmax_ex (Nat.succ_pos R')
      rw [← hr0]; exact hSr8 r0
  have hW8_nn : 0 ≤ intPow (nofWeight D) 8 :=
    intPow_nonneg (sumFin_nonneg (fun _ => Int.ofNat_nonneg _)) 8
  have h8bound : intPow ((N : Int) * (M : Int) * (K : Int)) 8 ≤
      intPow (nofWeight D) 8 * B :=
    Int.le_trans hpow8_le (Int.mul_le_mul_of_nonneg_left hSmax8_le hW8_nn)
  have hNMK_eq : (N : Int) * (M : Int) * (K : Int) = intPow ((nx : Int) * (ny : Int) * (nz : Int)) n := by
    have hpow : ∀ (a : Nat) (k : Nat), ((a ^ k : Nat) : Int) = intPow (a : Int) k := by
      intro a k; induction k with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ, Int.natCast_mul, ih]; rfl
    change ((nx ^ n : Nat) : Int) * ((ny ^ n : Nat) : Int) * ((nz ^ n : Nat) : Int) = _
    rw [hpow, hpow, hpow, intPow_mul, intPow_mul]
  have hTnorm : cubeNormSum T = intPow (cubeNormSum Φ) n := cubeNormSum_tensorPow3 Φ n
  cases (inferInstance : Decidable ((N : Int) * (M : Int) * (K : Int) = 0)) with
  | isTrue hzero =>
    have hLHS0 : intPow (((nx : Int) * (ny : Int) * (nz : Int)) * ((nx : Int) * (ny : Int) * (nz : Int))) n = 0 := by
      rw [intPow_mul, ← hNMK_eq, hzero, Int.mul_zero]
    rw [hLHS0]
    exact Int.mul_nonneg hW8_nn (intPow_nonneg (cubeNormSum_nonneg Φ) n)
  | isFalse hzero =>
    have hpos : 0 < (N : Int) * (M : Int) * (K : Int) := by omega
    have hpos6 : 0 < intPow ((N : Int) * (M : Int) * (K : Int)) 6 := by
      have hp : ∀ (x : Int) (k : Nat), 0 < x → 0 < intPow x k := by
        intro x k hx; induction k with
        | zero => exact Int.zero_lt_one
        | succ m ih => exact Int.mul_pos ih hx
      exact hp _ 6 hpos
    have h8split : intPow ((N : Int) * (M : Int) * (K : Int)) 8 =
        intPow ((N : Int) * (M : Int) * (K : Int)) 6 *
        (((N : Int) * (M : Int) * (K : Int)) * ((N : Int) * (M : Int) * (K : Int))) := by
      have := intPow_add ((N : Int) * (M : Int) * (K : Int)) 6 2
      simpa [intPow, Int.one_mul] using this
    have hBsplit : intPow (nofWeight D) 8 * B =
        intPow ((N : Int) * (M : Int) * (K : Int)) 6 *
        (intPow (nofWeight D) 8 * intPow (cubeNormSum Φ) n) := by
      dsimp only [B]
      rw [hTnorm, ← Int.mul_assoc, Int.mul_comm (intPow (nofWeight D) 8), Int.mul_assoc]
    rw [h8split, hBsplit] at h8bound
    have hcancel : ((N : Int) * (M : Int) * (K : Int)) * ((N : Int) * (M : Int) * (K : Int)) ≤
        intPow (nofWeight D) 8 * intPow (cubeNormSum Φ) n := by
      cases (inferInstance : Decidable (((N : Int) * (M : Int) * (K : Int)) * ((N : Int) * (M : Int) * (K : Int)) ≤
          intPow (nofWeight D) 8 * intPow (cubeNormSum Φ) n)) with
      | isTrue hle => exact hle
      | isFalse hle =>
        have hgt : intPow (nofWeight D) 8 * intPow (cubeNormSum Φ) n <
            ((N : Int) * (M : Int) * (K : Int)) * ((N : Int) * (M : Int) * (K : Int)) :=
          Int.lt_of_not_ge hle
        have hlt := Int.mul_lt_mul_of_pos_left hgt hpos6
        exact absurd h8bound (Int.not_le_of_gt hlt)
    rw [intPow_mul, ← hNMK_eq]
    exact hcancel

end GowersNOF

end SpinorSuperAlgebra
end TetrahedralSkewBraces
