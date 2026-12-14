module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Seams
public import DictoHeptahedra.Tied

@[expose] public section

/-!
# Every wall of every parent (DICTO, 14 Dec 2026)

Each parent is a closed surface of oriented triangles (`closed`); its walls are listed from the triangles by `walls`, one
per edge, so none is left out. For each wall the lattice continues (`Tie`) or the wall is a seam both ways (`Break`):
* fixed parents (tetrahedron, octahedron, cube, rhombic dodecahedron, cuboctahedron, icosahedron, dodecahedron): an exact
  checker over the numbers `a + b √5` (whole `a, b`, Cramer's rule, the irrationality of `√5`), proved sound once, run on
  every wall by the kernel;
* the families (`1 < s < 2`, every `t > 1`): each wall is carried from one of two representative walls by a signed
  permutation of the coordinates, which maps lattices to lattices.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Walls

open Real Seams Tied

/-! ## Numbers `a + b √5` -/

abbrev Z5 := ℤ × ℤ

def add5 (x y : Z5) : Z5 := (x.1 + y.1, x.2 + y.2)
def sub5 (x y : Z5) : Z5 := (x.1 - y.1, x.2 - y.2)
def mul5 (x y : Z5) : Z5 := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def conj5 (x : Z5) : Z5 := (x.1, -x.2)
def norm5 (x : Z5) : ℤ := x.1 * x.1 - 5 * x.2 * x.2

noncomputable def ev (x : Z5) : ℝ := x.1 + x.2 * √5

lemma s5sq : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

lemma ev_add (x y : Z5) : ev (add5 x y) = ev x + ev y := by simp [ev, add5]; ring
lemma ev_sub (x y : Z5) : ev (sub5 x y) = ev x - ev y := by simp [ev, sub5]; ring
lemma ev_mul (x y : Z5) : ev (mul5 x y) = ev x * ev y := by
  simp only [ev, mul5]; push_cast; linear_combination (-(x.2 : ℝ) * y.2) * s5sq
lemma ev_conj (x : Z5) : ev x * ev (conj5 x) = norm5 x := by
  simp only [ev, conj5, norm5]; push_cast; linear_combination (-(x.2 : ℝ) * x.2) * s5sq

lemma ev_inj {x y : Z5} (h : ev x = ev y) : x = y := by
  obtain ⟨a, b⟩ := int_sqrt5 (a := x.1 - y.1) (b := x.2 - y.2) (by simp only [ev] at h; push_cast; linarith)
  exact Prod.ext (by omega) (by omega)

def det5 (X Y Z : Fin 3 → Z5) : Z5 :=
  add5 (sub5 (mul5 (X 0) (sub5 (mul5 (Y 1) (Z 2)) (mul5 (Y 2) (Z 1))))
    (mul5 (X 1) (sub5 (mul5 (Y 0) (Z 2)) (mul5 (Y 2) (Z 0)))))
    (mul5 (X 2) (sub5 (mul5 (Y 0) (Z 1)) (mul5 (Y 1) (Z 0))))

noncomputable def evv (X : Fin 3 → Z5) : Fin 3 → ℝ := fun i => ev (X i)

lemma ev_det (X Y Z : Fin 3 → Z5) : ev (det5 X Y Z) = det3 (evv X) (evv Y) (evv Z) := by
  simp only [det5, det3, evv, ev_add, ev_sub, ev_mul]

/-- `num / d` as a whole number, if it is one -/
def intQ (num d : Z5) : Option ℤ :=
  if norm5 d ≠ 0 ∧ (mul5 num (conj5 d)).2 = 0 ∧ (mul5 num (conj5 d)).1 % norm5 d = 0 then
    some ((mul5 num (conj5 d)).1 / norm5 d) else none

lemma ev_ne {d : Z5} (h : norm5 d ≠ 0) : ev d ≠ 0 := by
  intro h0; have := ev_conj d; rw [h0, zero_mul] at this; exact h (by exact_mod_cast this.symm)

lemma intQ_sound {num d : Z5} {m : ℤ} (h : intQ num d = some m) : ev num = m * ev d := by
  unfold intQ at h
  split_ifs at h with hc
  obtain ⟨hN, h2, h1⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h1
  have hdiv : (mul5 num (conj5 d)).1 / norm5 d = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hN
  rw [hdiv]
  have e : ev num * ev (conj5 d) = ((q : ℝ) * ev d) * ev (conj5 d) := by
    rw [← ev_mul, mul_assoc, ev_conj]
    simp only [ev, h2, hq]; push_cast; ring
  have hc : ev (conj5 d) ≠ 0 := by
    intro h0; have := ev_conj d; rw [h0, mul_zero] at this; exact hN (by exact_mod_cast this.symm)
  exact mul_right_cancel₀ hc e

lemma intQ_complete {num d : Z5} {m : ℤ} (hN : norm5 d ≠ 0) (h : ev num = m * ev d) : intQ num d = some m := by
  have e : ev (mul5 num (conj5 d)) = ev ((m * norm5 d, 0) : Z5) := by
    rw [ev_mul, h, mul_assoc, ev_conj]; simp [ev]
  have := ev_inj e
  unfold intQ
  rw [this]
  simp [hN]

/-! ## The checker -/

lemma cramer (X Y Z W : Fin 3 → ℝ) :
    det3 X Y Z • W = det3 W Y Z • X + det3 X W Z • Y + det3 X Y W • Z := by
  funext k; fin_cases k <;> simp [det3] <;> ring

def tieB (X Y Z Z' : Fin 3 → Z5) : Bool :=
  decide (norm5 (det5 X Y Z) ≠ 0) && decide (det5 X Y (fun i => add5 (Z i) (Z' i)) = (0, 0)) &&
    (intQ (det5 (fun i => add5 (Z i) (Z' i)) Y Z) (det5 X Y Z)).isSome &&
    (intQ (det5 X (fun i => add5 (Z i) (Z' i)) Z) (det5 X Y Z)).isSome

def seamB (X Y Z Z' : Fin 3 → Z5) : Bool :=
  decide (norm5 (det5 X Y Z) ≠ 0) && !((intQ (det5 Z' Y Z) (det5 X Y Z)).isSome &&
    (intQ (det5 X Z' Z) (det5 X Y Z)).isSome && (intQ (det5 X Y Z') (det5 X Y Z)).isSome)

lemma tieB_sound {X Y Z Z' : Fin 3 → Z5} (h : tieB X Y Z Z' = true) : SameLattice (evv X) (evv Y) (evv Z) (evv Z') := by
  simp only [tieB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨hN, h3⟩, ⟨i, hi⟩⟩, ⟨j, hj⟩⟩ := h
  have hd := ev_ne hN
  set W : Fin 3 → Z5 := fun i => add5 (Z i) (Z' i)
  have hW : evv W = evv Z + evv Z' := by funext k; simp [W, evv, ev_add]
  have c := cramer (evv X) (evv Y) (evv Z) (evv W)
  rw [← ev_det, ← ev_det, ← ev_det, ← ev_det, intQ_sound hi, intQ_sound hj, h3] at c
  refine ⟨i, j, ?_⟩
  have : evv W = (i : ℝ) • evv X + (j : ℝ) • evv Y := by
    have c' : ev (det5 X Y Z) • evv W = ev (det5 X Y Z) • ((i : ℝ) • evv X + (j : ℝ) • evv Y) := by
      rw [c]; simp [ev, smul_add, smul_smul]; ring_nf
    exact smul_right_injective _ hd c'
  rw [hW] at this
  funext k; have := congrFun this k; simp at this ⊢; linarith

lemma det_comb1 (X Y Z : Fin 3 → ℝ) (a b c : ℝ) : det3 (a • X + b • Y + c • Z) Y Z = a * det3 X Y Z := by
  simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma det_comb2 (X Y Z : Fin 3 → ℝ) (a b c : ℝ) : det3 X (a • X + b • Y + c • Z) Z = b * det3 X Y Z := by
  simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma det_comb3 (X Y Z : Fin 3 → ℝ) (a b c : ℝ) : det3 X Y (a • X + b • Y + c • Z) = c * det3 X Y Z := by
  simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma seamB_sound {X Y Z Z' : Fin 3 → Z5} (h : seamB X Y Z Z' = true) : Seam (evv X) (evv Y) (evv Z) (evv Z') := by
  simp only [seamB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨hN, h⟩ := h
  rintro ⟨i, j, k, e⟩
  have e1 : ev (det5 Z' Y Z) = i * ev (det5 X Y Z) := by rw [ev_det, ev_det, e, det_comb1]
  have e2 : ev (det5 X Z' Z) = j * ev (det5 X Y Z) := by rw [ev_det, ev_det, e, det_comb2]
  have e3 : ev (det5 X Y Z') = k * ev (det5 X Y Z) := by rw [ev_det, ev_det, e, det_comb3]
  rw [intQ_complete hN e1, intQ_complete hN e2, intQ_complete hN e3] at h
  simp at h

/-! ## Scaling and the parents -/

noncomputable def ev3 (D : ℕ) (X : Fin 3 → Z5) : Fin 3 → ℝ := (1 / (D : ℝ)) • evv X

lemma same_smul {c : ℝ} (hc : c ≠ 0) {X Y Z Z' : Fin 3 → ℝ} (h : SameLattice X Y Z Z') :
    SameLattice (c • X) (c • Y) (c • Z) (c • Z') := by
  obtain ⟨i, j, e⟩ := h; exact ⟨i, j, by rw [e]; module⟩

lemma seam_smul {c : ℝ} (hc : c ≠ 0) {X Y Z Z' : Fin 3 → ℝ} (h : Seam X Y Z Z') :
    Seam (c • X) (c • Y) (c • Z) (c • Z') := by
  rintro ⟨i, j, k, e⟩; apply h; refine ⟨i, j, k, smul_right_injective _ hc ?_⟩
  simp only at e ⊢; rw [e]; module

theorem check_all {n : ℕ} (T : List (Fin n × Fin n × Fin n)) (q : Fin n → Fin 3 → Z5) (D : ℕ) (hD : D ≠ 0)
    (p : Fin n → Fin 3 → ℝ) (hp : ∀ i, p i = ev3 D (q i)) (e : Fin n × Fin n × Fin n × Fin n → Bool)
    (h : (walls T).all (fun w => if e w then tieB (q w.1) (q w.2.1) (q w.2.2.1) (q w.2.2.2) else
      seamB (q w.1) (q w.2.1) (q w.2.2.1) (q w.2.2.2) && seamB (q w.1) (q w.2.1) (q w.2.2.2) (q w.2.2.1)) = true) :
    ∀ w ∈ walls T, (e w = true → Tie p w) ∧ (e w = false → Break p w) := by
  intro w hw
  have hw' := List.all_eq_true.mp h w hw
  have hc : (1 / (D : ℝ)) ≠ 0 := by positivity
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [if_pos he] at hw'
    simp only [Tie, hp, ev3]; exact same_smul hc (tieB_sound hw')
  · rw [if_neg (by simp [he])] at hw'
    simp only [Bool.and_eq_true] at hw'
    simp only [Break, hp, ev3]; exact ⟨seam_smul hc (seamB_sound hw'.1), seam_smul hc (seamB_sound hw'.2)⟩

/-! ## Signed permutations carry walls -/

def sp (σ : Fin 3 → Fin 3) (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => if ε i then -x (σ i) else x (σ i)

lemma sp_inj {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) (ε : Fin 3 → Bool) : Function.Injective (sp σ ε) := by
  intro x y h
  have hs : Function.Surjective σ := Finite.surjective_of_injective hσ
  funext m; obtain ⟨i, rfl⟩ := hs m
  have := congrFun h i; simp only [sp] at this; split_ifs at this <;> linarith

lemma seam_sp {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) (ε : Fin 3 → Bool) {X Y Z Z' : Fin 3 → ℝ}
    (h : Seam X Y Z Z') : Seam (sp σ ε X) (sp σ ε Y) (sp σ ε Z) (sp σ ε Z') := by
  rintro ⟨i, j, k, e⟩; apply h; refine ⟨i, j, k, sp_inj hσ ε ?_⟩
  rw [e]; funext m; simp only [sp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

def Brk (X Y Z Z' : Fin 3 → ℝ) : Prop := Seam X Y Z Z' ∧ Seam X Y Z' Z

lemma brk_of {σ : Fin 3 → Fin 3} {ε : Fin 3 → Bool} (hσ : Function.Injective σ) {X Y Z Z' A B C E : Fin 3 → ℝ}
    (h : Brk X Y Z Z') (hA : sp σ ε X = A) (hB : sp σ ε Y = B) (hC : sp σ ε Z = C) (hE : sp σ ε Z' = E) :
    Brk A B C E := by
  subst hA hB hC hE; exact ⟨seam_sp hσ ε h.1, seam_sp hσ ε h.2⟩

lemma seam_xy {X Y Z Z' : Fin 3 → ℝ} (h : Seam Y X Z Z') : Seam X Y Z Z' := by
  rintro ⟨i, j, k, e⟩; exact h ⟨j, i, k, by rw [e]; abel⟩

lemma brk_xy {X Y Z Z' : Fin 3 → ℝ} (h : Brk Y X Z Z') : Brk X Y Z Z' := ⟨seam_xy h.1, seam_xy h.2⟩
lemma brk_zz {X Y Z Z' : Fin 3 → ℝ} (h : Brk X Y Z' Z) : Brk X Y Z Z' := ⟨h.2, h.1⟩

/-! ## Representative walls of the families, both ways -/

lemma rep_s0 {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Brk ![s, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  ⟨cube_rd_inface_seam h1 h2, by
    have := seam_sp (σ := ![0, 2, 1]) (ε := ![false, false, false]) (by decide) (cube_rd_inface_seam h1 h2)
    convert this using 1 <;> funext k <;> fin_cases k <;> simp [sp]⟩

lemma rep_s1 {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Brk ![1, 1, 1] ![1, 1, -1] ![s, 0, 0] ![0, s, 0] :=
  ⟨cube_rd_edge_seam h1 h2, by
    have := seam_sp (σ := ![1, 0, 2]) (ε := ![false, false, false]) (by decide) (cube_rd_edge_seam h1 h2)
    convert this using 1 <;> funext k <;> fin_cases k <;> simp [sp]⟩

lemma rep_t0 {t : ℝ} (ht : 1 < t) : Brk ![0, 1, t] ![0, -1, t] ![t, 0, 1] ![-t, 0, 1] :=
  ⟨jitterbug_square_seam ht, by
    have := seam_sp (σ := ![0, 1, 2]) (ε := ![true, false, false]) (by decide) (jitterbug_square_seam ht)
    convert this using 1 <;> funext k <;> fin_cases k <;> simp [sp]⟩

lemma rep_t1 {t : ℝ} (ht : 1 < t) : Brk ![0, 1, t] ![t, 0, 1] ![1, t, 0] ![0, -1, t] := by
  refine ⟨jitterbug_edge_seam ht, ?_⟩
  rintro ⟨i, j, k, e⟩
  have h0 := congrFun e 0
  simp at h0
  -- first coordinate: 1 = j t
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hj' : j ≤ -1 := by omega
    have : (j : ℝ) ≤ -1 := by exact_mod_cast hj'
    nlinarith
  · subst hj; simp at h0
  · have hj' : 1 ≤ j := by omega
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj'
    nlinarith

macro "V" : tactic => `(tactic| (funext k; fin_cases k <;> simp [sp, cubeS, jit] <;> try ring_nf))

/-! ## Every wall -/

def tetra5 : Fin 4 → Fin 3 → Z5 := ![![(1, 0), (1, 0), (1, 0)],
    ![(1, 0), (-1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (1, 0)]]

def octa5 : Fin 6 → Fin 3 → Z5 := ![![(1, 0), (0, 0), (0, 0)],
    ![(-1, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (0, 0)],
    ![(0, 0), (-1, 0), (0, 0)],
    ![(0, 0), (0, 0), (1, 0)],
    ![(0, 0), (0, 0), (-1, 0)]]

def cube5 : Fin 14 → Fin 3 → Z5 := ![![(1, 0), (1, 0), (1, 0)],
    ![(1, 0), (1, 0), (-1, 0)],
    ![(1, 0), (-1, 0), (1, 0)],
    ![(1, 0), (-1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (1, 0)],
    ![(-1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (-1, 0), (-1, 0)],
    ![(1, 0), (0, 0), (0, 0)],
    ![(-1, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (0, 0)],
    ![(0, 0), (-1, 0), (0, 0)],
    ![(0, 0), (0, 0), (1, 0)],
    ![(0, 0), (0, 0), (-1, 0)]]

def rd5 : Fin 14 → Fin 3 → Z5 := ![![(1, 0), (1, 0), (1, 0)],
    ![(1, 0), (1, 0), (-1, 0)],
    ![(1, 0), (-1, 0), (1, 0)],
    ![(1, 0), (-1, 0), (-1, 0)],
    ![(-1, 0), (1, 0), (1, 0)],
    ![(-1, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (1, 0)],
    ![(-1, 0), (-1, 0), (-1, 0)],
    ![(2, 0), (0, 0), (0, 0)],
    ![(-2, 0), (0, 0), (0, 0)],
    ![(0, 0), (2, 0), (0, 0)],
    ![(0, 0), (-2, 0), (0, 0)],
    ![(0, 0), (0, 0), (2, 0)],
    ![(0, 0), (0, 0), (-2, 0)]]

def cuboct5 : Fin 12 → Fin 3 → Z5 := ![![(0, 0), (1, 0), (1, 0)],
    ![(0, 0), (1, 0), (-1, 0)],
    ![(0, 0), (-1, 0), (1, 0)],
    ![(0, 0), (-1, 0), (-1, 0)],
    ![(1, 0), (0, 0), (1, 0)],
    ![(1, 0), (0, 0), (-1, 0)],
    ![(-1, 0), (0, 0), (1, 0)],
    ![(-1, 0), (0, 0), (-1, 0)],
    ![(1, 0), (1, 0), (0, 0)],
    ![(1, 0), (-1, 0), (0, 0)],
    ![(-1, 0), (1, 0), (0, 0)],
    ![(-1, 0), (-1, 0), (0, 0)]]

def ico5 : Fin 12 → Fin 3 → Z5 := ![![(0, 0), (2, 0), (1, 1)],
    ![(0, 0), (2, 0), (-1, -1)],
    ![(0, 0), (-2, 0), (1, 1)],
    ![(0, 0), (-2, 0), (-1, -1)],
    ![(1, 1), (0, 0), (2, 0)],
    ![(1, 1), (0, 0), (-2, 0)],
    ![(-1, -1), (0, 0), (2, 0)],
    ![(-1, -1), (0, 0), (-2, 0)],
    ![(2, 0), (1, 1), (0, 0)],
    ![(2, 0), (-1, -1), (0, 0)],
    ![(-2, 0), (1, 1), (0, 0)],
    ![(-2, 0), (-1, -1), (0, 0)]]

def dodeca5 : Fin 32 → Fin 3 → Z5 := ![![(10, 0), (10, 0), (10, 0)],
    ![(10, 0), (10, 0), (-10, 0)],
    ![(10, 0), (-10, 0), (10, 0)],
    ![(10, 0), (-10, 0), (-10, 0)],
    ![(-10, 0), (10, 0), (10, 0)],
    ![(-10, 0), (10, 0), (-10, 0)],
    ![(-10, 0), (-10, 0), (10, 0)],
    ![(-10, 0), (-10, 0), (-10, 0)],
    ![(0, 0), (-5, 5), (5, 5)],
    ![(0, 0), (-5, 5), (-5, -5)],
    ![(0, 0), (5, -5), (5, 5)],
    ![(0, 0), (5, -5), (-5, -5)],
    ![(5, 5), (0, 0), (-5, 5)],
    ![(-5, -5), (0, 0), (-5, 5)],
    ![(5, 5), (0, 0), (5, -5)],
    ![(-5, -5), (0, 0), (5, -5)],
    ![(-5, 5), (5, 5), (0, 0)],
    ![(-5, 5), (-5, -5), (0, 0)],
    ![(5, -5), (5, 5), (0, 0)],
    ![(5, -5), (-5, -5), (0, 0)],
    ![(5, 3), (5, 1), (0, 0)],
    ![(5, 1), (0, 0), (5, 3)],
    ![(0, 0), (5, 3), (5, 1)],
    ![(5, 1), (0, 0), (-5, -3)],
    ![(0, 0), (5, 3), (-5, -1)],
    ![(5, 3), (-5, -1), (0, 0)],
    ![(0, 0), (-5, -3), (5, 1)],
    ![(0, 0), (-5, -3), (-5, -1)],
    ![(-5, -3), (5, 1), (0, 0)],
    ![(-5, -1), (0, 0), (5, 3)],
    ![(-5, -1), (0, 0), (-5, -3)],
    ![(-5, -3), (-5, -1), (0, 0)]]


theorem tetra_every_wall : ∀ w ∈ walls tetraTris, Tie tetra w := fun w hw =>
  (check_all tetraTris tetra5 1 one_ne_zero tetra
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [tetra, tetra5, ev3, evv, ev])
    (fun _ => true) (by decide +kernel) w hw).1 rfl

theorem octa_every_wall : ∀ w ∈ walls octaTris, Tie octa w := fun w hw =>
  (check_all octaTris octa5 1 one_ne_zero octa
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [octa, octa5, ev3, evv, ev])
    (fun _ => true) (by decide +kernel) w hw).1 rfl

theorem cube_every_wall : ∀ w ∈ walls cubeTris,
    (w.1 < 8 ∧ w.2.1 < 8 → Break (cubeS 1) w) ∧ (¬ (w.1 < 8 ∧ w.2.1 < 8) → Tie (cubeS 1) w) := by
  intro w hw
  have := check_all cubeTris cube5 1 one_ne_zero (cubeS 1)
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [cubeS, cube5, ev3, evv, ev])
    (fun w => !decide (w.1 < 8 ∧ w.2.1 < 8)) (by decide +kernel) w hw
  refine ⟨fun h => this.2 (by simp [h]), fun h => this.1 (by simp [h])⟩

theorem rd_every_wall : ∀ w ∈ walls cubeTris, Tie (cubeS 2) w := fun w hw =>
  (check_all cubeTris rd5 1 one_ne_zero (cubeS 2)
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [cubeS, rd5, ev3, evv, ev])
    (fun _ => true) (by decide +kernel) w hw).1 rfl

theorem cuboct_every_wall : ∀ w ∈ walls jitTris, Tie (jit 1) w := fun w hw =>
  (check_all jitTris cuboct5 1 one_ne_zero (jit 1)
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [jit, cuboct5, ev3, evv, ev])
    (fun _ => true) (by decide +kernel) w hw).1 rfl

theorem icosahedron_every_wall : ∀ w ∈ walls jitTris, Break (jit ((1 + √5) / 2)) w := fun w hw =>
  (check_all jitTris ico5 2 two_ne_zero (jit ((1 + √5) / 2))
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [jit, ico5, ev3, evv, ev] <;> ring)
    (fun _ => false) (by decide +kernel) w hw).2 rfl

theorem dodecahedron_every_wall : ∀ w ∈ walls dodecaTris, Break dodeca w := fun w hw =>
  (check_all dodecaTris dodeca5 10 (by norm_num) dodeca
    (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [dodeca, dodeca5, ev3, evv, ev] <;> ring)
    (fun _ => false) (by decide +kernel) w hw).2 rfl

theorem cube_rd_every_wall {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : ∀ w ∈ walls cubeTris, Break (cubeS s) w := by
  have r0 := rep_s0 h1 h2
  have r1 := rep_s1 h1 h2
  have hW : walls cubeTris = [(0, 8, 1, 2), (0, 2, 8, 12), (2, 8, 0, 3), (2, 3, 8, 11), (3, 8, 2, 1), (1, 8, 3, 0), (4, 9, 6, 5), (4, 5, 9, 10), (5, 9, 4, 7), (5, 7, 9, 13), (7, 9, 5, 6), (6, 9, 7, 4), (0, 10, 4, 1), (0, 1, 10, 8), (1, 10, 0, 5), (1, 5, 10, 13), (5, 10, 1, 4), (4, 10, 5, 0), (2, 11, 3, 6), (2, 6, 11, 12), (6, 11, 2, 7), (6, 7, 11, 9), (7, 11, 6, 3), (3, 11, 7, 2), (0, 12, 2, 4), (0, 4, 12, 10), (4, 12, 0, 6), (4, 6, 12, 9), (6, 12, 4, 2), (2, 12, 6, 0), (1, 13, 5, 3), (1, 3, 13, 8), (3, 13, 1, 7), (3, 7, 13, 11), (7, 13, 3, 5), (5, 13, 7, 1)] := by decide +kernel
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact brk_xy (brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![false, false, false]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_of (σ := ![0, 2, 1]) (ε := ![false, false, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_of (σ := ![0, 1, 2]) (ε := ![false, true, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![false, true, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![false, true, true]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_xy (brk_of (σ := ![0, 1, 2]) (ε := ![false, false, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_of (σ := ![0, 1, 2]) (ε := ![true, false, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![true, false, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![true, false, true]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_of (σ := ![0, 2, 1]) (ε := ![true, false, true]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_of (σ := ![0, 1, 2]) (ε := ![true, true, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![true, true, false]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_xy (brk_of (σ := ![1, 0, 2]) (ε := ![false, false, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![false, false, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 0, 2]) (ε := ![false, false, true]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![false, false, true]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_of (σ := ![1, 0, 2]) (ε := ![true, false, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 0, 2]) (ε := ![true, false, false]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 0, 2]) (ε := ![false, true, false]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![false, true, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_of (σ := ![1, 0, 2]) (ε := ![true, true, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![true, true, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 0, 2]) (ε := ![true, true, true]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_xy (brk_of (σ := ![1, 0, 2]) (ε := ![false, true, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![false, false, false]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![false, false, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![true, false, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 2, 1]) (ε := ![true, false, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![true, true, false]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![false, true, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![false, false, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 2, 1]) (ε := ![false, false, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![false, true, true]) (by decide) r0 (by V) (by V) (by V) (by V)))
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![false, true, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![true, true, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![true, false, true]) (by decide) r0 (by V) (by V) (by V) (by V)))

theorem jitterbug_every_wall {t : ℝ} (ht : 1 < t) : ∀ w ∈ walls jitTris, Break (jit t) w := by
  have r0 := rep_t0 ht
  have r1 := rep_t1 ht
  have hW : walls jitTris = [(0, 2, 4, 6), (2, 4, 0, 9), (0, 6, 2, 10), (0, 4, 8, 2), (4, 8, 0, 5), (0, 10, 6, 8), (0, 8, 10, 4), (8, 10, 0, 1), (1, 5, 3, 8), (1, 3, 7, 5), (3, 7, 1, 11), (1, 8, 5, 10), (1, 7, 10, 3), (7, 10, 1, 6), (1, 10, 8, 7), (2, 9, 4, 11), (2, 6, 11, 0), (6, 11, 2, 7), (2, 11, 9, 6), (3, 5, 9, 1), (5, 9, 3, 4), (3, 11, 7, 9), (3, 9, 11, 5), (9, 11, 3, 2), (4, 5, 8, 9), (5, 8, 4, 1), (4, 9, 5, 2), (6, 10, 7, 0), (6, 7, 11, 10), (7, 11, 6, 3)] := by decide +kernel
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![false, false, false]) (by decide) r0 (by V) (by V) (by V) (by V)
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![false, true, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![true, false, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![false, false, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![false, false, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![true, false, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![false, false, false]) (by decide) r1 (by V) (by V) (by V) (by V)))
  · exact brk_of (σ := ![1, 2, 0]) (ε := ![false, false, false]) (by decide) r0 (by V) (by V) (by V) (by V)
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![false, false, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![false, false, true]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![0, 1, 2]) (ε := ![true, true, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![false, false, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![true, false, true]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![true, false, true]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![true, false, true]) (by decide) r1 (by V) (by V) (by V) (by V)))
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![false, true, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![true, true, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![true, true, false]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![true, true, false]) (by decide) r1 (by V) (by V) (by V) (by V)))
  · exact brk_of (σ := ![0, 1, 2]) (ε := ![false, true, true]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![false, true, true]) (by decide) r1 (by V) (by V) (by V) (by V)
  · exact brk_xy (brk_of (σ := ![1, 2, 0]) (ε := ![true, true, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_xy (brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![false, true, true]) (by decide) r1 (by V) (by V) (by V) (by V)))
  · exact brk_zz (brk_of (σ := ![1, 2, 0]) (ε := ![false, true, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_of (σ := ![2, 0, 1]) (ε := ![false, false, false]) (by decide) r0 (by V) (by V) (by V) (by V)
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![false, false, true]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![false, true, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![true, false, false]) (by decide) r1 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![true, false, false]) (by decide) r0 (by V) (by V) (by V) (by V))
  · exact brk_zz (brk_of (σ := ![2, 0, 1]) (ε := ![true, true, true]) (by decide) r1 (by V) (by V) (by V) (by V))

/-! ## One lattice: all sectors of a tied parent -/

/-- one step of a search through the sectors: add every sector across a wall from one already reached -/
def step {n : ℕ} (E : List (Finset (Fin n) × Finset (Fin n))) (S : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  (S ++ E.filterMap (fun e => if e.1 ∈ S then some e.2 else if e.2 ∈ S then some e.1 else none)).dedup

/-- the pairs of sectors meeting at each wall -/
def wallE {n : ℕ} (T : List (Fin n × Fin n × Fin n)) : List (Finset (Fin n) × Finset (Fin n)) :=
  (walls T).map fun w => ({w.1, w.2.1, w.2.2.1}, {w.1, w.2.1, w.2.2.2})

lemma reach_eq {n : ℕ} {M : Type} (E : List (Finset (Fin n) × Finset (Fin n))) (f : Finset (Fin n) → M)
    (hE : ∀ e ∈ E, f e.1 = f e.2) (x0 : Finset (Fin n)) : ∀ k, ∀ y ∈ (step E)^[k] [x0], f y = f x0 := by
  intro k
  induction k with
  | zero => intro y hy; simp at hy; rw [hy]
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', step, List.mem_dedup, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ih y hy
    · obtain ⟨e, he, hy⟩ := List.mem_filterMap.mp hy
      split_ifs at hy with h1 h2
      · simp only [Option.some.injEq] at hy; subst hy; rw [← hE e he]; exact ih _ h1
      · simp only [Option.some.injEq] at hy; subst hy; rw [hE e he]; exact ih _ h2

lemma same_lat {X Y Z Z' : Fin 3 → ℝ} (h : SameLattice X Y Z Z') : lat X Y Z = lat X Y Z' := by
  obtain ⟨i, j, e⟩ := h
  have hX : ∀ {P Q R : Fin 3 → ℝ}, P ∈ lat P Q R := fun {P Q R} => Submodule.subset_span (by simp)
  have hY : ∀ {P Q R : Fin 3 → ℝ}, Q ∈ lat P Q R := fun {P Q R} => Submodule.subset_span (by simp)
  apply le_antisymm
  · rw [lat, Submodule.span_le]
    rintro W (rfl | rfl | rfl)
    · exact hX
    · exact hY
    · exact mem_lat.mpr ⟨i, j, -1, by rw [e]; push_cast; module⟩
  · rw [lat, Submodule.span_le]
    rintro W (rfl | rfl | rfl)
    · exact hX
    · exact hY
    · exact mem_lat.mpr ⟨i, j, -1, by rw [e]; push_cast; module⟩

theorem one_lattice_of {n : ℕ} (T : List (Fin n × Fin n × Fin n)) (p : Fin n → Fin 3 → ℝ)
    (hT : ∀ w ∈ walls T, Tie p w) (k : ℕ) (t0 : Fin n × Fin n × Fin n)
    (hreach : T.all (fun t => decide (({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∈ (step (wallE T))^[k] [{t0.1, t0.2.1, t0.2.2}])) = true) :
    ∀ t ∈ T, ∀ t' ∈ T, lat (p t.1) (p t.2.1) (p t.2.2) = lat (p t'.1) (p t'.2.1) (p t'.2.2) := by
  let f : Finset (Fin n) → Submodule ℤ (Fin 3 → ℝ) := fun s => Submodule.span ℤ (p '' (s : Set (Fin n)))
  have hf : ∀ a b c : Fin n, f {a, b, c} = lat (p a) (p b) (p c) := by
    intro a b c; simp only [f, lat, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hE : ∀ e ∈ wallE T, f e.1 = f e.2 := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
    simp only [hf]; exact same_lat (hT w hw)
  have key : ∀ t ∈ T, lat (p t.1) (p t.2.1) (p t.2.2) = f {t0.1, t0.2.1, t0.2.2} := by
    intro t ht
    have := List.all_eq_true.mp hreach t ht
    rw [← hf]; exact reach_eq _ f hE _ k _ (of_decide_eq_true this)
  intro t ht t' ht'
  rw [key t ht, key t' ht']

theorem tetra_one_lattice : ∀ t ∈ tetraTris, ∀ t' ∈ tetraTris,
    lat (tetra t.1) (tetra t.2.1) (tetra t.2.2) = lat (tetra t'.1) (tetra t'.2.1) (tetra t'.2.2) :=
  one_lattice_of tetraTris tetra tetra_every_wall 4 (0, 1, 2) (by decide +kernel)

theorem octa_one_lattice : ∀ t ∈ octaTris, ∀ t' ∈ octaTris,
    lat (octa t.1) (octa t.2.1) (octa t.2.2) = lat (octa t'.1) (octa t'.2.1) (octa t'.2.2) :=
  one_lattice_of octaTris octa octa_every_wall 8 (octaTris.headD (0, 0, 0)) (by decide +kernel)

theorem cuboct_one_lattice : ∀ t ∈ jitTris, ∀ t' ∈ jitTris,
    lat (jit 1 t.1) (jit 1 t.2.1) (jit 1 t.2.2) = lat (jit 1 t'.1) (jit 1 t'.2.1) (jit 1 t'.2.2) :=
  one_lattice_of jitTris (jit 1) cuboct_every_wall 20 (jitTris.headD (0, 0, 0)) (by decide +kernel)

theorem rd_one_lattice : ∀ t ∈ cubeTris, ∀ t' ∈ cubeTris,
    lat (cubeS 2 t.1) (cubeS 2 t.2.1) (cubeS 2 t.2.2) = lat (cubeS 2 t'.1) (cubeS 2 t'.2.1) (cubeS 2 t'.2.2) :=
  one_lattice_of cubeTris (cubeS 2) rd_every_wall 24 (cubeTris.headD (0, 0, 0)) (by decide +kernel)

/-! ## The two movements classified -/

lemma seam_not_same {X Y Z Z' : Fin 3 → ℝ} (h : Seam X Y Z Z') : ¬ SameLattice X Y Z Z' := by
  rintro ⟨i, j, e⟩; exact h ⟨i, j, -1, by rw [e]; push_cast; module⟩

lemma seam_lat_ne {X Y Z Z' : Fin 3 → ℝ} (h : Seam X Y Z Z') : lat X Y Z ≠ lat X Y Z' := by
  intro e
  have : Z' ∈ lat X Y Z := e ▸ (Submodule.subset_span (by simp) : Z' ∈ lat X Y Z')
  obtain ⟨a, b, c, hc⟩ := mem_lat.mp this
  exact h ⟨a, b, c, hc⟩

lemma lat_set {X Y Z X' Y' Z' : Fin 3 → ℝ} (h : ({X, Y, Z} : Set (Fin 3 → ℝ)) = {X', Y', Z'}) :
    lat X Y Z = lat X' Y' Z' := by
  unfold lat; rw [h]

/-- **Fuller's movement classified**: for `t ≥ 1` the lattice continues across every wall exactly at `t = 1`. -/
theorem jitterbug_classify {t : ℝ} (ht : 1 ≤ t) : (∀ w ∈ walls jitTris, Tie (jit t) w) ↔ t = 1 := by
  constructor
  · intro h
    by_contra h1
    have ht' : 1 < t := lt_of_le_of_ne ht (Ne.symm h1)
    have hw : ((0, 2, 4, 6) : Fin 12 × Fin 12 × Fin 12 × Fin 12) ∈ walls jitTris := by decide +kernel
    exact seam_not_same (jitterbug_every_wall ht' _ hw).1 (h _ hw)
  · rintro rfl; exact cuboct_every_wall

/-- and all twenty sectors span one lattice exactly at `t = 1`: tie and one lattice go together along the movement -/
theorem jitterbug_one_lattice_iff {t : ℝ} (ht : 1 ≤ t) : (∀ a ∈ jitTris, ∀ b ∈ jitTris,
    lat (jit t a.1) (jit t a.2.1) (jit t a.2.2) = lat (jit t b.1) (jit t b.2.1) (jit t b.2.2)) ↔ t = 1 := by
  constructor
  · intro h
    by_contra h1
    have ht' : 1 < t := lt_of_le_of_ne ht (Ne.symm h1)
    have hw : ((0, 2, 4, 6) : Fin 12 × Fin 12 × Fin 12 × Fin 12) ∈ walls jitTris := by decide +kernel
    have e := h (4, 0, 2) (by decide) (2, 0, 6) (by decide)
    apply seam_lat_ne (jitterbug_every_wall ht' _ hw).1
    exact (lat_set (Set.ext fun _ => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)).trans (e.trans (lat_set (Set.ext fun _ => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)))
  · rintro rfl; exact cuboct_one_lattice

/-- **The cube's movement classified**: for `1 ≤ s ≤ 2` the lattice continues across every wall exactly at `s = 2`. -/
theorem cube_rd_classify {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : (∀ w ∈ walls cubeTris, Tie (cubeS s) w) ↔ s = 2 := by
  constructor
  · intro h
    by_contra hs
    have hw : ((0, 2, 8, 12) : Fin 14 × Fin 14 × Fin 14 × Fin 14) ∈ walls cubeTris := by decide +kernel
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact seam_not_same ((cube_every_wall _ hw).1 (by decide)).1 (h _ hw)
    · exact seam_not_same (cube_rd_every_wall h1' (lt_of_le_of_ne h2 hs) _ hw).1 (h _ hw)
  · rintro rfl; exact rd_every_wall

/-- and all twenty-four sectors span one lattice exactly at `s = 2` -/
theorem cube_rd_one_lattice_iff {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : (∀ a ∈ cubeTris, ∀ b ∈ cubeTris,
    lat (cubeS s a.1) (cubeS s a.2.1) (cubeS s a.2.2) = lat (cubeS s b.1) (cubeS s b.2.1) (cubeS s b.2.2)) ↔ s = 2 := by
  constructor
  · intro h
    by_contra hs
    have hw : ((0, 2, 8, 12) : Fin 14 × Fin 14 × Fin 14 × Fin 14) ∈ walls cubeTris := by decide +kernel
    have e := h (8, 0, 2) (by decide) (12, 2, 0) (by decide)
    have hb : Break (cubeS s) (0, 2, 8, 12) := by
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact (cube_every_wall _ hw).1 (by decide)
      · exact cube_rd_every_wall h1' (lt_of_le_of_ne h2 hs) _ hw
    apply seam_lat_ne hb.1
    exact (lat_set (Set.ext fun _ => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)).trans (e.trans (lat_set (Set.ext fun _ => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)))
  · rintro rfl; exact rd_one_lattice

/-- The cube's 36 walls: 12 along its edges, 24 inside its faces. -/
theorem cube_edge_count : ((walls cubeTris).filter (fun w => decide (w.1 < 8 ∧ w.2.1 < 8))).length = 12 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- The parents stay convex for `1 ≤ s ≤ 2`: every corner lies on the inner side of the plane of every face. -/
theorem cubeS_convex {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : ∀ t ∈ cubeTris, ∀ q : Fin 14,
    det3 (cubeS s t.2.1 - cubeS s t.1) (cubeS s t.2.2 - cubeS s t.1) (cubeS s q - cubeS s t.1) ≤ 0 := by
  intro t ht q
  simp only [cubeTris, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases q <;> simp [cubeS, det3] <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The icosahedron `jit φ` in the six-dimensional lift: each corner is `±v k` as `jv` says. -/
theorem ico_corners_lift : ∀ i, jit Lift.φ i = Props.sc (jv i) := by
  intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [jit, Props.sc, Lift.v, jv]

/-- and each of its twenty triangles is one of the twenty faces of `Lift.faces`. -/
theorem ico_tris_faces : ∀ t ∈ jitTris, ∃ f ∈ Lift.faces, f.Perm [jv t.1, jv t.2.1, jv t.2.2] := by
  decide +kernel

theorem walls_closed : closed tetraTris = true ∧ closed octaTris = true ∧ closed cubeTris = true ∧
    closed jitTris = true ∧ closed dodecaTris = true := by decide +kernel

theorem walls_count : (walls tetraTris).length = 6 ∧ (walls octaTris).length = 12 ∧ (walls cubeTris).length = 36 ∧
    (walls jitTris).length = 30 ∧ (walls dodecaTris).length = 90 := by decide +kernel

end DictoHeptahedra.Walls
