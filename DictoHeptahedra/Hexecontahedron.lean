module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Walls

@[expose] public section

/-!
# The twenty first cubes and the rhombic hexecontahedron (DICTO, 22 Dec 2026)

Each first cube is the union of the segments from the centre to its three outer rhombi (the faces at the corner sum,
`first_cube_star`), so the twenty first cubes fill the star of their sixty outer rhombi. The corners of those rhombi,
the points `placeR f δ` for `δ ∈ {0, 1}³` not zero, are exactly the 62 corners of the rhombic hexecontahedron: the
twelve corners `±v k` of the icosahedron, the twenty corners of a dodecahedron scaled by `φ²` (the corner sums of the
faces) and the thirty corners of an icosidodecahedron scaled by `2` (the sums over the edges), all scaled by `2/3`
(`hexecontahedron_corners`, `rhex_card`). The check is exact, over the numbers `a + b √5`, run by the kernel.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Shadow

open Real Lift Props Walls

/-! ## Each first cube is the star of its outer rhombi -/

lemma placeR_smul (f : List (Bool × Fin 6)) (τ : ℝ) (u : Fin 3 → ℝ) : placeR f (τ • u) = τ • placeR f u := by
  simp only [placeR, frame, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]; congr 2 <;> ring_nf

lemma cube0_iff (u : Fin 3 → ℝ) : u ∈ Families.cube 0 ↔ ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
  simp [Families.cube]

theorem first_cube_star (f : List (Bool × Fin 6)) :
    placeR f '' Families.cube 0 =
      {x | ∃ i : Fin 3, ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Families.cube 0, u i = 1 ∧ x = τ • placeR f u} := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [cube0_iff] at hu
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    by_cases h0 : u i = 0
    · refine ⟨i, 0, ⟨le_refl _, zero_le_one⟩, fun _ => 1, by rw [cube0_iff]; intro; norm_num, rfl, ?_⟩
      have : u = 0 := by
        funext j; have := hi j (Finset.mem_univ _); have := (hu j).1; simp; linarith
      rw [this]; simp [placeR, frame]
    · have hpos : 0 < u i := lt_of_le_of_ne (hu i).1 (Ne.symm h0)
      refine ⟨i, u i, ⟨(hu i).1, (hu i).2⟩, (u i)⁻¹ • u, ?_, by simp [hpos.ne'], ?_⟩
      · rw [cube0_iff]; intro j
        simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg (inv_nonneg.2 hpos.le) (hu j).1,
          by rw [inv_mul_le_iff₀ hpos]; simpa using hi j (Finset.mem_univ _)⟩
      · rw [← placeR_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · rintro ⟨i, τ, ⟨h0, h1⟩, u, hu, -, rfl⟩
    refine ⟨τ • u, ?_, placeR_smul f τ u⟩
    rw [cube0_iff] at hu ⊢; intro j
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg h0 (hu j).1, by nlinarith [(hu j).1, (hu j).2]⟩

/-! ## The corners, exactly -/

def neg5 (x : Z5) : Z5 := (-x.1, -x.2)

lemma ev_neg5 (x : Z5) : ev (neg5 x) = -ev x := by simp [ev, neg5]; ring

/-- `2 v k` over `a + b √5` -/
def v5 : Fin 6 → Fin 3 → Z5 := ![![(0, 0), (2, 0), (1, 1)], ![(0, 0), (-2, 0), (1, 1)], ![(2, 0), (1, 1), (0, 0)],
  ![(-2, 0), (1, 1), (0, 0)], ![(1, 1), (0, 0), (2, 0)], ![(1, 1), (0, 0), (-2, 0)]]

def sc5 (c : Bool × Fin 6) : Fin 3 → Z5 := fun k => if c.1 then v5 c.2 k else neg5 (v5 c.2 k)

lemma evv_sc5 (c : Bool × Fin 6) : evv (sc5 c) = (2 : ℝ) • sc c := by
  obtain ⟨b, j⟩ := c
  funext k
  cases b <;> fin_cases j <;> fin_cases k <;> simp [evv, sc5, sc, v5, Lift.v, φ, ev, neg5] <;> ring

/-- twice the corner `placeR f δ` scaled by `3/2`: the sum of the signed axes picked by `δ` -/
def corner5 (f : List (Bool × Fin 6)) (δ : Fin 3 → Bool) : Fin 3 → Z5 := fun k =>
  add5 (add5 (if δ 0 then sc5 (f.getD 0 (true, 0)) k else (0, 0)) (if δ 1 then sc5 (f.getD 1 (true, 0)) k else (0, 0)))
    (if δ 2 then sc5 (f.getD 2 (true, 0)) k else (0, 0))

lemma placeR_corner (f : List (Bool × Fin 6)) (δ : Fin 3 → Bool) :
    placeR f (fun i => if δ i then 1 else 0) = (1 / 3 : ℝ) • evv (corner5 f δ) := by
  have e := fun c k => congrFun (evv_sc5 c) k
  simp only [evv, Pi.smul_apply, smul_eq_mul] at e
  funext k
  simp only [placeR, frame, corner5, evv, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ev_add]
  have e0 : ev ((0, 0) : Z5) = 0 := by simp [ev]
  cases δ 0 <;> cases δ 1 <;> cases δ 2 <;> simp only [e, e0, ite_true, ite_false, Bool.false_eq_true] <;> simp <;> ring

/-- twice the five generators of `rhex` -/
def g5 : Fin 5 → Fin 3 → Z5 := ![![(0, 0), (2, 0), (1, 1)], ![(3, 1), (3, 1), (3, 1)], ![(0, 0), (4, 2), (1, 1)],
  ![(0, 0), (0, 0), (2, 2)], ![(1, 1), (2, 0), (3, 1)]]

noncomputable def gR : Fin 5 → Fin 3 → ℝ := ![![0, 1, φ], ![φ ^ 2, φ ^ 2, φ ^ 2], ![0, φ ^ 3, φ], ![0, 0, 2 * φ], ![φ, 1, φ ^ 2]]

lemma s5' : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

lemma evv_g5 (j : Fin 5) : evv (g5 j) = (2 : ℝ) • gR j := by
  funext k
  fin_cases j <;> fin_cases k <;> simp [evv, g5, gR, φ, ev] <;> ring_nf <;> simp [s5'] <;> ring_nf <;>
    nlinarith [s5', Real.sqrt_nonneg 5]

def orbit5 (x : Fin 3 → Z5) (k : Fin 3) (e : Fin 3 → Bool) : Fin 3 → Z5 := fun i => if e i then neg5 (x (i + k)) else x (i + k)

lemma evv_orbit5 (x : Fin 3 → Z5) (k : Fin 3) (e : Fin 3 → Bool) :
    evv (orbit5 x k e) = fun i => (if e i then -1 else 1) * evv x (i + k) := by
  funext i; simp only [evv, orbit5]; split_ifs <;> simp [ev_neg5]

def signs : List (Fin 3 → Bool) := [![false, false, false], ![false, false, true], ![false, true, false],
  ![false, true, true], ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

lemma mem_signs (e : Fin 3 → Bool) : e ∈ signs := by
  have : ∀ e : Fin 3 → Bool, e ∈ signs := by decide
  exact this e

def L5 : List (Fin 3 → Z5) :=
  (List.finRange 5).flatMap fun j => (List.finRange 3).flatMap fun k => signs.map fun e => orbit5 (g5 j) k e

lemma evv_inj {x y : Fin 3 → Z5} (h : evv x = evv y) : x = y := by
  funext k; exact ev_inj (congrFun h k)

lemma rhex_eq : rhex = {x | ∃ y ∈ L5, x = (1 / 2 : ℝ) • evv y} := by
  have key : ∀ j : Fin 5, orbit (gR j) = {x | ∃ k e, x = (1 / 2 : ℝ) • evv (orbit5 (g5 j) k e)} := by
    intro j; ext x
    simp only [orbit, Set.mem_setOf_eq, evv_orbit5, evv_g5]
    constructor <;> rintro ⟨k, e, rfl⟩ <;> refine ⟨k, e, ?_⟩ <;> funext i <;> simp <;> ring
  have h0 : orbit ![0, 1, φ] = {x | ∃ k e, x = (1 / 2 : ℝ) • evv (orbit5 (g5 0) k e)} := key 0
  have h1 : orbit ![φ ^ 2, φ ^ 2, φ ^ 2] = {x | ∃ k e, x = (1 / 2 : ℝ) • evv (orbit5 (g5 1) k e)} := key 1
  have h2 : orbit ![0, φ ^ 3, φ] = {x | ∃ k e, x = (1 / 2 : ℝ) • evv (orbit5 (g5 2) k e)} := key 2
  have h3 : orbit ![0, 0, 2 * φ] = {x | ∃ k e, x = (1 / 2 : ℝ) • evv (orbit5 (g5 3) k e)} := key 3
  have h4 : orbit ![φ, 1, φ ^ 2] = {x | ∃ k e, x = (1 / 2 : ℝ) • evv (orbit5 (g5 4) k e)} := key 4
  rw [rhex, h0, h1, h2, h3, h4]
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq, L5, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  constructor
  · rintro (((⟨k, e, rfl⟩) | (⟨k, e, rfl⟩ | ⟨k, e, rfl⟩)) | (⟨k, e, rfl⟩ | ⟨k, e, rfl⟩))
    · exact ⟨_, ⟨0, k, e, mem_signs e, rfl⟩, rfl⟩
    · exact ⟨_, ⟨1, k, e, mem_signs e, rfl⟩, rfl⟩
    · exact ⟨_, ⟨2, k, e, mem_signs e, rfl⟩, rfl⟩
    · exact ⟨_, ⟨3, k, e, mem_signs e, rfl⟩, rfl⟩
    · exact ⟨_, ⟨4, k, e, mem_signs e, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨j, k, e, -, rfl⟩, rfl⟩
    fin_cases j
    · exact Or.inl (Or.inl ⟨k, e, rfl⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨k, e, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨k, e, rfl⟩))
    · exact Or.inr (Or.inl ⟨k, e, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, e, rfl⟩)

lemma corners_sub : ∀ f ∈ faces, ∀ δ ∈ signs, δ ≠ ![false, false, false] → corner5 f δ ∈ L5 := by decide +kernel

lemma corners_sup : ∀ y ∈ L5, ∃ f ∈ faces, ∃ δ ∈ signs, δ ≠ ![false, false, false] ∧ corner5 f δ = y := by
  decide +kernel

/-- **The rhombic hexecontahedron**: the corners of the outer rhombi of the twenty first cubes are exactly the 62
corners of the rhombic hexecontahedron, scaled by `2/3`. -/
theorem hexecontahedron_corners :
    {x | ∃ f ∈ faces, ∃ δ : Fin 3 → Bool, δ ≠ (fun _ => false) ∧ x = placeR f (fun i => if δ i then 1 else 0)} =
      {x | ∃ y ∈ rhex, x = (2 / 3 : ℝ) • y} := by
  have hz : (fun _ => false : Fin 3 → Bool) = ![false, false, false] := by decide
  rw [rhex_eq]; ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, δ, hδ, rfl⟩
    refine ⟨(1 / 2 : ℝ) • evv (corner5 f δ), ⟨_, corners_sub f hf δ (mem_signs δ) (hz ▸ hδ), rfl⟩, ?_⟩
    rw [placeR_corner, smul_smul]; norm_num
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨f, hf, δ, -, hδ, rfl⟩ := corners_sup y hy
    refine ⟨f, hf, δ, hz ▸ hδ, ?_⟩
    rw [placeR_corner, smul_smul]; norm_num

/-- and they are 62 different points: 12 + 20 + 30. -/
theorem rhex_card : rhex.ncard = 62 := by
  have himg : rhex = (fun y => (1 / 2 : ℝ) • evv y) '' (L5.toFinset : Set (Fin 3 → Z5)) := by
    rw [rhex_eq]; ext x; simp [eq_comm]
  have hinj : Function.Injective (fun y : Fin 3 → Z5 => (1 / 2 : ℝ) • evv y) := by
    intro y y' h; apply evv_inj; exact smul_right_injective _ (by norm_num) h
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  decide +kernel

end DictoHeptahedra.Shadow
