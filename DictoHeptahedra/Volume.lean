module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Ammann

@[expose] public section

/-!
# Volumes: no union of cells has the volume of a solid with an oblate golden rhombohedron (DICTO, 15 Dec 2026)

The three corners of a face span a parallelepiped of volume `3 + √5` (`prolate_det`), and across a wall the shared corner
and the two far corners span one of volume `1 + √5` (`oblate_det`); the ratio is `φ` (`prolate_oblate_ratio`). At the
network's scale `2/3` the prolate golden rhombohedron has Lebesgue measure `(8/27)(3 + √5)` (`volume_prolate`), the oblate
one `(8/27)(1 + √5)` (`volume_oblate`), and every cell of the network has half the prolate one's
(`volume_cell`). Since `√5` is irrational, `k` halves of the prolate volume never equal `p` prolate plus `q ≥ 1` oblate
volumes (`half_cells_ne`), so the Lebesgue measure of a finite union of cells that pairwise meet in measure zero is never
`p` times the measure of the network's prolate rhombohedron plus `q ≥ 1` times that of its oblate one
(`cells_volume_ne`).

What this is: a statement about volumes, for the two rhombohedra at the network's own edge length, spanned by corners of
the icosahedron as in `golden_rhombohedron` and `wall_rhombohedron`. That a solid dissected into `p` prolate and `q`
oblate golden rhombohedra has the volume `p VP + q VO`, and that congruent copies have equal volume, are not proved here.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Shadow

open Real Lift Props Tied Walls MeasureTheory

/-! ## Determinants -/

/-- the square of the determinant is the determinant of the dot products (Gram) -/
lemma det3_sq (X Y Z : Fin 3 → ℝ) : det3 X Y Z ^ 2 =
    (X ⬝ᵥ X) * (Y ⬝ᵥ Y) * (Z ⬝ᵥ Z) + 2 * (X ⬝ᵥ Y) * (X ⬝ᵥ Z) * (Y ⬝ᵥ Z)
      - (X ⬝ᵥ X) * (Y ⬝ᵥ Z) ^ 2 - (Y ⬝ᵥ Y) * (X ⬝ᵥ Z) ^ 2 - (Z ⬝ᵥ Z) * (X ⬝ᵥ Y) ^ 2 := by
  simp only [det3, dotProduct, Fin.sum_univ_three]; ring

lemma sqrt5_sq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

lemma dot_phi {d : ℝ} (h : √5 * d = 2 + φ) : d = φ := by
  unfold φ at *
  linear_combination (√5 / 5) * h - (d / 5) * sqrt5_sq + (1 / 10) * sqrt5_sq

lemma dot_neg_phi {d : ℝ} (h : √5 * d = -(2 + φ)) : d = -φ := by
  have := dot_phi (d := -d) (by linarith)
  linarith

/-- **the prolate determinant**: the three corners of a face span a parallelepiped of volume `3 + √5 = 2φ²` -/
theorem prolate_det : ∀ f ∈ faces,
    |det3 (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0)))| = 3 + √5 := by
  intro f hf
  have h01 := golden_rhombohedron f hf 0 1 (by decide)
  have h02 := golden_rhombohedron f hf 0 2 (by decide)
  have h12 := golden_rhombohedron f hf 1 2 (by decide)
  have h20 := golden_rhombohedron f hf 2 0 (by decide)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h02 h12 h20
  have hpos : (0 : ℝ) < 3 + √5 := by linarith [s5]
  rw [← abs_of_pos hpos, ← sq_eq_sq_iff_abs_eq_abs, det3_sq, h01.1, h12.1, h20.1, dot_phi h01.2, dot_phi h02.2,
    dot_phi h12.2]
  unfold φ
  have h2 := sqrt5_sq
  have h3 : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h2]
  linarith

/-- **the oblate determinant**: across a wall (the hypotheses of `wall_rhombohedron`), the shared corner `a` and the two
far corners `c`, `d` span a parallelepiped of volume `1 + √5 = 2φ` -/
theorem oblate_det : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f → |det3 (sc a) (sc c) (sc d)| = 1 + √5 := by
  intro f hf g hg a ha b hb c hc d hd hab hag hbg hcg hdf
  obtain ⟨-, ⟨la, lc, ld⟩, hac, had, hcd⟩ := wall_rhombohedron f hf g hg a ha b hb c hc d hd hab hag hbg hcg hdf
  have hpos : (0 : ℝ) < 1 + √5 := by linarith [s5]
  rw [← abs_of_pos hpos, ← sq_eq_sq_iff_abs_eq_abs, det3_sq, la, lc, ld, dot_phi hac, dot_phi had, dot_neg_phi hcd]
  unfold φ
  have h2 := sqrt5_sq
  have h3 : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h2]
  linarith

/-- **the ratio of the two volumes is the golden ratio** -/
theorem prolate_oblate_ratio : (3 + √5 : ℝ) = φ * (1 + √5) := by
  unfold φ; linear_combination (-1 / 2 : ℝ) * sqrt5_sq

/-! ## The arithmetic core -/

/-- **`k` half-cells never have the volume of `p` prolate and `q ≥ 1` oblate rhombohedra**: with the network's volumes
`VP = (8/27)(3 + √5)` of the prolate golden rhombohedron (two cells) and `VO = (8/27)(1 + √5)` of the oblate one,
`k · VP/2 = p · VP + q · VO` forces `q = 0` (`√5` is irrational) -/
theorem half_cells_ne (k p q : ℕ) (hq : q ≠ 0) :
    (k : ℝ) * ((8 / 27) * (3 + √5) / 2) ≠ p * ((8 / 27) * (3 + √5)) + q * ((8 / 27) * (1 + √5)) := by
  intro h
  obtain ⟨e1, e2⟩ := Seams.int_sqrt5 (a := 3 * (k : ℤ) - 6 * p - 2 * q) (b := (k : ℤ) - 2 * p - 2 * q)
    (by push_cast; linarith)
  omega

/-! ## Lebesgue measure -/

/-- the matrix of the frame: columns `(2/3) X`, `(2/3) Y`, `(2/3) Z` -/
noncomputable def frameM (X Y Z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i => (2 / 3 : ℝ) * (![X, Y, Z] i) j

lemma frame_eq (X Y Z : Fin 3 → ℝ) : frame X Y Z = Matrix.toLin' (frameM X Y Z) := by
  funext u; funext j
  simp [frame, frameM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma frameM_det (X Y Z : Fin 3 → ℝ) : (frameM X Y Z).det = (8 / 27) * det3 X Y Z := by
  simp [Matrix.det_fin_three, frameM, det3]; ring

/-- the frame multiplies Lebesgue measure by `(8/27) |det|` -/
lemma volume_frame_image (X Y Z : Fin 3 → ℝ) (s : Set (Fin 3 → ℝ)) :
    volume (frame X Y Z '' s) = ENNReal.ofReal ((8 / 27) * |det3 X Y Z|) * volume s := by
  rw [frame_eq, Measure.addHaar_image_linearMap, LinearMap.det_toLin', frameM_det, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 8 / 27)]

lemma cube_eq_Icc (n : Fin 3 → ℤ) :
    Families.cube n = Set.Icc (fun i => (n i : ℝ)) (fun i => (n i : ℝ) + 1) := by
  ext x; simp [Families.cube, Set.mem_Icc, Pi.le_def, forall_and]

lemma volume_cube (n : Fin 3 → ℤ) : volume (Families.cube n) = 1 := by
  rw [cube_eq_Icc, Real.volume_Icc_pi]; simp

lemma sig_continuous : Continuous Families.sig := by unfold Families.sig; fun_prop

lemma piece_closed (b : Bool) (n : Fin 3 → ℤ) : IsClosed (Families.piece b n) := by
  cases b
  · have : Families.piece false n = Families.cube n ∩ {x | Families.nsum n + 3 / 2 ≤ Families.sig x} := rfl
    rw [this, cube_eq_Icc]
    exact isClosed_Icc.inter (isClosed_le continuous_const sig_continuous)
  · have : Families.piece true n = Families.cube n ∩ {x | Families.sig x ≤ Families.nsum n + 3 / 2} := rfl
    rw [this, cube_eq_Icc]
    exact isClosed_Icc.inter (isClosed_le sig_continuous continuous_const)

lemma piece_sub_cube (b : Bool) (n : Fin 3 → ℤ) : Families.piece b n ⊆ Families.cube n := by
  cases b <;> exact fun x hx => hx.1

lemma piece_compact (b : Bool) (n : Fin 3 → ℤ) : IsCompact (Families.piece b n) :=
  IsCompact.of_isClosed_subset (by rw [cube_eq_Icc]; exact isCompact_Icc) (piece_closed b n) (piece_sub_cube b n)

/-- a plane `x₀ + x₁ + x₂ = a` has measure zero -/
lemma volume_plane (a : ℝ) : volume {x : Fin 3 → ℝ | Families.sig x = a} = 0 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj 1 + LinearMap.proj 2
  have hL : ∀ x, L x = Families.sig x := fun x => rfl
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have h1 : (fun _ => (1 : ℝ)) ∈ LinearMap.ker L := by rw [h]; trivial
    rw [LinearMap.mem_ker, hL] at h1
    norm_num [Families.sig] at h1
  have hs : {x : Fin 3 → ℝ | Families.sig x = a} = (fun x => x + fun _ => -a / 3) ⁻¹' (LinearMap.ker L : Set (Fin 3 → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hL, Families.sig, Pi.add_apply]
    constructor <;> intro h <;> linarith
  rw [hs, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hne

/-- the point reflection of the cube at `n` in its centre -/
noncomputable def refl (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => 2 * n i + 1 - x i

lemma refl_refl (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : refl n (refl n x) = x := by
  funext i; simp [refl]

lemma refl_mem (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : refl n x ∈ Families.piece false n ↔ x ∈ Families.piece true n := by
  simp only [Families.piece, Families.cube, Families.sig, Families.nsum, Set.mem_ofPred_eq, refl]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    refine ⟨fun i => ⟨by linarith [(h1 i).1, (h1 i).2], by linarith [(h1 i).1, (h1 i).2]⟩, by linarith⟩

lemma refl_image (n : Fin 3 → ℤ) : refl n '' Families.piece true n = Families.piece false n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (refl_mem n y).2 hy
  · intro hx
    refine ⟨refl n x, ?_, refl_refl n x⟩
    rw [← refl_mem, refl_refl]; exact hx

lemma refl_eq (n : Fin 3 → ℤ) :
    refl n = AffineMap.homothety (fun i => (n i : ℝ) + 1 / 2 : Fin 3 → ℝ) (-1 : ℝ) := by
  funext x; funext i
  simp [refl, AffineMap.homothety_apply]; ring

lemma volume_piece_eq (n : Fin 3 → ℤ) : volume (Families.piece false n) = volume (Families.piece true n) := by
  rw [← refl_image, refl_eq, Measure.addHaar_image_homothety]
  simp

/-- **each half of a unit cube has Lebesgue measure `1/2`** -/
theorem volume_piece (b : Bool) (n : Fin 3 → ℤ) : volume (Families.piece b n) = ENNReal.ofReal (1 / 2) := by
  have hu : Families.piece true n ∪ Families.piece false n = Families.cube n := by
    ext x
    simp only [Families.piece, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_total (Families.sig x) (Families.nsum n + 3 / 2) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hi : volume (Families.piece true n ∩ Families.piece false n) = 0 := by
    refine measure_mono_null ?_ (volume_plane (Families.nsum n + 3 / 2))
    rintro x ⟨h1, h2⟩
    exact le_antisymm h1.2 h2.2
  have h := measure_union_add_inter (μ := volume) (Families.piece true n) (piece_closed false n).measurableSet
  rw [hu, hi, volume_cube, add_zero, volume_piece_eq, ← two_mul] at h
  have ht : volume (Families.piece true n) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left (a := volume (Families.piece true n)) (b := 2) (by rw [mul_comm]; exact h.symm)]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  cases b
  · rw [volume_piece_eq, ht]
  · exact ht

/-- **the network's prolate golden rhombohedron has Lebesgue measure `(8/27)(3 + √5)`**: the image of the unit cube
under the frame of a face -/
theorem volume_prolate {f : List (Bool × Fin 6)} (hf : f ∈ faces) (n : Fin 3 → ℤ) :
    volume (placeR f '' Families.cube n) = ENNReal.ofReal ((8 / 27) * (3 + √5)) := by
  have h : placeR f = frame (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0))) := rfl
  rw [h, volume_frame_image, prolate_det f hf, volume_cube, mul_one]

/-- **the network's oblate golden rhombohedron has Lebesgue measure `(8/27)(1 + √5)`**: the image of the unit cube
under the frame of the shared corner `a` and the two far corners `c`, `d` across a wall (edges `(2/3) sc a`, `(2/3) sc c`,
`(2/3) sc d`, the oblate golden rhombohedron by `wall_rhombohedron`) -/
theorem volume_oblate : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f →
    volume (frame (sc a) (sc c) (sc d) '' Families.cube 0) = ENNReal.ofReal ((8 / 27) * (1 + √5)) := by
  intro f hf g hg a ha b hb c hc d hd hab hag hbg hcg hdf
  rw [volume_frame_image, oblate_det f hf g hg a ha b hb c hc d hd hab hag hbg hcg hdf, volume_cube, mul_one]

/-- **each cell has half the Lebesgue measure of the prolate golden rhombohedron**: `(8/27)(3 + √5)/2` -/
theorem volume_cell {f : List (Bool × Fin 6)} (hf : f ∈ faces) (b : Bool) (n : Fin 3 → ℤ) :
    volume (placeR f '' Families.piece b n) = ENNReal.ofReal ((8 / 27) * (3 + √5) / 2) := by
  have h : placeR f = frame (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0))) := rfl
  have hpos : (0 : ℝ) ≤ (8 / 27) * (3 + √5) := by linarith [s5]
  rw [h, volume_frame_image, prolate_det f hf, volume_piece, ← ENNReal.ofReal_mul hpos]
  congr 1; ring

lemma placeR_continuous (f : List (Bool × Fin 6)) : Continuous (placeR f) := by
  have h : placeR f = frame (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0))) := rfl
  rw [h, frame_eq]
  exact LinearMap.continuous_of_finiteDimensional _

/-- **no union of cells has the volume of a solid with an oblate golden rhombohedron**: let `S` be a finite set of
cells of the network (the cell `(f, b, n)` is `placeR f '' Families.piece b n`, `f` a face) that pairwise meet in
Lebesgue measure zero. Then the Lebesgue measure of their union is never `p` times the measure of the network's prolate
golden rhombohedron (`P`, the image of a unit cube under the frame of a face `f₀`) plus `q ≥ 1` times the measure of the
network's oblate golden rhombohedron (`O`, the image of the unit cube under the frame of the corners `a`, `c`, `d` across
a wall, as in `wall_rhombohedron`).

A statement about volumes, at the network's edge length. Not proved here: that a solid dissected into `p` prolate and
`q` oblate golden rhombohedra of that edge length has this volume (additivity over the dissection and invariance under
congruence). -/
theorem cells_volume_ne (S : Finset (List (Bool × Fin 6) × Bool × (Fin 3 → ℤ)))
    (hS : ∀ c ∈ S, c.1 ∈ faces)
    (hdisj : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' →
      volume (placeR c.1 '' Families.piece c.2.1 c.2.2 ∩ placeR c'.1 '' Families.piece c'.2.1 c'.2.2) = 0)
    {f₀ : List (Bool × Fin 6)} (hf₀ : f₀ ∈ faces)
    {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {a b c d : Bool × Fin 6}
    (ha : a ∈ f) (hb : b ∈ f) (hc : c ∈ f) (hd : d ∈ g)
    (hab : a ≠ b) (hag : a ∈ g) (hbg : b ∈ g) (hcg : c ∉ g) (hdf : d ∉ f)
    (p q : ℕ) (hq : q ≠ 0) :
    volume (⋃ c ∈ S, placeR c.1 '' Families.piece c.2.1 c.2.2) ≠
      p * volume (placeR f₀ '' Families.cube 0) + q * volume (frame (sc a) (sc c) (sc d) '' Families.cube 0) := by
  have h5 := s5
  have hVP : (0 : ℝ) ≤ (8 / 27) * (3 + √5) := by linarith
  have hVO : (0 : ℝ) ≤ (8 / 27) * (1 + √5) := by linarith
  have hH : (0 : ℝ) ≤ (8 / 27) * (3 + √5) / 2 := by linarith
  rw [measure_biUnion_finset₀ (fun c hc c' hc' hcc' => hdisj c hc c' hc' hcc')
      (fun c _ => ((piece_compact c.2.1 c.2.2).image (placeR_continuous c.1)).isClosed.measurableSet.nullMeasurableSet),
    Finset.sum_congr rfl (fun c hc => volume_cell (hS c hc) c.2.1 c.2.2), Finset.sum_const, nsmul_eq_mul,
    volume_prolate hf₀, volume_oblate f hf g hg a ha b hb c hc d hd hab hag hbg hcg hdf]
  intro h
  rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_natCast q,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
  exact half_cells_ne S.card p q hq h

end DictoHeptahedra.Shadow
