module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Lift
public import DictoHeptahedra.Cones

@[expose] public section

/-!
# The selected points of the six-dimensional cubic lattice and the cells they make (DICTO, 15 Dec 2026)

The integer points selected by the network are the whole-number combinations, with coefficients `≥ 0`, of the three
signed axes of a face (`Sel`; intrinsically, `sel_iff`: the integer points whose nonzero coordinates lie on the axes of one
face, each with that corner's sign). The projection is one to one on the whole integer lattice (`projR_inj`), and the
vertices of the network are exactly the projections of the selected points (`vertices_eq`). Each cell of the network is
the projection of half of a unit cube of the six-dimensional lattice, at a selected point and spanned by the three signed
axes of its face (`cell_proj`); the corners of that cube are selected points (`latCell_corners`); and two cells meet
exactly in the projection of the meeting of their lattice half-cubes (`cells_meet_lattice`).

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Shadow

open Real Lift Props Tied Walls

lemma axis_cast (c : Bool × Fin 6) : (fun k => (axis c k : ℝ)) = Er c := by
  funext k; simp only [axis, Er]; split_ifs <;> simp

lemma sel_cast (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) :
    (fun k => (sel f n k : ℝ)) = ∑ i, (n i : ℝ) • Er (cr f i) := by
  funext k
  simp only [sel, cr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← axis_cast]

lemma liftR_int (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) : liftR f (fun i => (n i : ℝ)) = fun k => (sel f n k : ℝ) := by
  rw [liftR_eq, sel_cast]

lemma projR_liftR (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) : placeR f u = projR (liftR f u) := by
  rw [placeR_proj]; rfl

lemma face_axes : ∀ f ∈ faces, ∀ i j : Fin 3, (f.getD i (true, 0)).2 = (f.getD j (true, 0)).2 → i = j := by decide

lemma sel_apply (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) (k : Fin 6) :
    sel f n k = ∑ i : Fin 3, if (cr f i).2 = k then (if (cr f i).1 then n i else -n i) else 0 := by
  simp only [sel, cr, axis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (f.getD i (true, 0)).2 = k <;> by_cases h2 : (f.getD i (true, 0)).1 = true <;> simp [h1, h2]

lemma sel_on {f : List (Bool × Fin 6)} (hf : f ∈ faces) (n : Fin 3 → ℤ) (i : Fin 3) :
    sel f n (cr f i).2 = if (cr f i).1 then n i else -n i := by
  rw [sel_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [if_neg]; intro h; exact hj (face_axes f hf j i h)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sel_off {f : List (Bool × Fin 6)} (n : Fin 3 → ℤ) (k : Fin 6) (hk : ∀ i, (cr f i).2 ≠ k) : sel f n k = 0 := by
  rw [sel_apply]; exact Finset.sum_eq_zero fun i _ => if_neg (hk i)

/-- **which integer points are selected**: exactly those whose nonzero coordinates lie on the axes of the corners of one
face, each with that corner's sign -/
theorem sel_iff (m : Fin 6 → ℤ) : m ∈ Sel ↔ ∃ f ∈ faces, ∀ k, m k ≠ 0 →
    ∃ i : Fin 3, (f.getD i (true, 0)).2 = k ∧ 0 < (if (f.getD i (true, 0)).1 then m k else -m k) := by
  constructor
  · rintro ⟨f, hf, n, hn, rfl⟩
    refine ⟨f, hf, fun k hk => ?_⟩
    by_cases h : ∃ i, (cr f i).2 = k
    · obtain ⟨i, rfl⟩ := h
      refine ⟨i, rfl, ?_⟩
      have := sel_on hf n i
      change 0 < if (cr f i).1 then sel f n (cr f i).2 else -sel f n (cr f i).2
      rw [this] at hk ⊢
      cases hb : (cr f i).1 <;> simp only [hb, if_true, if_false, Bool.false_eq_true, neg_neg] at hk ⊢ <;>
        rcases lt_or_eq_of_le (hn i) with h | h <;> [exact h; exact absurd h.symm (by simpa using hk);
          exact h; exact absurd h.symm (by simpa using hk)]
    · push_neg at h; exact absurd (sel_off n k h) hk
  · rintro ⟨f, hf, hm⟩
    refine ⟨f, hf, fun i => if (cr f i).1 then m (cr f i).2 else -m (cr f i).2, fun i => ?_, ?_⟩
    · by_cases h0 : m (cr f i).2 = 0
      · simp [h0]
      · obtain ⟨j, hj, hpos⟩ := hm _ h0
        have := face_axes f hf j i hj
        subst this; exact hpos.le
    · funext k
      by_cases h : ∃ i, (cr f i).2 = k
      · obtain ⟨i, rfl⟩ := h
        rw [sel_on hf]
        cases (cr f i).1 <;> simp
      · push_neg at h
        rw [sel_off _ k h]
        by_contra hk
        obtain ⟨j, hj, -⟩ := hm k hk
        exact h j hj

/-- **every grid vertex is the projection of its selected integer point** -/
theorem vertex_proj (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) :
    placeR f (fun i => (n i : ℝ)) = projR (fun k => (sel f n k : ℝ)) := by
  rw [projR_liftR, liftR_int]

/-- **the projection is one to one on the six-dimensional integer lattice** -/
theorem projR_inj {m m' : Fin 6 → ℤ} (h : projR (fun k => (m k : ℝ)) = projR (fun k => (m' k : ℝ))) : m = m' := by
  have h2 : ∑ k, ((m - m') k : ℝ) • v k = 0 := by
    have := congrArg (fun x => (3 / 2 : ℝ) • x) h
    simp only [projR, smul_smul] at this
    norm_num at this
    simp only [Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib, this, sub_self]
  exact sub_eq_zero.mp (ico_indep _ h2)

/-- **the vertices of the network are exactly the projections of the selected integer points** -/
theorem vertices_eq :
    {x | ∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ x = placeR f (fun i => (n i : ℝ))} =
      (fun m : Fin 6 → ℤ => projR (fun k => (m k : ℝ))) '' Sel := by
  ext x
  constructor
  · rintro ⟨f, hf, n, hn, rfl⟩
    exact ⟨sel f n, ⟨f, hf, n, hn, rfl⟩, (vertex_proj f n).symm⟩
  · rintro ⟨m, ⟨f, hf, n, hn, rfl⟩, rfl⟩
    exact ⟨f, hf, n, hn, (vertex_proj f n).symm⟩

lemma liftR_image (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    liftR f '' Families.piece b n = latCell f b n := by
  have key : ∀ t : Fin 3 → ℝ, liftR f (fun i => (n i : ℝ) + t i) =
      (fun k => (sel f n k : ℝ)) + ∑ i, t i • (fun k => (axis (f.getD i (true, 0)) k : ℝ)) := by
    intro t
    rw [liftR_eq, sel_cast]
    simp only [axis_cast, ← Finset.sum_add_distrib, add_smul, cr]
  have mem : ∀ t : Fin 3 → ℝ, (fun i => (n i : ℝ) + t i) ∈ Families.piece b n ↔ t ∈ Families.piece b 0 := by
    intro t
    cases b <;> simp only [Families.piece, Families.cube, Families.sig, Families.nsum, Set.mem_setOf_eq,
      Pi.zero_apply, Int.cast_zero, zero_add] <;> constructor <;> rintro ⟨h1, h2⟩ <;>
      refine ⟨fun i => ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩, by linarith⟩
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => u i - n i, (mem _).1 ?_, ?_⟩
    · simpa using hu
    · rw [← key]; congr 1; funext i; ring
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (mem t).2 ht, key t⟩

/-- **each cell of the network is the projection of half of a unit cube of the six-dimensional cubic lattice**: at the
selected point `sel f n`, spanned by the three signed axes of the face `f` -/
theorem cell_proj (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    placeR f '' Families.piece b n = projR '' latCell f b n := by
  rw [← liftR_image, Set.image_image]
  exact Set.image_congr fun u _ => projR_liftR f u

/-- **the corners of the lattice cube of a cell are selected points** -/
theorem latCell_corners {f : List (Bool × Fin 6)} (hf : f ∈ faces) {n : Fin 3 → ℤ} (hn : ∀ i, 0 ≤ n i)
    (δ : Fin 3 → ℤ) (hδ : ∀ i, δ i = 0 ∨ δ i = 1) :
    sel f (n + δ) ∈ Sel ∧ sel f (n + δ) = sel f n + ∑ i : Fin 3, δ i • axis (f.getD i (true, 0)) := by
  refine ⟨⟨f, hf, n + δ, fun i => ?_, rfl⟩, ?_⟩
  · rcases hδ i with h | h <;> simp [h, hn i] <;> linarith [hn i]
  · simp only [sel, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- **two cells meet exactly in the projection of the meeting of their lattice half-cubes** -/
theorem cells_meet_lattice {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (b c : Bool)
    {n m : Fin 3 → ℤ} (hn : ∀ i, 0 ≤ n i) (hm : ∀ i, 0 ≤ m i) :
    placeR f '' Families.piece b n ∩ placeR g '' Families.piece c m = projR '' (latCell f b n ∩ latCell g c m) := by
  rw [← liftR_image, ← liftR_image]
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, e⟩⟩
    have hl := (cone_incidence hf hg (piece_nonneg b hn u hu) (piece_nonneg c hm w hw)).mp e.symm
    exact ⟨liftR f u, ⟨⟨u, hu, rfl⟩, ⟨w, hw, hl.symm⟩⟩, (projR_liftR f u).symm⟩
  · rintro ⟨y, ⟨⟨u, hu, rfl⟩, ⟨w, hw, e⟩⟩, rfl⟩
    refine ⟨⟨u, hu, projR_liftR f u⟩, ⟨w, hw, ?_⟩⟩
    rw [projR_liftR, e]

/-! ## The cones cover space, the vertices are discrete, and not every integer point is selected -/

lemma cramer3 (X Y Z x : Fin 3 → ℝ) :
    det3 X Y Z • x = det3 x Y Z • X + det3 X x Z • Y + det3 X Y x • Z := by
  funext j; fin_cases j <;> simp [det3] <;> ring

lemma face_nbr : ∀ f ∈ faces, ∀ i : Fin 3, ∃ g ∈ faces,
    f.getD i (true, 0) ∉ g ∧ ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g := by decide

/-- **the cones over the twenty faces cover space** -/
theorem cones_cover (x : Fin 3 → ℝ) : ∃ f ∈ faces, ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ x = placeR f u := by
  obtain ⟨f, hf, hmax⟩ := faces.toFinset.exists_max_image (fun g => faceSum g ⬝ᵥ x) ⟨_, List.mem_toFinset.2 (List.mem_cons_self ..)⟩
  rw [List.mem_toFinset] at hf
  set h := 2 + 3 * φ
  have hD := face_det f hf
  set D := det3 (sc (cr f 0)) (sc (cr f 1)) (sc (cr f 2))
  have hD' : D ≠ 0 := hD
  set w : Fin 3 → ℝ := ![D⁻¹ * det3 x (sc (cr f 1)) (sc (cr f 2)), D⁻¹ * det3 (sc (cr f 0)) x (sc (cr f 2)),
    D⁻¹ * det3 (sc (cr f 0)) (sc (cr f 1)) x]
  have hx : x = ∑ i, w i • sc (cr f i) := by
    have e := cramer3 (sc (cr f 0)) (sc (cr f 1)) (sc (cr f 2)) x
    have h1 : x = D⁻¹ • (D • x) := by rw [smul_smul, inv_mul_cancel₀ hD', one_smul]
    rw [h1, e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, Fin.sum_univ_three]
    rfl
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    obtain ⟨g, hg, hni, hj⟩ := face_nbr f hf i
    have hle : faceSum g ⬝ᵥ x ≤ faceSum f ⬝ᵥ x := hmax g (List.mem_toFinset.2 hg)
    have hfi : ∀ j, faceSum f ⬝ᵥ sc (cr f j) = h := fun j => ico_faces_on f hf _ (face_mem f hf j)
    have hgj : ∀ j, j ≠ i → faceSum g ⬝ᵥ sc (cr f j) = h := fun j hji => ico_faces_on g hg _ (hj j hji)
    have hgi : faceSum g ⬝ᵥ sc (cr f i) < h := face_strict g hg _ hni
    have key : (faceSum f - faceSum g) ⬝ᵥ x = w i * (h - faceSum g ⬝ᵥ sc (cr f i)) := by
      rw [hx, dotProduct_sum, Finset.sum_eq_single i]
      · rw [dotProduct_smul, sub_dotProduct, hfi, smul_eq_mul]
      · intro j _ hji; rw [dotProduct_smul, sub_dotProduct, hfi, hgj j hji, sub_self, smul_zero]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    rw [sub_dotProduct] at key
    have : 0 ≤ w i * (h - faceSum g ⬝ᵥ sc (cr f i)) := by rw [← key]; linarith
    by_contra hneg
    push_neg at hneg
    nlinarith
  refine ⟨f, hf, fun i => (3 / 2 : ℝ) * w i, fun i => by linarith [hw i], ?_⟩
  rw [placeR_eq, hx, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1; ring

lemma sc_abs (c : Bool × Fin 6) (j : Fin 3) : |sc c j| ≤ 2 := by
  have h5 := s5
  have h3 : √5 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases c with ⟨b, a⟩
  fin_cases a <;> fin_cases j <;> cases b <;> simp [sc, Lift.v, φ] <;> rw [abs_le] <;> constructor <;> linarith

lemma face_three : ∀ f ∈ faces, f = [f.getD 0 (true, 0), f.getD 1 (true, 0), f.getD 2 (true, 0)] := by decide

lemma faceSum_abs {f : List (Bool × Fin 6)} (hf : f ∈ faces) (j : Fin 3) : |faceSum f j| ≤ 6 := by
  have e : faceSum f = sc (cr f 0) + sc (cr f 1) + sc (cr f 2) := by
    conv_lhs => rw [face_three f hf]
    simp [faceSum, cr, add_assoc]
  rw [e]
  simp only [Pi.add_apply]
  have := sc_abs (cr f 0) j; have := sc_abs (cr f 1) j; have := sc_abs (cr f 2) j
  calc |sc (cr f 0) j + sc (cr f 1) j + sc (cr f 2) j| ≤ |sc (cr f 0) j + sc (cr f 1) j| + |sc (cr f 2) j| := abs_add_le _ _
    _ ≤ |sc (cr f 0) j| + |sc (cr f 1) j| + |sc (cr f 2) j| := by gcongr; exact abs_add_le _ _
    _ ≤ 6 := by linarith

/-- **the vertices of the network are discrete**: every bounded box holds finitely many of them -/
theorem vertices_finite (R : ℝ) :
    {x : Fin 3 → ℝ | (∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ x = placeR f (fun i => (n i : ℝ))) ∧
      ∀ j, |x j| ≤ R}.Finite := by
  set B : ℤ := ⌈14 * |R|⌉
  have hbox : (Set.Icc (0 : Fin 3 → ℤ) (fun _ => B)).Finite := Set.finite_Icc _ _
  refine ((faces.toFinset.finite_toSet).biUnion fun f _ => hbox.image (fun n : Fin 3 → ℤ => placeR f (fun i => (n i : ℝ)))).subset ?_
  rintro x ⟨⟨f, hf, n, hn, rfl⟩, hR⟩
  refine Set.mem_biUnion (x := f) (List.mem_toFinset.2 hf) ⟨n, ⟨fun i => hn i, fun i => ?_⟩, rfl⟩
  have hφ : 0 < φ := by unfold φ; positivity
  have hfi : ∀ j, faceSum f ⬝ᵥ sc (cr f j) = 2 + 3 * φ := fun j => ico_faces_on f hf _ (face_mem f hf j)
  have hdot : faceSum f ⬝ᵥ placeR f (fun i => (n i : ℝ)) = (2 / 3) * (2 + 3 * φ) * ((n 0 : ℝ) + n 1 + n 2) := by
    rw [placeR_eq, dotProduct_smul, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, Fin.sum_univ_three, hfi]
    ring
  have hb : faceSum f ⬝ᵥ placeR f (fun i => (n i : ℝ)) ≤ 18 * |R| := by
    simp only [dotProduct, Fin.sum_univ_three]
    have hx : ∀ j, |placeR f (fun i => (n i : ℝ)) j| ≤ |R| := fun j => (hR j).trans (le_abs_self R)
    have t : ∀ j, faceSum f j * placeR f (fun i => (n i : ℝ)) j ≤ 6 * |R| := by
      intro j
      calc faceSum f j * placeR f (fun i => (n i : ℝ)) j ≤ |faceSum f j * placeR f (fun i => (n i : ℝ)) j| := le_abs_self _
        _ = |faceSum f j| * |placeR f (fun i => (n i : ℝ)) j| := abs_mul _ _
        _ ≤ 6 * |R| := mul_le_mul (faceSum_abs hf j) (hx j) (abs_nonneg _) (by norm_num)
    linarith [t 0, t 1, t 2]
  rw [hdot] at hb
  have h0 : (0 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have h1 : (0 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  have h2 : (0 : ℝ) ≤ n 2 := by exact_mod_cast hn 2
  have hni : (n i : ℝ) ≤ 14 * |R| := by
    have hs : (n i : ℝ) ≤ (n 0 : ℝ) + n 1 + n 2 := by fin_cases i <;> simp <;> linarith
    nlinarith [abs_nonneg R]
  have : (n i : ℝ) ≤ (B : ℝ) := hni.trans (Int.le_ceil _)
  exact_mod_cast this

/-- **not every integer point is selected**: a point with four nonzero coordinates is not -/
theorem not_all_selected : (![1, 1, 1, 1, 0, 0] : Fin 6 → ℤ) ∉ Sel := by
  rw [sel_iff]
  rintro ⟨f, hf, h⟩
  have key : ∀ f ∈ faces, ¬ ∀ k : Fin 6, (![1, 1, 1, 1, 0, 0] : Fin 6 → ℤ) k ≠ 0 →
      ∃ i : Fin 3, (f.getD i (true, 0)).2 = k ∧ 0 < (if (f.getD i (true, 0)).1 then (![1, 1, 1, 1, 0, 0] : Fin 6 → ℤ) k
        else -(![1, 1, 1, 1, 0, 0] : Fin 6 → ℤ) k) := by decide
  exact key f hf h

/-! ## The projected unit cube is the prolate golden rhombohedron -/

set_option maxHeartbeats 4000000 in
/-- **the three edges of the projected unit cube of every cone**: the signed corners of the face have equal length
(`|e|² = 2 + φ`) and meet pairwise at `cos = 1/√5` (`√5 (e · e') = 2 + φ`), so every face of the parallelepiped is a
golden rhombus and the parallelepiped is the prolate golden rhombohedron -/
theorem golden_rhombohedron : ∀ f ∈ faces, ∀ i j : Fin 3, i ≠ j →
    sc (f.getD i (true, 0)) ⬝ᵥ sc (f.getD i (true, 0)) = 2 + φ ∧
      √5 * (sc (f.getD i (true, 0)) ⬝ᵥ sc (f.getD j (true, 0))) = 2 + φ := by
  intro f hf i j hij
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 := s5
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [sc, Lift.v, dotProduct, Fin.sum_univ_three, φ] <;> constructor <;> nlinarith

/-- **each cell is half of a prolate golden rhombohedron**: the cell at grid point `n` is the grid vertex plus the half of
the parallelepiped spanned by the three edges `(2/3) e` of `golden_rhombohedron`, cut through its centre -/
theorem cell_rhombohedron (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    placeR f '' Families.piece b n = {x | ∃ t ∈ Families.piece b 0,
      x = placeR f (fun i => (n i : ℝ)) + ∑ i : Fin 3, t i • ((2 / 3 : ℝ) • sc (f.getD i (true, 0)))} := by
  have mem : ∀ t : Fin 3 → ℝ, (fun i => (n i : ℝ) + t i) ∈ Families.piece b n ↔ t ∈ Families.piece b 0 := by
    intro t
    cases b <;> simp only [Families.piece, Families.cube, Families.sig, Families.nsum, Set.mem_setOf_eq,
      Pi.zero_apply, Int.cast_zero, zero_add] <;> constructor <;> rintro ⟨h1, h2⟩ <;>
      refine ⟨fun i => ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩, by linarith⟩
  have key : ∀ t : Fin 3 → ℝ, placeR f (fun i => (n i : ℝ) + t i) =
      placeR f (fun i => (n i : ℝ)) + ∑ i : Fin 3, t i • ((2 / 3 : ℝ) • sc (f.getD i (true, 0))) := by
    intro t
    simp only [placeR_eq, cr, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ring
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => u i - n i, (mem _).1 (by simpa using hu), ?_⟩
    rw [← key]; congr 1; funext i; ring
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (mem t).2 ht, key t⟩

end DictoHeptahedra.Shadow
