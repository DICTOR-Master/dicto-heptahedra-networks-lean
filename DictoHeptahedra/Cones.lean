module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Lift
public import DictoHeptahedra.Pieces
public import DictoHeptahedra.Walls

@[expose] public section

/-!
# Cells and their incidences in six dimensions (DICTO, 14 Dec 2026)

For real points of the cones (frame coordinates `≥ 0`) over any two faces of the icosahedron, the points coincide in
space exactly when their lifts coincide in six dimensions (`cone_incidence`). The real projection from six dimensions is
not one to one, so this uses the cones: the plane of each face holds its three corners and has every other corner
strictly inside, so a point of two cones uses only their common corners, and a face's corners are independent. Hence two
cells of the network, in any two cones, meet exactly in the projection of the meeting of their lifts (`cells_meet`).

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Shadow

open Real Lift Props Tied Walls

def cr (f : List (Bool × Fin 6)) (i : Fin 3) : Bool × Fin 6 := f.getD i (true, 0)

def Er (c : Bool × Fin 6) : Fin 6 → ℝ := fun k => if c.2 = k then (if c.1 then 1 else -1) else 0

lemma liftR_eq (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) : liftR f u = ∑ i, u i • Er (cr f i) := by
  funext k
  simp only [liftR, Er, cr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma placeR_eq (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) : placeR f u = (2 / 3 : ℝ) • ∑ i, u i • sc (cr f i) := by
  simp [placeR, frame, cr, Fin.sum_univ_three]

lemma scR_eq (c : Bool × Fin 6) : sc c = ∑ k, Er c k • v k := by
  rcases c with ⟨b, a⟩
  cases b <;> simp [sc, Er, ite_smul, Finset.sum_ite_eq]

/-- **every real point of every cone is the projection of its lift** -/
theorem placeR_proj (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) :
    placeR f u = (2 / 3 : ℝ) • ∑ k, liftR f u k • v k := by
  rw [placeR_eq, liftR_eq]
  congr 1
  simp only [scR_eq, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma regroup {V : Type} [AddCommGroup V] [Module ℝ V] (f g : List (Bool × Fin 6)) (w : Fin 3 → ℝ)
    (F : Bool × Fin 6 → V) (hdist : ∀ i j : Fin 3, cr f i = cr f j → i = j)
    (hmem : ∀ j, w j ≠ 0 → ∃ i, cr f i = cr g j) :
    ∑ j, w j • F (cr g j) = ∑ i, (∑ j, if cr g j = cr f i then w j else 0) • F (cr f i) := by
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hw : w j = 0
  · simp [hw]
  · obtain ⟨i0, hi0⟩ := hmem j hw
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0.symm, hi0]
    · intro i _ hi
      rw [if_neg]
      intro h
      exact hi (hdist i i0 (h.symm.trans hi0.symm))
    · intro h; exact absurd (Finset.mem_univ _) h

lemma indep3 {X Y Z : Fin 3 → ℝ} (hd : det3 X Y Z ≠ 0) {a b c : ℝ} (h : a • X + b • Y + c • Z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := det_comb1 X Y Z a b c
  have h2 := det_comb2 X Y Z a b c
  have h3 := det_comb3 X Y Z a b c
  rw [h] at h1 h2 h3
  simp only [det3, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero, sub_self] at h1 h2 h3
  exact ⟨(mul_eq_zero.mp h1.symm).resolve_right hd, (mul_eq_zero.mp h2.symm).resolve_right hd,
    (mul_eq_zero.mp h3.symm).resolve_right hd⟩

/-! ## Finite facts about the twenty faces -/

lemma face_mem : ∀ f ∈ faces, ∀ i : Fin 3, f.getD i (true, 0) ∈ f := by decide
lemma face_idx : ∀ f ∈ faces, ∀ c ∈ f, ∃ i : Fin 3, f.getD i (true, 0) = c := by decide
lemma face_dist : ∀ f ∈ faces, ∀ i j : Fin 3, f.getD i (true, 0) = f.getD j (true, 0) → i = j := by decide

lemma s5 : (2 : ℝ) < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
/-- every corner off a face lies strictly inside the plane of that face -/
lemma face_strict : ∀ f ∈ faces, ∀ c : Bool × Fin 6, c ∉ f → faceSum f ⬝ᵥ sc c < 2 + 3 * φ := by
  intro f hf c hc
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h5 := s5
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases c with ⟨b, a⟩ <;> fin_cases a <;> cases b <;>
    simp [faceSum, sc, Lift.v, dotProduct, Fin.sum_univ_three, φ] at hc ⊢ <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- the three corners of each face are independent -/
lemma face_det : ∀ f ∈ faces, det3 (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0))) ≠ 0 := by
  intro f hf
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h5 := s5
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sc, Lift.v, det3, φ] <;> (repeat' constructor) <;> intro h <;> nlinarith

/-! ## Incidence in the cones -/

/-- **two real points of the cones over any two faces coincide exactly when their lifts do** -/
theorem cone_incidence {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {u w : Fin 3 → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) : placeR f u = placeR g w ↔ liftR f u = liftR g w := by
  constructor
  swap
  · intro h; rw [placeR_proj, placeR_proj, h]
  intro hx
  have hx' : ∑ i, u i • sc (cr f i) = ∑ j, w j • sc (cr g j) := by
    rw [placeR_eq, placeR_eq] at hx
    exact smul_right_injective _ (by norm_num) hx
  set h := 2 + 3 * φ
  have onf : ∀ i, faceSum f ⬝ᵥ sc (cr f i) = h := fun i => ico_faces_on f hf _ (face_mem f hf i)
  have ong : ∀ i, faceSum g ⬝ᵥ sc (cr g i) = h := fun i => ico_faces_on g hg _ (face_mem g hg i)
  have lef : ∀ j, faceSum f ⬝ᵥ sc (cr g j) ≤ h := fun j => by
    by_cases hm : cr g j ∈ f
    · exact (ico_faces_on f hf _ hm).le
    · exact (face_strict f hf _ hm).le
  have leg : ∀ i, faceSum g ⬝ᵥ sc (cr f i) ≤ h := fun i => by
    by_cases hm : cr f i ∈ g
    · exact (ico_faces_on g hg _ hm).le
    · exact (face_strict g hg _ hm).le
  have s1 := congrArg (fun x => faceSum f ⬝ᵥ x) hx'
  have s2 := congrArg (fun x => faceSum g ⬝ᵥ x) hx'
  simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, smul_eq_mul, onf, ong] at s1 s2
  have t : ∀ j, 0 ≤ w j * (h - faceSum f ⬝ᵥ sc (cr g j)) := fun j => mul_nonneg (hw j) (by linarith [lef j])
  have r : ∀ i, 0 ≤ u i * (h - faceSum g ⬝ᵥ sc (cr f i)) := fun i => mul_nonneg (hu i) (by linarith [leg i])
  have tot : (w 0 * (h - faceSum f ⬝ᵥ sc (cr g 0)) + w 1 * (h - faceSum f ⬝ᵥ sc (cr g 1)) +
      w 2 * (h - faceSum f ⬝ᵥ sc (cr g 2))) + (u 0 * (h - faceSum g ⬝ᵥ sc (cr f 0)) +
      u 1 * (h - faceSum g ⬝ᵥ sc (cr f 1)) + u 2 * (h - faceSum g ⬝ᵥ sc (cr f 2))) = 0 := by
    linear_combination s1 - s2
  have tz : ∀ j, w j * (h - faceSum f ⬝ᵥ sc (cr g j)) = 0 := by
    intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [t 0, t 1, t 2, r 0, r 1, r 2]
  have hmem : ∀ j, w j ≠ 0 → ∃ i, cr f i = cr g j := by
    intro j hj
    have hm : cr g j ∈ f := by
      by_contra hm
      have := face_strict f hf _ hm
      have := tz j
      rcases mul_eq_zero.mp this with h0 | h0
      · exact hj h0
      · linarith
    exact face_idx f hf _ hm
  have hdist : ∀ i j : Fin 3, cr f i = cr f j → i = j := face_dist f hf
  set w' : Fin 3 → ℝ := fun i => ∑ j, if cr g j = cr f i then w j else 0
  have hsc := regroup f g w sc hdist hmem
  rw [← hx', ← sub_eq_zero, ← Finset.sum_sub_distrib] at hsc
  simp only [← sub_smul, Fin.sum_univ_three] at hsc
  obtain ⟨e0, e1, e2⟩ := indep3 (face_det f hf) hsc
  have huw : u = w' := by
    funext i; fin_cases i <;> simp only [w', Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [e0, e1, e2]
  rw [liftR_eq, liftR_eq, regroup f g w Er hdist hmem, huw]

/-- **cells meet in the projection of the meeting of their lifts**: for sets of frame coordinates in the cones over two
faces (each piece of the cut cube grid with `n ≥ 0` is one), the images meet exactly in the image of the coordinates whose
lifts are lifts of the other set. -/
theorem cells_meet {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {A B : Set (Fin 3 → ℝ)}
    (hA : ∀ u ∈ A, ∀ i, 0 ≤ u i) (hB : ∀ w ∈ B, ∀ i, 0 ≤ w i) :
    placeR f '' A ∩ placeR g '' B = placeR f '' {u | u ∈ A ∧ ∃ w ∈ B, liftR f u = liftR g w} := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, e⟩⟩
    exact ⟨u, ⟨hu, w, hw, ((cone_incidence hf hg (hA u hu) (hB w hw)).mp e.symm)⟩, rfl⟩
  · rintro ⟨u, ⟨hu, w, hw, e⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, ⟨w, hw, ((cone_incidence hf hg (hA u hu) (hB w hw)).mpr e).symm⟩⟩

/-- the pieces of the cut cube grid with `n ≥ 0` lie in the cone -/
theorem piece_nonneg (b : Bool) {n : Fin 3 → ℤ} (hn : ∀ k, 0 ≤ n k) : ∀ u ∈ Families.piece b n, ∀ i, 0 ≤ u i := by
  intro u hu i
  have hc : u ∈ Families.cube n := by cases b <;> exact hu.1
  have := (hc i).1
  have : (0 : ℝ) ≤ n i := by exact_mod_cast hn i
  linarith

end DictoHeptahedra.Shadow
