module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Lift
public import DictoHeptahedra.Cones
public import DictoHeptahedra.Lattice

@[expose] public section

/-!
# The two golden rhombohedra in the network, and the twenty first cubes (DICTO, 15 Dec 2026)

Each cone gives the prolate golden rhombohedron (`golden_rhombohedron`). Across each wall the two far corners and a
shared corner lie on three different axes of six-dimensional space and give the oblate golden rhombohedron
(`wall_rhombohedron`); each face has three walls (`wall_count`), thirty walls in all (`wall_total`).

The first cube of the cone over a face `f` is `placeR f '' Families.cube 0`. Two first cubes meet exactly in the part of
either spanned by the corners the two faces share (`first_cubes_meet`): a rhombus for two faces across a wall
(`first_cubes_wall`), and each of the three rhombi of a first cube through the centre is shared with exactly one other
first cube (`central_face_nbr`). A point of a first cube off those three rhombi lies in no other first cube
(`first_cube_private`), and the part of the union of the twenty first cubes in the cone over `f` is the first cube of `f`
(`first_cubes_union_in_cone`).

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Shadow

open Real Lift Props Tied Walls

/-! ## Walls: the oblate golden rhombohedron -/

lemma sc_flip (c : Bool × Fin 6) : sc (!c.1, c.2) = -sc c := by
  rcases c with ⟨b, a⟩; cases b <;> simp [sc]

lemma sc_adj {f : List (Bool × Fin 6)} (hf : f ∈ faces) {c d : Bool × Fin 6} (hc : c ∈ f) (hd : d ∈ f) (hcd : c ≠ d) :
    sc c ⬝ᵥ sc c = 2 + φ ∧ √5 * (sc c ⬝ᵥ sc d) = 2 + φ := by
  obtain ⟨i, rfl⟩ := face_idx f hf c hc
  obtain ⟨j, rfl⟩ := face_idx f hf d hd
  exact golden_rhombohedron f hf i j (fun h => hcd (by rw [h]))

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- two faces with two common corners and a corner not in common share exactly two corners -/
lemma wall_two : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, (a ≠ b ∧ a ∈ g ∧ b ∈ g ∧ c ∉ g) →
    (f.filter (· ∈ g)).length = 2 := by decide

/-- across a wall, the far corners `c`, `d` lie on different axes, and `c` shares a face with the corner opposite `d` -/
lemma wall_far : ∀ f ∈ faces, ∀ g ∈ faces, ∀ c ∈ f, ∀ d ∈ g, (f.filter (· ∈ g)).length = 2 → c ∉ g → d ∉ f →
    c.2 ≠ d.2 ∧ ∃ h ∈ faces, c ∈ h ∧ (!d.1, d.2) ∈ h := by decide

lemma mem_axes : ∀ f ∈ faces, ∀ c ∈ f, ∀ d ∈ f, c.2 = d.2 → c = d := by decide

/-- **the wall between two cones gives the oblate golden rhombohedron** (Kowalewski 1938; with the prolate one of
`golden_rhombohedron`, the two rhombohedra of Ammann's three-dimensional Penrose tiling): for two faces `f`, `g` sharing
the two corners `a ≠ b`, with far corners `c` of `f` and `d` of `g`, the corners `a`, `c`, `d` lie on three different
axes of six-dimensional space, have equal length (`|e|² = 2 + φ`), and meet at `cos = 1/√5, 1/√5, −1/√5`
(`√5 (a · c) = √5 (a · d) = 2 + φ`, `√5 (c · d) = −(2 + φ)`). So the three-dimensional face of the unit cube of the
six-dimensional lattice on those three axes projects to a parallelepiped whose faces are golden rhombi, with one obtuse
pair of edges at `a`'s corner: the oblate golden rhombohedron. -/
theorem wall_rhombohedron : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f →
    (a.2 ≠ c.2 ∧ a.2 ≠ d.2 ∧ c.2 ≠ d.2) ∧
    (sc a ⬝ᵥ sc a = 2 + φ ∧ sc c ⬝ᵥ sc c = 2 + φ ∧ sc d ⬝ᵥ sc d = 2 + φ) ∧
    (√5 * (sc a ⬝ᵥ sc c) = 2 + φ ∧ √5 * (sc a ⬝ᵥ sc d) = 2 + φ ∧ √5 * (sc c ⬝ᵥ sc d) = -(2 + φ)) := by
  intro f hf g hg a ha b hb c hc d hd hab hag hbg hcg hdf
  have hac : a ≠ c := fun h => hcg (h ▸ hag)
  have had : a ≠ d := fun h => hdf (h ▸ ha)
  obtain ⟨hcd, h, hh, hch, hdh⟩ := wall_far f hf g hg c hc d hd (wall_two f hf g hg a ha b hb c hc ⟨hab, hag, hbg, hcg⟩) hcg hdf
  have hcd' : c ≠ (!d.1, d.2) := fun e => hcd (by rw [e])
  have e := (sc_adj hh hch hdh hcd').2
  rw [sc_flip, dotProduct_neg] at e
  refine ⟨⟨fun e => hac (mem_axes f hf a ha c hc e), fun e => had (mem_axes g hg a hag d hd e), hcd⟩,
    ⟨(sc_adj hf ha hc hac).1, (sc_adj hf hc ha hac.symm).1, (sc_adj hg hd hag had.symm).1⟩,
    (sc_adj hf ha hc hac).2, (sc_adj hg hag hd had).2, by linarith⟩

/-- **each face has three walls**: exactly three faces share exactly two corners with it -/
theorem wall_count : ∀ f ∈ faces, (faces.filter fun g => (f.filter (· ∈ g)).length = 2).length = 3 := by decide

/-- **thirty walls**: sixty ordered pairs of faces sharing exactly two corners -/
theorem wall_total : (faces.flatMap fun f => faces.filter fun g => (f.filter (· ∈ g)).length = 2).length = 60 := by
  decide

/-! ## The twenty first cubes -/

lemma liftR_on {f : List (Bool × Fin 6)} (hf : f ∈ faces) (u : Fin 3 → ℝ) (i : Fin 3) :
    liftR f u (cr f i).2 = if (cr f i).1 then u i else -u i := by
  simp only [liftR]
  rw [Finset.sum_eq_single i]
  · simp [cr]
  · intro j _ hj; rw [if_neg]; intro h; exact hj (face_axes f hf j i h)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma liftR_off {g : List (Bool × Fin 6)} (w : Fin 3 → ℝ) (k : Fin 6) (hk : ∀ j, (cr g j).2 ≠ k) : liftR g w k = 0 := by
  simp only [liftR]
  exact Finset.sum_eq_zero fun j _ => if_neg (hk j)

/-- equal lifts, one coordinate at a time: the `i`-th corner of `f` is a corner of `g` with the same coordinate, or it is
not a corner of `g` and the coordinate is minus one of `g`'s or zero -/
lemma lift_coord {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {u w : Fin 3 → ℝ}
    (h : liftR f u = liftR g w) (i : Fin 3) :
    (∃ j, cr g j = cr f i ∧ u i = w j) ∨ (cr f i ∉ g ∧ ((∃ j, u i = -w j) ∨ u i = 0)) := by
  have e1 := liftR_on hf u i
  rw [h] at e1
  by_cases hk : ∃ j, (cr g j).2 = (cr f i).2
  · obtain ⟨j, hj⟩ := hk
    have e2 : liftR g w (cr f i).2 = if (cr g j).1 then w j else -w j := by rw [← hj]; exact liftR_on hg w j
    rw [e2] at e1
    by_cases hb : (cr g j).1 = (cr f i).1
    · left
      refine ⟨j, Prod.ext hb hj, ?_⟩
      rw [hb] at e1
      cases hc : (cr f i).1 <;> simp only [hc, if_true, if_false, Bool.false_eq_true] at e1 <;> linarith
    · right
      refine ⟨fun hm => ?_, Or.inl ⟨j, ?_⟩⟩
      · obtain ⟨j', hj'⟩ := face_idx g hg _ hm
        have hj'' : cr g j' = cr f i := hj'
        have : j' = j := face_axes g hg j' j (by change (cr g j').2 = (cr g j).2; rw [hj'', hj])
        subst this
        exact hb (by rw [hj''])
      · cases hc : (cr f i).1 <;> cases hd : (cr g j).1 <;>
          simp only [hc, hd, if_true, if_false, Bool.false_eq_true, not_true_eq_false] at e1 hb <;> linarith
  · push_neg at hk
    rw [liftR_off w _ hk] at e1
    right
    refine ⟨fun hm => ?_, Or.inr ?_⟩
    · obtain ⟨j, hj⟩ := face_idx g hg _ hm
      have hj'' : cr g j = cr f i := hj
      exact hk j (by rw [hj''])
    · cases hc : (cr f i).1 <;> simp only [hc, if_true, if_false, Bool.false_eq_true] at e1 <;> linarith

lemma cube0_nonneg : ∀ u ∈ Families.cube 0, ∀ i, 0 ≤ u i := fun u hu i => by simpa using (hu i).1

lemma cube0_le : ∀ u ∈ Families.cube 0, ∀ i, u i ≤ 1 := fun u hu i => by simpa using (hu i).2

/-- **two first cubes meet exactly in the part spanned by the corners their faces share**: the points of the first cube
of `f` whose frame coordinate is zero on every corner of `f` that is not a corner of `g`. For two shared corners this is
a rhombus, for one a segment, for none the centre alone. -/
theorem first_cubes_meet {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) :
    placeR f '' Families.cube 0 ∩ placeR g '' Families.cube 0 =
      placeR f '' {u | u ∈ Families.cube 0 ∧ ∀ i : Fin 3, f.getD i (true, 0) ∉ g → u i = 0} := by
  rw [cells_meet hf hg cube0_nonneg cube0_nonneg]
  congr 1
  ext u
  constructor
  · rintro ⟨hu, w, hw, e⟩
    refine ⟨hu, fun i hi => ?_⟩
    rcases lift_coord hf hg e i with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj⟩ | h0⟩
    · exact (hi (by have hm := face_mem g hg j; rw [show g.getD j (true, 0) = f.getD i (true, 0) from hj] at hm; exact hm)).elim
    · linarith [cube0_nonneg u hu i, cube0_nonneg w hw j]
    · exact h0
  · rintro ⟨hu, hz⟩
    have hmem : ∀ i, u i ≠ 0 → ∃ j, cr g j = cr f i := by
      intro i hi
      by_contra hm
      exact hi (hz i fun hin => hm (face_idx g hg _ hin))
    refine ⟨hu, fun j => ∑ i, if cr f i = cr g j then u i else 0, fun j => ?_, ?_⟩
    · simp only [Pi.zero_apply, Int.cast_zero, zero_add]
      constructor
      · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact cube0_nonneg u hu i; exact le_rfl]
      · by_cases hex : ∃ i0, cr f i0 = cr g j
        · obtain ⟨i0, hi0⟩ := hex
          rw [Finset.sum_eq_single i0]
          · rw [if_pos hi0]; exact cube0_le u hu i0
          · intro i _ hi
            rw [if_neg]
            intro h
            exact hi (face_dist f hf i i0 (h.trans hi0.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        · push_neg at hex
          rw [Finset.sum_eq_zero fun i _ => if_neg (hex i)]
          norm_num
    · rw [liftR_eq, liftR_eq]
      exact regroup g f u Er (face_dist g hg) hmem

/-- **across a wall the two first cubes share a rhombus**: if the `i`-th corner of `f` is not a corner of `g` and the
other two are, the first cubes meet exactly in the face `u i = 0` of the first cube of `f` (a golden rhombus, by
`golden_rhombohedron`, through the centre) -/
theorem first_cubes_wall {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (i : Fin 3)
    (hi : f.getD i (true, 0) ∉ g) (hj : ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g) :
    placeR f '' Families.cube 0 ∩ placeR g '' Families.cube 0 =
      placeR f '' {u | u ∈ Families.cube 0 ∧ u i = 0} := by
  rw [first_cubes_meet hf hg]
  congr 1
  ext u
  constructor
  · rintro ⟨hu, hz⟩; exact ⟨hu, hz i hi⟩
  · rintro ⟨hu, h0⟩
    refine ⟨hu, fun j hjn => ?_⟩
    by_cases hji : j = i
    · rw [hji]; exact h0
    · exact absurd (hj j hji) hjn

/-- **each rhombus of a first cube through the centre is shared with exactly one other first cube**: for each face `f`
and each `i`, exactly one face holds the two corners of `f` other than the `i`-th and not the `i`-th -/
theorem central_face_nbr : ∀ f ∈ faces, ∀ i : Fin 3,
    (faces.filter fun g => f.getD i (true, 0) ∉ g ∧ ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g).length = 1 := by
  decide

lemma face_ne : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g → ∃ i : Fin 3, f.getD i (true, 0) ∉ g := by decide

/-- **a point of a first cube off its three rhombi through the centre lies in no other first cube** (so the three other
rhombi of each first cube, sixty in all, are shared with no other first cube, away from their edges on the first three) -/
theorem first_cube_private {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (hfg : f ≠ g)
    {u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) : placeR f u ∉ placeR g '' Families.cube 0 := by
  rintro ⟨w, hw, e⟩
  have hl := (cone_incidence hf hg (fun i => (hu i).le) (cube0_nonneg w hw)).mp e.symm
  obtain ⟨i, hi⟩ := face_ne f hf g hg hfg
  rcases lift_coord hf hg hl i with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj⟩ | h0⟩
  · exact (hi (by have hm := face_mem g hg j; rw [show g.getD j (true, 0) = f.getD i (true, 0) from hj] at hm; exact hm)).elim
  · linarith [hu i, cube0_nonneg w hw j]
  · linarith [hu i]

/-- **in each cone the union of the twenty first cubes is that cone's first cube** (the cones cover space, by
`cones_cover`, so this gives the whole union: its surface is the sixty rhombi `u i = 1` of the twenty first cubes) -/
theorem first_cubes_union_in_cone {f : List (Bool × Fin 6)} (hf : f ∈ faces) :
    placeR f '' {u | ∀ i, 0 ≤ u i} ∩ ⋃ g ∈ faces, placeR g '' Families.cube 0 = placeR f '' Families.cube 0 := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hx⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨g, hg, w, hw, e⟩ := hx
    have hl := (cone_incidence hf hg hu (cube0_nonneg w hw)).mp e.symm
    refine ⟨u, fun i => ?_, rfl⟩
    simp only [Pi.zero_apply, Int.cast_zero, zero_add]
    refine ⟨hu i, ?_⟩
    rcases lift_coord hf hg hl i with ⟨j, -, hj⟩ | ⟨-, ⟨j, hj⟩ | h0⟩
    · rw [hj]; exact cube0_le w hw j
    · linarith [cube0_nonneg w hw j]
    · linarith
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, cube0_nonneg u hu, rfl⟩, ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨f, hf, u, hu, rfl⟩

end DictoHeptahedra.Shadow
