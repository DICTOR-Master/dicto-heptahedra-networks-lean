module

public import DictoHeptahedra.Hulls
public import DictoHeptahedra.Statement

@[expose] public section

/-!
# Proposition 1 (the piece is the half-cube), the convexity in Theorem 4, the faces in Theorem 5 (#136; DICTO 14 Dec 2026)

Plain real statements from the certified solids of `Hulls` through one bridge lemma.

With Claude (Anthropic).
-/

open DictoHeptahedraProof DictoNesting DictoHeptahedra.Hulls

namespace DictoHeptahedra.Props

lemma fLin_eq (f : ZV) (x : Fin 3 → ℝ) : fLin f x = evV f ⬝ᵥ x := by
  simp [fLin, evV, dotProduct, Fin.sum_univ_three]

/-- Bridge: a certified solid as plain real statements. -/
lemma bridge {m n : ℕ} {A : Fin m → ZV} {B : Fin m → ZP} {P : Fin n → ZV} (h : faceSolid A B = cornerSolid P)
    (N : Fin m → Fin 3 → ℝ) (o : Fin m → ℝ) (Q : Fin n → Fin 3 → ℝ)
    (hN : ∀ i, evV (A i) = N i) (hB : ∀ i, ev (B i) = o i) (hQ : ∀ j, evV (P j) = Q j) :
    convexHull ℝ (Set.range Q) = {x | ∀ i, N i ⬝ᵥ x ≤ o i} := by
  have hq : Q = fun j => evV (P j) := funext fun j => (hQ j).symm
  rw [hq]; change cornerSolid P = _; rw [← h]; ext x
  simp only [faceSolid, Set.mem_setOf_eq, fLin_eq, hN, hB]


/-- Proposition 1 (in the cone's frame, doubled): the #126 piece is the half-cube. -/
theorem piece_is_halfcube : convexHull ℝ (Set.range cutCorner) = {x | ∀ i, halfN i ⬝ᵥ x ≤ halfO i} :=
  bridge half_two halfN halfO cutCorner
    (by intro i; funext k; fin_cases i <;> fin_cases k <;> simp [evV, ev, halfA, halfN])
    (by intro i; fin_cases i <;> simp [ev, halfB, halfO])
    (by intro j; funext k; fin_cases j <;> fin_cases k <;> simp [cutCorner, Xc, cutPair, evV, ev, halfP] <;> norm_num)


/-- Theorem 4: the reshaped pentagonal bipyramid is convex, its ten faces the planes `bipN i · x = 1`. -/
theorem bip_hull : convexHull ℝ (Set.range ![Lift.E 0, Lift.E 1, Lift.E 2, Lift.E 3, Lift.E 4, Lift.N, Lift.S]) =
    {x | ∀ i, bipN i ⬝ᵥ x ≤ 1} :=
  bridge bip_two bipN (fun _ => 1) _
    (by intro i; funext k; fin_cases i <;> fin_cases k <;> simp [evV, ev, bipA, bipN])
    (by intro i; fin_cases i <;> simp [ev, bipB])
    (by intro j; funext k; fin_cases j <;> fin_cases k <;> simp [Lift.E, Lift.N, Lift.S, evV, ev, bipP])


lemma faces_length : Lift.faces.length = 20 := rfl
noncomputable def icoN (i : Fin 20) : Fin 3 → ℝ := faceSum (Lift.faces[i.val]'(lt_of_lt_of_eq i.isLt faces_length.symm))

lemma gold_eq : gold = Lift.φ := rfl

lemma hico_N : ∀ i, evV (icoA i) = icoN i := by
  intro i; funext k; fin_cases i <;> fin_cases k <;>
    simp [evV, ev, icoA, icoN, faceSum, sc, Lift.faces, Lift.v, gold_eq] <;> ring

lemma hico_P : ∀ j, evV (icoP j) = icoCorner j := by
  intro j; funext k; fin_cases j <;> fin_cases k <;> simp [evV, ev, icoP, icoCorner, sc, Lift.v, gold_eq]

/-- Theorem 5 (faces): the icosahedron, the hull of its twelve corners, is cut out exactly by the planes of the twenty listed
faces, `faceSum f · x ≤ 2 + 3φ`. -/
theorem ico_hull : convexHull ℝ (Set.range icoCorner) = {x | ∀ f ∈ Lift.faces, faceSum f ⬝ᵥ x ≤ 2 + 3 * Lift.φ} := by
  rw [bridge ico_two icoN (fun _ => 2 + 3 * Lift.φ) icoCorner hico_N
    (by intro i; fin_cases i <;> simp [ev, icoB, gold_eq]) hico_P]
  ext x; simp only [Set.mem_setOf_eq]
  constructor
  · intro h f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact h ⟨i, lt_of_lt_of_eq hi faces_length⟩
  · intro h i; exact h _ (List.getElem_mem _)

/-- Theorem 5 (faces): each listed face's three corners lie on its plane. -/
theorem ico_faces_on : ∀ f ∈ Lift.faces, ∀ c ∈ f, faceSum f ⬝ᵥ sc c = 2 + 3 * Lift.φ := by
  have key : ∀ i : Fin 20, ∀ c ∈ Lift.faces[i.val]'(lt_of_lt_of_eq i.isLt faces_length.symm),
      zvDot (icoA i) (icoP ⟨if c.1 then 2 * c.2.val else 2 * c.2.val + 1, by split <;> omega⟩) = icoB i := by
    decide +kernel
  intro f hf c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hk := key ⟨i, lt_of_lt_of_eq hi faces_length⟩ c hc
  have hB : ∀ i, icoB i = ((2 : ℤ), (3 : ℤ)) := by decide
  rw [hB] at hk
  have hsc : sc c = icoCorner ⟨if c.1 then 2 * c.2.val else 2 * c.2.val + 1, by split <;> omega⟩ := by
    obtain ⟨b, k⟩ := c; cases b <;> fin_cases k <;> rfl
  have := congrArg ev hk
  rw [← fLin_evV, fLin_eq, hico_N, hico_P] at this
  rw [hsc]; simpa [icoN, ev, gold_eq, add_comm] using this

end DictoHeptahedra.Props
