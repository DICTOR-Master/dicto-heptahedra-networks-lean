module

public import DictoHeptahedra.Statement

@[expose] public section

/-!
# Propositions 1 (filling), 2, 3 (the count) and 4, and the convexity in Theorem 2b (#136; DICTO 14 Dec 2026)

DICTO: "complete the others", "do the easy pieces of 3 and 4". Not here (Lean roadmap): the Euler characteristic of the shells.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Props

/-- Proposition 4: every plane σ = c, c > 0, of a sector passes through the inside of a piece: a point strictly inside a unit cube
`n + (0,1)³` (n whole, n ≥ 0) with coordinate sum c, off the cutting plane σ = |n| + 3/2 (so inside its heptahedron or its window). -/
theorem no_flat_seam (c : ℝ) (hc : 0 < c) : ∃ n : Fin 3 → ℕ, ∃ x : Fin 3 → ℝ,
    (∀ k, (n k : ℝ) < x k ∧ x k < n k + 1) ∧ x 0 + x 1 + x 2 = c ∧
    x 0 + x 1 + x 2 ≠ (n 0 : ℝ) + n 1 + n 2 + 3 / 2 := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (m : ℝ) < c ∧ c ≤ m + 1 := by
    refine ⟨⌈c⌉₊ - 1, ?_, ?_⟩
    · have h1 : 1 ≤ ⌈c⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have := Nat.lt_ceil.mp (show ⌈c⌉₊ - 1 < ⌈c⌉₊ by omega)
      exact this
    · have h1 : 1 ≤ ⌈c⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
      push_cast [Nat.cast_sub h1]; linarith [Nat.le_ceil c]
  set a := (c - m) / 3 with ha
  have a0 : 0 < a := by rw [ha]; linarith
  have a1 : a < 1 := by rw [ha]; linarith
  refine ⟨![m, 0, 0], ![m + a, a, a], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp <;> constructor <;> linarith
  · simp; rw [ha]; ring
  · simp; intro h; rw [ha] at h; linarith

/-- Theorem 2b, convexity: for 1 ≤ s ≤ 2 the plane of the triangle (s,0,0), (1,1,1), (1,1,-1), namely x + (s-1) y = s, supports
all fourteen corners; the cube`s symmetries carry this triangle to all twenty-four. -/
theorem rd_family_convex {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    ∀ p ∈ ([![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![-1,1,1], ![-1,1,-1], ![-1,-1,1], ![-1,-1,-1],
      ![s,0,0], ![-s,0,0], ![0,s,0], ![0,-s,0], ![0,0,s], ![0,0,-s]] : List (Fin 3 → ℝ)),
      p 0 + (s - 1) * p 1 ≤ s := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> nlinarith

/-- Negative control for the convexity: at s = 3 the apex (0, 3, 0) lies beyond the plane. -/
theorem rd_family_not_convex_at_3 : ¬ ((0 : ℝ) + (3 - 1) * 3 ≤ 3) := by norm_num

/-- Proposition 1 (filling): every point of a cone, in its frame `u, v, w ≥ 0`, lies in a unit cube `n + [0,1]³` of the grid, below
or above its cutting plane `σ = |n| + 3/2`: in its heptahedron or its window. -/
theorem cut_grid_fills (x : Fin 3 → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ n : Fin 3 → ℤ, (∀ k, 0 ≤ n k) ∧ (x ∈ Families.piece true n ∨ x ∈ Families.piece false n) := by
  refine ⟨fun k => ⌊x k⌋, fun k => Int.floor_nonneg.mpr (hx k), ?_⟩
  have hc : x ∈ Families.cube (fun k => ⌊x k⌋) := fun k => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  rcases le_total (Families.sig x) (Families.nsum (fun k => ⌊x k⌋) + 3 / 2) with h | h
  · exact Or.inl ⟨hc, h⟩
  · exact Or.inr ⟨hc, h⟩


/-- Proposition 2 (same fan, same network): a linear map sending a cone's corners to another's carries every set of the cut cube
grid, placed by the one frame, onto the same set placed by the other. -/
theorem same_fan (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {X Y Z X' Y' Z' : Fin 3 → ℝ} (hX : L X = X') (hY : L Y = Y') (hZ : L Z = Z')
    (S : Set (Fin 3 → ℝ)) : L '' (frame X Y Z '' S) = frame X' Y' Z' '' S := by
  rw [Set.image_image]; congr 1; funext u; simp [frame, map_add, map_smul, hX, hY, hZ]

/-- Proposition 2 (walls): two cones sharing the corners `X, Y` place the same points on their common wall (`w = 0`), so the
piecewise linear map is well defined there and the pieces of the two sides meet the wall in the same polygons. -/
theorem wall_agree (X Y Z Z' : Fin 3 → ℝ) (u : Fin 3 → ℝ) (hu : u 2 = 0) : frame X Y Z u = frame X Y Z' u := by
  simp [frame, hu]


lemma sum_aux (s : ℕ) : 2 * ∑ a ∈ Finset.range (s + 1), (s - a + 1) = (s + 1) * (s + 2) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have : ∑ a ∈ Finset.range (k + 1), (k + 1 - (a + 1) + 1) = ∑ a ∈ Finset.range (k + 1), (k - a + 1) :=
      Finset.sum_congr rfl (fun a _ => by omega)
    rw [this, mul_add, ih]; ring_nf; omega

/-- Proposition 3 (the count): shell s carries T(s+1) = (s+1)(s+2)/2 hexagons per cone, one per cube of corner sum s. -/
theorem shell_count (s : ℕ) : 2 * (shellCubes s).card = (s + 1) * (s + 2) := by
  have h : shellCubes s = ((Finset.range (s + 1)).sigma (fun a => Finset.range (s - a + 1))).image
      (fun p => (p.1, p.2, s - p.1 - p.2)) := by
    ext ⟨a, b, c⟩
    simp only [shellCubes, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Finset.mem_sigma, Prod.mk.injEq, Sigma.exists]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, h⟩; exact ⟨a, b, ⟨by omega, by omega⟩, rfl, rfl, by omega⟩
    · rintro ⟨a, b, ⟨h1, h2⟩, rfl, rfl, rfl⟩; omega
  rw [h, Finset.card_image_of_injOn, Finset.card_sigma]
  · simp only [Finset.card_range]; exact sum_aux s
  · rintro ⟨a, b⟩ _ ⟨a2, b2⟩ _ hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, -⟩ := hh; rfl

/-- Control: shell 2 has 6 cubes per cone. -/
example : (shellCubes 2).card = 6 := by decide

end DictoHeptahedra.Props
