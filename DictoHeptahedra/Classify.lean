module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Families
public import DictoHeptahedra.Box

@[expose] public section

/-!
# The convex unions of pieces, classified (DICTO, 14 Dec 2026)

In the cut cube grid, a finite nonempty set `S` of pieces has a convex union exactly when it is a single piece, or it
holds both pieces (heptahedron and window) of every cube of a box `lo ≤ n ≤ hi` of whole cubes and no other piece
(`convex_iff`). Both directions are proved: every single piece and every such box is convex, and nothing else is.
Since every sector of every parent is a linear image of the grid, and linear maps keep and reflect convexity, the convex
unions of pieces in every sector are the single pieces and the parallelepipeds of whole cells.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Families

/-- a cube of the grid is convex -/
lemma cube_convex (n : Fin 3 → ℤ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hx1, hx2⟩ := hx i; obtain ⟨hy1, hy2⟩ := hy i
  have e1 := mul_le_mul_of_nonneg_left hx1 ha; have e2 := mul_le_mul_of_nonneg_left hy1 hb
  have e3 := mul_le_mul_of_nonneg_left hx2 ha; have e4 := mul_le_mul_of_nonneg_left hy2 hb
  have hb' : b = 1 - a := by linarith
  subst hb'
  constructor <;> nlinarith

/-- every piece is convex -/
lemma piece_convex (b : Bool) (n : Fin 3 → ℤ) : Convex ℝ (piece b n) := by
  intro x hx y hy a c ha hc hac
  have hc' : c = 1 - a := by linarith
  cases b <;> simp only [piece, Set.mem_ofPred_eq, sig] at hx hy ⊢ <;>
  refine ⟨cube_convex n hx.1 hy.1 ha hc hac, ?_⟩ <;>
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> subst hc'
  · have e1 := mul_le_mul_of_nonneg_left hx.2 ha; have e2 := mul_le_mul_of_nonneg_left hy.2 hc
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left hx.2 ha; have e2 := mul_le_mul_of_nonneg_left hy.2 hc
    nlinarith

/-- the whole cubes `lo ≤ n ≤ hi` fill the real box `lo ≤ x ≤ hi + 1` -/
lemma U_box {lo hi : Fin 3 → ℤ} (hlh : ∀ i, lo i ≤ hi i) :
    U {n | ∀ i, lo i ≤ n i ∧ n i ≤ hi i} = {x | ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ) + 1} := by
  ext x; simp only [mem_U, Set.mem_ofPred_eq, cube]
  constructor
  · rintro ⟨n, hn, hx⟩ i
    obtain ⟨h1, h2⟩ := hn i; obtain ⟨h3, h4⟩ := hx i
    have : (lo i : ℝ) ≤ n i := by exact_mod_cast h1
    have : (n i : ℝ) ≤ hi i := by exact_mod_cast h2
    constructor <;> linarith
  · intro hx
    refine ⟨fun i => min ⌊x i⌋ (hi i), fun i => ?_, fun i => ?_⟩
    · obtain ⟨h1, _⟩ := hx i
      exact ⟨le_min (Int.le_floor.mpr h1) (hlh i), min_le_right _ _⟩
    · obtain ⟨h1, h2⟩ := hx i
      show ((min ⌊x i⌋ (hi i) : ℤ) : ℝ) ≤ x i ∧ x i ≤ ((min ⌊x i⌋ (hi i) : ℤ) : ℝ) + 1
      rcases le_total ⌊x i⌋ (hi i) with h | h
      · rw [min_eq_left h]; exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      · rw [min_eq_right h]
        exact ⟨by have := Int.floor_le (x i); have : ((hi i : ℤ) : ℝ) ≤ ⌊x i⌋ := by exact_mod_cast h
                  linarith, h2⟩

/-- a real box is convex -/
lemma realbox_convex (lo hi : Fin 3 → ℤ) : Convex ℝ {x : P3 | ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ) + 1} := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hx1, hx2⟩ := hx i; obtain ⟨hy1, hy2⟩ := hy i
  have e1 := mul_le_mul_of_nonneg_left hx1 ha; have e2 := mul_le_mul_of_nonneg_left hy1 hb
  have e3 := mul_le_mul_of_nonneg_left hx2 ha; have e4 := mul_le_mul_of_nonneg_left hy2 hb
  have hb' : b = 1 - a := by linarith
  subst hb'
  constructor <;> nlinarith

/-- a finite set of grid points closed under the boxes between any two of its points is the box of its extremes -/
lemma fill {T : Finset (Fin 3 → ℤ)} (hne : T.Nonempty)
    (hbox : ∀ m ∈ T, ∀ p ∈ T, ∀ n : Fin 3 → ℤ, (∀ i, min (m i) (p i) ≤ n i ∧ n i ≤ max (m i) (p i)) → n ∈ T)
    (n : Fin 3 → ℤ) (hn : ∀ i, T.inf' hne (fun q => q i) ≤ n i ∧ n i ≤ T.sup' hne (fun q => q i)) : n ∈ T := by
  have fix : ∀ q ∈ T, ∀ i : Fin 3, Function.update q i (n i) ∈ T := by
    intro q hq i
    obtain ⟨m, hm, hmi⟩ := Finset.exists_mem_eq_inf' hne (fun q => q i)
    obtain ⟨M, hM, hMi⟩ := Finset.exists_mem_eq_sup' hne (fun q => q i)
    obtain ⟨h1, h2⟩ := hn i
    rcases le_total (n i) (q i) with h | h
    · refine hbox q hq m hm _ fun j => ?_
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    · refine hbox q hq M hM _ fun j => ?_
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
  obtain ⟨q, hq⟩ := hne
  have h0 := fix q hq 0
  have h1 := fix _ h0 1
  have h2 := fix _ h1 2
  have : Function.update (Function.update (Function.update q 0 (n 0)) 1 (n 1)) 2 (n 2) = n := by
    funext j; fin_cases j <;> simp
  exact this ▸ h2

/-- **Theorem 3, classified**: a finite nonempty set of pieces has a convex union exactly when it is one piece, or both
pieces of every cube of a box of whole cubes and nothing else -/
theorem convex_iff {S : Finset (Bool × (Fin 3 → ℤ))} (hS : S.Nonempty) :
    Convex ℝ (K S) ↔ S.card = 1 ∨
      ∃ lo hi : Fin 3 → ℤ, (∀ i, lo i ≤ hi i) ∧ ∀ p : Bool × (Fin 3 → ℤ), p ∈ S ↔ ∀ i, lo i ≤ p.2 i ∧ p.2 i ≤ hi i := by
  constructor
  · intro hK
    by_cases h1 : S.card = 1
    · exact Or.inl h1
    right
    have h2 : 2 ≤ S.card := by
      have := Finset.card_pos.mpr hS; omega
    set T : Finset (Fin 3 → ℤ) := (S.filter (fun p => p.1 = true)).image Prod.snd with hTdef
    have memT : ∀ n, n ∈ T ↔ (true, n) ∈ S := by
      intro n; simp only [hTdef, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨b, m⟩, ⟨hp, hb⟩, rfl⟩; simp at hb; subst hb; exact hp
      · intro h; exact ⟨(true, n), ⟨h, rfl⟩, rfl⟩
    have hTne : T.Nonempty := by
      obtain ⟨⟨b, n⟩, hp⟩ := hS
      refine ⟨n, (memT n).mpr ?_⟩
      cases b
      · exact (pair hK h2 n).mpr hp
      · exact hp
    have hU : Convex ℝ (U (T : Set (Fin 3 → ℤ))) := by
      have : K S = U (T : Set (Fin 3 → ℤ)) := by
        rw [union_eq hK h2]; ext x; simp [U, memT]
      rwa [this] at hK
    have hbox : ∀ m ∈ T, ∀ p ∈ T, ∀ n : Fin 3 → ℤ, (∀ i, min (m i) (p i) ≤ n i ∧ n i ≤ max (m i) (p i)) → n ∈ T :=
      fun m hm p hp n hn => by
        have := box hU (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hp) n hn
        exact Finset.mem_coe.mp this
    refine ⟨fun i => T.inf' hTne (fun q => q i), fun i => T.sup' hTne (fun q => q i), fun i => ?_, fun p => ?_⟩
    · obtain ⟨q, hq⟩ := hTne
      exact (Finset.inf'_le (fun q => q i) hq).trans (Finset.le_sup' (fun q => q i) hq)
    · obtain ⟨b, n⟩ := p
      have key : (b, n) ∈ S ↔ n ∈ T := by
        rw [memT]; cases b
        · exact (pair hK h2 n).symm
        · rfl
      rw [key]
      constructor
      · intro hn i; exact ⟨Finset.inf'_le (fun q => q i) hn, Finset.le_sup' (fun q => q i) hn⟩
      · intro hn; exact fill hTne hbox n hn
  · rintro (h1 | ⟨lo, hi, hlh, hmem⟩)
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      have : K {p} = piece p.1 p.2 := by ext x; simp [mem_K]
      rw [this]; exact piece_convex _ _
    · have : K S = {x : P3 | ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ) + 1} := by
        rw [← U_box hlh]; ext x
        simp only [mem_K, mem_U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨b, n⟩, hp, hx⟩; exact ⟨n, (hmem _).mp hp, piece_sub_cube b n hx⟩
        · rintro ⟨n, hn, hx⟩
          rcases (cube_eq n ▸ hx : x ∈ piece true n ∪ piece false n) with h | h
          · exact ⟨(true, n), (hmem _).mpr hn, h⟩
          · exact ⟨(false, n), (hmem _).mpr hn, h⟩
      rw [this]; exact realbox_convex lo hi

end DictoHeptahedra.Families
