module

public import Mathlib
public import DictoHeptahedra.Statement

@[expose] public section

/-!
# Tied parents: the lattice continues across every wall exactly when all sectors span one lattice (DICTO, 14 Dec 2026)

A sector of a parent is a cone `(O, X, Y, Z)`; its lattice is the whole-number span of `X, Y, Z`. Across the wall `X, Y`
the neighbour is `(O, X, Y, Z')`, with `Z` and `Z'` on opposite sides of the plane `O X Y`.
* `wall_iff`: the lattice continues across the wall (`SameLattice X Y Z Z'`) exactly when the two sectors span the same
  lattice.
* `tied_iff`: for any parent whose sectors are joined through walls, the lattice continues across every wall exactly when
  all sectors span one lattice.
  So a parent ties exactly when every face, with the centre, is a basis of one lattice: written in that lattice's
  coordinates, the corners are whole-number points and every face is a basis of `ℤ³`, the pattern of a smooth Fano
  polytope. Which patterns occur is the classification of smooth Fano 3-polytopes (Batyrev; Watanabe and Watanabe),
  cited, not formalised.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Tied

open Seams

/-- the determinant of three vectors (rows) -/
def det3 (X Y Z : Fin 3 → ℝ) : ℝ :=
  X 0 * (Y 1 * Z 2 - Y 2 * Z 1) - X 1 * (Y 0 * Z 2 - Y 2 * Z 0) + X 2 * (Y 0 * Z 1 - Y 1 * Z 0)

/-- the lattice of a sector: the whole-number combinations of its corners -/
def lat (X Y Z : Fin 3 → ℝ) : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ {X, Y, Z}

lemma mem_lat {X Y Z W : Fin 3 → ℝ} : W ∈ lat X Y Z ↔ ∃ a b c : ℤ, W = (a : ℝ) • X + (b : ℝ) • Y + (c : ℝ) • Z := by
  simp only [lat, Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, b, c, by simp [Int.cast_smul_eq_zsmul]; abel⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, by simp [Int.cast_smul_eq_zsmul]; abel⟩

lemma det_comb (X Y Z : Fin 3 → ℝ) (a b c : ℝ) : det3 X Y (a • X + b • Y + c • Z) = c * det3 X Y Z := by
  simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **one wall**: the lattice continues across it exactly when both sectors span the same lattice -/
theorem wall_iff {X Y Z Z' : Fin 3 → ℝ} (hopp : det3 X Y Z * det3 X Y Z' < 0) :
    SameLattice X Y Z Z' ↔ lat X Y Z' = lat X Y Z := by
  constructor
  · rintro ⟨i, j, h⟩
    have hX : ∀ {P Q R : Fin 3 → ℝ}, P ∈ lat P Q R := fun {P Q R} => Submodule.subset_span (by simp)
    have hY : ∀ {P Q R : Fin 3 → ℝ}, Q ∈ lat P Q R := fun {P Q R} => Submodule.subset_span (by simp)
    apply le_antisymm
    · rw [lat, Submodule.span_le]
      rintro W (rfl | rfl | rfl)
      · exact hX
      · exact hY
      · exact mem_lat.mpr ⟨i, j, -1, by rw [h]; push_cast; module⟩
    · rw [lat, Submodule.span_le]
      rintro W (rfl | rfl | rfl)
      · exact hX
      · exact hY
      · exact mem_lat.mpr ⟨i, j, -1, by rw [h]; push_cast; module⟩
  · intro h
    have h1 : Z' ∈ lat X Y Z := h ▸ Submodule.subset_span (by simp)
    have h2 : Z ∈ lat X Y Z' := h.symm ▸ Submodule.subset_span (by simp)
    obtain ⟨a, b, c, hc⟩ := mem_lat.mp h1
    obtain ⟨a', b', c', hc'⟩ := mem_lat.mp h2
    have d1 : det3 X Y Z' = c * det3 X Y Z := by rw [hc, det_comb]
    have d2 : det3 X Y Z = c' * det3 X Y Z' := by rw [hc', det_comb]
    have hD : det3 X Y Z ≠ 0 := by intro h0; rw [h0] at hopp; simp at hopp
    have e : ((c' : ℝ) * c) * det3 X Y Z = 1 * det3 X Y Z := by
      calc ((c' : ℝ) * c) * det3 X Y Z = c' * (c * det3 X Y Z) := by ring
        _ = c' * det3 X Y Z' := by rw [d1]
        _ = 1 * det3 X Y Z := by rw [one_mul, d2]
    have hcc : ((c' * c : ℤ) : ℝ) = 1 := by push_cast; exact mul_right_cancel₀ hD e
    have hcc' : c' * c = 1 := by exact_mod_cast hcc
    have hneg : (c : ℝ) < 0 := by
      rw [d1] at hopp
      have : 0 < det3 X Y Z * det3 X Y Z := mul_self_pos.mpr hD
      nlinarith
    have hc1 : c = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hcc' with ⟨_, h1⟩ | ⟨_, h1⟩
      · exfalso; rw [h1] at hneg; norm_num at hneg
      · exact h1
    exact ⟨a, b, by rw [hc, hc1]; push_cast; module⟩

/-- a wall of a parent: sectors `a` and `b` are `X, Y, Z` and `X, Y, Z'`, with `Z, Z'` on opposite sides -/
structure Wall (ι : Type*) (sec : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  a : ι
  b : ι
  X : Fin 3 → ℝ
  Y : Fin 3 → ℝ
  Z : Fin 3 → ℝ
  Z' : Fin 3 → ℝ
  ha : lat (sec a).1 (sec a).2.1 (sec a).2.2 = lat X Y Z
  hb : lat (sec b).1 (sec b).2.1 (sec b).2.2 = lat X Y Z'
  opp : det3 X Y Z * det3 X Y Z' < 0

/-- **tied parents**: for a parent whose sectors are all joined through its walls, the lattice continues across every
wall exactly when all its sectors span one lattice -/
theorem tied_iff {ι : Type*} {sec : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)} (walls : List (Wall ι sec))
    (hconn : ∀ p q : ι, Relation.ReflTransGen (fun p q => ∃ w ∈ walls, (w.a = p ∧ w.b = q) ∨ (w.a = q ∧ w.b = p)) p q) :
    (∀ w ∈ walls, SameLattice w.X w.Y w.Z w.Z') ↔
      ∀ p q, lat (sec p).1 (sec p).2.1 (sec p).2.2 = lat (sec q).1 (sec q).2.1 (sec q).2.2 := by
  constructor
  · intro h p q
    induction hconn p q with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨w, hw, hab⟩ := hst
      have := (wall_iff w.opp).mp (h w hw)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ih, w.ha, w.hb, this]
      · rw [ih, w.hb, w.ha, this]
  · intro h w _
    exact (wall_iff w.opp).mpr (by rw [← w.ha, ← w.hb]; exact h _ _)

end DictoHeptahedra.Tied
