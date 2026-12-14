module

public import Mathlib

@[expose] public section

/-!
# The DICTO Heptahedra networks: seams, the jitterbug, families and the six-dimensional lift (statements)

Statements of DICTO's paper "The DICTO Heptahedra Networks: One Twin Lattice, the Shadow of a Lattice in Six Dimensions".

**Seams** (Theorems 1, 2). Around a convex parent the DICTO Heptahedra sit in cones over its faces; in the sector of a
triangle `X, Y, Z` (corners measured from the centre) the cells follow the lattice spanned by `X, Y, Z`. Across the wall
`X, Y` the neighbouring triangle is `X, Y, Z'`. `SameLattice X Y Z Z'`: `Z' = i X + j Y - Z` with whole `i, j`, so both
sectors share one lattice. `Seam X Y Z Z'`: `Z'` is not a whole combination of `X, Y, Z`. The parents: tetrahedron,
octahedron, cube, cuboctahedron, the jitterbug path `(0, ±1, ±t)` (cyclic; `t = 1` cuboctahedron, `t = φ` icosahedron),
dodecahedron.

**Families** (Theorem 3). The cut cube grid: each unit cube `cube n` is cut by the plane `x+y+z = n0+n1+n2+3/2` into two
pieces, `piece true n` (the DICTO heptahedron side) and `piece false n`; `K S` is the union of a finite set `S` of pieces.
A convex union of at least two pieces contains, with each piece, the other piece of its cube, and its cubes form a box.

**Distortion and lift** (Theorems 4, 5). A reshaped pentagonal bipyramid (`E`, `N`, `S`) whose walls all continue and
whose faces are lattice bases; the icosahedron's corners `±v k` with `v 0 … v 5` independent over the whole numbers, each
face `±v a, ±v b, ±v c` with distinct indices, edges of squared length 4 (`d2`): the icosahedral network is the image of
one lattice in six dimensions.

With Claude (Anthropic).
-/

namespace DictoHeptahedra

open Real

namespace Seams

/-- The neighbour's lattice equals this one. -/
def SameLattice (X Y Z Z' : Fin 3 → ℝ) : Prop := ∃ i j : ℤ, Z' = (i : ℝ) • X + (j : ℝ) • Y - Z

/-- The neighbour's lattice is not inside this one. -/
def Seam (X Y Z Z' : Fin 3 → ℝ) : Prop := ¬ ∃ i j k : ℤ, Z' = (i : ℝ) • X + (j : ℝ) • Y + (k : ℝ) • Z

end Seams

namespace Families

abbrev P3 := Fin 3 → ℝ

def sig (x : P3) : ℝ := x 0 + x 1 + x 2

def nsum (n : Fin 3 → ℤ) : ℝ := n 0 + n 1 + n 2

def cube (n : Fin 3 → ℤ) : Set P3 := {x | ∀ i, (n i : ℝ) ≤ x i ∧ x i ≤ n i + 1}

def piece : Bool → (Fin 3 → ℤ) → Set P3
  | true, n => {x | x ∈ cube n ∧ sig x ≤ nsum n + 3 / 2}
  | false, n => {x | x ∈ cube n ∧ nsum n + 3 / 2 ≤ sig x}

def K (S : Finset (Bool × (Fin 3 → ℤ))) : Set P3 := ⋃ p ∈ S, piece p.1 p.2

/-- The union of the cubes of `T`. -/
def U (T : Set (Fin 3 → ℤ)) : Set P3 := ⋃ n ∈ T, cube n

end Families

namespace Lift

def E : Fin 5 → Fin 3 → ℝ := ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]]

def N : Fin 3 → ℝ := ![0, 0, 1]

def S : Fin 3 → ℝ := ![0, 0, -1]

noncomputable def φ : ℝ := (1 + √5) / 2

noncomputable def v : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, φ], ![0, -1, φ], ![1, φ, 0], ![-1, φ, 0], ![φ, 0, 1], ![φ, 0, -1]]

/-- The twenty faces, as signed indices: each face is `±v a, ±v b, ±v c`. -/
def faces : List (List (Bool × Fin 6)) :=
  [[(true, 0), (true, 1), (true, 4)], [(true, 0), (true, 1), (false, 5)], [(true, 0), (true, 2), (true, 3)],
   [(true, 0), (true, 2), (true, 4)], [(true, 0), (true, 3), (false, 5)], [(false, 0), (false, 1), (false, 4)],
   [(false, 0), (false, 1), (true, 5)], [(false, 0), (false, 2), (false, 3)], [(false, 0), (false, 2), (false, 4)],
   [(false, 0), (false, 3), (true, 5)], [(true, 1), (false, 2), (false, 3)], [(true, 1), (false, 2), (false, 5)],
   [(true, 1), (false, 3), (true, 4)], [(false, 1), (true, 2), (true, 3)], [(false, 1), (true, 2), (true, 5)],
   [(false, 1), (true, 3), (false, 4)], [(true, 2), (true, 4), (true, 5)], [(false, 2), (false, 4), (false, 5)],
   [(true, 3), (false, 4), (false, 5)], [(false, 3), (true, 4), (true, 5)]]

/-- Squared distance. -/
noncomputable def d2 (x y : Fin 3 → ℝ) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2

end Lift

end DictoHeptahedra

-- END DEFINITIONS

open Real DictoHeptahedra.Seams DictoHeptahedra.Families DictoHeptahedra.Lift

namespace DictoHeptahedra.Networks

theorem tetrahedron_same : SameLattice ![1, 1, 1] ![1, -1, -1] ![-1, 1, -1] ![-1, -1, 1] :=
  sorry

theorem octahedron_same : SameLattice ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ![0, 0, -1] :=
  sorry

theorem cube_inface_same : SameLattice ![1, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  sorry

theorem cuboct_square_same : SameLattice ![0, 1, 1] ![0, -1, 1] ![1, 0, 1] ![-1, 0, 1] :=
  sorry

theorem cuboct_edge_same : SameLattice ![0, 1, 1] ![1, 0, 1] ![1, 1, 0] ![0, -1, 1] :=
  sorry

theorem cube_edge_seam : Seam ![1, 1, 1] ![1, 1, -1] ![1, 0, 0] ![0, 1, 0] :=
  sorry

theorem jitterbug_square_seam {t : ℝ} (ht : 1 < t) : Seam ![0, 1, t] ![0, -1, t] ![t, 0, 1] ![-t, 0, 1] :=
  sorry

theorem jitterbug_edge_seam {t : ℝ} (ht : 1 < t) : Seam ![0, 1, t] ![t, 0, 1] ![1, t, 0] ![0, -1, t] :=
  sorry

theorem rd_inface_same : SameLattice ![2, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  sorry

theorem rd_edge_same : SameLattice ![1, 1, 1] ![1, 1, -1] ![2, 0, 0] ![0, 2, 0] :=
  sorry

theorem cube_rd_inface_seam {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Seam ![s, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  sorry

theorem cube_rd_edge_seam {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Seam ![1, 1, 1] ![1, 1, -1] ![s, 0, 0] ![0, s, 0] :=
  sorry

theorem icosahedron_seam :
    Seam ![0, 1, (1 + √5) / 2] ![0, -1, (1 + √5) / 2] ![(1 + √5) / 2, 0, 1] ![-((1 + √5) / 2), 0, 1] :=
  sorry

theorem dodecahedron_inface_seam :
    Seam ![1 / 2 + √5 / 10, 0, 1 / 2 + 3 * √5 / 10] ![1, 1, 1] ![0, -1 / 2 + √5 / 2, 1 / 2 + √5 / 2]
      ![1 / 2 + √5 / 2, 0, -1 / 2 + √5 / 2] :=
  sorry

theorem dodecahedron_edge_seam :
    Seam ![0, -1 / 2 + √5 / 2, 1 / 2 + √5 / 2] ![1, 1, 1] ![1 / 2 + √5 / 10, 0, 1 / 2 + 3 * √5 / 10]
      ![0, 1 / 2 + 3 * √5 / 10, 1 / 2 + √5 / 10] :=
  sorry

theorem H_imp_W {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) {n : Fin 3 → ℤ}
    (hH : (true, n) ∈ S) : (false, n) ∈ S :=
  sorry

theorem W_imp_H {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) {n : Fin 3 → ℤ}
    (hW : (false, n) ∈ S) : (true, n) ∈ S :=
  sorry

theorem pair {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) (n : Fin 3 → ℤ) :
    (true, n) ∈ S ↔ (false, n) ∈ S :=
  sorry

theorem union_eq {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) :
    K S = ⋃ n ∈ {n | (true, n) ∈ S}, cube n :=
  sorry

theorem box {T : Set (Fin 3 → ℤ)} (hC : Convex ℝ (U T)) {m p : Fin 3 → ℤ} (hm : m ∈ T) (hp : p ∈ T) (n : Fin 3 → ℤ)
    (hn : ∀ i, min (m i) (p i) ≤ n i ∧ n i ≤ max (m i) (p i)) : n ∈ T :=
  sorry

theorem pieces_box {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) {m p : Fin 3 → ℤ}
    (hm : (true, m) ∈ S) (hp : (true, p) ∈ S) (n : Fin 3 → ℤ)
    (hn : ∀ i, min (m i) (p i) ≤ n i ∧ n i ≤ max (m i) (p i)) : (true, n) ∈ S ∧ (false, n) ∈ S :=
  sorry

theorem equator_same (k : Fin 5) : SameLattice (E k) (E (k + 1)) N S :=
  sorry

theorem meridian_same_N (k : Fin 5) : SameLattice N (E k) (E (k - 1)) (E (k + 1)) :=
  sorry

theorem meridian_same_S (k : Fin 5) : SameLattice S (E k) (E (k - 1)) (E (k + 1)) :=
  sorry

theorem faces_unimodular (k : Fin 5) :
    Matrix.det (Matrix.of ![E k, E (k + 1), N]) = 1 ∧ Matrix.det (Matrix.of ![E k, E (k + 1), S]) = -1 :=
  sorry

theorem ico_indep (n : Fin 6 → ℤ) (h : ∑ k, (n k : ℝ) • v k = 0) : n = 0 :=
  sorry

theorem faces_card : faces.length = 20 :=
  sorry

theorem faces_distinct : ∀ f ∈ faces, (f.map Prod.snd).Nodup :=
  sorry

theorem ico_edge_0p_1p : d2 (v 0) (v 1) = 4 :=
  sorry

theorem ico_edge_0p_4p : d2 (v 0) (v 4) = 4 :=
  sorry

theorem ico_edge_1p_4p : d2 (v 1) (v 4) = 4 :=
  sorry

theorem ico_edge_0p_5m : d2 (v 0) (-v 5) = 4 :=
  sorry

theorem ico_edge_1p_5m : d2 (v 1) (-v 5) = 4 :=
  sorry

theorem ico_edge_0p_2p : d2 (v 0) (v 2) = 4 :=
  sorry

theorem ico_edge_0p_3p : d2 (v 0) (v 3) = 4 :=
  sorry

theorem ico_edge_2p_3p : d2 (v 2) (v 3) = 4 :=
  sorry

theorem ico_edge_2p_4p : d2 (v 2) (v 4) = 4 :=
  sorry

theorem ico_edge_3p_5m : d2 (v 3) (-v 5) = 4 :=
  sorry

theorem ico_edge_0m_1m : d2 (-v 0) (-v 1) = 4 :=
  sorry

theorem ico_edge_0m_4m : d2 (-v 0) (-v 4) = 4 :=
  sorry

theorem ico_edge_1m_4m : d2 (-v 1) (-v 4) = 4 :=
  sorry

theorem ico_edge_0m_5p : d2 (-v 0) (v 5) = 4 :=
  sorry

theorem ico_edge_1m_5p : d2 (-v 1) (v 5) = 4 :=
  sorry

theorem ico_edge_0m_2m : d2 (-v 0) (-v 2) = 4 :=
  sorry

theorem ico_edge_0m_3m : d2 (-v 0) (-v 3) = 4 :=
  sorry

theorem ico_edge_2m_3m : d2 (-v 2) (-v 3) = 4 :=
  sorry

theorem ico_edge_2m_4m : d2 (-v 2) (-v 4) = 4 :=
  sorry

theorem ico_edge_3m_5p : d2 (-v 3) (v 5) = 4 :=
  sorry

theorem ico_edge_1p_2m : d2 (v 1) (-v 2) = 4 :=
  sorry

theorem ico_edge_1p_3m : d2 (v 1) (-v 3) = 4 :=
  sorry

theorem ico_edge_2m_5m : d2 (-v 2) (-v 5) = 4 :=
  sorry

theorem ico_edge_3m_4p : d2 (-v 3) (v 4) = 4 :=
  sorry

theorem ico_edge_1m_2p : d2 (-v 1) (v 2) = 4 :=
  sorry

theorem ico_edge_1m_3p : d2 (-v 1) (v 3) = 4 :=
  sorry

theorem ico_edge_2p_5p : d2 (v 2) (v 5) = 4 :=
  sorry

theorem ico_edge_3p_4m : d2 (v 3) (-v 4) = 4 :=
  sorry

theorem ico_edge_4p_5p : d2 (v 4) (v 5) = 4 :=
  sorry

theorem ico_edge_4m_5m : d2 (-v 4) (-v 5) = 4 :=
  sorry

end DictoHeptahedra.Networks
