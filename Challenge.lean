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

namespace Props

/-- The frame of the cone `(O, X, Y, Z)` (`O` the origin): `u ↦ (2/3)(u₀ X + u₁ Y + u₂ Z)`. -/
noncomputable def frame (X Y Z : Fin 3 → ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := (2 / 3 : ℝ) • (u 0 • X + u 1 • Y + u 2 • Z)

/-- The cubes of corner sum s in one sector. -/
def shellCubes (s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (s + 1)) ×ˢ (Finset.range (s + 1)) ×ˢ (Finset.range (s + 1))).filter (fun n => n.1 + n.2.1 + n.2.2 = s)

/-- The cone's corners in its frame, doubled: `O = 0`, `X₁, X₂, X₃ = 3e₁, 3e₂, 3e₃`. -/
def Xc : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![3, 0, 0], ![0, 3, 0], ![0, 0, 3]]

/-- The #126 cut: corner `O` kept; each other corner `Xₖ` cut at a third towards each other corner `Xⱼ`: `(2/3)Xₖ + (1/3)Xⱼ`. -/
def cutPair : Fin 10 → Fin 4 × Fin 4 := ![(0, 0), (1, 0), (2, 0), (3, 0), (1, 2), (1, 3), (2, 1), (2, 3), (3, 1), (3, 2)]

noncomputable def cutCorner (i : Fin 10) : Fin 3 → ℝ := (2 / 3 : ℝ) • Xc (cutPair i).1 + (1 / 3 : ℝ) • Xc (cutPair i).2

/-- The half-cube's face planes `halfN i · x ≤ halfO i`: `x ≥ 0`, `x ≤ 2`, `x + y + z ≤ 3`. -/
def halfN : Fin 7 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]

def halfO : Fin 7 → ℝ := ![0, 0, 0, 2, 2, 2, 3]

/-- The reshaped pentagonal bipyramid's face planes `bipN i · x ≤ 1`. -/
def bipN : Fin 10 → Fin 3 → ℝ := ![![1, 0, 1], ![0, 1, 1], ![-1, 1, 1], ![-1, -1, 1], ![1, -1, 1],
  ![1, 0, -1], ![0, 1, -1], ![-1, 1, -1], ![-1, -1, -1], ![1, -1, -1]]

/-- A signed corner `±vₖ` of the icosahedron. -/
noncomputable def sc (c : Bool × Fin 6) : Fin 3 → ℝ := if c.1 then Lift.v c.2 else -Lift.v c.2

/-- The twelve corners in the order `+v₁, −v₁, …, +v₆, −v₆`. -/
noncomputable def icoCorner : Fin 12 → Fin 3 → ℝ := ![sc (true, 0), sc (false, 0), sc (true, 1), sc (false, 1), sc (true, 2),
  sc (false, 2), sc (true, 3), sc (false, 3), sc (true, 4), sc (false, 4), sc (true, 5), sc (false, 5)]

/-- The sum of a face's corners (its outward normal). -/
noncomputable def faceSum (f : List (Bool × Fin 6)) : Fin 3 → ℝ := (f.map sc).sum

end Props

namespace Walls

open Seams

variable {n : ℕ}

/-- The corner of an oriented triangle opposite its directed edge `a → b`, if it has that edge. -/
def apex (a b : Fin n) : Fin n × Fin n × Fin n → Option (Fin n)
  | ⟨x, y, z⟩ => if x = a ∧ y = b then some z else if y = a ∧ z = b then some x else if z = a ∧ x = b then some y else none

/-- The walls of a surface of oriented triangles, one for each edge `a < b`: `(a, b, c, d)`, with `c` the third corner of
the triangle on this side and `d` that of the triangle across. -/
def walls (T : List (Fin n × Fin n × Fin n)) : List (Fin n × Fin n × Fin n × Fin n) :=
  T.flatMap fun ⟨x, y, z⟩ => [(x, y, z), (y, z, x), (z, x, y)].filterMap fun ⟨a, b, c⟩ =>
    if a < b then ((T.filterMap (apex b a)).head?).map fun d => (a, b, c, d) else none

/-- A closed surface: every directed edge of every triangle is met exactly once the other way. -/
def closed (T : List (Fin n × Fin n × Fin n)) : Bool :=
  T.all fun ⟨x, y, z⟩ => [(x, y), (y, z), (z, x)].all fun ⟨a, b⟩ => (T.filterMap (apex b a)).length == 1

/-- The lattice continues across the wall `w` of the parent with corners `p`. -/
def Tie (p : Fin n → Fin 3 → ℝ) (w : Fin n × Fin n × Fin n × Fin n) : Prop :=
  SameLattice (p w.1) (p w.2.1) (p w.2.2.1) (p w.2.2.2)

/-- The wall `w` is a seam both ways: neither sector's lattice holds the other's far corner. -/
def Break (p : Fin n → Fin 3 → ℝ) (w : Fin n × Fin n × Fin n × Fin n) : Prop :=
  Seam (p w.1) (p w.2.1) (p w.2.2.1) (p w.2.2.2) ∧ Seam (p w.1) (p w.2.1) (p w.2.2.2) (p w.2.2.1)

/-- The tetrahedron. -/
def tetra : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1],
    ![1, -1, -1],
    ![-1, 1, -1],
    ![-1, -1, 1]]

def tetraTris : List (Fin 4 × Fin 4 × Fin 4) := [(2, 0, 1), (1, 0, 3), (3, 0, 2), (2, 1, 3)]

/-- The octahedron. -/
def octa : Fin 6 → Fin 3 → ℝ := ![![1, 0, 0],
    ![-1, 0, 0],
    ![0, 1, 0],
    ![0, -1, 0],
    ![0, 0, 1],
    ![0, 0, -1]]

def octaTris : List (Fin 6 × Fin 6 × Fin 6) := [(4, 0, 2), (2, 0, 5), (3, 0, 4), (5, 0, 3), (2, 1, 4), (5, 1, 2), (4, 1, 3), (3, 1, 5)]

/-- The cube's corners `0 … 7` and its face centres `8 … 13` moved out to distance `s`: `s = 1` the cube coned from its
face centres, `s = 2` the rhombic dodecahedron. -/
def cubeS (s : ℝ) : Fin 14 → Fin 3 → ℝ := ![![1, 1, 1],
    ![1, 1, -1],
    ![1, -1, 1],
    ![1, -1, -1],
    ![-1, 1, 1],
    ![-1, 1, -1],
    ![-1, -1, 1],
    ![-1, -1, -1],
    ![s, 0, 0],
    ![-s, 0, 0],
    ![0, s, 0],
    ![0, -s, 0],
    ![0, 0, s],
    ![0, 0, -s]]

def cubeTris : List (Fin 14 × Fin 14 × Fin 14) := [(8, 1, 0), (8, 0, 2), (8, 2, 3), (8, 3, 1), (9, 6, 4), (9, 4, 5), (9, 5, 7), (9, 7, 6), (10, 4, 0), (10, 0, 1), (10, 1, 5), (10, 5, 4), (11, 3, 2), (11, 2, 6), (11, 6, 7), (11, 7, 3), (12, 2, 0), (12, 0, 4), (12, 4, 6), (12, 6, 2), (13, 5, 1), (13, 1, 3), (13, 3, 7), (13, 7, 5)]

/-- Fuller's movement: corners `(0, ±1, ±t)` and cyclic shifts, each square split along Fuller's diagonal; `t = 1` the
cuboctahedron, `t = φ` the icosahedron. -/
def jit (t : ℝ) : Fin 12 → Fin 3 → ℝ := ![![0, 1, t],
    ![0, 1, -t],
    ![0, -1, t],
    ![0, -1, -t],
    ![t, 0, 1],
    ![t, 0, -1],
    ![-t, 0, 1],
    ![-t, 0, -1],
    ![1, t, 0],
    ![1, -t, 0],
    ![-1, t, 0],
    ![-1, -t, 0]]

def jitTris : List (Fin 12 × Fin 12 × Fin 12) := [(4, 0, 2), (2, 0, 6), (8, 0, 4), (6, 0, 10), (10, 0, 8), (3, 1, 5), (7, 1, 3), (5, 1, 8), (10, 1, 7), (8, 1, 10), (4, 2, 9), (11, 2, 6), (9, 2, 11), (9, 3, 5), (7, 3, 11), (11, 3, 9), (8, 4, 5), (5, 4, 9), (7, 6, 10), (11, 6, 7)]

/-- The dodecahedron: corners `0 … 19`, face centres `20 … 31`. -/
noncomputable def dodeca : Fin 32 → Fin 3 → ℝ := ![![1, 1, 1],
    ![1, 1, -1],
    ![1, -1, 1],
    ![1, -1, -1],
    ![-1, 1, 1],
    ![-1, 1, -1],
    ![-1, -1, 1],
    ![-1, -1, -1],
    ![0, -1/2 + √5/2, 1/2 + √5/2],
    ![0, -1/2 + √5/2, -√5/2 - 1/2],
    ![0, 1/2 - √5/2, 1/2 + √5/2],
    ![0, 1/2 - √5/2, -√5/2 - 1/2],
    ![1/2 + √5/2, 0, -1/2 + √5/2],
    ![-√5/2 - 1/2, 0, -1/2 + √5/2],
    ![1/2 + √5/2, 0, 1/2 - √5/2],
    ![-√5/2 - 1/2, 0, 1/2 - √5/2],
    ![-1/2 + √5/2, 1/2 + √5/2, 0],
    ![-1/2 + √5/2, -√5/2 - 1/2, 0],
    ![1/2 - √5/2, 1/2 + √5/2, 0],
    ![1/2 - √5/2, -√5/2 - 1/2, 0],
    ![1/2 + 3*√5/10, √5/10 + 1/2, 0],
    ![√5/10 + 1/2, 0, 1/2 + 3*√5/10],
    ![0, 1/2 + 3*√5/10, √5/10 + 1/2],
    ![√5/10 + 1/2, 0, -3*√5/10 - 1/2],
    ![0, 1/2 + 3*√5/10, -1/2 - √5/10],
    ![1/2 + 3*√5/10, -1/2 - √5/10, 0],
    ![0, -3*√5/10 - 1/2, √5/10 + 1/2],
    ![0, -3*√5/10 - 1/2, -1/2 - √5/10],
    ![-3*√5/10 - 1/2, √5/10 + 1/2, 0],
    ![-1/2 - √5/10, 0, 1/2 + 3*√5/10],
    ![-1/2 - √5/10, 0, -3*√5/10 - 1/2],
    ![-3*√5/10 - 1/2, -1/2 - √5/10, 0]]

def dodecaTris : List (Fin 32 × Fin 32 × Fin 32) := [(20, 1, 16), (20, 16, 0), (20, 0, 12), (20, 12, 14), (20, 14, 1), (21, 2, 12), (21, 12, 0), (21, 0, 8), (21, 8, 10), (21, 10, 2), (22, 4, 8), (22, 8, 0), (22, 0, 16), (22, 16, 18), (22, 18, 4), (23, 11, 9), (23, 9, 1), (23, 1, 14), (23, 14, 3), (23, 3, 11), (24, 18, 16), (24, 16, 1), (24, 1, 9), (24, 9, 5), (24, 5, 18), (25, 14, 12), (25, 12, 2), (25, 2, 17), (25, 17, 3), (25, 3, 14), (26, 19, 17), (26, 17, 2), (26, 2, 10), (26, 10, 6), (26, 6, 19), (27, 7, 11), (27, 11, 3), (27, 3, 17), (27, 17, 19), (27, 19, 7), (28, 15, 13), (28, 13, 4), (28, 4, 18), (28, 18, 5), (28, 5, 15), (29, 10, 8), (29, 8, 4), (29, 4, 13), (29, 13, 6), (29, 6, 10), (30, 7, 15), (30, 15, 5), (30, 5, 9), (30, 9, 11), (30, 11, 7), (31, 7, 19), (31, 19, 6), (31, 6, 13), (31, 13, 15), (31, 15, 7)]

end Walls

end DictoHeptahedra

-- END DEFINITIONS

open Real DictoHeptahedra.Seams DictoHeptahedra.Families DictoHeptahedra.Lift DictoHeptahedra.Props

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

theorem no_flat_seam (c : ℝ) (hc : 0 < c) : ∃ n : Fin 3 → ℕ, ∃ x : Fin 3 → ℝ,
    (∀ k, (n k : ℝ) < x k ∧ x k < n k + 1) ∧ x 0 + x 1 + x 2 = c ∧
    x 0 + x 1 + x 2 ≠ (n 0 : ℝ) + n 1 + n 2 + 3 / 2 :=
  sorry

theorem rd_family_convex {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    ∀ p ∈ ([![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![-1,1,1], ![-1,1,-1], ![-1,-1,1], ![-1,-1,-1],
      ![s,0,0], ![-s,0,0], ![0,s,0], ![0,-s,0], ![0,0,s], ![0,0,-s]] : List (Fin 3 → ℝ)),
      p 0 + (s - 1) * p 1 ≤ s :=
  sorry

theorem cut_grid_fills (x : Fin 3 → ℝ) (hx : ∀ k, 0 ≤ x k) : ∃ n : Fin 3 → ℕ, (∀ k, (n k : ℝ) ≤ x k ∧ x k ≤ n k + 1) ∧
    (x 0 + x 1 + x 2 ≤ (n 0 : ℝ) + n 1 + n 2 + 3 / 2 ∨ (n 0 : ℝ) + n 1 + n 2 + 3 / 2 ≤ x 0 + x 1 + x 2) :=
  sorry

theorem same_fan (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {X Y Z X' Y' Z' : Fin 3 → ℝ} (hX : L X = X') (hY : L Y = Y') (hZ : L Z = Z')
    (S : Set (Fin 3 → ℝ)) : L '' (frame X Y Z '' S) = frame X' Y' Z' '' S :=
  sorry

theorem wall_agree (X Y Z Z' : Fin 3 → ℝ) (u : Fin 3 → ℝ) (hu : u 2 = 0) : frame X Y Z u = frame X Y Z' u :=
  sorry

theorem shell_count (s : ℕ) : 2 * (shellCubes s).card = (s + 1) * (s + 2) :=
  sorry

theorem piece_is_halfcube : convexHull ℝ (Set.range cutCorner) = {x | ∀ i, halfN i ⬝ᵥ x ≤ halfO i} :=
  sorry

theorem bip_hull : convexHull ℝ (Set.range ![Lift.E 0, Lift.E 1, Lift.E 2, Lift.E 3, Lift.E 4, Lift.N, Lift.S]) =
    {x | ∀ i, bipN i ⬝ᵥ x ≤ 1} :=
  sorry

theorem ico_hull : convexHull ℝ (Set.range icoCorner) = {x | ∀ f ∈ Lift.faces, faceSum f ⬝ᵥ x ≤ 2 + 3 * Lift.φ} :=
  sorry

theorem ico_faces_on : ∀ f ∈ Lift.faces, ∀ c ∈ f, faceSum f ⬝ᵥ sc c = 2 + 3 * Lift.φ :=
  sorry

end DictoHeptahedra.Networks
