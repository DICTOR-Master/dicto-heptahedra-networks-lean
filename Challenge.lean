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
Every wall: each parent is a closed surface of oriented triangles (`closed`), and `walls` lists one wall per edge.
`Tie p w`: the lattice continues across `w`; `Break p w`: `w` is a seam both ways. Every wall of the tetrahedron,
octahedron, cube (`cubeS 1`), rhombic dodecahedron (`cubeS 2`), cuboctahedron (`jit 1`), icosahedron and dodecahedron is
decided, and every wall for every `t > 1` and every `1 < s < 2`; the sectors of each tied parent share one lattice.
Why `k = −1`: across every wall of the five Platonic parents the far corner of the neighbouring sector is the mirror
image of this sector's far corner in the plane through the centre and the wall (`mirror`), and a mirror image is
`a X + b Y − Z`.
The single lattices: face-centred cubic (`fcc`) at `t = 1`, body-centred cubic (`bcc`) at `s = 2`. The seam table of the
non-Platonic deltahedra, each a closed surface of equilateral triangles (`Equi`): triangular bipyramid (`tbp h`, every
wall continues at any height), pentagonal bipyramid (`pbp`, the 5 equator walls continue, the other 10 are seams), snub
disphenoid (`snub t`, `t` any root of `8 t³ − 4 t² − 3 t + 1` in `(1/2, 1)`; one exists, `snub_root`; uniqueness is
not stated), triaugmented triangular prism (`ttp`) and
gyroelongated square bipyramid (`gsb`): every wall a seam.

**Families** (Theorem 3). The cut cube grid: each unit cube `cube n` is cut by the plane `x+y+z = n0+n1+n2+3/2` into two
pieces, `piece true n` (the DICTO heptahedron side) and `piece false n`; `K S` is the union of a finite set `S` of pieces.
A convex union of at least two pieces contains, with each piece, the other piece of its cube, and its cubes form a box;
the convex unions are exactly the single pieces and the boxes of whole cells (`convex_iff`).

**Tied parents** (Theorem 4). Across a wall with its far corners on opposite sides, the lattice continues exactly when
the two sectors span the same lattice (`wall_iff`, `lat`); for a parent whose sectors are joined through walls, every
wall continues exactly when all sectors span one lattice (`tied_iff`). A reshaped pentagonal bipyramid (`E`, `N`, `S`)
whose walls all continue and whose faces are lattice bases.

**Six dimensions** (Theorem 5). The icosahedron's corners `±v k` with `v 0 … v 5` independent over the whole numbers, each
face `±v a, ±v b, ±v c` with distinct indices, edges of squared length 4 (`d2`). Every point of the network is the
projection of its lift (`place`, `lift`, `proj`); the projection is one to one on rational points, so two points of the
network coincide exactly when their lifts do (`incidence`). Each first cube is the union of the segments from the centre
to its three outer rhombi; their corners other than the centre are exactly the 62 points of `rhex` scaled by `2/3`
(`orbit`, `rhex`; that `rhex` is the corner set of the rhombic hexecontahedron is by hand).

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

namespace Tied

open Seams

/-- the determinant of three vectors (rows) -/
def det3 (X Y Z : Fin 3 → ℝ) : ℝ :=
  X 0 * (Y 1 * Z 2 - Y 2 * Z 1) - X 1 * (Y 0 * Z 2 - Y 2 * Z 0) + X 2 * (Y 0 * Z 1 - Y 1 * Z 0)

/-- the lattice of a sector: the whole-number combinations of its corners -/
def lat (X Y Z : Fin 3 → ℝ) : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ {X, Y, Z}

/-- lattice data for a wall: sector indices `a`, `b` whose lattices equal `lat X Y Z` and `lat X Y Z'`, with `Z`, `Z'` on opposite sides of the plane of `X`, `Y` (adjacency of the actual sectors is not checked; two sectors across a geometric wall give such data) -/
structure Wall (ι : Type) (sec : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  a : ι
  b : ι
  X : Fin 3 → ℝ
  Y : Fin 3 → ℝ
  Z : Fin 3 → ℝ
  Z' : Fin 3 → ℝ
  ha : lat (sec a).1 (sec a).2.1 (sec a).2.2 = lat X Y Z
  hb : lat (sec b).1 (sec b).2.1 (sec b).2.2 = lat X Y Z'
  opp : det3 X Y Z * det3 X Y Z' < 0

end Tied

namespace Shadow

open Lift Props

/-- the point with frame coordinates `u` in the cone over the face `f` -/
noncomputable def place (f : List (Bool × Fin 6)) (u : Fin 3 → ℚ) : Fin 3 → ℝ :=
  frame (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0))) (fun i => (u i : ℝ))

/-- the lift: `±u i` on the axis of the `i`-th corner of `f` -/
def lift (f : List (Bool × Fin 6)) (u : Fin 3 → ℚ) : Fin 6 → ℚ := fun k =>
  ∑ i : Fin 3, if (f.getD i (true, 0)).2 = k then (if (f.getD i (true, 0)).1 then u i else -u i) else 0

/-- the projection of six-dimensional space -/
noncomputable def proj (m : Fin 6 → ℚ) : Fin 3 → ℝ := (2 / 3 : ℝ) • ∑ k, (m k : ℝ) • v k

/-- the point with real frame coordinates `u` in the cone over the face `f` -/
noncomputable def placeR (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  frame (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0))) u

/-- its lift: `±u i` on the axis of the `i`-th corner of `f` -/
noncomputable def liftR (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) : Fin 6 → ℝ := fun k =>
  ∑ i : Fin 3, if (f.getD i (true, 0)).2 = k then (if (f.getD i (true, 0)).1 then u i else -u i) else 0

/-- the projection of real six-dimensional space -/
noncomputable def projR (m : Fin 6 → ℝ) : Fin 3 → ℝ := (2 / 3 : ℝ) • ∑ k, m k • v k

/-- the signed unit vector of six-dimensional space on the axis of a corner -/
def axis (c : Bool × Fin 6) : Fin 6 → ℤ := fun k => if c.2 = k then (if c.1 then 1 else -1) else 0

/-- the integer point selected by the face `f` and the grid point `n` -/
def sel (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) : Fin 6 → ℤ := ∑ i : Fin 3, n i • axis (f.getD i (true, 0))

/-- the selected integer points: whole-number combinations, with coefficients `≥ 0`, of the three signed axes of a face -/
def Sel : Set (Fin 6 → ℤ) := {m | ∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ m = sel f n}

/-- half of the unit cube of the six-dimensional cubic lattice at `sel f n` spanned by the three signed axes of `f`,
cut as the piece `b` -/
def latCell (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) : Set (Fin 6 → ℝ) :=
  {y | ∃ t ∈ Families.piece b 0, y = (fun k => (sel f n k : ℝ)) + ∑ i : Fin 3, t i • (fun k => (axis (f.getD i (true, 0)) k : ℝ))}

/-- the orbit of `x` under cyclic shifts of the coordinates and changes of sign -/
def orbit (x : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {y | ∃ (k : Fin 3) (e : Fin 3 → Bool), y = fun i => (if e i then -1 else 1) * x (i + k)}

/-- 62 points, taken by hand as the corners of the rhombic hexecontahedron (no polyhedron of that name is defined): the
icosahedron `±v k`, the dodecahedron scaled by `φ²` (cube and
golden-rectangle corners) and the icosidodecahedron scaled by `2` (axis and golden corners) -/
noncomputable def rhex : Set (Fin 3 → ℝ) := orbit ![0, 1, φ] ∪ (orbit ![φ ^ 2, φ ^ 2, φ ^ 2] ∪ orbit ![0, φ ^ 3, φ]) ∪
  (orbit ![0, 0, 2 * φ] ∪ orbit ![φ, 1, φ ^ 2])

end Shadow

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

/-- The corners of `jit t` as signed axes `±v k` of the six-dimensional lift (`t = φ`). -/
def jv : Fin 12 → Bool × Fin 6 :=
  ![(true, 0), (false, 1), (true, 1), (false, 0), (true, 4), (true, 5), (false, 5), (false, 4), (true, 2), (false, 3),
    (true, 3), (false, 2)]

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

/-- the cross product -/
def cross (X Y : Fin 3 → ℝ) : Fin 3 → ℝ := ![X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0]

/-- the mirror image of `x` in the plane through the centre and the wall `X, Y` -/
noncomputable def mirror (X Y x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x - (2 * (x ⬝ᵥ cross X Y) / (cross X Y ⬝ᵥ cross X Y)) • cross X Y

/-- the face-centred cubic lattice: whole points with even coordinate sum -/
def fcc : Set (Fin 3 → ℝ) := {x | ∃ n : Fin 3 → ℤ, x = (fun i => (n i : ℝ)) ∧ Even (n 0 + n 1 + n 2)}

/-- the body-centred cubic lattice: whole points with all coordinates even or all odd -/
def bcc : Set (Fin 3 → ℝ) := {x | ∃ n : Fin 3 → ℤ, x = (fun i => (n i : ℝ)) ∧ ((∀ i, Even (n i)) ∨ ∀ i, Odd (n i))}

/-- The triangular bipyramid of height `h`: equator `0, 1, 2`, apexes `3, 4`. -/
noncomputable def tbp (h : ℝ) : Fin 5 → Fin 3 → ℝ := ![![1, 0, 0], ![-1 / 2, √3 / 2, 0], ![-1 / 2, -(√3 / 2), 0],
  ![0, 0, h], ![0, 0, -h]]

def tbpTris : List (Fin 5 × Fin 5 × Fin 5) := [(3, 0, 1), (3, 1, 2), (3, 2, 0), (4, 0, 2), (4, 1, 0), (4, 2, 1)]

/-- The regular pentagonal bipyramid: equator `0 … 4`, apexes `5, 6`. -/
noncomputable def pbp : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![(√5 - 1) / 4, √(10 + 2 * √5) / 4, 0],
  ![-(√5 + 1) / 4, √(10 - 2 * √5) / 4, 0], ![-(√5 + 1) / 4, -(√(10 - 2 * √5) / 4), 0],
  ![(√5 - 1) / 4, -(√(10 + 2 * √5) / 4), 0], ![0, 0, (√5 - 1) / 2], ![0, 0, -((√5 - 1) / 2)]]

def pbpTris : List (Fin 7 × Fin 7 × Fin 7) :=
  [(1, 0, 6), (1, 2, 5), (1, 5, 0), (1, 6, 2), (3, 2, 6), (3, 4, 5), (3, 5, 2), (3, 6, 4), (5, 4, 0), (6, 0, 4)]

noncomputable def snubS (t : ℝ) : ℝ := √(t ^ 2 - 1 / 2)

noncomputable def snubR (t : ℝ) : ℝ := snubS t * (8 * t ^ 3 + 4 * t ^ 2 - 3 * t)

/-- The snub disphenoid (for `t` any root of `8 t³ − 4 t² − 3 t + 1` between `1/2` and `1`, edges `2 t`; one exists,
`snub_root`; uniqueness is not stated). -/
noncomputable def snub (t : ℝ) : Fin 8 → Fin 3 → ℝ := ![![t, snubR t, 0], ![-t, snubR t, 0], ![0, -snubR t, t],
  ![0, -snubR t, -t], ![1, -snubS t, 0], ![-1, -snubS t, 0], ![0, snubS t, 1], ![0, snubS t, -1]]

def snubTris : List (Fin 8 × Fin 8 × Fin 8) := [(1, 0, 7), (1, 5, 6), (1, 6, 0), (1, 7, 5), (2, 3, 4), (2, 4, 6),
  (2, 5, 3), (2, 6, 5), (3, 5, 7), (3, 7, 4), (6, 4, 0), (7, 0, 4)]

/-- The triaugmented triangular prism: prism `0 … 5`, caps `6, 7, 8`. -/
noncomputable def ttp : Fin 9 → Fin 3 → ℝ := ![![2, 0, √3], ![2, 0, -√3], ![-1, √3, √3], ![-1, √3, -√3],
  ![-1, -√3, √3], ![-1, -√3, -√3], ![(1 + √6) / 2, (√3 + 3 * √2) / 2, 0], ![-1 - √6, 0, 0],
  ![(1 + √6) / 2, -((√3 + 3 * √2) / 2), 0]]

def ttpTris : List (Fin 9 × Fin 9 × Fin 9) := [(1, 0, 8), (2, 0, 6), (2, 4, 0), (2, 7, 4), (3, 1, 5), (3, 2, 6),
  (3, 5, 7), (3, 6, 1), (3, 7, 2), (4, 8, 0), (5, 1, 8), (5, 4, 7), (5, 8, 4), (6, 0, 1)]

noncomputable def gsbQ : ℝ := √(√2 / 2)

/-- The gyroelongated square bipyramid: antiprism `0 … 7`, apexes `8, 9`. -/
noncomputable def gsb : Fin 10 → Fin 3 → ℝ := ![![√2, 0, gsbQ], ![0, √2, gsbQ], ![-√2, 0, gsbQ], ![0, -√2, gsbQ],
  ![1, 1, -gsbQ], ![-1, 1, -gsbQ], ![-1, -1, -gsbQ], ![1, -1, -gsbQ], ![0, 0, gsbQ + √2], ![0, 0, -gsbQ - √2]]

def gsbTris : List (Fin 10 × Fin 10 × Fin 10) := [(1, 2, 8), (1, 8, 0), (4, 0, 7), (4, 1, 0), (4, 7, 9), (5, 1, 4),
  (5, 2, 1), (5, 4, 9), (5, 6, 2), (5, 9, 6), (6, 3, 2), (7, 0, 3), (7, 3, 6), (7, 6, 9), (8, 2, 3), (8, 3, 0)]

/-- every triangle of `T` has all three squared edges `e` -/
def Equi {n : ℕ} (p : Fin n → Fin 3 → ℝ) (T : List (Fin n × Fin n × Fin n)) (e : ℝ) : Prop :=
  ∀ x ∈ T, Lift.d2 (p x.1) (p x.2.1) = e ∧ Lift.d2 (p x.2.1) (p x.2.2) = e ∧ Lift.d2 (p x.2.2) (p x.1) = e

end Walls

end DictoHeptahedra

-- END DEFINITIONS

open Real DictoHeptahedra.Seams DictoHeptahedra.Families DictoHeptahedra.Lift DictoHeptahedra.Props DictoHeptahedra.Walls DictoHeptahedra.Tied DictoHeptahedra.Shadow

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

theorem cut_grid_fills (x : Fin 3 → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ n : Fin 3 → ℤ, (∀ k, 0 ≤ n k) ∧ (x ∈ Families.piece true n ∨ x ∈ Families.piece false n) :=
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

theorem tetra_every_wall : ∀ w ∈ walls tetraTris, Tie tetra w :=
  sorry

theorem octa_every_wall : ∀ w ∈ walls octaTris, Tie octa w :=
  sorry

theorem cube_every_wall : ∀ w ∈ walls cubeTris,
    (w.1 < 8 ∧ w.2.1 < 8 → Break (cubeS 1) w) ∧ (¬ (w.1 < 8 ∧ w.2.1 < 8) → Tie (cubeS 1) w) :=
  sorry

theorem rd_every_wall : ∀ w ∈ walls cubeTris, Tie (cubeS 2) w :=
  sorry

theorem cuboct_every_wall : ∀ w ∈ walls jitTris, Tie (jit 1) w :=
  sorry

theorem icosahedron_every_wall : ∀ w ∈ walls jitTris, Break (jit ((1 + √5) / 2)) w :=
  sorry

theorem dodecahedron_every_wall : ∀ w ∈ walls dodecaTris, Break dodeca w :=
  sorry

theorem cube_rd_every_wall {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : ∀ w ∈ walls cubeTris, Break (cubeS s) w :=
  sorry

theorem jitterbug_every_wall {t : ℝ} (ht : 1 < t) : ∀ w ∈ walls jitTris, Break (jit t) w :=
  sorry

theorem walls_closed : closed tetraTris = true ∧ closed octaTris = true ∧ closed cubeTris = true ∧
    closed jitTris = true ∧ closed dodecaTris = true :=
  sorry

theorem walls_count : (walls tetraTris).length = 6 ∧ (walls octaTris).length = 12 ∧ (walls cubeTris).length = 36 ∧
    (walls jitTris).length = 30 ∧ (walls dodecaTris).length = 90 :=
  sorry

theorem wall_iff {X Y Z Z' : Fin 3 → ℝ} (hopp : det3 X Y Z * det3 X Y Z' < 0) :
    SameLattice X Y Z Z' ↔ lat X Y Z' = lat X Y Z :=
  sorry

theorem tied_iff {ι : Type} {sec : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)} (walls : List (Wall ι sec))
    (hconn : ∀ p q : ι, Relation.ReflTransGen (fun p q => ∃ w ∈ walls, (w.a = p ∧ w.b = q) ∨ (w.a = q ∧ w.b = p)) p q) :
    (∀ w ∈ walls, SameLattice w.X w.Y w.Z w.Z') ↔
      ∀ p q, lat (sec p).1 (sec p).2.1 (sec p).2.2 = lat (sec q).1 (sec q).2.1 (sec q).2.2 :=
  sorry

theorem convex_iff {S : Finset (Bool × (Fin 3 → ℤ))} (hS : S.Nonempty) :
    Convex ℝ (K S) ↔ S.card = 1 ∨
      ∃ lo hi : Fin 3 → ℤ, (∀ i, lo i ≤ hi i) ∧ ∀ p : Bool × (Fin 3 → ℤ), p ∈ S ↔ ∀ i, lo i ≤ p.2 i ∧ p.2 i ≤ hi i :=
  sorry

theorem place_eq_proj (f : List (Bool × Fin 6)) (u : Fin 3 → ℚ) : place f u = proj (lift f u) :=
  sorry

theorem proj_inj {m m' : Fin 6 → ℚ} (h : proj m = proj m') : m = m' :=
  sorry

theorem incidence (f g : List (Bool × Fin 6)) (u w : Fin 3 → ℚ) :
    place f u = place g w ↔ lift f u = lift g w :=
  sorry

theorem tetra_one_lattice : ∀ t ∈ tetraTris, ∀ t' ∈ tetraTris,
    lat (tetra t.1) (tetra t.2.1) (tetra t.2.2) = lat (tetra t'.1) (tetra t'.2.1) (tetra t'.2.2) :=
  sorry

theorem octa_one_lattice : ∀ t ∈ octaTris, ∀ t' ∈ octaTris,
    lat (octa t.1) (octa t.2.1) (octa t.2.2) = lat (octa t'.1) (octa t'.2.1) (octa t'.2.2) :=
  sorry

theorem cuboct_one_lattice : ∀ t ∈ jitTris, ∀ t' ∈ jitTris,
    lat (jit 1 t.1) (jit 1 t.2.1) (jit 1 t.2.2) = lat (jit 1 t'.1) (jit 1 t'.2.1) (jit 1 t'.2.2) :=
  sorry

theorem rd_one_lattice : ∀ t ∈ cubeTris, ∀ t' ∈ cubeTris,
    lat (cubeS 2 t.1) (cubeS 2 t.2.1) (cubeS 2 t.2.2) = lat (cubeS 2 t'.1) (cubeS 2 t'.2.1) (cubeS 2 t'.2.2) :=
  sorry

theorem jitterbug_classify {t : ℝ} (ht : 1 ≤ t) : (∀ w ∈ walls jitTris, Tie (jit t) w) ↔ t = 1 :=
  sorry

theorem jitterbug_one_lattice_iff {t : ℝ} (ht : 1 ≤ t) : (∀ a ∈ jitTris, ∀ b ∈ jitTris,
    lat (jit t a.1) (jit t a.2.1) (jit t a.2.2) = lat (jit t b.1) (jit t b.2.1) (jit t b.2.2)) ↔ t = 1 :=
  sorry

theorem cube_rd_classify {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : (∀ w ∈ walls cubeTris, Tie (cubeS s) w) ↔ s = 2 :=
  sorry

theorem cube_rd_one_lattice_iff {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : (∀ a ∈ cubeTris, ∀ b ∈ cubeTris,
    lat (cubeS s a.1) (cubeS s a.2.1) (cubeS s a.2.2) = lat (cubeS s b.1) (cubeS s b.2.1) (cubeS s b.2.2)) ↔ s = 2 :=
  sorry

theorem cube_edge_count : ((walls cubeTris).filter (fun w => decide (w.1 < 8 ∧ w.2.1 < 8))).length = 12 :=
  sorry

theorem cubeS_convex {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : ∀ t ∈ cubeTris, ∀ q : Fin 14,
    det3 (cubeS s t.2.1 - cubeS s t.1) (cubeS s t.2.2 - cubeS s t.1) (cubeS s q - cubeS s t.1) ≤ 0 :=
  sorry

theorem ico_corners_lift : ∀ i, jit Lift.φ i = Props.sc (jv i) :=
  sorry

theorem ico_tris_faces : ∀ t ∈ jitTris, ∃ f ∈ Lift.faces, f.Perm [jv t.1, jv t.2.1, jv t.2.2] :=
  sorry

theorem cone_incidence {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {u w : Fin 3 → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) : placeR f u = placeR g w ↔ liftR f u = liftR g w :=
  sorry

theorem cells_meet {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {A B : Set (Fin 3 → ℝ)}
    (hA : ∀ u ∈ A, ∀ i, 0 ≤ u i) (hB : ∀ w ∈ B, ∀ i, 0 ≤ w i) :
    placeR f '' A ∩ placeR g '' B = placeR f '' {u | u ∈ A ∧ ∃ w ∈ B, liftR f u = liftR g w} :=
  sorry

theorem piece_nonneg (b : Bool) {n : Fin 3 → ℤ} (hn : ∀ k, 0 ≤ n k) : ∀ u ∈ Families.piece b n, ∀ i, 0 ≤ u i :=
  sorry

theorem placeR_proj (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) :
    placeR f u = (2 / 3 : ℝ) • ∑ k, liftR f u k • v k :=
  sorry

theorem sel_iff (m : Fin 6 → ℤ) : m ∈ Sel ↔ ∃ f ∈ faces, ∀ k, m k ≠ 0 →
    ∃ i : Fin 3, (f.getD i (true, 0)).2 = k ∧ 0 < (if (f.getD i (true, 0)).1 then m k else -m k) :=
  sorry

theorem vertex_proj (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) :
    placeR f (fun i => (n i : ℝ)) = projR (fun k => (sel f n k : ℝ)) :=
  sorry

theorem projR_inj {m m' : Fin 6 → ℤ} (h : projR (fun k => (m k : ℝ)) = projR (fun k => (m' k : ℝ))) : m = m' :=
  sorry

theorem vertices_eq :
    {x | ∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ x = placeR f (fun i => (n i : ℝ))} =
      (fun m : Fin 6 → ℤ => projR (fun k => (m k : ℝ))) '' Sel :=
  sorry

theorem cell_proj (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    placeR f '' Families.piece b n = projR '' latCell f b n :=
  sorry

theorem latCell_corners {f : List (Bool × Fin 6)} (hf : f ∈ faces) {n : Fin 3 → ℤ} (hn : ∀ i, 0 ≤ n i)
    (δ : Fin 3 → ℤ) (hδ : ∀ i, δ i = 0 ∨ δ i = 1) :
    sel f (n + δ) ∈ Sel ∧ sel f (n + δ) = sel f n + ∑ i : Fin 3, δ i • axis (f.getD i (true, 0)) :=
  sorry

theorem cells_meet_lattice {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (b c : Bool)
    {n m : Fin 3 → ℤ} (hn : ∀ i, 0 ≤ n i) (hm : ∀ i, 0 ≤ m i) :
    placeR f '' Families.piece b n ∩ placeR g '' Families.piece c m = projR '' (latCell f b n ∩ latCell g c m) :=
  sorry

theorem cones_cover (x : Fin 3 → ℝ) : ∃ f ∈ faces, ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ x = placeR f u :=
  sorry

theorem vertices_finite (R : ℝ) :
    {x : Fin 3 → ℝ | (∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ x = placeR f (fun i => (n i : ℝ))) ∧
      ∀ j, |x j| ≤ R}.Finite :=
  sorry

theorem not_all_selected : (![1, 1, 1, 1, 0, 0] : Fin 6 → ℤ) ∉ Sel :=
  sorry

theorem golden_rhombohedron : ∀ f ∈ faces, ∀ i j : Fin 3, i ≠ j →
    sc (f.getD i (true, 0)) ⬝ᵥ sc (f.getD i (true, 0)) = 2 + φ ∧
      √5 * (sc (f.getD i (true, 0)) ⬝ᵥ sc (f.getD j (true, 0))) = 2 + φ :=
  sorry

theorem cell_rhombohedron (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    placeR f '' Families.piece b n = {x | ∃ t ∈ Families.piece b 0,
      x = placeR f (fun i => (n i : ℝ)) + ∑ i : Fin 3, t i • ((2 / 3 : ℝ) • sc (f.getD i (true, 0)))} :=
  sorry

theorem wall_rhombohedron : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f →
    (a.2 ≠ c.2 ∧ a.2 ≠ d.2 ∧ c.2 ≠ d.2) ∧
    (sc a ⬝ᵥ sc a = 2 + φ ∧ sc c ⬝ᵥ sc c = 2 + φ ∧ sc d ⬝ᵥ sc d = 2 + φ) ∧
    (√5 * (sc a ⬝ᵥ sc c) = 2 + φ ∧ √5 * (sc a ⬝ᵥ sc d) = 2 + φ ∧ √5 * (sc c ⬝ᵥ sc d) = -(2 + φ)) :=
  sorry

theorem wall_count : ∀ f ∈ faces, (faces.filter fun g => (f.filter (· ∈ g)).length = 2).length = 3 :=
  sorry

theorem wall_total : (faces.flatMap fun f => faces.filter fun g => (f.filter (· ∈ g)).length = 2).length = 60 :=
  sorry

theorem first_cubes_meet {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) :
    placeR f '' Families.cube 0 ∩ placeR g '' Families.cube 0 =
      placeR f '' {u | u ∈ Families.cube 0 ∧ ∀ i : Fin 3, f.getD i (true, 0) ∉ g → u i = 0} :=
  sorry

theorem first_cubes_wall {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (i : Fin 3)
    (hi : f.getD i (true, 0) ∉ g) (hj : ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g) :
    placeR f '' Families.cube 0 ∩ placeR g '' Families.cube 0 =
      placeR f '' {u | u ∈ Families.cube 0 ∧ u i = 0} :=
  sorry

theorem central_face_nbr : ∀ f ∈ faces, ∀ i : Fin 3,
    (faces.filter fun g => f.getD i (true, 0) ∉ g ∧ ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g).length = 1 :=
  sorry

theorem first_cube_private {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (hfg : f ≠ g)
    {u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) : placeR f u ∉ placeR g '' Families.cube 0 :=
  sorry

theorem first_cubes_union_in_cone {f : List (Bool × Fin 6)} (hf : f ∈ faces) :
    placeR f '' {u | ∀ i, 0 ≤ u i} ∩ ⋃ g ∈ faces, placeR g '' Families.cube 0 = placeR f '' Families.cube 0 :=
  sorry

open MeasureTheory in
theorem prolate_det : ∀ f ∈ faces,
    |det3 (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0)))| = 3 + √5 :=
  sorry

open MeasureTheory in
theorem oblate_det : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f → |det3 (sc a) (sc c) (sc d)| = 1 + √5 :=
  sorry

open MeasureTheory in
theorem prolate_oblate_ratio : (3 + √5 : ℝ) = φ * (1 + √5) :=
  sorry

open MeasureTheory in
theorem half_cells_ne (k p q : ℕ) (hq : q ≠ 0) :
    (k : ℝ) * ((8 / 27) * (3 + √5) / 2) ≠ p * ((8 / 27) * (3 + √5)) + q * ((8 / 27) * (1 + √5)) :=
  sorry

open MeasureTheory in
theorem volume_piece (b : Bool) (n : Fin 3 → ℤ) : volume (Families.piece b n) = ENNReal.ofReal (1 / 2) :=
  sorry

open MeasureTheory in
theorem volume_prolate {f : List (Bool × Fin 6)} (hf : f ∈ faces) (n : Fin 3 → ℤ) :
    volume (placeR f '' Families.cube n) = ENNReal.ofReal ((8 / 27) * (3 + √5)) :=
  sorry

open MeasureTheory in
theorem volume_oblate : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f →
    volume (frame (sc a) (sc c) (sc d) '' Families.cube 0) = ENNReal.ofReal ((8 / 27) * (1 + √5)) :=
  sorry

open MeasureTheory in
theorem volume_cell {f : List (Bool × Fin 6)} (hf : f ∈ faces) (b : Bool) (n : Fin 3 → ℤ) :
    volume (placeR f '' Families.piece b n) = ENNReal.ofReal ((8 / 27) * (3 + √5) / 2) :=
  sorry

open MeasureTheory in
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
      p * volume (placeR f₀ '' Families.cube 0) + q * volume (frame (sc a) (sc c) (sc d) '' Families.cube 0) :=
  sorry

theorem mirror_k {X Y Z : Fin 3 → ℝ} (hd : det3 X Y Z ≠ 0) :
    (∃ a b : ℝ, mirror X Y Z = a • X + b • Y - Z) ∧ ∀ i j k : ℝ, mirror X Y Z = i • X + j • Y + k • Z → k = -1 :=
  sorry

theorem platonic_mirror :
    (∀ w ∈ walls tetraTris, mirror (tetra w.1) (tetra w.2.1) (tetra w.2.2.1) = tetra w.2.2.2) ∧
    (∀ w ∈ walls octaTris, mirror (octa w.1) (octa w.2.1) (octa w.2.2.1) = octa w.2.2.2) ∧
    (∀ w ∈ walls cubeTris, mirror (cubeS 1 w.1) (cubeS 1 w.2.1) (cubeS 1 w.2.2.1) = cubeS 1 w.2.2.2) ∧
    (∀ w ∈ walls jitTris, mirror (jit ((1 + √5) / 2) w.1) (jit ((1 + √5) / 2) w.2.1) (jit ((1 + √5) / 2) w.2.2.1) =
      jit ((1 + √5) / 2) w.2.2.2) ∧
    (∀ w ∈ walls dodecaTris, mirror (dodeca w.1) (dodeca w.2.1) (dodeca w.2.2.1) = dodeca w.2.2.2) :=
  sorry

theorem cuboct_fcc : ∀ t ∈ jitTris, (lat (jit 1 t.1) (jit 1 t.2.1) (jit 1 t.2.2) : Set (Fin 3 → ℝ)) = fcc :=
  sorry

theorem rd_bcc : ∀ t ∈ cubeTris, (lat (cubeS 2 t.1) (cubeS 2 t.2.1) (cubeS 2 t.2.2) : Set (Fin 3 → ℝ)) = bcc :=
  sorry

theorem deltahedra_closed : closed tbpTris = true ∧ closed pbpTris = true ∧ closed snubTris = true ∧
    closed ttpTris = true ∧ closed gsbTris = true :=
  sorry

theorem deltahedra_walls_count : (walls tbpTris).length = 9 ∧ (walls pbpTris).length = 15 ∧
    (walls snubTris).length = 18 ∧ (walls ttpTris).length = 21 ∧ (walls gsbTris).length = 24 :=
  sorry

theorem tbp_every_wall (h : ℝ) : ∀ w ∈ walls tbpTris, Tie (tbp h) w :=
  sorry

theorem pbp_every_wall : ∀ w ∈ walls pbpTris, (w.2.1 < 5 → Tie pbp w) ∧ (5 ≤ w.2.1 → Break pbp w) :=
  sorry

theorem pbp_equator_count : ((walls pbpTris).filter (fun w => decide (w.2.1 < 5))).length = 5 :=
  sorry

theorem snub_root : ∃ t : ℝ, 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0 ∧ 1 / 2 < t ∧ t < 1 :=
  sorry

theorem snub_every_wall {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    ∀ w ∈ walls snubTris, Break (snub t) w :=
  sorry

theorem ttp_every_wall : ∀ w ∈ walls ttpTris, Break ttp w :=
  sorry

theorem gsb_every_wall : ∀ w ∈ walls gsbTris, Break gsb w :=
  sorry

theorem deltahedra_equilateral {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Equi (tbp √2) tbpTris 3 ∧ Equi pbp pbpTris ((5 - √5) / 2) ∧ Equi (snub t) snubTris (4 * t ^ 2) ∧
      Equi ttp ttpTris 12 ∧ Equi gsb gsbTris 4 :=
  sorry

theorem first_cube_star (f : List (Bool × Fin 6)) :
    placeR f '' Families.cube 0 =
      {x | ∃ i : Fin 3, ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Families.cube 0, u i = 1 ∧ x = τ • placeR f u} :=
  sorry

theorem hexecontahedron_corners :
    {x | ∃ f ∈ faces, ∃ δ : Fin 3 → Bool, δ ≠ (fun _ => false) ∧ x = placeR f (fun i => if δ i then 1 else 0)} =
      {x | ∃ y ∈ rhex, x = (2 / 3 : ℝ) • y} :=
  sorry

theorem rhex_card : rhex.ncard = 62 :=
  sorry

end DictoHeptahedra.Networks
