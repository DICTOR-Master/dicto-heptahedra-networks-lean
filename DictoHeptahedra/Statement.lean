module

public import Mathlib

@[expose] public section

/-!
# DICTO Heptahedra networks: the definitions of the statements (copied from Challenge.lean)

All the definitions of `Challenge.lean`, word for word, in one module (Lean names auxiliary proof terms after the first
definition of a module that needs one, so the comparator accepts the library only when the block is one verbatim copy).
The library files import this module.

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
