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

end DictoHeptahedra

-- END DEFINITIONS
