# The DICTO Heptahedra Networks in Lean

A Lean 4 / Mathlib formalisation of Theorems 1, 2, 2b, 3 and 5, Table 2 (the seams of the non-Platonic deltahedra), Theorem 4 (the equivalence and the reshaped bipyramid), Propositions 1, 2 and 4, and the count in Proposition 3, of DICTO's paper *The DICTO Heptahedra Networks: One Twin Lattice, the Shadow of a Lattice in Six Dimensions*
(Cuboctahedral and Icosahedral: Seams, Shells and Families), Version 3, 15 December 2026, DICTO DOI 10.5281/zenodo.25209516 (all versions 10.5281/zenodo.25179192).

**Known, new, and what is answered.** The DICTO Heptahedra fill space, and around any convex parent they build concentric shells
(DICTO, #126, doi:10.5281/zenodo.24698637); inside the cone over each face the cells follow one lattice, the cut cube grid. New
here, machine-checked: every wall of the five Platonic parents and of the cuboctahedron and rhombic dodecahedron decided by
the whole-number test (the lattice continues, or the wall is a seam both ways), with each parent's triangle list closed (every directed edge is met exactly once the other way, a combinatorial check)
and one wall per edge; Fuller's jitterbug path from the cuboctahedron, where every wall continues and all sectors share one
lattice, to the icosahedron, with every wall a seam for every t > 1 (the sectors on the two sides of every wall span different lattices), and the second pair, cube to
rhombic dodecahedron, for every s with 1 ≤ s ≤ 2; the convex unions of finite, nonempty sets of pieces inside a sector classified (exactly the single pieces and the
boxes of whole cells); for wall data with far corners on opposite sides that join every two sectors, every wall continues exactly when all sectors span one lattice (`tied_iff`; that a parent's walls give such data is by hand), and a reshaped pentagonal bipyramid whose
fifteen walls all continue; and the icosahedral network as the shadow of an explicit part of the cubic lattice in six dimensions (the selected integer
points, `sel_iff`; grid vertices and pieces as their projections, `vertices_eq`, `cell_proj`; the cones cover space and the
vertices are discrete, `cones_cover`, `vertices_finite`; every point the projection of its lift; in the cones over any two faces, points coincide exactly when their lifts do, so pieces meet exactly in the projection of the meeting of their lifts); along both movements, the lattice continues across every wall exactly at one stage, the same stage at which all sectors share one lattice. Also: across every wall of the five Platonic parents the far corner of the neighbouring sector is the mirror image of this sector's far corner, the paper's reason for k = −1 (`platonic_mirror`, `mirror_k`); the single lattices are face-centred cubic at t = 1 and body-centred cubic at s = 2 (`cuboct_fcc`, `rd_bcc`); the seam table of the non-Platonic deltahedra, wall by wall; and the corners of the twenty first cubes other than the centre are exactly the 62 points of `rhex` scaled by 2/3 (`hexecontahedron_corners`, `rhex_card`; the identification of `rhex` with the corners of the rhombic hexecontahedron is by hand). The cut-and-project picture of icosahedral quasicrystals
is known (Kramer and Neri 1984, Duneau and Katz 1985, Elser 1985); the statements here are for the networks of the paper.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`, section
`automation`.

## The result

`Challenge.lean` states 147 theorems in the namespace `DictoHeptahedra.Networks`; `Solution.lean` proves them, each by the
library theorem of the same name. The definitions they use are in `DictoHeptahedra/Statement.lean`, a verbatim copy of the
definitions block of `Challenge.lean`:

- `SameLattice X Y Z Z'`: `Z' = i X + j Y − Z` for whole `i, j` (across the wall `X, Y`, the neighbouring sector `X, Y, Z'` has
  the same lattice as `X, Y, Z`); `Seam X Y Z Z'`: `Z'` is no whole combination of `X, Y, Z`.
- `cube n` (the unit cube at the whole-number point `n`), `piece true n` and `piece false n` (its two parts on either side of the
  plane `x + y + z = n0 + n1 + n2 + 3/2`: the heptahedron and its window), `K S` (the union of a finite set of pieces), `U T` (the
  union of the cubes of a set of whole-number points).
- `E`, `N`, `S` (the reshaped pentagonal bipyramid), `φ`, `v` (the icosahedron's corners `±v k`), `faces`, `d2` (squared distance).
- `det3`, `lat` (the lattice spanned by a sector's corners), `Wall` (lattice data for a wall: two sector indices `a`, `b` whose lattices equal `lat X Y Z` and `lat X Y Z'`, with `Z`, `Z'` on opposite sides of the plane of `X`, `Y`; the structure does not check that the two sectors are geometric neighbours or that their own corner triples are `X, Y, Z` and `X, Y, Z'`. Two sectors adjacent across a geometric wall, with `X`, `Y` their shared corners and `Z`, `Z'` their far corners, give such data: that is the application in Theorem 4).
- `place`, `lift`, `proj` (a point of the network by its rational frame coordinates, its lift to six dimensions, the projection back); `placeR`, `liftR` (the same for real frame coordinates); `projR`, `axis`, `sel`, `Sel`, `latCell` (the real projection, the signed unit vectors, the selected integer points and the lattice half-cubes).
- `walls`, `closed` (the walls of a surface of oriented triangles, one per edge; `closed`: every directed edge is met exactly once the other way), `Tie`, `Break` (the
  lattice continues across a wall; the wall is a seam both ways), and the parents `tetra`, `octa`, `cubeS s`, `jit t`, `dodeca`
  with their triangles.
- `cross`, `mirror` (the reflection in the plane through the centre and a wall), `fcc`, `bcc` (the face-centred and
  body-centred cubic lattices as sets of whole points), the deltahedra `tbp h`, `pbp`, `snub t` (with `snubS`, `snubR`),
  `ttp`, `gsb` (with `gsbQ`) and their triangles, `Equi` (every triangle equilateral), `orbit`, `rhex` (the 62 corners of the
  rhombic hexecontahedron).

`CLAIMS.md` maps every claim of the paper to the theorems that prove it, with what is not formalised.

## Correspondence with the paper

| Lean theorem (`DictoHeptahedra.Networks.`) | Paper | Statement |
|---|---|---|
| `tetra_every_wall`, `octa_every_wall` | Theorem 1 | Every wall of the tetrahedron (6) and octahedron (12): the lattice continues. |
| `cube_every_wall` | Theorem 1 | Every wall of the cube (36): the 12 edges are seams both ways, the 24 walls inside the faces continue. |
| `icosahedron_every_wall`, `dodecahedron_every_wall` | Theorem 1 | Every wall of the icosahedron (30) and dodecahedron (90) is a seam both ways. |
| `tetra_one_lattice`, `octa_one_lattice` | Theorem 1 | All sectors of the tetrahedron, of the octahedron, span one lattice. |
| `walls_closed`, `walls_count` | Theorem 1 | Each parent's triangle list is closed (every directed edge is met exactly once the other way, a combinatorial check); 6, 12, 36, 30 and 90 walls. |
| `cuboct_every_wall`, `cuboct_one_lattice` | Theorem 2 | At t = 1 every one of the 30 walls continues; all twenty sectors span one lattice. |
| `jitterbug_every_wall` | Theorem 2 | For every t > 1 every one of the 30 walls is a seam both ways. |
| `jitterbug_classify`, `jitterbug_one_lattice_iff` | Theorem 2 | For t ≥ 1: every wall continues exactly at t = 1, and all sectors span one lattice exactly at t = 1. |
| `cube_rd_classify`, `cube_rd_one_lattice_iff` | Theorem 2b | For 1 ≤ s ≤ 2: every wall continues exactly at s = 2, and all sectors span one lattice exactly at s = 2. |
| `cubeS_convex` | Theorem 2b | For 1 ≤ s ≤ 2 every corner lies on the inner side of every face plane. |
| `cube_edge_count` | Theorem 1 | 12 of the cube's 36 walls are along its edges. |
| `sel_iff`, `projR_inj`, `vertices_eq`, `vertex_proj` | Theorem 5 | The selected integer points of six-dimensional space (nonzero coordinates on the axes of one face, with its corners' signs); the projection is one to one on the integer lattice; the grid vertices of the network (the corners of the cubes of the cut grid) are exactly the projections of the selected points. |
| `cones_cover`, `vertices_finite`, `not_all_selected` | Theorem 5 | The cones over the twenty faces cover space; every bounded box holds finitely many grid vertices; not every integer point is selected. |
| `golden_rhombohedron`, `cell_rhombohedron` | Theorem 5 | Projected, the unit cube of every cone is the prolate golden rhombohedron (Kowalewski 1938): equal edges at cos = 1/√5; each piece is half of one, cut through its centre, each cell (its two pieces together, immediate from the definition of `piece`) a whole one. |
| `wall_rhombohedron`, `wall_count`, `wall_total` | Theorem 5 | Across each of the thirty walls the projected cube is the oblate golden rhombohedron: with the prolate one, the two rhombohedra of Ammann's three-dimensional Penrose tiling. |
| `first_cubes_meet`, `first_cubes_wall`, `central_face_nbr`, `first_cube_private`, `first_cubes_union_in_cone` | Theorem 5 | The twenty first cubes meet pairwise exactly in what their shared corners span, each central rhombus shared with one neighbour. |
| `first_cube_star`, `hexecontahedron_corners`, `rhex_card` | Theorem 5 | Each first cube is the cone from the centre over its three outer rhombi; their corners other than the centre are exactly the 62 corners of the rhombic hexecontahedron (scaled by 2/3; that these 62 points are the corners of the rhombic hexecontahedron is by hand, no polyhedron of that name is defined): the arrangement of the rhombic hexecontahedron. |
| `mirror_k`, `platonic_mirror` | Theorem 1 | For every wall of the five Platonic parents, the far corner across the wall is the mirror image of the far corner on this side in the plane through the centre and the wall; a mirror image is a X + b Y − Z, so k = −1. (That the reflection carries the whole parent to itself is not stated.) |
| `cuboct_fcc`, `rd_bcc` | Theorems 2, 2b | The single lattices: face-centred cubic at t = 1, body-centred cubic at s = 2. |
| `deltahedra_closed`, `deltahedra_walls_count`, `deltahedra_equilateral` | Table 2 | The five non-Platonic deltahedra, each given by corner coordinates and a triangle list: the list is closed (edge pairing), has 9, 15, 18, 21 and 24 walls, and every triangle is equilateral (the triangular bipyramid at height √2). Convexity and the identification with the solids of those names are by hand. |
| `tbp_every_wall` | Table 2 | Triangular bipyramid, any height: the lattice continues across all 9 walls. |
| `pbp_every_wall`, `pbp_equator_count` | Table 2 | Pentagonal bipyramid: the 5 equator walls continue; the other 10 are seams both ways (coefficient (√5 − 1)/2 = 1/φ). |
| `snub_root`, `snub_every_wall` | Table 2 | Snub disphenoid (t any root of 8t³ − 4t² − 3t + 1 in (1/2, 1); one exists, `snub_root`; uniqueness is not stated): every one of the 18 walls is a seam both ways. |
| `ttp_every_wall`, `gsb_every_wall` | Table 2 | Triaugmented triangular prism (21 walls) and gyroelongated square bipyramid (24 walls): every wall a seam both ways. |
| `prolate_det`, `oblate_det`, `prolate_oblate_ratio`, `half_cells_ne`, `volume_piece`, `volume_prolate`, `volume_oblate`, `volume_cell`, `cells_volume_ne` | Theorem 5 | Volumes (8/27)(3+√5) and (8/27)(1+√5), ratio φ; each piece half a prolate; no finite union of pieces meeting pairwise in measure zero has the volume of p prolate and q ≥ 1 oblate rhombohedra. |
| `cell_proj`, `latCell_corners`, `cells_meet_lattice` | Theorem 5 | Each piece is the projection of half of a unit cube of the lattice at a selected point, spanned by the signed axes of its face, the eight corners of that cube being selected points; two pieces meet exactly in the projection of the meeting of their lattice half-cubes. |
| `placeR_proj`, `cone_incidence`, `cells_meet`, `piece_nonneg` | Theorem 5 | Every real point is the projection of its lift; real points of the cones over any two faces coincide exactly when their lifts do; two pieces meet exactly in the projection of the meeting of their lifts. |
| `ico_corners_lift`, `ico_tris_faces` | Theorem 5 | The icosahedron of the wall theorems is the lift's: each corner is ±v k, each triangle a listed face. |
| `rd_every_wall`, `rd_one_lattice` | Theorem 2b | At s = 2 every one of the 36 walls continues; all twenty-four sectors span one lattice. |
| `cube_rd_every_wall` | Theorem 2b | For every 1 < s < 2 every one of the 36 walls is a seam both ways. |
| `convex_iff` | Theorem 3 | The convex unions of finite, nonempty sets of pieces are exactly the single pieces and the boxes of whole cells (both directions). |
| `wall_iff`, `tied_iff` | Theorem 4 | Across a wall with its far corners on opposite sides, the lattice continues exactly when the two sectors span one lattice. For a list of `Wall` data whose walls join every two sector indices (`hconn`: the graph on the indices with an edge for each wall is connected), every wall continues exactly when all sectors span one lattice; applied by hand to the walls of a parent (not a compared theorem), a parent ties exactly when all its sectors do. |
| `place_eq_proj`, `proj_inj`, `incidence` | Theorem 5 | Every point with rational frame coordinates (every corner of every cell among them) is the projection of its lift; the projection is one to one on rational points of six-dimensional space; such points coincide exactly when their lifts do. |
| `tetrahedron_same` | Theorem 1 | Tetrahedron, edge wall: the lattice continues ((i, j) = (−1, −1)). |
| `octahedron_same` | Theorem 1 | Octahedron, edge wall: the lattice continues ((i, j) = (0, 0)). |
| `cube_inface_same` | Theorem 1 | Cube, wall inside a face: the lattice continues ((i, j) = (2, 0)). |
| `cuboct_square_same` | Theorem 2 | Cuboctahedron (the jitterbug at t = 1), wall inside a square: the lattice continues. |
| `cuboct_edge_same` | Theorem 2 | Cuboctahedron, edge wall: the lattice continues. |
| `cube_edge_seam` | Theorem 1 | Cube, edge wall: a seam. |
| `jitterbug_square_seam` | Theorem 2 | Every t > 1 on the jitterbug path: the wall inside a square of the cuboctahedron is a seam. |
| `jitterbug_edge_seam` | Theorem 2 | Every t > 1 on the jitterbug path: the edge wall is a seam. |
| `icosahedron_seam` | Theorems 1, 2 | Icosahedron (the jitterbug at t = φ): a seam. |
| `rd_inface_same` | Theorem 2b | Rhombic dodecahedron (the cube's face centres moved to (2, 0, 0)), wall inside a former face: the lattice continues. |
| `rd_edge_same` | Theorem 2b | Rhombic dodecahedron, wall across a former cube edge: the lattice continues. |
| `cube_rd_inface_seam` | Theorem 2b | Every s with 1 < s < 2 (face centres at (s, 0, 0)): the wall inside a former face is a seam. |
| `cube_rd_edge_seam` | Theorem 2b | Every s with 1 < s < 2: the wall across a former cube edge is a seam. |
| `dodecahedron_inface_seam` | Theorem 1 | Dodecahedron, wall inside a face: a seam. |
| `dodecahedron_edge_seam` | Theorem 1 | Dodecahedron, edge wall: a seam. |
| `H_imp_W` | Theorem 3 | A convex union of at least two pieces that holds the heptahedron of a cube holds its window. |
| `W_imp_H` | Theorem 3 | And conversely (by the point reflection of the grid). |
| `pair` | Theorem 3 | Heptahedron iff window, cube by cube. |
| `union_eq` | Theorem 3 | The union is the union of whole cubes. |
| `box` | Theorem 3 | A convex union of unit cubes is a box: every cube between two of its cubes belongs to it. |
| `pieces_box` | Theorem 3 | Theorem 3 in full: the cubes of a convex union of at least two pieces form a box. |
| `equator_same` | Theorem 4 | The reshaped pentagonal bipyramid: its five equator walls continue the lattice. |
| `meridian_same_N` | Theorem 4 | Its five northern meridian walls continue the lattice. |
| `meridian_same_S` | Theorem 4 | Its five southern meridian walls continue the lattice. |
| `faces_unimodular` | Theorem 4 | Each of its ten faces, with the centre, is a lattice basis (determinant ±1). |
| `ico_indep` | Theorem 5 | The six corner vectors v 0 … v 5 of the icosahedron are independent over the whole numbers. |
| `faces_card` | Theorem 5 | The twenty faces, as signed index triples. |
| `faces_distinct` | Theorem 5 | Each face is ±v a, ±v b, ±v c with distinct a, b, c. |
| `ico_edge_…` (30 theorems) | Theorem 5 | The thirty edges of the twenty faces have squared length 4. |
| `no_flat_seam` | Proposition 4 | Every plane σ = c, c > 0, of a sector passes through the inside of a piece. |
| `rd_family_convex` | Theorem 2b | For 1 ≤ s ≤ 2, all fourteen corners lie on the inner side of one face plane (all 24 face planes: `cubeS_convex`). |
| `cut_grid_fills` | Proposition 1 | Every point of a cone lies in the heptahedron or the window of a cube of the grid. |
| `same_fan` | Proposition 2 | A linear map sending a cone's corners to another's carries the grid placed by one frame onto the other's. |
| `wall_agree` | Proposition 2 | Two cones sharing a wall place the same points on it. |
| `shell_count` | Proposition 3 | Shell s has T(s + 1) = (s + 1)(s + 2)/2 cubes of corner sum s per cone (one hexagonal cut in each, by hand). |
| `piece_is_halfcube` | Proposition 1 | The #126 piece, in the cone's frame doubled, is the half-cube [0,2]³ ∩ {x + y + z ≤ 3}. |
| `bip_hull` | Theorem 4 | The hull of the seven corners of the reshaped pentagonal bipyramid is cut out by its ten listed face planes. |
| `ico_hull` | Theorem 5 | The icosahedron (hull of its twelve corners) is cut out by the planes of the twenty listed faces. |
| `ico_faces_on` | Theorem 5 | Each listed face's three corners lie on its plane. |

## Scope

Reading the six-dimensional statements. `place`, `placeR`, `lift`, `liftR`, `sel` and `latCell` take any list `f` of signed axes and any coordinates, and `f.getD i (true, 0)` reads a missing entry as `+v 0`. So `place_eq_proj`, `placeR_proj`, `vertex_proj` and `cell_proj` are algebraic identities that hold for every list and every coordinates, including lists that are not a face (the empty list collapses the frame to a line) and points outside the network (for a listed face, `sel f n` with a negative entry of `n` need not lie in `Sel`). Their geometric reading, a grid vertex or a piece of the network as the projection of a selected lattice point or lattice half-cube, holds when `f ∈ faces` and, for a network cube based at a selected point, `n ≥ 0`; these are the hypotheses of `vertices_eq`, `latCell_corners`, `piece_nonneg` and `cells_meet_lattice`, which state it.

Not formalised (on the DICTO Lean roadmap): the Euler characteristic of the shells (Proposition 3). Not formalised: the classification of smooth Fano
3-polytopes used in Theorem 4 (Batyrev 1999; Watanabe and Watanabe 1982), which is cited.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
lake build
python3 scripts/compare_statements.py
bash scripts/verify-comparator.sh
```

Axioms: `propext`, `Classical.choice`, `Quot.sound` only. The three kernels (Lean, NanoDa, con-ron) are run by the
official Palomar workflow. Negative controls, each refused: a seam claimed at the cuboctahedron and at the rhombic
dodecahedron, the cube's edges claimed to continue, the rhombic dodecahedron's walls claimed to be seams, a wall with both
far corners on one side, an L of three cubes claimed convex, the convexity proof at s = 3, a projection that is not one to
one, the cone incidence proof without the cones, the proof of which points are selected without the corners' signs, the proof that the cones cover space without the strict inequality at the faces, the rhombohedron's edges claimed at 60°, the wall rhombohedron claimed prolate, and the volume inequality without at least one oblate piece; every wall of the jitterbug at t = 2 claimed a mirror plane, the
rhombic dodecahedron's sectors claimed face-centred cubic, the lattice claimed to continue across a wall of the
triaugmented triangular prism, the snub disphenoid claimed to have 16 walls, and the rhombic hexecontahedron claimed to
have 60 corners. The controls were run outside the repository on copies of the entry files; they are not part of the
comparison.

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the paper
has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
