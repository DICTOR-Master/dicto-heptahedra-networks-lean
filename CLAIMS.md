# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
The parents are closed surfaces of oriented triangles (`walls_closed`); `walls` lists one wall per edge, so a statement
quantified over `walls` covers every wall.

- Theorem 1, tetrahedron and octahedron: the lattice continues across every wall :: classification :: tetra_every_wall, octa_every_wall, walls_closed, walls_count :: quantified over all 6 and all 12 walls listed from the faces; the kernel checks each wall with a checker proved sound
- Theorem 1, cube coned from its face centres: the 24 walls inside the faces continue, the 12 edges are seams :: classification :: cube_every_wall, walls_closed, walls_count :: every one of the 36 walls is decided, in-face walls tie and edge walls break both ways
- Theorem 1, icosahedron and dodecahedron: every wall is a seam :: classification :: icosahedron_every_wall, dodecahedron_every_wall, walls_closed, walls_count :: all 30 and all 90 walls, exact over a + b√5 with the irrationality of √5; seams both ways (neither lattice holds the other's far corner)
- Theorem 2, Fuller's movement: at t = 1 every wall continues; for every t > 1 every wall is a seam :: classification :: cuboct_every_wall, jitterbug_every_wall :: all 30 walls at t = 1; for every real t > 1 all 30 walls, each carried by an explicit signed permutation from a representative proved for every t > 1
- Theorem 2, at t = 1 the twenty sectors share one lattice :: structure :: cuboct_one_lattice :: stated for every pair of the twenty sectors: each wall's two sectors span the same lattice, and a search through the walls, checked by the kernel, reaches every sector
- Theorem 2b, the cube and the rhombic dodecahedron: s = 1 as Theorem 1; every wall a seam for 1 < s < 2; every wall continues at s = 2 :: classification :: cube_every_wall, cube_rd_every_wall, rd_every_wall :: all 36 walls at s = 1 and s = 2; for every real s in (1, 2) all 36 walls, each by an explicit symmetry
- Theorem 2b, at s = 2 the twenty-four sectors share one lattice :: structure :: rd_one_lattice :: stated for every pair of the twenty-four sectors, as for Theorem 2
- Theorem 1, the networks of the tetrahedron and the octahedron are single lattices :: structure :: tetra_one_lattice, octa_one_lattice :: stated for every pair of sectors
- Theorem 2b, the parents stay convex for 1 ≤ s ≤ 2 :: structure :: rd_family_convex :: the plane inequality for every s in the range
- Theorem 3, the convex unions of pieces are exactly the single pieces and the boxes of whole cells :: classification :: convex_iff, pair, union_eq, box, pieces_box :: both directions for every finite set of pieces: nothing else is convex, and every single piece and every box is
- Theorem 4, the lattice continues across every wall of a parent exactly when all its sectors span one lattice (the smooth Fano pattern) :: classification :: wall_iff, tied_iff :: for every parent whose sectors are joined through walls, in both directions; the list of smooth Fano 3-polytopes is cited (Batyrev; Watanabe and Watanabe; Casagrande), not formalised
- Theorem 4, the reshaped pentagonal bipyramid ties, every face a lattice basis, and is convex :: construction :: equator_same, meridian_same_N, meridian_same_S, faces_unimodular, bip_hull :: all fifteen walls and all ten faces, and the convex hull
- Theorem 4, the icosahedron cannot tie :: impossibility :: icosahedron_every_wall :: every wall of the icosahedron is a seam
- Theorem 5, every point of the icosahedral network is the projection of its six-dimensional lift, the projection is one to one, and two points or cells meet exactly when their lifts do :: structure :: place_eq_proj, proj_inj, incidence, ico_indep :: for every face list and all rational frame coordinates
- Theorem 5, each of the twenty faces lies on three different axes and the faces are the icosahedron's :: structure :: faces_card, faces_distinct, ico_hull, ico_faces_on :: all twenty faces listed and checked to cut out the icosahedron
- Proposition 1, the cut cube grid fills each cone; the piece is the half-cube of #126 :: structure :: cut_grid_fills, piece_is_halfcube :: every point of a cone lies in a piece
- Proposition 2, same fan, same network :: structure :: same_fan, wall_agree :: for any two cones related by the corner-to-corner linear map
- Proposition 3, shell s has (s + 1)(s + 2)/2 hexagons per cone :: structure :: shell_count :: for every s
- Proposition 4, no plane σ = c > 0 of a sector is made of faces of whole pieces :: impossibility :: no_flat_seam :: for every c > 0

Not formalised, stated as such in the paper: the identification of the single lattices as the face-centred cubic
(t = 1) and body-centred cubic (s = 2) lattices (by hand, checked exactly by study scripts); the Euler characteristic of
the shells; the classification of smooth Fano 3-polytopes (cited); the wall counts of the non-Platonic deltahedra; that every wall of
a Platonic parent is a mirror plane (the reason given in the paper for k = −1; the theorems decide each wall directly).
