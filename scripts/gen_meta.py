"""Write README.md and formalization.yaml of the DICTO Heptahedra networks entry from Challenge.lean (DICTO, 14 Dec 2026; with Claude
(Anthropic)): one row per compared theorem, with the paper statement it formalises."""
import re
TITLE = 'The DICTO Heptahedra Networks: One Twin Lattice, the Shadow of a Lattice in Six Dimensions'
SUB = 'Cuboctahedral and Icosahedral: Seams, Shells and Families'
th = re.findall(r'^theorem (\S+)', open('Challenge.lean').read(), re.M)
NOTE = {
 'tetrahedron_same': ('Theorem 1', 'Tetrahedron, edge wall: the lattice continues ((i, j) = (−1, −1)).'),
 'octahedron_same': ('Theorem 1', 'Octahedron, edge wall: the lattice continues ((i, j) = (0, 0)).'),
 'cube_inface_same': ('Theorem 1', 'Cube, wall inside a face: the lattice continues ((i, j) = (2, 0)).'),
 'cube_edge_seam': ('Theorem 1', 'Cube, edge wall: a seam.'),
 'icosahedron_seam': ('Theorems 1, 2', 'Icosahedron (the jitterbug at t = φ): a seam.'),
 'dodecahedron_inface_seam': ('Theorem 1', 'Dodecahedron, wall inside a face: a seam.'),
 'dodecahedron_edge_seam': ('Theorem 1', 'Dodecahedron, edge wall: a seam.'),
 'cuboct_square_same': ('Theorem 2', 'Cuboctahedron (the jitterbug at t = 1), wall inside a square: the lattice continues.'),
 'cuboct_edge_same': ('Theorem 2', 'Cuboctahedron, edge wall: the lattice continues.'),
 'jitterbug_square_seam': ('Theorem 2', 'Every t > 1 on the jitterbug path: the wall inside a square of the cuboctahedron is a seam.'),
 'jitterbug_edge_seam': ('Theorem 2', 'Every t > 1 on the jitterbug path: the edge wall is a seam.'),
 'H_imp_W': ('Theorem 3', 'A convex union of at least two pieces that holds the heptahedron of a cube holds its window.'),
 'W_imp_H': ('Theorem 3', 'And conversely (by the point reflection of the grid).'),
 'pair': ('Theorem 3', 'Heptahedron iff window, cube by cube.'),
 'union_eq': ('Theorem 3', 'The union is the union of whole cubes.'),
 'box': ('Theorem 3', 'A convex union of unit cubes is a box: every cube between two of its cubes belongs to it.'),
 'pieces_box': ('Theorem 3', 'Theorem 3 in full: the cubes of a convex union of at least two pieces form a box.'),
 'equator_same': ('Theorem 4', 'The reshaped pentagonal bipyramid: its five equator walls continue the lattice.'),
 'meridian_same_N': ('Theorem 4', 'Its five northern meridian walls continue the lattice.'),
 'meridian_same_S': ('Theorem 4', 'Its five southern meridian walls continue the lattice.'),
 'faces_unimodular': ('Theorem 4', 'Each of its ten faces, with the centre, is a lattice basis (determinant ±1).'),
 'ico_indep': ('Theorem 5', 'The six corner vectors v 0 … v 5 of the icosahedron are independent over the whole numbers.'),
 'faces_card': ('Theorem 5', 'The twenty faces, as signed index triples.'),
 'faces_distinct': ('Theorem 5', 'Each face is ±v a, ±v b, ±v c with distinct a, b, c.'),
}
def note(n):
    if n.startswith('ico_edge_'):
        a, b = n[9:].split('_'); f = lambda s: ('' if s[1] == 'p' else '−') + 'v ' + s[0]
        return ('Theorem 5', f'Edge {f(a)}, {f(b)} has squared length 4.')
    return NOTE[n]
assert all(note(n) for n in th)
edges = [n for n in th if n.startswith('ico_edge_')]
rows = '\n'.join(f'| `{n}` | {note(n)[0]} | {note(n)[1]} |' for n in th if not n.startswith('ico_edge_'))
rows += f'\n| `ico_edge_…` ({len(edges)} theorems) | Theorem 5 | The thirty edges of the twenty faces have squared length 4. |'
readme = f'''# The DICTO Heptahedra Networks in Lean

A Lean 4 / Mathlib formalisation of Theorems 1, 2, 3 and 5, and the construction in Theorem 4, of DICTO's paper *{TITLE}*
({SUB}).

**Known, new, and what is answered.** The DICTO Heptahedra fill space, and around any convex parent they build concentric shells
(DICTO, #126, doi:10.5281/zenodo.24698637); inside the cone over each face the cells follow one lattice, the cut cube grid. New
here, machine-checked: the whole-number test across every wall of the five Platonic parents and the cuboctahedron (where the
lattice continues, where it breaks into a seam); Fuller's jitterbug path from the cuboctahedron, where every wall continues, to the
icosahedron, where every wall is a seam, with every wall a seam for every t > 1 (one network, two lattices); the families inside
a sector (a convex union of at least two pieces of the cut cube grid is a box of whole cells); a reshaped pentagonal bipyramid
whose fifteen walls all continue; and the icosahedron as the shadow of the cubic lattice in six dimensions (its six corner vectors
independent over the whole numbers, each face on three different axes). The cut-and-project picture of icosahedral quasicrystals
is known (Kramer and Neri 1984, Duneau and Katz 1985, Elser 1985); the statements here are for the networks of the paper.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`, section
`automation`.

## The result

`Challenge.lean` states {len(th)} theorems in the namespace `DictoHeptahedra.Networks`; `Solution.lean` proves them, each by the
library theorem of the same name. The definitions they use are in `DictoHeptahedra/Statement.lean`, a verbatim copy of the
definitions block of `Challenge.lean`:

- `SameLattice X Y Z Z'`: `Z' = i X + j Y − Z` for whole `i, j` (across the wall `X, Y`, the neighbouring sector `X, Y, Z'` has
  the same lattice as `X, Y, Z`); `Seam X Y Z Z'`: `Z'` is no whole combination of `X, Y, Z`.
- `cube n` (the unit cube at the whole-number point `n`), `piece true n` and `piece false n` (its two parts on either side of the
  plane `x + y + z = n0 + n1 + n2 + 3/2`: the heptahedron and its window), `K S` (the union of a finite set of pieces), `U T` (the
  union of the cubes of a set of whole-number points).
- `E`, `N`, `S` (the reshaped pentagonal bipyramid), `φ`, `v` (the icosahedron's corners `±v k`), `faces`, `d2` (squared distance).

## Correspondence with the paper

| Lean theorem (`DictoHeptahedra.Networks.`) | Paper | Statement |
|---|---|---|
{rows}

## Scope

Not formalised: Proposition 1 (the cut cube grid inside each cone, from #126), Propositions 2–4 (by hand in the paper, with
exact computed checks), the exact seam counts of the other deltahedra (exact computer algebra in the paper's study), and the
classification of smooth Fano 3-polytopes used in Theorem 4 (Batyrev 1999; Watanabe and Watanabe 1982), which is cited.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
lake build
python3 scripts/compare_statements.py
bash scripts/verify-comparator.sh
```

Axioms: `propext`, `Classical.choice`, `Quot.sound` only. The three kernels (Lean, NanoDa, con-ron) accept the {len(th)} theorems,
and the comparator rejects a copy of the entry with the hypothesis `1 < t` of `jitterbug_square_seam` changed to `0 < t` (both
run on the entry's Lean files, identical in this commit).

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the paper
has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
'''
open('README.md', 'w').write(readme)
names = ', '.join(th)
align = ''.join(f'''    - source: "{note(n)[0]}"
      lean: "DictoHeptahedra.Networks.{n}"
      module: "Challenge"
      status: "proved"
      note: "{note(n)[1]}"
''' for n in th)
yaml = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# formalization.yaml v0.4
version: "v0.4"

project:
  name: "The DICTO Heptahedra networks: seams of the Platonic parents, the jitterbug twin lattice, families as boxes, the six-dimensional lift"
  description: >-
    Around a convex parent the DICTO Heptahedra fill the cones over its
    faces, each cone following one lattice. Across every wall of the five
    Platonic parents and the cuboctahedron, the lattice is shown to
    continue or to break (a seam) by a whole-number test; along Fuller's
    jitterbug path from the cuboctahedron (every wall continues) every wall
    is a seam for every t > 1, the icosahedron included. Inside a sector, a
    convex union of at least two pieces of the cut cube grid is a box of
    whole cells. A reshaped pentagonal bipyramid has all fifteen walls
    continuing, each face a lattice basis. The icosahedron's six corner
    vectors are independent over the whole numbers and each face lies on
    three different axes, so the icosahedral network is the image of the
    cubic lattice in six dimensions. This formalises Theorems 1, 2, 3 and
    5, and the construction in Theorem 4, of DICTO's paper "{TITLE}".
  authors:
    - "DICTO"
  license: "Apache-2.0"
  responsible_maintainers:
    - "DICTO"

classification:
  arxiv: ["math.MG"]
  msc2020: ["52C22", "52B10"]

sources:
  - title: "{TITLE} ({SUB}); Theorems 1, 2, 3, 5 and the construction in Theorem 4"
    authors:
      - "DICTO"
    id: "PENDING-DOI"
    type: "paper"
    location: "PENDING-DOI"
    relationship: "formalizes"
    note: >-
      Theorems 1 (seams of the Platonic parents), 2 (the jitterbug twin
      pair), 3 (families inside a sector are boxes) and 5 (the
      six-dimensional lattice), and the reshaped pentagonal bipyramid of
      Theorem 4, are formalised. Not formalised: Propositions 1 to 4, the
      exact seam counts of the other deltahedra, and the cited
      classification of smooth Fano 3-polytopes used in Theorem 4.
    license: "CC-BY-SA-4.0"
    author_endorsement: "participated"
  - title: "The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space (paper #126)"
    authors:
      - "DICTO"
    id: "doi:10.5281/zenodo.24698637"
    type: "paper"
    location: "https://doi.org/10.5281/zenodo.24698637"
    relationship: "background"
    note: "The DICTO Heptahedra, their shells round a convex parent and the cut cube grid of a cone (Theorem 7 there)."
    license: "CC-BY-SA-4.0"
    author_endorsement: "participated"
  - title: "On periodic and non-periodic space fillings of Em obtained by projection"
    authors:
      - "P. Kramer"
      - "R. Neri"
    id: "doi:10.1107/S0108767384001203"
    type: "paper"
    location: "Acta Cryst. A 40 (1984) 580-587"
    relationship: "background"
    note: "Projection from higher-dimensional lattices to icosahedral structures (the six-dimensional picture of Theorem 5)."
    author_endorsement: "n/a"
  - title: "Quasiperiodic patterns"
    authors:
      - "M. Duneau"
      - "A. Katz"
    id: "doi:10.1103/PhysRevLett.54.2688"
    type: "paper"
    location: "Phys. Rev. Lett. 54 (1985) 2688-2691"
    relationship: "background"
    note: "Cut-and-project construction of icosahedral quasiperiodic patterns from the six-dimensional cubic lattice."
    author_endorsement: "n/a"
  - title: "Indexing problems in quasicrystal diffraction"
    authors:
      - "V. Elser"
    id: "doi:10.1103/PhysRevB.32.4892"
    type: "paper"
    location: "Phys. Rev. B 32 (1985) 4892-4898"
    relationship: "background"
    note: "Indexing icosahedral diffraction by six whole numbers."
    author_endorsement: "n/a"
  - title: "On the classification of toric Fano 4-folds"
    authors:
      - "V. V. Batyrev"
    id: "doi:10.1007/BF02367245"
    type: "paper"
    location: "J. Math. Sci. 94 (1999) 1021-1050"
    relationship: "background"
    note: "The eighteen smooth Fano 3-polytopes (Theorem 2.5.2 there), cited in Theorem 4; not formalised."
    author_endorsement: "n/a"

status:
  scope: >-
    Formalised ({len(th)} theorems, namespace DictoHeptahedra.Networks):
    {names}. Not formalised: Propositions 1 to 4 of the paper, the exact
    seam counts of the other deltahedra, the classification of smooth Fano
    3-polytopes (cited).
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: []

automation:
  methods:
    - method: "agent"
      models: ["Claude Opus (Anthropic)"]
      framework: "Claude Code (Opus)"
      tool_setup: >-
        A Claude Code agent wrote the Lean statements and proofs in a terminal
        session, compiling with Lake against Mathlib v4.35.0-rc2 on a Linux
        workstation; plain Mathlib tactics; the entry files (statement module,
        Challenge, Solution) generated from the library by scripts/gen_entry.py.
      cost:
        wall_time: "one day (14 December 2026)"
        spend_usd: "subscription-based"
        hardware: "local Linux workstation"
      prompting_notes: >-
        DICTO set the investigation and its proposals (the networks as
        lattices, the twin lattice of the cuboctahedral and icosahedral
        networks, the jitterbug, a higher dimension); the agent proved the
        statements with milestone builds and negative controls.
  spend_usd: "subscription-based"
  notes: >-
    DICTO directed the work; the Lean statements and proofs were written by
    the agent. Every milestone was checked by a Lake build and by #print
    axioms (only propext, Classical.choice and Quot.sound). No independent
    human line-by-line audit of the Lean code has been made.

fidelity:
  divergences: >-
    (1) The seam test is stated for the corner vectors of each wall as
    explicit coordinates (corners measured from the centre); the parents
    are given by these coordinates, not as polytopes. (2) The families are
    stated in the frame of one cone (the cut cube grid of whole-number
    cubes); the affine map to each sector is not formalised. (3) Theorem 4
    is formalised for the reshaped pentagonal bipyramid only; the bound on
    the number of corners and the classification are cited. (4) Theorem 5
    is stated as independence over the whole numbers, the twenty faces as
    signed index triples, and the thirty edges as squared lengths.

review:
  status: "self-assessed"
  reviewers:
    - "none"
  notes: >-
    The statement file was compared with the paper (correspondence table
    in README.md). Outside the repository, on the entry's Lean files
    (identical in the release commit): a copy of the entry with the
    hypothesis 1 < t of jitterbug_square_seam changed to 0 < t is rejected
    by the comparator ("theorem statement do not match"). The paper has not
    had human peer review.

alignment:
  namespace: "DictoHeptahedra.Networks"
  statements:
{align}
acknowledgements: >-
  Mathlib and the Lean FRO toolchain; the Palomar template. Mathematical
  credits as listed under sources and as cited in the paper: Fuller (the
  jitterbug); Mackay; Kramer and Neri; Duneau and Katz; Elser; Batyrev;
  Watanabe and Watanabe; Casagrande.
'''
open('formalization.yaml', 'w').write(yaml)
print('README.md, formalization.yaml written:', len(th), 'theorems')
