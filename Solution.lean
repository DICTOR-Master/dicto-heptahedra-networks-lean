module

public import Mathlib
public import DictoHeptahedra.Seams
public import DictoHeptahedra.Families
public import DictoHeptahedra.Box
public import DictoHeptahedra.Lift
public import DictoHeptahedra.Pieces
public import DictoHeptahedra.Props
public import DictoHeptahedra.Classify
public import DictoHeptahedra.Tied
public import DictoHeptahedra.Walls
public import DictoHeptahedra.Shadow
public import DictoHeptahedra.Cones
public import DictoHeptahedra.Lattice
public import DictoHeptahedra.Ammann
public import DictoHeptahedra.Volume
public import DictoHeptahedra.Reasons
public import DictoHeptahedra.Deltahedra
public import DictoHeptahedra.Hexecontahedron

@[expose] public section

open Real DictoHeptahedra.Seams DictoHeptahedra.Families DictoHeptahedra.Lift DictoHeptahedra.Props DictoHeptahedra.Walls DictoHeptahedra.Tied DictoHeptahedra.Shadow

namespace DictoHeptahedra.Networks

theorem tetrahedron_same : SameLattice ![1, 1, 1] ![1, -1, -1] ![-1, 1, -1] ![-1, -1, 1] :=
  @_root_.DictoHeptahedra.Seams.tetrahedron_same

theorem octahedron_same : SameLattice ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ![0, 0, -1] :=
  @_root_.DictoHeptahedra.Seams.octahedron_same

theorem cube_inface_same : SameLattice ![1, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  @_root_.DictoHeptahedra.Seams.cube_inface_same

theorem cuboct_square_same : SameLattice ![0, 1, 1] ![0, -1, 1] ![1, 0, 1] ![-1, 0, 1] :=
  @_root_.DictoHeptahedra.Seams.cuboct_square_same

theorem cuboct_edge_same : SameLattice ![0, 1, 1] ![1, 0, 1] ![1, 1, 0] ![0, -1, 1] :=
  @_root_.DictoHeptahedra.Seams.cuboct_edge_same

theorem cube_edge_seam : Seam ![1, 1, 1] ![1, 1, -1] ![1, 0, 0] ![0, 1, 0] :=
  @_root_.DictoHeptahedra.Seams.cube_edge_seam

theorem jitterbug_square_seam {t : ℝ} (ht : 1 < t) : Seam ![0, 1, t] ![0, -1, t] ![t, 0, 1] ![-t, 0, 1] :=
  @_root_.DictoHeptahedra.Seams.jitterbug_square_seam t ht

theorem jitterbug_edge_seam {t : ℝ} (ht : 1 < t) : Seam ![0, 1, t] ![t, 0, 1] ![1, t, 0] ![0, -1, t] :=
  @_root_.DictoHeptahedra.Seams.jitterbug_edge_seam t ht

theorem rd_inface_same : SameLattice ![2, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  @_root_.DictoHeptahedra.Seams.rd_inface_same

theorem rd_edge_same : SameLattice ![1, 1, 1] ![1, 1, -1] ![2, 0, 0] ![0, 2, 0] :=
  @_root_.DictoHeptahedra.Seams.rd_edge_same

theorem cube_rd_inface_seam {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Seam ![s, 0, 0] ![1, 1, 1] ![1, -1, 1] ![1, 1, -1] :=
  @_root_.DictoHeptahedra.Seams.cube_rd_inface_seam s h1 h2

theorem cube_rd_edge_seam {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : Seam ![1, 1, 1] ![1, 1, -1] ![s, 0, 0] ![0, s, 0] :=
  @_root_.DictoHeptahedra.Seams.cube_rd_edge_seam s h1 h2

theorem icosahedron_seam :
    Seam ![0, 1, (1 + √5) / 2] ![0, -1, (1 + √5) / 2] ![(1 + √5) / 2, 0, 1] ![-((1 + √5) / 2), 0, 1] :=
  @_root_.DictoHeptahedra.Seams.icosahedron_seam

theorem dodecahedron_inface_seam :
    Seam ![1 / 2 + √5 / 10, 0, 1 / 2 + 3 * √5 / 10] ![1, 1, 1] ![0, -1 / 2 + √5 / 2, 1 / 2 + √5 / 2]
      ![1 / 2 + √5 / 2, 0, -1 / 2 + √5 / 2] :=
  @_root_.DictoHeptahedra.Seams.dodecahedron_inface_seam

theorem dodecahedron_edge_seam :
    Seam ![0, -1 / 2 + √5 / 2, 1 / 2 + √5 / 2] ![1, 1, 1] ![1 / 2 + √5 / 10, 0, 1 / 2 + 3 * √5 / 10]
      ![0, 1 / 2 + 3 * √5 / 10, 1 / 2 + √5 / 10] :=
  @_root_.DictoHeptahedra.Seams.dodecahedron_edge_seam

theorem H_imp_W {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) {n : Fin 3 → ℤ}
    (hH : (true, n) ∈ S) : (false, n) ∈ S :=
  @_root_.DictoHeptahedra.Families.H_imp_W S hK h2 n hH

theorem W_imp_H {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) {n : Fin 3 → ℤ}
    (hW : (false, n) ∈ S) : (true, n) ∈ S :=
  @_root_.DictoHeptahedra.Families.W_imp_H S hK h2 n hW

theorem pair {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) (n : Fin 3 → ℤ) :
    (true, n) ∈ S ↔ (false, n) ∈ S :=
  @_root_.DictoHeptahedra.Families.pair S hK h2 n

theorem union_eq {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) :
    K S = ⋃ n ∈ {n | (true, n) ∈ S}, cube n :=
  @_root_.DictoHeptahedra.Families.union_eq S hK h2

theorem box {T : Set (Fin 3 → ℤ)} (hC : Convex ℝ (U T)) {m p : Fin 3 → ℤ} (hm : m ∈ T) (hp : p ∈ T) (n : Fin 3 → ℤ)
    (hn : ∀ i, min (m i) (p i) ≤ n i ∧ n i ≤ max (m i) (p i)) : n ∈ T :=
  @_root_.DictoHeptahedra.Families.box T hC m p hm hp n hn

theorem pieces_box {S : Finset (Bool × (Fin 3 → ℤ))} (hK : Convex ℝ (K S)) (h2 : 2 ≤ S.card) {m p : Fin 3 → ℤ}
    (hm : (true, m) ∈ S) (hp : (true, p) ∈ S) (n : Fin 3 → ℤ)
    (hn : ∀ i, min (m i) (p i) ≤ n i ∧ n i ≤ max (m i) (p i)) : (true, n) ∈ S ∧ (false, n) ∈ S :=
  @_root_.DictoHeptahedra.Families.pieces_box S hK h2 m p hm hp n hn

theorem equator_same (k : Fin 5) : SameLattice (E k) (E (k + 1)) N S :=
  @_root_.DictoHeptahedra.Lift.equator_same k

theorem meridian_same_N (k : Fin 5) : SameLattice N (E k) (E (k - 1)) (E (k + 1)) :=
  @_root_.DictoHeptahedra.Lift.meridian_same_N k

theorem meridian_same_S (k : Fin 5) : SameLattice S (E k) (E (k - 1)) (E (k + 1)) :=
  @_root_.DictoHeptahedra.Lift.meridian_same_S k

theorem faces_unimodular (k : Fin 5) :
    Matrix.det (Matrix.of ![E k, E (k + 1), N]) = 1 ∧ Matrix.det (Matrix.of ![E k, E (k + 1), S]) = -1 :=
  @_root_.DictoHeptahedra.Lift.faces_unimodular k

theorem ico_indep (n : Fin 6 → ℤ) (h : ∑ k, (n k : ℝ) • v k = 0) : n = 0 :=
  @_root_.DictoHeptahedra.Lift.ico_indep n h

theorem faces_card : faces.length = 20 :=
  @_root_.DictoHeptahedra.Lift.faces_card

theorem faces_distinct : ∀ f ∈ faces, (f.map Prod.snd).Nodup :=
  @_root_.DictoHeptahedra.Lift.faces_distinct

theorem ico_edge_0p_1p : d2 (v 0) (v 1) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0p_1p

theorem ico_edge_0p_4p : d2 (v 0) (v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0p_4p

theorem ico_edge_1p_4p : d2 (v 1) (v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1p_4p

theorem ico_edge_0p_5m : d2 (v 0) (-v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0p_5m

theorem ico_edge_1p_5m : d2 (v 1) (-v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1p_5m

theorem ico_edge_0p_2p : d2 (v 0) (v 2) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0p_2p

theorem ico_edge_0p_3p : d2 (v 0) (v 3) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0p_3p

theorem ico_edge_2p_3p : d2 (v 2) (v 3) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_2p_3p

theorem ico_edge_2p_4p : d2 (v 2) (v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_2p_4p

theorem ico_edge_3p_5m : d2 (v 3) (-v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_3p_5m

theorem ico_edge_0m_1m : d2 (-v 0) (-v 1) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0m_1m

theorem ico_edge_0m_4m : d2 (-v 0) (-v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0m_4m

theorem ico_edge_1m_4m : d2 (-v 1) (-v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1m_4m

theorem ico_edge_0m_5p : d2 (-v 0) (v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0m_5p

theorem ico_edge_1m_5p : d2 (-v 1) (v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1m_5p

theorem ico_edge_0m_2m : d2 (-v 0) (-v 2) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0m_2m

theorem ico_edge_0m_3m : d2 (-v 0) (-v 3) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_0m_3m

theorem ico_edge_2m_3m : d2 (-v 2) (-v 3) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_2m_3m

theorem ico_edge_2m_4m : d2 (-v 2) (-v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_2m_4m

theorem ico_edge_3m_5p : d2 (-v 3) (v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_3m_5p

theorem ico_edge_1p_2m : d2 (v 1) (-v 2) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1p_2m

theorem ico_edge_1p_3m : d2 (v 1) (-v 3) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1p_3m

theorem ico_edge_2m_5m : d2 (-v 2) (-v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_2m_5m

theorem ico_edge_3m_4p : d2 (-v 3) (v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_3m_4p

theorem ico_edge_1m_2p : d2 (-v 1) (v 2) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1m_2p

theorem ico_edge_1m_3p : d2 (-v 1) (v 3) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_1m_3p

theorem ico_edge_2p_5p : d2 (v 2) (v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_2p_5p

theorem ico_edge_3p_4m : d2 (v 3) (-v 4) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_3p_4m

theorem ico_edge_4p_5p : d2 (v 4) (v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_4p_5p

theorem ico_edge_4m_5m : d2 (-v 4) (-v 5) = 4 :=
  @_root_.DictoHeptahedra.Lift.ico_edge_4m_5m

theorem no_flat_seam (c : ℝ) (hc : 0 < c) : ∃ n : Fin 3 → ℕ, ∃ x : Fin 3 → ℝ,
    (∀ k, (n k : ℝ) < x k ∧ x k < n k + 1) ∧ x 0 + x 1 + x 2 = c ∧
    x 0 + x 1 + x 2 ≠ (n 0 : ℝ) + n 1 + n 2 + 3 / 2 :=
  _root_.DictoHeptahedra.Props.no_flat_seam c hc

theorem rd_family_convex {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    ∀ p ∈ ([![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![-1,1,1], ![-1,1,-1], ![-1,-1,1], ![-1,-1,-1],
      ![s,0,0], ![-s,0,0], ![0,s,0], ![0,-s,0], ![0,0,s], ![0,0,-s]] : List (Fin 3 → ℝ)),
      p 0 + (s - 1) * p 1 ≤ s :=
  _root_.DictoHeptahedra.Props.rd_family_convex h1 h2

theorem cut_grid_fills (x : Fin 3 → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ n : Fin 3 → ℤ, (∀ k, 0 ≤ n k) ∧ (x ∈ Families.piece true n ∨ x ∈ Families.piece false n) :=
  @_root_.DictoHeptahedra.Props.cut_grid_fills x hx

theorem same_fan (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {X Y Z X' Y' Z' : Fin 3 → ℝ} (hX : L X = X') (hY : L Y = Y') (hZ : L Z = Z')
    (S : Set (Fin 3 → ℝ)) : L '' (frame X Y Z '' S) = frame X' Y' Z' '' S :=
  _root_.DictoHeptahedra.Props.same_fan L hX hY hZ S

theorem wall_agree (X Y Z Z' : Fin 3 → ℝ) (u : Fin 3 → ℝ) (hu : u 2 = 0) : frame X Y Z u = frame X Y Z' u :=
  _root_.DictoHeptahedra.Props.wall_agree X Y Z Z' u hu

theorem shell_count (s : ℕ) : 2 * (shellCubes s).card = (s + 1) * (s + 2) :=
  _root_.DictoHeptahedra.Props.shell_count s

theorem piece_is_halfcube : convexHull ℝ (Set.range cutCorner) = {x | ∀ i, halfN i ⬝ᵥ x ≤ halfO i} :=
  _root_.DictoHeptahedra.Props.piece_is_halfcube

theorem bip_hull : convexHull ℝ (Set.range ![Lift.E 0, Lift.E 1, Lift.E 2, Lift.E 3, Lift.E 4, Lift.N, Lift.S]) =
    {x | ∀ i, bipN i ⬝ᵥ x ≤ 1} :=
  _root_.DictoHeptahedra.Props.bip_hull

theorem ico_hull : convexHull ℝ (Set.range icoCorner) = {x | ∀ f ∈ Lift.faces, faceSum f ⬝ᵥ x ≤ 2 + 3 * Lift.φ} :=
  _root_.DictoHeptahedra.Props.ico_hull

theorem ico_faces_on : ∀ f ∈ Lift.faces, ∀ c ∈ f, faceSum f ⬝ᵥ sc c = 2 + 3 * Lift.φ :=
  _root_.DictoHeptahedra.Props.ico_faces_on

theorem tetra_every_wall : ∀ w ∈ walls tetraTris, Tie tetra w :=
  @_root_.DictoHeptahedra.Walls.tetra_every_wall

theorem octa_every_wall : ∀ w ∈ walls octaTris, Tie octa w :=
  @_root_.DictoHeptahedra.Walls.octa_every_wall

theorem cube_every_wall : ∀ w ∈ walls cubeTris,
    (w.1 < 8 ∧ w.2.1 < 8 → Break (cubeS 1) w) ∧ (¬ (w.1 < 8 ∧ w.2.1 < 8) → Tie (cubeS 1) w) :=
  @_root_.DictoHeptahedra.Walls.cube_every_wall

theorem rd_every_wall : ∀ w ∈ walls cubeTris, Tie (cubeS 2) w :=
  @_root_.DictoHeptahedra.Walls.rd_every_wall

theorem cuboct_every_wall : ∀ w ∈ walls jitTris, Tie (jit 1) w :=
  @_root_.DictoHeptahedra.Walls.cuboct_every_wall

theorem icosahedron_every_wall : ∀ w ∈ walls jitTris, Break (jit ((1 + √5) / 2)) w :=
  @_root_.DictoHeptahedra.Walls.icosahedron_every_wall

theorem dodecahedron_every_wall : ∀ w ∈ walls dodecaTris, Break dodeca w :=
  @_root_.DictoHeptahedra.Walls.dodecahedron_every_wall

theorem cube_rd_every_wall {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : ∀ w ∈ walls cubeTris, Break (cubeS s) w :=
  by apply @_root_.DictoHeptahedra.Walls.cube_rd_every_wall <;> assumption

theorem jitterbug_every_wall {t : ℝ} (ht : 1 < t) : ∀ w ∈ walls jitTris, Break (jit t) w :=
  by apply @_root_.DictoHeptahedra.Walls.jitterbug_every_wall <;> assumption

theorem walls_closed : closed tetraTris = true ∧ closed octaTris = true ∧ closed cubeTris = true ∧
    closed jitTris = true ∧ closed dodecaTris = true :=
  @_root_.DictoHeptahedra.Walls.walls_closed

theorem walls_count : (walls tetraTris).length = 6 ∧ (walls octaTris).length = 12 ∧ (walls cubeTris).length = 36 ∧
    (walls jitTris).length = 30 ∧ (walls dodecaTris).length = 90 :=
  @_root_.DictoHeptahedra.Walls.walls_count

theorem wall_iff {X Y Z Z' : Fin 3 → ℝ} (hopp : det3 X Y Z * det3 X Y Z' < 0) :
    SameLattice X Y Z Z' ↔ lat X Y Z' = lat X Y Z :=
  by apply @_root_.DictoHeptahedra.Tied.wall_iff <;> assumption

theorem tied_iff {ι : Type} {sec : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)} (walls : List (Wall ι sec))
    (hconn : ∀ p q : ι, Relation.ReflTransGen (fun p q => ∃ w ∈ walls, (w.a = p ∧ w.b = q) ∨ (w.a = q ∧ w.b = p)) p q) :
    (∀ w ∈ walls, SameLattice w.X w.Y w.Z w.Z') ↔
      ∀ p q, lat (sec p).1 (sec p).2.1 (sec p).2.2 = lat (sec q).1 (sec q).2.1 (sec q).2.2 :=
  by apply @_root_.DictoHeptahedra.Tied.tied_iff <;> assumption

theorem convex_iff {S : Finset (Bool × (Fin 3 → ℤ))} (hS : S.Nonempty) :
    Convex ℝ (K S) ↔ S.card = 1 ∨
      ∃ lo hi : Fin 3 → ℤ, (∀ i, lo i ≤ hi i) ∧ ∀ p : Bool × (Fin 3 → ℤ), p ∈ S ↔ ∀ i, lo i ≤ p.2 i ∧ p.2 i ≤ hi i :=
  by apply @_root_.DictoHeptahedra.Families.convex_iff <;> assumption

theorem place_eq_proj (f : List (Bool × Fin 6)) (u : Fin 3 → ℚ) : place f u = proj (lift f u) :=
  by apply @_root_.DictoHeptahedra.Shadow.place_eq_proj <;> assumption

theorem proj_inj {m m' : Fin 6 → ℚ} (h : proj m = proj m') : m = m' :=
  by apply @_root_.DictoHeptahedra.Shadow.proj_inj <;> assumption

theorem incidence (f g : List (Bool × Fin 6)) (u w : Fin 3 → ℚ) :
    place f u = place g w ↔ lift f u = lift g w :=
  by apply @_root_.DictoHeptahedra.Shadow.incidence <;> assumption

theorem tetra_one_lattice : ∀ t ∈ tetraTris, ∀ t' ∈ tetraTris,
    lat (tetra t.1) (tetra t.2.1) (tetra t.2.2) = lat (tetra t'.1) (tetra t'.2.1) (tetra t'.2.2) :=
  @_root_.DictoHeptahedra.Walls.tetra_one_lattice

theorem octa_one_lattice : ∀ t ∈ octaTris, ∀ t' ∈ octaTris,
    lat (octa t.1) (octa t.2.1) (octa t.2.2) = lat (octa t'.1) (octa t'.2.1) (octa t'.2.2) :=
  @_root_.DictoHeptahedra.Walls.octa_one_lattice

theorem cuboct_one_lattice : ∀ t ∈ jitTris, ∀ t' ∈ jitTris,
    lat (jit 1 t.1) (jit 1 t.2.1) (jit 1 t.2.2) = lat (jit 1 t'.1) (jit 1 t'.2.1) (jit 1 t'.2.2) :=
  @_root_.DictoHeptahedra.Walls.cuboct_one_lattice

theorem rd_one_lattice : ∀ t ∈ cubeTris, ∀ t' ∈ cubeTris,
    lat (cubeS 2 t.1) (cubeS 2 t.2.1) (cubeS 2 t.2.2) = lat (cubeS 2 t'.1) (cubeS 2 t'.2.1) (cubeS 2 t'.2.2) :=
  @_root_.DictoHeptahedra.Walls.rd_one_lattice

theorem jitterbug_classify {t : ℝ} (ht : 1 ≤ t) : (∀ w ∈ walls jitTris, Tie (jit t) w) ↔ t = 1 :=
  by apply @_root_.DictoHeptahedra.Walls.jitterbug_classify <;> assumption

theorem jitterbug_one_lattice_iff {t : ℝ} (ht : 1 ≤ t) : (∀ a ∈ jitTris, ∀ b ∈ jitTris,
    lat (jit t a.1) (jit t a.2.1) (jit t a.2.2) = lat (jit t b.1) (jit t b.2.1) (jit t b.2.2)) ↔ t = 1 :=
  by apply @_root_.DictoHeptahedra.Walls.jitterbug_one_lattice_iff <;> assumption

theorem cube_rd_classify {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : (∀ w ∈ walls cubeTris, Tie (cubeS s) w) ↔ s = 2 :=
  by apply @_root_.DictoHeptahedra.Walls.cube_rd_classify <;> assumption

theorem cube_rd_one_lattice_iff {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : (∀ a ∈ cubeTris, ∀ b ∈ cubeTris,
    lat (cubeS s a.1) (cubeS s a.2.1) (cubeS s a.2.2) = lat (cubeS s b.1) (cubeS s b.2.1) (cubeS s b.2.2)) ↔ s = 2 :=
  by apply @_root_.DictoHeptahedra.Walls.cube_rd_one_lattice_iff <;> assumption

theorem cube_edge_count : ((walls cubeTris).filter (fun w => decide (w.1 < 8 ∧ w.2.1 < 8))).length = 12 :=
  @_root_.DictoHeptahedra.Walls.cube_edge_count

theorem cubeS_convex {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : ∀ t ∈ cubeTris, ∀ q : Fin 14,
    det3 (cubeS s t.2.1 - cubeS s t.1) (cubeS s t.2.2 - cubeS s t.1) (cubeS s q - cubeS s t.1) ≤ 0 :=
  by apply @_root_.DictoHeptahedra.Walls.cubeS_convex <;> assumption

theorem ico_corners_lift : ∀ i, jit Lift.φ i = Props.sc (jv i) :=
  @_root_.DictoHeptahedra.Walls.ico_corners_lift

theorem ico_tris_faces : ∀ t ∈ jitTris, ∃ f ∈ Lift.faces, f.Perm [jv t.1, jv t.2.1, jv t.2.2] :=
  @_root_.DictoHeptahedra.Walls.ico_tris_faces

theorem cone_incidence {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {u w : Fin 3 → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) : placeR f u = placeR g w ↔ liftR f u = liftR g w :=
  by apply @_root_.DictoHeptahedra.Shadow.cone_incidence <;> assumption

theorem cells_meet {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) {A B : Set (Fin 3 → ℝ)}
    (hA : ∀ u ∈ A, ∀ i, 0 ≤ u i) (hB : ∀ w ∈ B, ∀ i, 0 ≤ w i) :
    placeR f '' A ∩ placeR g '' B = placeR f '' {u | u ∈ A ∧ ∃ w ∈ B, liftR f u = liftR g w} :=
  by apply @_root_.DictoHeptahedra.Shadow.cells_meet <;> assumption

theorem piece_nonneg (b : Bool) {n : Fin 3 → ℤ} (hn : ∀ k, 0 ≤ n k) : ∀ u ∈ Families.piece b n, ∀ i, 0 ≤ u i :=
  by apply @_root_.DictoHeptahedra.Shadow.piece_nonneg <;> assumption

theorem placeR_proj (f : List (Bool × Fin 6)) (u : Fin 3 → ℝ) :
    placeR f u = (2 / 3 : ℝ) • ∑ k, liftR f u k • v k :=
  @_root_.DictoHeptahedra.Shadow.placeR_proj f u

theorem sel_iff (m : Fin 6 → ℤ) : m ∈ Sel ↔ ∃ f ∈ faces, ∀ k, m k ≠ 0 →
    ∃ i : Fin 3, (f.getD i (true, 0)).2 = k ∧ 0 < (if (f.getD i (true, 0)).1 then m k else -m k) :=
  by apply @_root_.DictoHeptahedra.Shadow.sel_iff <;> assumption

theorem vertex_proj (f : List (Bool × Fin 6)) (n : Fin 3 → ℤ) :
    placeR f (fun i => (n i : ℝ)) = projR (fun k => (sel f n k : ℝ)) :=
  by apply @_root_.DictoHeptahedra.Shadow.vertex_proj <;> assumption

theorem projR_inj {m m' : Fin 6 → ℤ} (h : projR (fun k => (m k : ℝ)) = projR (fun k => (m' k : ℝ))) : m = m' :=
  by apply @_root_.DictoHeptahedra.Shadow.projR_inj <;> assumption

theorem vertices_eq :
    {x | ∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ x = placeR f (fun i => (n i : ℝ))} =
      (fun m : Fin 6 → ℤ => projR (fun k => (m k : ℝ))) '' Sel :=
  by apply @_root_.DictoHeptahedra.Shadow.vertices_eq <;> assumption

theorem cell_proj (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    placeR f '' Families.piece b n = projR '' latCell f b n :=
  by apply @_root_.DictoHeptahedra.Shadow.cell_proj <;> assumption

theorem latCell_corners {f : List (Bool × Fin 6)} (hf : f ∈ faces) {n : Fin 3 → ℤ} (hn : ∀ i, 0 ≤ n i)
    (δ : Fin 3 → ℤ) (hδ : ∀ i, δ i = 0 ∨ δ i = 1) :
    sel f (n + δ) ∈ Sel ∧ sel f (n + δ) = sel f n + ∑ i : Fin 3, δ i • axis (f.getD i (true, 0)) :=
  by apply @_root_.DictoHeptahedra.Shadow.latCell_corners <;> assumption

theorem cells_meet_lattice {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (b c : Bool)
    {n m : Fin 3 → ℤ} (hn : ∀ i, 0 ≤ n i) (hm : ∀ i, 0 ≤ m i) :
    placeR f '' Families.piece b n ∩ placeR g '' Families.piece c m = projR '' (latCell f b n ∩ latCell g c m) :=
  by apply @_root_.DictoHeptahedra.Shadow.cells_meet_lattice <;> assumption

theorem cones_cover (x : Fin 3 → ℝ) : ∃ f ∈ faces, ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ x = placeR f u :=
  by apply @_root_.DictoHeptahedra.Shadow.cones_cover <;> assumption

theorem vertices_finite (R : ℝ) :
    {x : Fin 3 → ℝ | (∃ f ∈ faces, ∃ n : Fin 3 → ℤ, (∀ i, 0 ≤ n i) ∧ x = placeR f (fun i => (n i : ℝ))) ∧
      ∀ j, |x j| ≤ R}.Finite :=
  by apply @_root_.DictoHeptahedra.Shadow.vertices_finite <;> assumption

theorem not_all_selected : (![1, 1, 1, 1, 0, 0] : Fin 6 → ℤ) ∉ Sel :=
  by apply @_root_.DictoHeptahedra.Shadow.not_all_selected <;> assumption

theorem golden_rhombohedron : ∀ f ∈ faces, ∀ i j : Fin 3, i ≠ j →
    sc (f.getD i (true, 0)) ⬝ᵥ sc (f.getD i (true, 0)) = 2 + φ ∧
      √5 * (sc (f.getD i (true, 0)) ⬝ᵥ sc (f.getD j (true, 0))) = 2 + φ :=
  by apply @_root_.DictoHeptahedra.Shadow.golden_rhombohedron <;> assumption

theorem cell_rhombohedron (f : List (Bool × Fin 6)) (b : Bool) (n : Fin 3 → ℤ) :
    placeR f '' Families.piece b n = {x | ∃ t ∈ Families.piece b 0,
      x = placeR f (fun i => (n i : ℝ)) + ∑ i : Fin 3, t i • ((2 / 3 : ℝ) • sc (f.getD i (true, 0)))} :=
  by apply @_root_.DictoHeptahedra.Shadow.cell_rhombohedron <;> assumption

theorem wall_rhombohedron : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f →
    (a.2 ≠ c.2 ∧ a.2 ≠ d.2 ∧ c.2 ≠ d.2) ∧
    (sc a ⬝ᵥ sc a = 2 + φ ∧ sc c ⬝ᵥ sc c = 2 + φ ∧ sc d ⬝ᵥ sc d = 2 + φ) ∧
    (√5 * (sc a ⬝ᵥ sc c) = 2 + φ ∧ √5 * (sc a ⬝ᵥ sc d) = 2 + φ ∧ √5 * (sc c ⬝ᵥ sc d) = -(2 + φ)) :=
  by apply @_root_.DictoHeptahedra.Shadow.wall_rhombohedron <;> assumption

theorem wall_count : ∀ f ∈ faces, (faces.filter fun g => (f.filter (· ∈ g)).length = 2).length = 3 :=
  by apply @_root_.DictoHeptahedra.Shadow.wall_count <;> assumption

theorem wall_total : (faces.flatMap fun f => faces.filter fun g => (f.filter (· ∈ g)).length = 2).length = 60 :=
  by apply @_root_.DictoHeptahedra.Shadow.wall_total <;> assumption

theorem first_cubes_meet {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) :
    placeR f '' Families.cube 0 ∩ placeR g '' Families.cube 0 =
      placeR f '' {u | u ∈ Families.cube 0 ∧ ∀ i : Fin 3, f.getD i (true, 0) ∉ g → u i = 0} :=
  by apply @_root_.DictoHeptahedra.Shadow.first_cubes_meet <;> assumption

theorem first_cubes_wall {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (i : Fin 3)
    (hi : f.getD i (true, 0) ∉ g) (hj : ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g) :
    placeR f '' Families.cube 0 ∩ placeR g '' Families.cube 0 =
      placeR f '' {u | u ∈ Families.cube 0 ∧ u i = 0} :=
  by apply @_root_.DictoHeptahedra.Shadow.first_cubes_wall <;> assumption

theorem central_face_nbr : ∀ f ∈ faces, ∀ i : Fin 3,
    (faces.filter fun g => f.getD i (true, 0) ∉ g ∧ ∀ j : Fin 3, j ≠ i → f.getD j (true, 0) ∈ g).length = 1 :=
  by apply @_root_.DictoHeptahedra.Shadow.central_face_nbr <;> assumption

theorem first_cube_private {f g : List (Bool × Fin 6)} (hf : f ∈ faces) (hg : g ∈ faces) (hfg : f ≠ g)
    {u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) : placeR f u ∉ placeR g '' Families.cube 0 :=
  by apply @_root_.DictoHeptahedra.Shadow.first_cube_private <;> assumption

theorem first_cubes_union_in_cone {f : List (Bool × Fin 6)} (hf : f ∈ faces) :
    placeR f '' {u | ∀ i, 0 ≤ u i} ∩ ⋃ g ∈ faces, placeR g '' Families.cube 0 = placeR f '' Families.cube 0 :=
  by apply @_root_.DictoHeptahedra.Shadow.first_cubes_union_in_cone <;> assumption

open MeasureTheory in
theorem prolate_det : ∀ f ∈ faces,
    |det3 (sc (f.getD 0 (true, 0))) (sc (f.getD 1 (true, 0))) (sc (f.getD 2 (true, 0)))| = 3 + √5 :=
  by apply @_root_.DictoHeptahedra.Shadow.prolate_det <;> assumption

open MeasureTheory in
theorem oblate_det : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f → |det3 (sc a) (sc c) (sc d)| = 1 + √5 :=
  by apply @_root_.DictoHeptahedra.Shadow.oblate_det <;> assumption

open MeasureTheory in
theorem prolate_oblate_ratio : (3 + √5 : ℝ) = φ * (1 + √5) :=
  by apply @_root_.DictoHeptahedra.Shadow.prolate_oblate_ratio <;> assumption

open MeasureTheory in
theorem half_cells_ne (k p q : ℕ) (hq : q ≠ 0) :
    (k : ℝ) * ((8 / 27) * (3 + √5) / 2) ≠ p * ((8 / 27) * (3 + √5)) + q * ((8 / 27) * (1 + √5)) :=
  by apply @_root_.DictoHeptahedra.Shadow.half_cells_ne <;> assumption

open MeasureTheory in
theorem volume_piece (b : Bool) (n : Fin 3 → ℤ) : volume (Families.piece b n) = ENNReal.ofReal (1 / 2) :=
  by apply @_root_.DictoHeptahedra.Shadow.volume_piece <;> assumption

open MeasureTheory in
theorem volume_prolate {f : List (Bool × Fin 6)} (hf : f ∈ faces) (n : Fin 3 → ℤ) :
    volume (placeR f '' Families.cube n) = ENNReal.ofReal ((8 / 27) * (3 + √5)) :=
  by apply @_root_.DictoHeptahedra.Shadow.volume_prolate <;> assumption

open MeasureTheory in
theorem volume_oblate : ∀ f ∈ faces, ∀ g ∈ faces, ∀ a ∈ f, ∀ b ∈ f, ∀ c ∈ f, ∀ d ∈ g,
    a ≠ b → a ∈ g → b ∈ g → c ∉ g → d ∉ f →
    volume (frame (sc a) (sc c) (sc d) '' Families.cube 0) = ENNReal.ofReal ((8 / 27) * (1 + √5)) :=
  by apply @_root_.DictoHeptahedra.Shadow.volume_oblate <;> assumption

open MeasureTheory in
theorem volume_cell {f : List (Bool × Fin 6)} (hf : f ∈ faces) (b : Bool) (n : Fin 3 → ℤ) :
    volume (placeR f '' Families.piece b n) = ENNReal.ofReal ((8 / 27) * (3 + √5) / 2) :=
  by apply @_root_.DictoHeptahedra.Shadow.volume_cell <;> assumption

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
  DictoHeptahedra.Shadow.cells_volume_ne S hS hdisj hf₀ hf hg ha hb hc hd hab hag hbg hcg hdf p q hq

theorem mirror_k {X Y Z : Fin 3 → ℝ} (hd : det3 X Y Z ≠ 0) :
    (∃ a b : ℝ, mirror X Y Z = a • X + b • Y - Z) ∧ ∀ i j k : ℝ, mirror X Y Z = i • X + j • Y + k • Z → k = -1 :=
  by apply @_root_.DictoHeptahedra.Walls.mirror_k <;> assumption

theorem platonic_mirror :
    (∀ w ∈ walls tetraTris, mirror (tetra w.1) (tetra w.2.1) (tetra w.2.2.1) = tetra w.2.2.2) ∧
    (∀ w ∈ walls octaTris, mirror (octa w.1) (octa w.2.1) (octa w.2.2.1) = octa w.2.2.2) ∧
    (∀ w ∈ walls cubeTris, mirror (cubeS 1 w.1) (cubeS 1 w.2.1) (cubeS 1 w.2.2.1) = cubeS 1 w.2.2.2) ∧
    (∀ w ∈ walls jitTris, mirror (jit ((1 + √5) / 2) w.1) (jit ((1 + √5) / 2) w.2.1) (jit ((1 + √5) / 2) w.2.2.1) =
      jit ((1 + √5) / 2) w.2.2.2) ∧
    (∀ w ∈ walls dodecaTris, mirror (dodeca w.1) (dodeca w.2.1) (dodeca w.2.2.1) = dodeca w.2.2.2) :=
  @_root_.DictoHeptahedra.Walls.platonic_mirror

theorem cuboct_fcc : ∀ t ∈ jitTris, (lat (jit 1 t.1) (jit 1 t.2.1) (jit 1 t.2.2) : Set (Fin 3 → ℝ)) = fcc :=
  @_root_.DictoHeptahedra.Walls.cuboct_fcc

theorem rd_bcc : ∀ t ∈ cubeTris, (lat (cubeS 2 t.1) (cubeS 2 t.2.1) (cubeS 2 t.2.2) : Set (Fin 3 → ℝ)) = bcc :=
  @_root_.DictoHeptahedra.Walls.rd_bcc

theorem deltahedra_closed : closed tbpTris = true ∧ closed pbpTris = true ∧ closed snubTris = true ∧
    closed ttpTris = true ∧ closed gsbTris = true :=
  @_root_.DictoHeptahedra.Walls.deltahedra_closed

theorem deltahedra_walls_count : (walls tbpTris).length = 9 ∧ (walls pbpTris).length = 15 ∧
    (walls snubTris).length = 18 ∧ (walls ttpTris).length = 21 ∧ (walls gsbTris).length = 24 :=
  @_root_.DictoHeptahedra.Walls.deltahedra_walls_count

theorem tbp_every_wall (h : ℝ) : ∀ w ∈ walls tbpTris, Tie (tbp h) w :=
  by apply @_root_.DictoHeptahedra.Walls.tbp_every_wall <;> assumption

theorem pbp_every_wall : ∀ w ∈ walls pbpTris, (w.2.1 < 5 → Tie pbp w) ∧ (5 ≤ w.2.1 → Break pbp w) :=
  @_root_.DictoHeptahedra.Walls.pbp_every_wall

theorem pbp_equator_count : ((walls pbpTris).filter (fun w => decide (w.2.1 < 5))).length = 5 :=
  @_root_.DictoHeptahedra.Walls.pbp_equator_count

theorem snub_root : ∃ t : ℝ, 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0 ∧ 1 / 2 < t ∧ t < 1 :=
  @_root_.DictoHeptahedra.Walls.snub_root

theorem snub_every_wall {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    ∀ w ∈ walls snubTris, Break (snub t) w :=
  by apply @_root_.DictoHeptahedra.Walls.snub_every_wall <;> assumption

theorem ttp_every_wall : ∀ w ∈ walls ttpTris, Break ttp w :=
  @_root_.DictoHeptahedra.Walls.ttp_every_wall

theorem gsb_every_wall : ∀ w ∈ walls gsbTris, Break gsb w :=
  @_root_.DictoHeptahedra.Walls.gsb_every_wall

theorem deltahedra_equilateral {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Equi (tbp √2) tbpTris 3 ∧ Equi pbp pbpTris ((5 - √5) / 2) ∧ Equi (snub t) snubTris (4 * t ^ 2) ∧
      Equi ttp ttpTris 12 ∧ Equi gsb gsbTris 4 :=
  by apply @_root_.DictoHeptahedra.Walls.deltahedra_equilateral <;> assumption

theorem first_cube_star (f : List (Bool × Fin 6)) :
    placeR f '' Families.cube 0 =
      {x | ∃ i : Fin 3, ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Families.cube 0, u i = 1 ∧ x = τ • placeR f u} :=
  @_root_.DictoHeptahedra.Shadow.first_cube_star f

theorem hexecontahedron_corners :
    {x | ∃ f ∈ faces, ∃ δ : Fin 3 → Bool, δ ≠ (fun _ => false) ∧ x = placeR f (fun i => if δ i then 1 else 0)} =
      {x | ∃ y ∈ rhex, x = (2 / 3 : ℝ) • y} :=
  @_root_.DictoHeptahedra.Shadow.hexecontahedron_corners

theorem rhex_card : rhex.ncard = 62 :=
  @_root_.DictoHeptahedra.Shadow.rhex_card

end DictoHeptahedra.Networks
