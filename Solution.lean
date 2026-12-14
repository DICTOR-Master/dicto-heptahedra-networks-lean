module

public import Mathlib
public import DictoHeptahedra.Seams
public import DictoHeptahedra.Families
public import DictoHeptahedra.Box
public import DictoHeptahedra.Lift

@[expose] public section

open Real DictoHeptahedra.Seams DictoHeptahedra.Families DictoHeptahedra.Lift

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

end DictoHeptahedra.Networks
