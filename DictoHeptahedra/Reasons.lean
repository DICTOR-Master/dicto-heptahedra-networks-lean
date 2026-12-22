module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Walls

@[expose] public section

/-!
# Why `k = −1`, and which lattices (DICTO, 22 Dec 2026)

Every wall of each of the five Platonic parents is a mirror plane: the far corner across the wall is the mirror image of
the near one in the plane through the centre and the wall (`platonic_mirror`, an exact check over `a + b √5` run by the
kernel); a mirror image `Z'` of `Z` is `a X + b Y − Z`, so `k = −1` (`mirror_k`). The single lattices of Theorems 2 and
2b: at `t = 1` every sector spans the face-centred cubic lattice (`cuboct_fcc`), at `s = 2` the body-centred cubic
lattice (`rd_bcc`).

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Walls

open Real Seams Tied

lemma det3_dot (X Y Z : Fin 3 → ℝ) : det3 X Y Z = Z ⬝ᵥ cross X Y := by
  simp [det3, cross, dotProduct, Fin.sum_univ_three]; ring

lemma cross_zero {X Y : Fin 3 → ℝ} (h : cross X Y ⬝ᵥ cross X Y = 0) : cross X Y = 0 := by
  have h' : (cross X Y 0) ^ 2 + (cross X Y 1) ^ 2 + (cross X Y 2) ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h
  have a := sq_nonneg (cross X Y 0); have b := sq_nonneg (cross X Y 1); have c := sq_nonneg (cross X Y 2)
  have e0 : cross X Y 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have e1 : cross X Y 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have e2 : cross X Y 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  funext m; fin_cases m
  · exact e0
  · exact e1
  · exact e2

/-- Lagrange's identity: `|n|² w − (w · n) n` lies in the plane of `X, Y`, `n = X × Y`. -/
lemma lagrange (X Y w : Fin 3 → ℝ) :
    (cross X Y ⬝ᵥ cross X Y) • w - (w ⬝ᵥ cross X Y) • cross X Y =
      ((w ⬝ᵥ X) * (Y ⬝ᵥ Y) - (w ⬝ᵥ Y) * (X ⬝ᵥ Y)) • X + ((w ⬝ᵥ Y) * (X ⬝ᵥ X) - (w ⬝ᵥ X) * (X ⬝ᵥ Y)) • Y := by
  funext m; fin_cases m <;> simp [cross, dotProduct, Fin.sum_univ_three] <;> ring

/-- **A mirror wall has `k = −1`**: the mirror image of `Z` in the plane through the centre, `X` and `Y` is
`a X + b Y − Z`, and when `X, Y, Z` are independent `−1` is its only coefficient on `Z`. -/
theorem mirror_k {X Y Z : Fin 3 → ℝ} (hd : det3 X Y Z ≠ 0) :
    (∃ a b : ℝ, mirror X Y Z = a • X + b • Y - Z) ∧ ∀ i j k : ℝ, mirror X Y Z = i • X + j • Y + k • Z → k = -1 := by
  have hn : cross X Y ⬝ᵥ cross X Y ≠ 0 := by
    intro h0; exact hd (by rw [det3_dot, cross_zero h0]; simp)
  have ex : ∃ a b : ℝ, mirror X Y Z = a • X + b • Y - Z := by
    refine ⟨2 * ((Z ⬝ᵥ X) * (Y ⬝ᵥ Y) - (Z ⬝ᵥ Y) * (X ⬝ᵥ Y)) / (cross X Y ⬝ᵥ cross X Y),
      2 * ((Z ⬝ᵥ Y) * (X ⬝ᵥ X) - (Z ⬝ᵥ X) * (X ⬝ᵥ Y)) / (cross X Y ⬝ᵥ cross X Y), ?_⟩
    have L := lagrange X Y Z
    funext m
    have Lm := congrFun L m
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at Lm ⊢
    rw [mirror]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination 2 * Lm
  refine ⟨ex, fun i j k h => ?_⟩
  obtain ⟨a, b, e⟩ := ex
  have h1 : det3 X Y (mirror X Y Z) = k * det3 X Y Z := by rw [h, det_comb3]
  have h2 : det3 X Y (mirror X Y Z) = -1 * det3 X Y Z := by
    rw [e, show a • X + b • Y - Z = a • X + b • Y + (-1 : ℝ) • Z by module, det_comb3]
  exact mul_right_cancel₀ hd (h1.symm.trans h2)

lemma mirror_of {X Y Z Z' : Fin 3 → ℝ} (hn : cross X Y ⬝ᵥ cross X Y ≠ 0) (h1 : det3 X Y (Z + Z') = 0)
    (h2 : (Z' - Z) ⬝ᵥ X = 0) (h3 : (Z' - Z) ⬝ᵥ Y = 0) : mirror X Y Z = Z' := by
  have L := lagrange X Y (Z' - Z)
  rw [h2, h3] at L
  simp only [zero_mul, sub_zero, zero_smul, add_zero, sub_dotProduct] at L
  have hd : Z ⬝ᵥ cross X Y + Z' ⬝ᵥ cross X Y = 0 := by rw [← add_dotProduct, ← det3_dot]; exact h1
  funext m
  have Lm := congrFun L m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at Lm
  rw [mirror]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (-1) * Lm - cross X Y m * hd

/-! ## The exact check over `a + b √5` -/

def dot5 (X Y : Fin 3 → Z5) : Z5 := add5 (add5 (mul5 (X 0) (Y 0)) (mul5 (X 1) (Y 1))) (mul5 (X 2) (Y 2))
def cross5 (X Y : Fin 3 → Z5) : Fin 3 → Z5 :=
  ![sub5 (mul5 (X 1) (Y 2)) (mul5 (X 2) (Y 1)), sub5 (mul5 (X 2) (Y 0)) (mul5 (X 0) (Y 2)),
    sub5 (mul5 (X 0) (Y 1)) (mul5 (X 1) (Y 0))]

lemma ev_dot (X Y : Fin 3 → Z5) : ev (dot5 X Y) = evv X ⬝ᵥ evv Y := by
  simp [dot5, evv, ev_add, ev_mul, dotProduct, Fin.sum_univ_three]
lemma evv_cross (X Y : Fin 3 → Z5) : evv (cross5 X Y) = cross (evv X) (evv Y) := by
  funext m; fin_cases m <;> simp [cross5, cross, evv, ev_sub, ev_mul]

def mirrorB (X Y Z Z' : Fin 3 → Z5) : Bool :=
  decide (norm5 (dot5 (cross5 X Y) (cross5 X Y)) ≠ 0) && decide (det5 X Y (fun i => add5 (Z i) (Z' i)) = (0, 0)) &&
    decide (dot5 (fun i => sub5 (Z' i) (Z i)) X = (0, 0)) && decide (dot5 (fun i => sub5 (Z' i) (Z i)) Y = (0, 0))

lemma mirrorB_sound {X Y Z Z' : Fin 3 → Z5} (h : mirrorB X Y Z Z' = true) :
    mirror (evv X) (evv Y) (evv Z) = evv Z' := by
  simp only [mirrorB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hN, h1⟩, h2⟩, h3⟩ := h
  have e1 := congrArg ev h1; have e2 := congrArg ev h2; have e3 := congrArg ev h3
  rw [ev_det] at e1; rw [ev_dot] at e2 e3
  have hW : evv (fun i => add5 (Z i) (Z' i)) = evv Z + evv Z' := by funext m; simp [evv, ev_add]
  have hV : evv (fun i => sub5 (Z' i) (Z i)) = evv Z' - evv Z := by funext m; simp [evv, ev_sub]
  rw [hW] at e1; rw [hV] at e2 e3
  apply mirror_of
  · rw [← evv_cross, ← ev_dot]; exact ev_ne hN
  · rw [e1]; simp [ev]
  · rw [e2]; simp [ev]
  · rw [e3]; simp [ev]

lemma mirror_smul {c : ℝ} (hc : c ≠ 0) (X Y x : Fin 3 → ℝ) : mirror (c • X) (c • Y) (c • x) = c • mirror X Y x := by
  have hcr : cross (c • X) (c • Y) = (c * c) • cross X Y := by
    funext m; fin_cases m <;> simp [cross] <;> ring
  by_cases hn : cross X Y ⬝ᵥ cross X Y = 0
  · simp [mirror, hcr, cross_zero hn]
  · rw [mirror, mirror, hcr]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub, smul_smul]
    congr 1
    congr 1
    field_simp

theorem mirror_all {n : ℕ} (T : List (Fin n × Fin n × Fin n)) (q : Fin n → Fin 3 → Z5) (D : ℕ) (hD : D ≠ 0)
    (p : Fin n → Fin 3 → ℝ) (hp : ∀ i, p i = ev3 D (q i))
    (h : (walls T).all (fun w => mirrorB (q w.1) (q w.2.1) (q w.2.2.1) (q w.2.2.2)) = true) :
    ∀ w ∈ walls T, mirror (p w.1) (p w.2.1) (p w.2.2.1) = p w.2.2.2 := by
  intro w hw
  have hw' := List.all_eq_true.mp h w hw
  simp only [hp, ev3]
  have hc : (1 / (D : ℝ)) ≠ 0 := by positivity
  rw [mirror_smul hc, mirrorB_sound hw']

/-- **Theorem 1's reason**: every wall of the tetrahedron, octahedron, cube (coned from its face centres), icosahedron
and dodecahedron (coned from its face centres) is a mirror plane: the far corner is the mirror image of the near one. -/
theorem platonic_mirror :
    (∀ w ∈ walls tetraTris, mirror (tetra w.1) (tetra w.2.1) (tetra w.2.2.1) = tetra w.2.2.2) ∧
    (∀ w ∈ walls octaTris, mirror (octa w.1) (octa w.2.1) (octa w.2.2.1) = octa w.2.2.2) ∧
    (∀ w ∈ walls cubeTris, mirror (cubeS 1 w.1) (cubeS 1 w.2.1) (cubeS 1 w.2.2.1) = cubeS 1 w.2.2.2) ∧
    (∀ w ∈ walls jitTris, mirror (jit ((1 + √5) / 2) w.1) (jit ((1 + √5) / 2) w.2.1) (jit ((1 + √5) / 2) w.2.2.1) =
      jit ((1 + √5) / 2) w.2.2.2) ∧
    (∀ w ∈ walls dodecaTris, mirror (dodeca w.1) (dodeca w.2.1) (dodeca w.2.2.1) = dodeca w.2.2.2) :=
  ⟨mirror_all tetraTris tetra5 1 one_ne_zero tetra
      (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [tetra, tetra5, ev3, evv, ev]) (by decide +kernel),
    mirror_all octaTris octa5 1 one_ne_zero octa
      (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [octa, octa5, ev3, evv, ev]) (by decide +kernel),
    mirror_all cubeTris cube5 1 one_ne_zero (cubeS 1)
      (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [cubeS, cube5, ev3, evv, ev]) (by decide +kernel),
    mirror_all jitTris ico5 2 two_ne_zero (jit ((1 + √5) / 2))
      (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [jit, ico5, ev3, evv, ev] <;> ring)
      (by decide +kernel),
    mirror_all dodecaTris dodeca5 10 (by norm_num) dodeca
      (by intro i; fin_cases i <;> funext k <;> fin_cases k <;> simp [dodeca, dodeca5, ev3, evv, ev] <;> ring)
      (by decide +kernel)⟩

/-! ## The single lattices -/

lemma lat_coe {X Y Z : Fin 3 → ℝ} (x : Fin 3 → ℝ) :
    x ∈ (lat X Y Z : Set (Fin 3 → ℝ)) ↔ ∃ a b c : ℤ, x = (a : ℝ) • X + (b : ℝ) • Y + (c : ℝ) • Z := mem_lat

lemma fcc_one : (lat ![1, 0, 1] ![0, 1, 1] ![0, -1, 1] : Set (Fin 3 → ℝ)) = fcc := by
  ext x; rw [lat_coe]; constructor
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨![a, b - c, a + b + c], ?_, ⟨a + b, by simp; ring⟩⟩
    funext m; fin_cases m <;> simp <;> ring
  · rintro ⟨n, rfl, ⟨m, hm⟩⟩
    refine ⟨n 0, m - n 0, m - n 0 - n 1, ?_⟩
    have hm' : (n 2 : ℝ) = m + m - n 0 - n 1 := by
      have : n 2 = m + m - n 0 - n 1 := by omega
      exact_mod_cast this
    funext k; fin_cases k <;> simp <;> linarith

lemma bcc_one : (lat ![2, 0, 0] ![1, 1, 1] ![1, -1, 1] : Set (Fin 3 → ℝ)) = bcc := by
  ext x; rw [lat_coe]; constructor
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨![2 * a + b + c, b - c, b + c], ?_, ?_⟩
    · funext m; fin_cases m <;> simp <;> ring
    · rcases Int.even_or_odd (b + c) with h | h
      · left; intro i; fin_cases i <;> simp
        · obtain ⟨r, hr⟩ := h; exact ⟨a + r, by omega⟩
        · obtain ⟨r, hr⟩ := h; exact ⟨r - c, by omega⟩
        · exact h
      · right; intro i; fin_cases i <;> simp
        · obtain ⟨r, hr⟩ := h; exact ⟨a + r, by omega⟩
        · obtain ⟨r, hr⟩ := h; exact ⟨r - c, by omega⟩
        · exact h
  · rintro ⟨n, rfl, h | h⟩
    · obtain ⟨p, hp⟩ := h 0; obtain ⟨q, hq⟩ := h 1; obtain ⟨r, hr⟩ := h 2
      refine ⟨p - r, q + r, r - q, ?_⟩
      funext k; fin_cases k <;> simp [hp, hq, hr] <;> ring
    · obtain ⟨p, hp⟩ := h 0; obtain ⟨q, hq⟩ := h 1; obtain ⟨r, hr⟩ := h 2
      refine ⟨p - r, q + r + 1, r - q, ?_⟩
      funext k; fin_cases k <;> simp [hp, hq, hr] <;> ring

/-- **Theorem 2's single lattice**: at `t = 1` every one of the twenty sectors spans the face-centred cubic lattice. -/
theorem cuboct_fcc : ∀ t ∈ jitTris, (lat (jit 1 t.1) (jit 1 t.2.1) (jit 1 t.2.2) : Set (Fin 3 → ℝ)) = fcc := by
  intro t ht
  rw [cuboct_one_lattice t ht (4, 0, 2) (by decide), ← fcc_one]
  congr 3

/-- **Theorem 2b's single lattice**: at `s = 2` every one of the twenty-four sectors spans the body-centred cubic
lattice. -/
theorem rd_bcc : ∀ t ∈ cubeTris, (lat (cubeS 2 t.1) (cubeS 2 t.2.1) (cubeS 2 t.2.2) : Set (Fin 3 → ℝ)) = bcc := by
  intro t ht
  rw [rd_one_lattice t ht (8, 0, 2) (by decide), ← bcc_one]
  congr 3

end DictoHeptahedra.Walls
