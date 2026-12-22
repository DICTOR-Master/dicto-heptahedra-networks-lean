module

public import Mathlib
public import DictoHeptahedra.Statement
public import DictoHeptahedra.Walls

@[expose] public section

/-!
# The seams of the non-Platonic deltahedra (DICTO, 22 Dec 2026)

The seam table of the paper for the five deltahedra that are not Platonic, wall by wall, exactly. Each solid is a closed
surface of equilateral triangles (`deltahedra_closed`, `deltahedra_equilateral`) with 9, 15, 18, 21 and 24 walls
(`deltahedra_walls_count`). The triangular bipyramid: the lattice continues across all 9 walls, at any height
(`tbp_every_wall`). The pentagonal bipyramid: across the 5 equator walls it continues, and every other wall is a seam
both ways, the far corners adding up to `(√5 − 1)/2 = 1/φ` times the shared corner (`pbp_every_wall`,
`pbp_equator_count`). The snub disphenoid, the triaugmented triangular prism and the gyroelongated square bipyramid:
every wall is a seam both ways (`snub_every_wall`, `ttp_every_wall`, `gsb_every_wall`); a few representative walls are
decided by bounding the only possible whole coefficient strictly between two consecutive whole numbers, and the
symmetries of each solid (orthogonal matrices, checked exactly) carry them to every other wall.

With Claude (Anthropic).
-/

namespace DictoHeptahedra.Walls

open Real Seams Tied

/-! ## Tools -/

/-- `n P = a` has no whole solution `n` when `a` lies strictly between `m P` and `(m + 1) P`. -/
lemma ne_of_between {P a : ℝ} (m : ℤ) (hP : 0 < P) (h0 : m * P < a) (h1 : a < (m + 1) * P) (n : ℤ) :
    (n : ℝ) * P ≠ a := by
  intro h
  rcases le_or_gt n m with h' | h'
  · have : (n : ℝ) ≤ m := by exact_mod_cast h'
    nlinarith
  · have h'' : m + 1 ≤ n := by omega
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h''
    nlinarith

lemma s2sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
lemma s3sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
lemma q5sq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
lemma s2cu : √2 ^ 3 = 2 * √2 := by rw [pow_succ, s2sq]
lemma s3cu : √3 ^ 3 = 3 * √3 := by rw [pow_succ, s3sq]
lemma s5cu : √5 ^ 3 = 5 * √5 := by rw [pow_succ, q5sq]
lemma s2q : √2 ^ 4 = (4 : ℝ) := by rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, s2sq]; norm_num
lemma s3q : √3 ^ 4 = (9 : ℝ) := by rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, s3sq]; norm_num
lemma s5q : √5 ^ 4 = (25 : ℝ) := by rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, q5sq]; norm_num
lemma s6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
lemma s2b : 1.41 < √2 ∧ √2 < 1.42 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
lemma s3b : 1.73 < √3 ∧ √3 < 1.74 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
lemma s6b : 2.44 < √6 ∧ √6 < 2.45 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
lemma s5b : 2.23 < √5 ∧ √5 < 2.24 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
lemma gq2 : gsbQ ^ 2 = √2 / 2 := Real.sq_sqrt (by positivity)
lemma gqb : 0.8 < gsbQ ∧ gsbQ < 0.85 := by
  have := s2b
  exact ⟨by rw [gsbQ, Real.lt_sqrt (by norm_num)]; linarith, by rw [gsbQ, Real.sqrt_lt' (by norm_num)]; linarith⟩

lemma pS2 : √(10 + √5 * 2) ^ 2 = 10 + √5 * 2 := Real.sq_sqrt (by positivity)

macro "RAD" : tactic => `(tactic| (ring_nf; try simp only [s2sq, s3sq, q5sq, s2cu, s3cu, s5cu, s2q, s3q, s5q, gq2, pS2]; try ring_nf; try simp only [s2sq, s3sq, q5sq, s2cu, s3cu, s5cu, s2q, s3q, s5q, gq2, pS2]; try ring_nf))

/-! ## The snub disphenoid: four representative walls -/

lemma snub_facts {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    3 / 4 < t ∧ t < 4 / 5 ∧ 0 < snubS t ∧ snubS t ^ 2 = t ^ 2 - 1 / 2 ∧ snubR t = snubS t * (8 * t ^ 2 - 1) := by
  have t1 : 3 / 4 < t := by
    by_contra h; have h := not_lt.mp h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h)) (show (0 : ℝ) ≤ t + 3 / 4 by linarith)]
  have t2 : t < 4 / 5 := by
    by_contra h; have h := not_lt.mp h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)) (show (0 : ℝ) ≤ t by linarith),
      mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ t by linarith)]
  have hp : 0 < t ^ 2 - 1 / 2 := by nlinarith
  refine ⟨t1, t2, Real.sqrt_pos.2 hp, Real.sq_sqrt hp.le, ?_⟩
  rw [snubR]; congr 1; linarith

lemma snub_r0 {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Brk (snub t 0) (snub t 7) (snub t 1) (snub t 4) := by
  obtain ⟨t1, t2, hs, -, hr⟩ := snub_facts ht h1 h2
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : (1 : ℝ) = i * t + k * -t := by simpa [snub] using congrFun e 0
    refine ne_of_between 1 (P := t) (a := 1) (by linarith) (by push_cast; linarith) (by push_cast; linarith) (i - k) ?_
    push_cast; linear_combination -e0
  · rintro ⟨i, j, k, e⟩
    have e0 : -t = i * t + k * 1 := by simpa [snub] using congrFun e 0
    have e1 : snubR t = i * snubR t + j * snubS t + k * -snubS t := by simpa [snub] using congrFun e 1
    have e2 : (0 : ℝ) = j * -1 := by simpa [snub] using congrFun e 2
    rw [hr] at e1
    refine ne_of_between 0 (P := snubS t * (8 * t ^ 2 - 1 + t)) (a := snubS t * (8 * t ^ 2 - 1 - t)) (by nlinarith) ?_ ?_ i ?_
    · push_cast; nlinarith
    · push_cast; nlinarith
    · linear_combination (-1) * e1 - snubS t * e0 - snubS t * e2

lemma snub_r1 {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Brk (snub t 1) (snub t 5) (snub t 6) (snub t 7) := by
  obtain ⟨t1, t2, hs, -, hr⟩ := snub_facts ht h1 h2
  have hP : 0 < snubS t * (8 * t ^ 2 - 1 + t) := by nlinarith
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * -t + j * -1 := by simpa [snub] using congrFun e 0
    have e1 : snubS t = i * snubR t + j * -snubS t + k * snubS t := by simpa [snub] using congrFun e 1
    have e2 : (-1 : ℝ) = k := by simpa [snub] using congrFun e 2
    rw [hr] at e1
    refine ne_of_between 0 (a := 2 * snubS t) hP (by push_cast; nlinarith) (by push_cast; nlinarith) i ?_
    linear_combination (-1) * e1 + snubS t * e2 + snubS t * e0
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * -t + j * -1 := by simpa [snub] using congrFun e 0
    have e1 : snubS t = i * snubR t + j * -snubS t + k * snubS t := by simpa [snub] using congrFun e 1
    have e2 : (1 : ℝ) = k * -1 := by simpa [snub] using congrFun e 2
    rw [hr] at e1
    refine ne_of_between 0 (a := 2 * snubS t) hP (by push_cast; nlinarith) (by push_cast; nlinarith) i ?_
    linear_combination (-1) * e1 - snubS t * e2 + snubS t * e0

lemma snub_r2 {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Brk (snub t 5) (snub t 6) (snub t 1) (snub t 2) := by
  obtain ⟨t1, t2, -, -, -⟩ := snub_facts ht h1 h2
  constructor
  · rintro ⟨i, j, k, e⟩
    have e2 : t = j := by simpa [snub] using congrFun e 2
    exact ne_of_between 0 (a := t) one_pos (by push_cast; linarith) (by push_cast; linarith) j (by linear_combination -e2)
  · rintro ⟨i, j, k, e⟩
    have e0 : -t = i * -1 := by simpa [snub] using congrFun e 0
    exact ne_of_between 0 (a := t) one_pos (by push_cast; linarith) (by push_cast; linarith) i (by linear_combination e0)

lemma snub_r3 {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Brk (snub t 0) (snub t 1) (snub t 6) (snub t 7) := by
  obtain ⟨t1, t2, hs, -, hr⟩ := snub_facts ht h1 h2
  have hP : 0 < 2 * snubS t * (8 * t ^ 2 - 1) := by nlinarith
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * t + j * -t := by simpa [snub] using congrFun e 0
    have e1 : snubS t = i * snubR t + j * snubR t + k * snubS t := by simpa [snub] using congrFun e 1
    have e2 : (-1 : ℝ) = k := by simpa [snub] using congrFun e 2
    have hij : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * t = 0 := by linear_combination -e0
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [hr, ← hij] at e1
    refine ne_of_between 0 (a := 2 * snubS t) hP (by push_cast; nlinarith) (by push_cast; nlinarith) i ?_
    linear_combination (-1) * e1 + snubS t * e2
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * t + j * -t := by simpa [snub] using congrFun e 0
    have e1 : snubS t = i * snubR t + j * snubR t + k * snubS t := by simpa [snub] using congrFun e 1
    have e2 : (1 : ℝ) = k * -1 := by simpa [snub] using congrFun e 2
    have hij : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * t = 0 := by linear_combination -e0
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [hr, ← hij] at e1
    refine ne_of_between 0 (a := 2 * snubS t) hP (by push_cast; nlinarith) (by push_cast; nlinarith) i ?_
    linear_combination (-1) * e1 - snubS t * e2

/-! ## The triaugmented triangular prism: three representative walls -/

lemma r3ne : √3 ≠ 0 := by positivity
lemma r2ne : √2 ≠ 0 := by positivity

lemma ttp_r0 : Brk (ttp 0) (ttp 8) (ttp 1) (ttp 4) := by
  have b2 := s2b; have b3 := s3b
  have hP : 0 < √3 + 3 * √2 := by positivity
  constructor
  · rintro ⟨i, j, k, e⟩
    have e1 : -√3 = j * -((√3 + 3 * √2) / 2) := by simpa [ttp] using congrFun e 1
    exact ne_of_between 0 hP (by push_cast; linarith) (by push_cast; linarith) j (a := 2 * √3)
      (by linear_combination 2 * e1)
  · rintro ⟨i, j, k, e⟩
    have e0 : (2 : ℝ) = i * 2 + j * ((1 + √6) / 2) + k * -1 := by simpa [ttp] using congrFun e 0
    have e1 : (0 : ℝ) = j * -((√3 + 3 * √2) / 2) + k * -√3 := by simpa [ttp] using congrFun e 1
    have e2 : -√3 = i * √3 + k * √3 := by simpa [ttp] using congrFun e 2
    have hi : (i : ℝ) = -1 - k := by
      have : ((i : ℝ) + k + 1) * √3 = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    rw [s6] at e0
    have hA : (j : ℝ) * ((1 + √2 * √3) / 2) = 4 + 3 * k := by linear_combination -e0 - 2 * hi
    have hB : (j : ℝ) * ((√3 + 3 * √2) / 2) = -k * √3 := by linear_combination e1
    have hk : (k : ℝ) = -1 := by
      have : (4 + 4 * (k : ℝ)) * √3 = 0 := by
        linear_combination (-√3) * hA + hB + (j * √2 / 2) * s3sq
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    rw [hk] at hB
    exact ne_of_between 0 hP (by push_cast; linarith) (by push_cast; linarith) j (a := 2 * √3)
      (by linear_combination 2 * hB)

lemma ttp_r1 : Brk (ttp 2) (ttp 4) (ttp 0) (ttp 7) := by
  have b6 := s6b
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : -1 - √6 = i * -1 + j * -1 + k * 2 := by simpa [ttp] using congrFun e 0
    have e1 : (0 : ℝ) = i * √3 + j * -√3 := by simpa [ttp] using congrFun e 1
    have e2 : (0 : ℝ) = i * √3 + j * √3 + k * √3 := by simpa [ttp] using congrFun e 2
    have h1 : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * √3 = 0 := by linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    have h2 : (k : ℝ) = -i - j := by
      have : ((i : ℝ) + j + k) * √3 = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    exact ne_of_between 0 (by norm_num : (0 : ℝ) < 6) (by push_cast; linarith) (by push_cast; linarith) i
      (a := 1 + √6) (by linear_combination e0 + 3 * h1 + 2 * h2)
  · rintro ⟨i, j, k, e⟩
    have e1 : (0 : ℝ) = i * √3 + j * -√3 := by simpa [ttp] using congrFun e 1
    have e2 : √3 = i * √3 + j * √3 := by simpa [ttp] using congrFun e 2
    have h1 : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * √3 = 0 := by linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    have h3 : (i : ℝ) + j = 1 := by
      have : ((i : ℝ) + j - 1) * √3 = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    exact ne_of_between 0 (by norm_num : (0 : ℝ) < 2) (by push_cast; linarith) (by push_cast; linarith) i
      (a := 1) (by linear_combination h3 + h1)

lemma ttp_r2 : Brk (ttp 2) (ttp 3) (ttp 7) (ttp 6) := by
  have b2 := s2b; have b3 := s3b; have b6 := s6b
  constructor
  · rintro ⟨i, j, k, e⟩
    have e1 : (√3 + 3 * √2) / 2 = i * √3 + j * √3 := by simpa [ttp] using congrFun e 1
    have e2 : (0 : ℝ) = i * √3 + j * -√3 := by simpa [ttp] using congrFun e 2
    have h1 : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * √3 = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    exact ne_of_between 0 (by positivity : (0 : ℝ) < 4 * √3) (by push_cast; linarith) (by push_cast; linarith) i
      (a := √3 + 3 * √2) (by linear_combination -2 * e1 + 2 * √3 * h1)
  · rintro ⟨i, j, k, e⟩
    have e0 : -1 - √6 = i * -1 + j * -1 + k * ((1 + √6) / 2) := by simpa [ttp] using congrFun e 0
    have e1 : (0 : ℝ) = i * √3 + j * √3 + k * ((√3 + 3 * √2) / 2) := by simpa [ttp] using congrFun e 1
    have e2 : (0 : ℝ) = i * √3 + j * -√3 := by simpa [ttp] using congrFun e 2
    have h1 : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * √3 = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    rw [s6] at e0
    have hk : (k : ℝ) * ((1 + √2 * √3) / 2) = -2 * i := by
      have : ((k : ℝ) * ((1 + √2 * √3) / 2) + 2 * i) * √3 = 0 := by
        linear_combination -e1 + √3 * h1 + (k * √2 / 2) * s3sq
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r3ne
    rw [← s6] at e0 hk
    exact ne_of_between 0 (by norm_num : (0 : ℝ) < 4) (by push_cast; linarith) (by push_cast; linarith) i
      (a := 1 + √6) (by linear_combination e0 + h1 + hk)

/-! ## The gyroelongated square bipyramid: three representative walls -/

lemma gsb_r0 : Brk (gsb 1) (gsb 2) (gsb 8) (gsb 5) := by
  have b2 := s2b; have bq := gqb
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : (-1 : ℝ) = j * -√2 := by simpa [gsb] using congrFun e 0
    exact ne_of_between 0 (by positivity : (0 : ℝ) < √2) (by push_cast; linarith) (by push_cast; linarith) j
      (a := 1) (by linear_combination e0)
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = j * -√2 + k * -1 := by simpa [gsb] using congrFun e 0
    have e1 : (0 : ℝ) = i * √2 + k * 1 := by simpa [gsb] using congrFun e 1
    have e2 : gsbQ + √2 = i * gsbQ + j * gsbQ + k * -gsbQ := by simpa [gsb] using congrFun e 2
    have h1 : (i : ℝ) = j := by
      have : ((i : ℝ) - j) * √2 = 0 := by linear_combination -e0 - e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r2ne
    exact ne_of_between 0 (by nlinarith : (0 : ℝ) < gsbQ * (2 + √2)) (by push_cast; nlinarith)
      (by push_cast; nlinarith) i (a := gsbQ + √2) (by linear_combination -e2 + gsbQ * h1 - gsbQ * e1)

lemma gsb_r1 : Brk (gsb 2) (gsb 8) (gsb 1) (gsb 3) := by
  have b2 := s2b; have bq := gqb
  have hP : (0 : ℝ) < gsbQ + √2 := by linarith
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * -√2 := by simpa [gsb] using congrFun e 0
    have e1 : -√2 = k * √2 := by simpa [gsb] using congrFun e 1
    have e2 : gsbQ = i * gsbQ + j * (gsbQ + √2) + k * gsbQ := by simpa [gsb] using congrFun e 2
    have hi : (i : ℝ) = 0 := by
      have : (i : ℝ) * √2 = 0 := by linear_combination e0
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h r2ne
    have hk : (k : ℝ) = -1 := by
      have : ((k : ℝ) + 1) * √2 = 0 := by linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r2ne
    exact ne_of_between 0 hP (by push_cast; linarith) (by push_cast; linarith) j (a := 2 * gsbQ)
      (by linear_combination -e2 - gsbQ * hi - gsbQ * hk)
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * -√2 := by simpa [gsb] using congrFun e 0
    have e1 : √2 = k * -√2 := by simpa [gsb] using congrFun e 1
    have e2 : gsbQ = i * gsbQ + j * (gsbQ + √2) + k * gsbQ := by simpa [gsb] using congrFun e 2
    have hi : (i : ℝ) = 0 := by
      have : (i : ℝ) * √2 = 0 := by linear_combination e0
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h r2ne
    have hk : (k : ℝ) = -1 := by
      have : ((k : ℝ) + 1) * √2 = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h r2ne
    exact ne_of_between 0 hP (by push_cast; linarith) (by push_cast; linarith) j (a := 2 * gsbQ)
      (by linear_combination -e2 - gsbQ * hi - gsbQ * hk)

lemma gsb_r2 : Brk (gsb 0) (gsb 7) (gsb 4) (gsb 3) := by
  have b2 := s2b; have bq := gqb
  constructor
  · rintro ⟨i, j, k, e⟩
    have e0 : (0 : ℝ) = i * √2 + j * 1 + k * 1 := by simpa [gsb] using congrFun e 0
    have e2 : gsbQ = i * gsbQ + j * -gsbQ + k * -gsbQ := by simpa [gsb] using congrFun e 2
    have h3 : (i : ℝ) - j - k = 1 := by
      have : ((i : ℝ) - j - k - 1) * gsbQ = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    exact ne_of_between 0 (by positivity : (0 : ℝ) < 1 + √2) (by push_cast; linarith) (by push_cast; linarith) i
      (a := 1) (by linear_combination h3 - e0)
  · rintro ⟨i, j, k, e⟩
    have e0 : (1 : ℝ) = i * √2 + j * 1 := by simpa [gsb] using congrFun e 0
    have e1 : (1 : ℝ) = j * -1 + k * -√2 := by simpa [gsb] using congrFun e 1
    exact ne_of_between 1 (by positivity : (0 : ℝ) < √2) (by push_cast; linarith) (by push_cast; linarith) (i - k)
      (a := 2) (by push_cast; linear_combination -e0 - e1)

/-! ## Symmetries carry walls -/

lemma seam_mat (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.transpose * M = 1) {X Y Z Z' : Fin 3 → ℝ} (h : Seam X Y Z Z') :
    Seam (M.mulVec X) (M.mulVec Y) (M.mulVec Z) (M.mulVec Z') := by
  rintro ⟨i, j, k, e⟩; apply h; refine ⟨i, j, k, ?_⟩
  have := congrArg (fun v => M.transpose.mulVec v) e
  simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM] using this

lemma brk_mat (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.transpose * M = 1) {X Y Z Z' A B C E : Fin 3 → ℝ} (h : Brk X Y Z Z')
    (hA : M.mulVec X = A) (hB : M.mulVec Y = B) (hC : M.mulVec Z = C) (hE : M.mulVec Z' = E) : Brk A B C E := by
  subst hA hB hC hE; exact ⟨seam_mat M hM h.1, seam_mat M hM h.2⟩

/-- the symmetries of the snub disphenoid (signed permutations) -/
def snubG : Fin 8 → Matrix (Fin 3) (Fin 3) ℝ := ![!![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![1, 0, 0; 0, 1, 0; 0, 0, -1],
  !![0, 0, 1; 0, -1, 0; 1, 0, 0],
  !![-1, 0, 0; 0, 1, 0; 0, 0, -1],
  !![0, 0, 1; 0, -1, 0; -1, 0, 0],
  !![0, 0, -1; 0, -1, 0; 1, 0, 0],
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]]

/-- the symmetries of the triaugmented triangular prism -/
noncomputable def ttpG : Fin 12 → Matrix (Fin 3) (Fin 3) ℝ := ![!![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![-1/2, -(√3/2), 0; √3/2, -1/2, 0; 0, 0, 1],
  !![1, 0, 0; 0, -1, 0; 0, 0, 1],
  !![1, 0, 0; 0, 1, 0; 0, 0, -1],
  !![-1/2, √3/2, 0; -(√3/2), -1/2, 0; 0, 0, 1],
  !![-1/2, -(√3/2), 0; -(√3/2), 1/2, 0; 0, 0, 1],
  !![-1/2, -(√3/2), 0; √3/2, -1/2, 0; 0, 0, -1],
  !![-1/2, √3/2, 0; √3/2, 1/2, 0; 0, 0, 1],
  !![1, 0, 0; 0, -1, 0; 0, 0, -1],
  !![-1/2, √3/2, 0; -(√3/2), -1/2, 0; 0, 0, -1],
  !![-1/2, -(√3/2), 0; -(√3/2), 1/2, 0; 0, 0, -1],
  !![-1/2, √3/2, 0; √3/2, 1/2, 0; 0, 0, -1]]

/-- the symmetries of the gyroelongated square bipyramid -/
noncomputable def gsbG : Fin 16 → Matrix (Fin 3) (Fin 3) ℝ := ![!![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![0, -1, 0; 1, 0, 0; 0, 0, 1],
  !![0, 1, 0; 1, 0, 0; 0, 0, 1],
  !![√2/2, -(√2/2), 0; √2/2, √2/2, 0; 0, 0, -1],
  !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
  !![1, 0, 0; 0, -1, 0; 0, 0, 1],
  !![-(√2/2), -(√2/2), 0; √2/2, -(√2/2), 0; 0, 0, -1],
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![-(√2/2), √2/2, 0; √2/2, √2/2, 0; 0, 0, -1],
  !![√2/2, √2/2, 0; √2/2, -(√2/2), 0; 0, 0, -1],
  !![0, 1, 0; -1, 0, 0; 0, 0, 1],
  !![0, -1, 0; -1, 0, 0; 0, 0, 1],
  !![-(√2/2), √2/2, 0; -(√2/2), -(√2/2), 0; 0, 0, -1],
  !![√2/2, -(√2/2), 0; -(√2/2), -(√2/2), 0; 0, 0, -1],
  !![-(√2/2), -(√2/2), 0; -(√2/2), √2/2, 0; 0, 0, -1],
  !![√2/2, √2/2, 0; -(√2/2), √2/2, 0; 0, 0, -1]]

macro "MI" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [snubG, ttpG, gsbG, Matrix.mul_apply, Fin.sum_univ_three] <;> RAD))
macro "MV" : tactic => `(tactic| (funext k; fin_cases k <;> simp [snubG, snub, ttpG, ttp, gsbG, gsb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, s6] <;> RAD))

lemma snubG_inv : ∀ g, (snubG g).transpose * snubG g = 1 := by intro g; fin_cases g <;> MI
lemma ttpG_inv : ∀ g, (ttpG g).transpose * ttpG g = 1 := by intro g; fin_cases g <;> MI
lemma gsbG_inv : ∀ g, (gsbG g).transpose * gsbG g = 1 := by intro g; fin_cases g <;> MI

set_option maxHeartbeats 4000000 in
/-- **The snub disphenoid**: every one of its 18 walls is a seam both ways. -/
theorem snub_every_wall {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    ∀ w ∈ walls snubTris, Break (snub t) w := by
  have r0 := snub_r0 ht h1 h2; have r1 := snub_r1 ht h1 h2; have r2 := snub_r2 ht h1 h2; have r3 := snub_r3 ht h1 h2
  have hW : walls snubTris = [(0, 7, 1, 4), (1, 5, 6, 7), (5, 6, 1, 2), (1, 6, 0, 5), (0, 1, 6, 7), (1, 7, 5, 0), (2, 3, 4, 5), (3, 4, 2, 7), (2, 4, 6, 3), (4, 6, 2, 0), (2, 5, 3, 6), (2, 6, 5, 4), (3, 5, 7, 2), (5, 7, 3, 1), (3, 7, 4, 5), (0, 6, 4, 1), (0, 4, 7, 6), (4, 7, 0, 3)] := by decide +kernel
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact brk_mat (snubG 0) (snubG_inv 0) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (snubG 0) (snubG_inv 0) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (snubG 0) (snubG_inv 0) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (snubG 4) (snubG_inv 4) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (snubG 0) (snubG_inv 0) r3 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (snubG 1) (snubG_inv 1) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (snubG 3) (snubG_inv 3) r3 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (snubG 7) (snubG_inv 7) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (snubG 6) (snubG_inv 6) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (snubG 1) (snubG_inv 1) r2 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (snubG 3) (snubG_inv 3) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (snubG 5) (snubG_inv 5) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (snubG 5) (snubG_inv 5) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (snubG 2) (snubG_inv 2) r2 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (snubG 3) (snubG_inv 3) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (snubG 2) (snubG_inv 2) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (snubG 1) (snubG_inv 1) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_xy (brk_zz (brk_mat (snubG 3) (snubG_inv 3) r2 (by MV) (by MV) (by MV) (by MV)))

set_option maxHeartbeats 4000000 in
/-- **The triaugmented triangular prism**: every one of its 21 walls is a seam both ways. -/
theorem ttp_every_wall : ∀ w ∈ walls ttpTris, Break ttp w := by
  have r0 := ttp_r0; have r1 := ttp_r1; have r2 := ttp_r2
  have hW : walls ttpTris = [(0, 8, 1, 4), (0, 6, 2, 1), (2, 4, 0, 7), (0, 2, 4, 6), (2, 7, 4, 3), (1, 5, 3, 8), (2, 6, 3, 0), (3, 5, 7, 1), (5, 7, 3, 4), (3, 6, 1, 2), (1, 3, 6, 5), (3, 7, 2, 5), (2, 3, 7, 6), (4, 8, 0, 5), (0, 4, 8, 2), (1, 8, 5, 0), (4, 7, 5, 2), (5, 8, 4, 1), (4, 5, 8, 7), (0, 1, 6, 8), (1, 6, 0, 3)] := by decide +kernel
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact brk_mat (ttpG 0) (ttpG_inv 0) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (ttpG 2) (ttpG_inv 2) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (ttpG 0) (ttpG_inv 0) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (ttpG 4) (ttpG_inv 4) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (ttpG 7) (ttpG_inv 7) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_xy (brk_mat (ttpG 6) (ttpG_inv 6) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (ttpG 1) (ttpG_inv 1) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (ttpG 3) (ttpG_inv 3) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (ttpG 9) (ttpG_inv 9) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (ttpG 6) (ttpG_inv 6) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (ttpG 9) (ttpG_inv 9) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (ttpG 11) (ttpG_inv 11) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (ttpG 0) (ttpG_inv 0) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (ttpG 5) (ttpG_inv 5) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_xy (brk_zz (brk_mat (ttpG 1) (ttpG_inv 1) r1 (by MV) (by MV) (by MV) (by MV)))
  · exact brk_zz (brk_mat (ttpG 3) (ttpG_inv 3) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (ttpG 4) (ttpG_inv 4) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (ttpG 10) (ttpG_inv 10) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (ttpG 1) (ttpG_inv 1) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (ttpG 4) (ttpG_inv 4) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (ttpG 8) (ttpG_inv 8) r0 (by MV) (by MV) (by MV) (by MV)

set_option maxHeartbeats 4000000 in
/-- **The gyroelongated square bipyramid**: every one of its 24 walls is a seam both ways. -/
theorem gsb_every_wall : ∀ w ∈ walls gsbTris, Break gsb w := by
  have r0 := gsb_r0; have r1 := gsb_r1; have r2 := gsb_r2
  have hW : walls gsbTris = [(1, 2, 8, 5), (2, 8, 1, 3), (1, 8, 0, 2), (0, 1, 8, 4), (0, 7, 4, 3), (0, 4, 1, 7), (4, 7, 9, 0), (7, 9, 4, 6), (1, 4, 5, 0), (4, 5, 1, 9), (1, 5, 2, 4), (4, 9, 5, 7), (5, 6, 2, 9), (2, 5, 6, 1), (5, 9, 6, 4), (2, 6, 3, 5), (0, 3, 7, 8), (3, 7, 0, 6), (3, 6, 7, 2), (6, 7, 3, 9), (6, 9, 7, 5), (2, 3, 8, 6), (3, 8, 2, 0), (0, 8, 3, 1)] := by decide +kernel
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact brk_mat (gsbG 0) (gsbG_inv 0) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (gsbG 0) (gsbG_inv 0) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (gsbG 10) (gsbG_inv 10) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_xy (brk_mat (gsbG 7) (gsbG_inv 7) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (gsbG 0) (gsbG_inv 0) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_xy (brk_mat (gsbG 3) (gsbG_inv 3) r2 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (gsbG 8) (gsbG_inv 8) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (gsbG 6) (gsbG_inv 6) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (gsbG 1) (gsbG_inv 1) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_xy (brk_zz (brk_mat (gsbG 14) (gsbG_inv 14) r0 (by MV) (by MV) (by MV) (by MV)))
  · exact brk_zz (brk_mat (gsbG 2) (gsbG_inv 2) r2 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (gsbG 12) (gsbG_inv 12) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (gsbG 3) (gsbG_inv 3) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (gsbG 4) (gsbG_inv 4) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (gsbG 13) (gsbG_inv 13) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (gsbG 7) (gsbG_inv 7) r2 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (gsbG 2) (gsbG_inv 2) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (gsbG 11) (gsbG_inv 11) r2 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (gsbG 10) (gsbG_inv 10) r2 (by MV) (by MV) (by MV) (by MV)
  · exact brk_zz (brk_mat (gsbG 6) (gsbG_inv 6) r0 (by MV) (by MV) (by MV) (by MV))
  · exact brk_zz (brk_mat (gsbG 3) (gsbG_inv 3) r1 (by MV) (by MV) (by MV) (by MV))
  · exact brk_mat (gsbG 1) (gsbG_inv 1) r0 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (gsbG 1) (gsbG_inv 1) r1 (by MV) (by MV) (by MV) (by MV)
  · exact brk_mat (gsbG 4) (gsbG_inv 4) r1 (by MV) (by MV) (by MV) (by MV)

/-! ## The bipyramids -/

lemma tie_of {n : ℕ} {p : Fin n → Fin 3 → ℝ} {a b c d : Fin n} (i j : ℤ)
    (h : p d = (i : ℝ) • p a + (j : ℝ) • p b - p c) : Tie p (a, b, c, d) := ⟨i, j, h⟩

/-- **The triangular bipyramid, at any height**: the lattice continues across every one of its 9 walls. -/
theorem tbp_every_wall (h : ℝ) : ∀ w ∈ walls tbpTris, Tie (tbp h) w := by
  have hW : walls tbpTris = [(0, 1, 3, 4), (1, 3, 0, 2), (1, 2, 3, 4), (2, 3, 1, 0), (0, 3, 2, 1), (0, 2, 4, 3),
    (2, 4, 0, 1), (0, 4, 1, 2), (1, 4, 2, 0)] := by decide +kernel
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tie_of 0 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of (-1) 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of 0 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of (-1) 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of (-1) 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of 0 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of (-1) 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of (-1) 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)
  · exact tie_of (-1) 0 (by funext k; fin_cases k <;> simp [tbp] <;> ring)

lemma pb_key : √(10 - 2 * √5) = (√5 - 1) / 2 * √(10 + 2 * √5) := by
  have h1 : (1 : ℝ) ≤ √5 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hp : (0 : ℝ) ≤ 10 + 2 * √5 := by positivity
  rw [← Real.sqrt_sq (show 0 ≤ (√5 - 1) / 2 by linarith), ← Real.sqrt_mul (by positivity)]
  congr 1
  linear_combination (-(2 * √5 + 6) / 4) * q5sq

lemma pb_S : √(10 + 2 * √5) ^ 2 = 10 + 2 * √5 := Real.sq_sqrt (by positivity)

lemma brk_sum {X Y Z Z' : Fin 3 → ℝ} {l : ℝ} (h : Z + Z' = l • X) (hd : det3 X Y Z ≠ 0) (h0 : 0 < l) (h1 : l < 1) :
    Brk X Y Z Z' := by
  have he : Z' = l • X + (0 : ℝ) • Y + (-1 : ℝ) • Z := by rw [← h]; module
  have he' : Z = l • X + (0 : ℝ) • Y + (-1 : ℝ) • Z' := by rw [eq_sub_of_add_eq' h]; module
  have hd' : det3 X Y Z' ≠ 0 := by rw [he, det_comb3]; simpa using hd
  constructor
  · rintro ⟨i, j, k, e⟩
    have a1 : det3 Z' Y Z = i * det3 X Y Z := by rw [e, det_comb1]
    have a2 : det3 Z' Y Z = l * det3 X Y Z := by rw [he, det_comb1]
    exact ne_of_between 0 (P := 1) (a := l) one_pos (by simpa using h0) (by simpa using h1) i
      (by rw [mul_one]; exact mul_right_cancel₀ hd (a1.symm.trans a2))
  · rintro ⟨i, j, k, e⟩
    have a1 : det3 Z Y Z' = i * det3 X Y Z' := by rw [e, det_comb1]
    have a2 : det3 Z Y Z' = l * det3 X Y Z' := by rw [he', det_comb1]
    exact ne_of_between 0 (P := 1) (a := l) one_pos (by simpa using h0) (by simpa using h1) i
      (by rw [mul_one]; exact mul_right_cancel₀ hd' (a1.symm.trans a2))

macro "PS" : tactic => `(tactic| (funext k; fin_cases k <;> simp [pbp, pb_key] <;> RAD))
lemma s5gt1 : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma pT : 0 < √(10 + √5 * 2) := Real.sqrt_pos.2 (by positivity)
lemma pT5 : 0 < √5 * √(10 + √5 * 2) - √(10 + √5 * 2) := by nlinarith [pT, s5gt1]

macro "PD" : tactic => `(tactic| (simp [det3, pbp, pb_key]; ring_nf; first
  | exact ⟨by linarith [s5gt1], pT.ne'⟩
  | exact ⟨pT.ne', by linarith [s5gt1]⟩
  | (intro H; simp only [q5sq, s5cu] at H; ring_nf at H; linarith [pT5])))

/-- **The regular pentagonal bipyramid**: the lattice continues across its 5 equator walls, and every other wall (10)
is a seam both ways (the coefficient `(√5 − 1)/2 = 1/φ`). -/
theorem pbp_every_wall : ∀ w ∈ walls pbpTris, (w.2.1 < 5 → Tie pbp w) ∧ (5 ≤ w.2.1 → Break pbp w) := by
  have hW : walls pbpTris = [(0, 6, 1, 4), (1, 2, 5, 6), (2, 5, 1, 3), (1, 5, 0, 2), (0, 1, 5, 6), (1, 6, 2, 0),
    (2, 6, 3, 1), (3, 4, 5, 6), (4, 5, 3, 0), (3, 5, 2, 4), (2, 3, 5, 6), (3, 6, 4, 2), (0, 5, 4, 1), (0, 4, 6, 5),
    (4, 6, 0, 3)] := by decide +kernel
  have b5 := s5b
  have hS : 0 < √(10 + 2 * √5) := Real.sqrt_pos.2 (by positivity)
  have hT : 0 < √(10 + √5 * 2) := by rw [mul_comm]; exact hS
  have hT5 := mul_pos (show (0 : ℝ) < √5 - 1 by linarith) hT
  intro w hw
  rw [hW] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun _ => tie_of 0 0 (by funext k; fin_cases k <;> simp [pbp] <;> ring), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun _ => tie_of 0 0 (by funext k; fin_cases k <;> simp [pbp] <;> ring), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun _ => tie_of 0 0 (by funext k; fin_cases k <;> simp [pbp] <;> ring), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun _ => tie_of 0 0 (by funext k; fin_cases k <;> simp [pbp] <;> ring), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩
  · exact ⟨fun _ => tie_of 0 0 (by funext k; fin_cases k <;> simp [pbp] <;> ring), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => brk_sum (l := (√5 - 1) / 2) (by PS) (by PD) (by linarith) (by linarith)⟩

theorem pbp_equator_count : ((walls pbpTris).filter (fun w => decide (w.2.1 < 5))).length = 5 := by decide +kernel

/-! ## Counts, the root, and equal edges -/

theorem deltahedra_closed : closed tbpTris = true ∧ closed pbpTris = true ∧ closed snubTris = true ∧
    closed ttpTris = true ∧ closed gsbTris = true := by decide +kernel

theorem deltahedra_walls_count : (walls tbpTris).length = 9 ∧ (walls pbpTris).length = 15 ∧
    (walls snubTris).length = 18 ∧ (walls ttpTris).length = 21 ∧ (walls gsbTris).length = 24 := by decide +kernel

theorem snub_root : ∃ t : ℝ, 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0 ∧ 1 / 2 < t ∧ t < 1 := by
  have hc : ContinuousOn (fun t : ℝ => 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1) (Set.Icc (1 / 2) 1) := by fun_prop
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hc (by norm_num : (0 : ℝ) ∈ Set.Ioo _ _)
  exact ⟨t, ht, h1, h2⟩

macro "EQ" : tactic => `(tactic| (simp only [Equi, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]; repeat' constructor))

set_option maxHeartbeats 1000000 in
lemma equi_rest : Equi (tbp √2) tbpTris 3 ∧ Equi pbp pbpTris ((5 - √5) / 2) ∧ Equi ttp ttpTris 12 ∧
    Equi gsb gsbTris 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tbpTris, pbpTris, ttpTris, gsbTris] <;> EQ <;>
    simp [Lift.d2, tbp, pbp, ttp, gsb, pb_key, s6] <;> RAD

set_option maxHeartbeats 1000000 in
lemma equi_snub {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Equi (snub t) snubTris (4 * t ^ 2) := by
  obtain ⟨-, -, -, hs2, -⟩ := snub_facts ht h1 h2
  simp only [snubTris]; EQ
  all_goals simp [Lift.d2, snub, snubR]
  all_goals first
    | ring1
    | linear_combination 4 * hs2
    | linear_combination (64 * t ^ 6 + 64 * t ^ 5 - 32 * t ^ 4 - 40 * t ^ 3 + t ^ 2 + 6 * t + 1) * hs2 +
        (8 * t ^ 5 + 12 * t ^ 4 + t ^ 3 - 5 * t ^ 2 - 3 * t / 2 + 1 / 2) * ht
    | linear_combination (64 * t ^ 6 + 64 * t ^ 5 - 32 * t ^ 4 - 8 * t ^ 3 + 17 * t ^ 2 - 6 * t + 1) * hs2 +
        (8 * t ^ 5 + 12 * t ^ 4 + t ^ 3 - t ^ 2 + 5 * t / 2 + 1 / 2) * ht

/-- Every face of each solid is an equilateral triangle: the triangular bipyramid of height `√2`, the pentagonal
bipyramid, the snub disphenoid, the triaugmented triangular prism and the gyroelongated square bipyramid. -/
theorem deltahedra_equilateral {t : ℝ} (ht : 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1 = 0) (h1 : 1 / 2 < t) (h2 : t < 1) :
    Equi (tbp √2) tbpTris 3 ∧ Equi pbp pbpTris ((5 - √5) / 2) ∧ Equi (snub t) snubTris (4 * t ^ 2) ∧
      Equi ttp ttpTris 12 ∧ Equi gsb gsbTris 4 :=
  ⟨equi_rest.1, equi_rest.2.1, equi_snub ht h1 h2, equi_rest.2.2.1, equi_rest.2.2.2⟩

end DictoHeptahedra.Walls
