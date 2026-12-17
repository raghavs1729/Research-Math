import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
import re
d = (ROOT + '/scripts/poly/work/')
cert = open(d + 'cert_lemmas.lean.txt').read()
cor2 = open(d + 'cor2_part.lean.txt').read()

header = '''/-
Lemma 10 of `largeprime/T63-fourier.md` (the polynomial inequality with margin c₀ = 1/50), and the
arithmetic of its Corollary 2 on the box used by (T63).  Pure real arithmetic, kernel-checked
(no `native_decide`).
-/
import LowDensity.LargePrime.Defs

namespace LowDensity

/-! ### Lemma 10

Normalised form (`M = 1`): for `0 ≤ x, z ≤ 1`, `0 ≤ s`, `s + x ≤ 2`,
`L(s,x,z) = s⁴ + 2s²(x²+z²) - 6(x⁴+z⁴) - 3(x²-z²)² + (13/2) s x z ≤ (112/25) s²`.

* For `s ≤ 1` this follows from an explicit sum of squares (`polyMargin_small`).
* For `1 < s ≤ e := 2 - x`, `g(t) = L(t,x,z) - (112/25) t²` satisfies the interpolation
  identity `(e-1) g(s) = (e-s) g(1) + (s-1) g(e) - (e-1)(s-1)(e-s) h` with `h ≥ 0` (the second
  divided difference), `g(1) ≤ 0` by the first case and `g(e) = -P_c(x,z)/2`.
* `P_c ≥ 0` on `[0,1]²` is certified by an exact Bernstein subdivision into 46 dyadic boxes
  (`largeprime/scripts/fourier/cert.py`): on each box `P_c` is written (and checked by `ring`)
  as a combination with nonnegative rational coefficients of products of powers of `x - x₀`,
  `x₁ - x`, `z - z₀`, `z₁ - z`; the boxes are glued along the quadtree by case splits.
-/

/-- The certificate polynomial `P_c(x,z) = -2 g(2 - x)` of Lemma 10 (with `c₀ = 1/50`). -/
noncomputable def polyMarginPc (x z : ℝ) : ℝ :=
  12 * x ^ 4 + 32 * x ^ 3 - 16 * x ^ 2 * z ^ 2 + 13 * x ^ 2 * z - 1376 / 25 * x ^ 2
    + 16 * x * z ^ 2 - 26 * x * z + 704 / 25 * x + 18 * z ^ 4 - 16 * z ^ 2 + 96 / 25

'''

middle = '''
/-- `P_c ≥ 0` on the unit square. -/
theorem polyMarginPc_nonneg (x z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : 0 ≤ polyMarginPc x z :=
  polyMarginPc_nonneg_r x z hx0 hx1 hz0 hz1

/-- Lemma 10, case `0 ≤ s ≤ 1` (no constraint on `x, z` needed). -/
theorem polyMargin_small (s x z : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 4 + 2 * s ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4) - 3 * (x ^ 2 - z ^ 2) ^ 2
      + 13 / 2 * s * x * z ≤ 112 / 25 * s ^ 2 := by
  have hA : 0 ≤ 112 / 25 - s ^ 2 - (2 * s + 13 / 4) ^ 2 / 12 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1)]
  nlinarith [sq_nonneg (x ^ 2 + z ^ 2 - (2 * s ^ 2 + 13 / 4 * s) / 6),
    mul_nonneg hs0 (sq_nonneg (x - z)), sq_nonneg (x ^ 2 - z ^ 2), mul_nonneg (sq_nonneg s) hA]

/-- Lemma 10, normalised form (`M = 1`, `112/25 = 9/2 - 1/50`). -/
theorem polyMargin_norm (s x z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hs0 : 0 ≤ s) (hs : s + x ≤ 2) :
    s ^ 4 + 2 * s ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4) - 3 * (x ^ 2 - z ^ 2) ^ 2
      + 13 / 2 * s * x * z ≤ 112 / 25 * s ^ 2 := by
  rcases le_or_gt s 1 with hs1 | hs1
  · exact polyMargin_small s x z hs0 hs1
  · have hx1' : 0 < 1 - x := by linarith
    have he : 0 ≤ 2 - x - s := by linarith
    have g1 := polyMargin_small 1 x z zero_le_one le_rfl
    have hP := polyMarginPc_nonneg x z hx0 hx1 hz0 hz1
    have hPe : (2 - x) ^ 4 + 2 * (2 - x) ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
        - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * (2 - x) * x * z - 112 / 25 * (2 - x) ^ 2
        = -(polyMarginPc x z) / 2 := by
      unfold polyMarginPc; ring
    have hh : 0 ≤ 1 + (2 - x) + s + (2 - x) ^ 2 + (2 - x) * s + s ^ 2 + 2 * (x ^ 2 + z ^ 2)
        - 112 / 25 := by
      have he1 : (1:ℝ) ≤ 2 - x := by linarith
      nlinarith [mul_le_mul he1 he1 zero_le_one (by linarith),
        mul_le_mul he1 hs1.le zero_le_one (by linarith),
        mul_le_mul hs1.le hs1.le zero_le_one (by linarith), sq_nonneg x, sq_nonneg z]
    have key : (1 - x) * (s ^ 4 + 2 * s ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
          - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * s * x * z - 112 / 25 * s ^ 2)
        = (2 - x - s) * ((1:ℝ) ^ 4 + 2 * 1 ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
          - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * 1 * x * z - 112 / 25 * 1 ^ 2)
        + (s - 1) * ((2 - x) ^ 4 + 2 * (2 - x) ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
          - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * (2 - x) * x * z - 112 / 25 * (2 - x) ^ 2)
        - (1 - x) * (s - 1) * (2 - x - s) * (1 + (2 - x) + s + (2 - x) ^ 2 + (2 - x) * s
          + s ^ 2 + 2 * (x ^ 2 + z ^ 2) - 112 / 25) := by
      ring
    have t1 : (2 - x - s) * ((1:ℝ) ^ 4 + 2 * 1 ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
          - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * 1 * x * z - 112 / 25 * 1 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos he (by linarith only [g1])
    have t2 : (s - 1) * ((2 - x) ^ 4 + 2 * (2 - x) ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
          - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * (2 - x) * x * z - 112 / 25 * (2 - x) ^ 2)
          ≤ 0 := by
      rw [hPe]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hs1]) (by linarith only [hP])
    have t3 : 0 ≤ (1 - x) * (s - 1) * (2 - x - s) * (1 + (2 - x) + s + (2 - x) ^ 2 + (2 - x) * s
        + s ^ 2 + 2 * (x ^ 2 + z ^ 2) - 112 / 25) :=
      mul_nonneg (mul_nonneg (mul_nonneg hx1'.le (by linarith only [hs1])) he) hh
    have t4 : (1 - x) * (s ^ 4 + 2 * s ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4)
          - 3 * (x ^ 2 - z ^ 2) ^ 2 + 13 / 2 * s * x * z - 112 / 25 * s ^ 2)
          ≤ (1 - x) * 0 := by
      rw [key, mul_zero]
      linarith only [t1, t2, t3]
    have t5 := le_of_mul_le_mul_left t4 hx1'
    linarith only [t5]

/-- Lemma 10, homogeneous form (10.1): for `M > 0`, `0 ≤ x, z ≤ M`, `0 ≤ s ≤ 2M - x`,
`s⁴ + 2s²(x²+z²) - 6(x⁴+z⁴) - 3(x²-z²)² + (13/2) M s x z - (9/2) M² s² ≤ -(1/50) M² s²`. -/
theorem poly_margin (M s x z : ℝ) (hM : 0 < M) (hx0 : 0 ≤ x) (hxM : x ≤ M) (hz0 : 0 ≤ z)
    (hzM : z ≤ M) (hs0 : 0 ≤ s) (hs : s + x ≤ 2 * M) :
    s ^ 4 + 2 * s ^ 2 * (x ^ 2 + z ^ 2) - 6 * (x ^ 4 + z ^ 4) - 3 * (x ^ 2 - z ^ 2) ^ 2
      + 13 / 2 * M * s * x * z - 9 / 2 * M ^ 2 * s ^ 2 ≤ -(1 / 50) * M ^ 2 * s ^ 2 := by
  obtain ⟨s', rfl⟩ : ∃ s', s = M * s' := ⟨s / M, (mul_div_cancel₀ s hM.ne').symm⟩
  obtain ⟨x', rfl⟩ : ∃ x', x = M * x' := ⟨x / M, (mul_div_cancel₀ x hM.ne').symm⟩
  obtain ⟨z', rfl⟩ : ∃ z', z = M * z' := ⟨z / M, (mul_div_cancel₀ z hM.ne').symm⟩
  have hx0' : 0 ≤ x' := le_of_mul_le_mul_left (by linarith : M * 0 ≤ M * x') hM
  have hx1' : x' ≤ 1 := le_of_mul_le_mul_left (by linarith : M * x' ≤ M * 1) hM
  have hz0' : 0 ≤ z' := le_of_mul_le_mul_left (by linarith : M * 0 ≤ M * z') hM
  have hz1' : z' ≤ 1 := le_of_mul_le_mul_left (by linarith : M * z' ≤ M * 1) hM
  have hs0' : 0 ≤ s' := le_of_mul_le_mul_left (by linarith : M * 0 ≤ M * s') hM
  have hs' : s' + x' ≤ 2 := le_of_mul_le_mul_left (by linarith : M * (s' + x') ≤ M * 2) hM
  have h := polyMargin_norm s' x' z' hx0' hx1' hz0' hz1' hs0' hs'
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ M ^ 4)
  have e : (M * s') ^ 4 + 2 * (M * s') ^ 2 * ((M * x') ^ 2 + (M * z') ^ 2)
      - 6 * ((M * x') ^ 4 + (M * z') ^ 4) - 3 * ((M * x') ^ 2 - (M * z') ^ 2) ^ 2
      + 13 / 2 * M * (M * s') * (M * x') * (M * z') - 9 / 2 * M ^ 2 * (M * s') ^ 2
      - (-(1 / 50) * M ^ 2 * (M * s') ^ 2)
      = M ^ 4 * (s' ^ 4 + 2 * s' ^ 2 * (x' ^ 2 + z' ^ 2) - 6 * (x' ^ 4 + z' ^ 4)
        - 3 * (x' ^ 2 - z' ^ 2) ^ 2 + 13 / 2 * s' * x' * z') - M ^ 4 * (112 / 25 * s' ^ 2) := by
    ring
  linarith

/-! ### Corollary 2 on the box `R ≥ 3000`, `R ≤ a ≤ b ≤ (1 + 1/3000) R`

With `a = R(1+x)`, `b = R(1+y)`, `d = 1/R` (so `0 ≤ x ≤ y ≤ 1/3000`, `0 < d ≤ 1/3000`):
`K/R³ = k(x,y,d)` and `((63/4) R K - Q₀ - c₀ b² s²)/R⁴ = f(x,y,d)` are explicit polynomials
(`cor2box_k`, `cor2box_f`) with constant terms `809/150` and `153/200`; every other monomial lies
in `[0, 1/3000]`, and the negative coefficients sum to `> -162` resp. `> -1935`, so
`k ≥ 809/150 - 162/3000 > 0` and `f ≥ 153/200 - 1935/3000 > 0`.
-/

/-- Crude bound for a monomial of positive degree in three variables from `[0, 1/3000]`. -/
theorem cor2box_mono (x y d : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3000) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 3000) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 3000) (i j k : ℕ)
    (h : i + j + k ≠ 0) :
    0 ≤ x ^ i * y ^ j * d ^ k ∧ x ^ i * y ^ j * d ^ k ≤ 1 / 3000 := by
  refine ⟨by positivity, ?_⟩
  have hx1' : x ≤ 1 := by linarith
  have hy1' : y ≤ 1 := by linarith
  have hd1' : d ≤ 1 := by linarith
  have px : x ^ i ≤ 1 := pow_le_one₀ hx0 hx1'
  have py : y ^ j ≤ 1 := pow_le_one₀ hy0 hy1'
  have pd : d ^ k ≤ 1 := pow_le_one₀ hd0 hd1'
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · have hk : k ≠ 0 := by omega
      have pd' : d ^ k ≤ 1 / 3000 := (pow_le_of_le_one hd0 hd1' hk).trans hd1
      calc x ^ i * y ^ j * d ^ k ≤ 1 * 1 * (1 / 3000) := by gcongr
        _ = 1 / 3000 := by norm_num
    · have py' : y ^ j ≤ 1 / 3000 := (pow_le_of_le_one hy0 hy1' hj).trans hy1
      calc x ^ i * y ^ j * d ^ k ≤ 1 * (1 / 3000) * 1 := by gcongr
        _ = 1 / 3000 := by norm_num
  · have px' : x ^ i ≤ 1 / 3000 := (pow_le_of_le_one hx0 hx1' hi).trans hx1
    calc x ^ i * y ^ j * d ^ k ≤ 1 / 3000 * 1 * 1 := by gcongr
      _ = 1 / 3000 := by norm_num

'''

# drop the theorem header lines of cor2 that we already wrote? cor2 text starts with "theorem cor2_box"
footer = '''
end LowDensity

#print axioms LowDensity.poly_margin
#print axioms LowDensity.cor2_box
'''
open(d + 'TestPoly.lean', 'w').write(header + cert + middle + cor2 + "\n" + footer)
