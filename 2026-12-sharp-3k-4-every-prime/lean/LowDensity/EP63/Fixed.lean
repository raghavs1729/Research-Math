/-
# Fixed-size adaptive certificates (the small half of EP63)

`Extremal.adaptive_bound` (`LargePrime/Adaptive.lean`) turns a coefficient vector `θ` satisfying
`hF` (a continuum inequality) and `hP` (a finite one) into `objective θ a b r p ≥ 0` for every
extremal failure.  At FIXED integer sizes `(r, a, b)` this file reduces all hypotheses, and the
negativity of the objective on the window `63R/4 ≤ p ≤ 230R`, to Boolean checks that the kernel
can evaluate (`decide +kernel`, no `native_decide`):

* `ICert`: an integer-scaled certificate, `θ = (1/D)·(ya, …, w)`;
* `hF`: two charts `s = u (L - x)` and `s = u (L - z)` map the two halves of the Fourier domain onto
  the box `[0,1] × [0,a] × [0,b]`; the chart polynomials `chartB`, `chartA` are checked by the
  Bernstein checker of `LargePrime/BernZ.lean`, except on one box at the origin, where the form
  vanishes and the origin lemma `origin_nonneg` is used instead (`coverC`, `originOK`);
* `hP`: `physOK`, a loop over the finitely many integer points;
* objective: `objOK`, the values at `p = 63R/4` and `p = 230R`; the objective is convex in `p`
  (`objective_neg_of_ends`).
-/
import LowDensity.LargePrime.Adaptive
import LowDensity.LargePrime.BernZ

namespace LowDensity
namespace EP63

open BernZ

/-! ## Integer-scaled certificates -/

/-- `θ = (1/D) · (ya, yb, yc, z0, zA, zB, zD, Ps, Px, Pz, s4, s2x2, s2z2, x4, z4, x2z2, w)`. -/
structure ICert where
  ya : ℤ
  yb : ℤ
  yc : ℤ
  z0 : ℤ
  zA : ℤ
  zB : ℤ
  zD : ℤ
  Ps : ℤ
  Px : ℤ
  Pz : ℤ
  s4 : ℤ
  s2x2 : ℤ
  s2z2 : ℤ
  x4 : ℤ
  z4 : ℤ
  x2z2 : ℤ
  w : ℤ
  D : ℤ
deriving Repr

namespace ICert

variable (c : ICert)

/-- The real certificate `θ = k / D`. -/
noncomputable def toCert : AdaptiveCert where
  ya := c.ya / c.D
  yb := c.yb / c.D
  yc := c.yc / c.D
  z0 := c.z0 / c.D
  zA := c.zA / c.D
  zB := c.zB / c.D
  zD := c.zD / c.D
  Ps := c.Ps / c.D
  Px := c.Px / c.D
  Pz := c.Pz / c.D
  s4 := c.s4 / c.D
  s2x2 := c.s2x2 / c.D
  s2z2 := c.s2z2 / c.D
  x4 := c.x4 / c.D
  z4 := c.z4 / c.D
  x2z2 := c.x2z2 / c.D
  w := c.w / c.D

/-- `D` times the Fourier form, with the worst `w = -sgn(θ.w)·sxz`. -/
noncomputable def G (s x z : ℝ) : ℝ :=
  c.Ps * s ^ 2 + c.Px * x ^ 2 + c.Pz * z ^ 2 + c.s4 * s ^ 4 + c.s2x2 * s ^ 2 * x ^ 2
    + c.s2z2 * s ^ 2 * z ^ 2 + c.x4 * x ^ 4 + c.z4 * z ^ 4 + c.x2z2 * x ^ 2 * z ^ 2
    - ((|c.w| : ℤ) : ℝ) * (s * x * z)

theorem fourier_ge (hD : 0 < c.D) {s x z w : ℝ} (hw : |w| ≤ s * x * z) : c.G s x z / c.D ≤ c.toCert.fourier s x z w := by
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have key : -(((|c.w| : ℤ) : ℝ) * (s * x * z)) ≤ (c.w : ℝ) * w := by
    have h1 : -(|(c.w : ℝ)| * |w|) ≤ (c.w : ℝ) * w := by
      rw [← abs_mul]; exact neg_abs_le _
    have h2 : |(c.w : ℝ)| * |w| ≤ |(c.w : ℝ)| * (s * x * z) :=
      mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    push_cast
    linarith
  rw [div_le_iff₀ hD']
  simp only [AdaptiveCert.fourier, toCert, G]
  field_simp
  nlinarith [key]

/-! ## Chart polynomials (coefficient `p[i][j][k]` of `u^i x^j z^k`) -/

/-- `D · G(u (L - x), x, z)`. -/
def chartB (L : ℤ) : Arr3 :=
  let W := |c.w|
  [ [[0, 0, c.Pz, 0, c.z4], [], [c.Px, 0, c.x2z2], [], [c.x4]],
    [[], [0, -W * L], [0, W]],
    [[c.Ps * L ^ 2, 0, c.s2z2 * L ^ 2], [-2 * c.Ps * L, 0, -2 * c.s2z2 * L],
      [c.Ps + c.s2x2 * L ^ 2, 0, c.s2z2], [-2 * c.s2x2 * L], [c.s2x2]],
    [],
    [[c.s4 * L ^ 4], [-4 * c.s4 * L ^ 3], [6 * c.s4 * L ^ 2], [-4 * c.s4 * L], [c.s4]] ]

/-- `D · G(u (L - z), x, z)`. -/
def chartA (L : ℤ) : Arr3 :=
  let W := |c.w|
  [ [[0, 0, c.Pz, 0, c.z4], [], [c.Px, 0, c.x2z2], [], [c.x4]],
    [[], [0, -W * L, W]],
    [[c.Ps * L ^ 2, -2 * c.Ps * L, c.Ps + c.s2z2 * L ^ 2, -2 * c.s2z2 * L, c.s2z2], [],
      [c.s2x2 * L ^ 2, -2 * c.s2x2 * L, c.s2x2]],
    [],
    [[c.s4 * L ^ 4, -4 * c.s4 * L ^ 3, 6 * c.s4 * L ^ 2, -4 * c.s4 * L, c.s4]] ]

theorem eval_chartB (L : ℤ) (u x z : ℝ) : eval3 (c.chartB L) u x z = c.G (u * (L - x)) x z := by
  simp only [chartB, eval3, G, List.map, peval]
  push_cast
  ring

theorem eval_chartA (L : ℤ) (u x z : ℝ) : eval3 (c.chartA L) u x z = c.G (u * (L - z)) x z := by
  simp only [chartA, eval3, G, List.map, peval]
  push_cast
  ring

end ICert

/-! ## Bernstein cover with an escape at the origin -/

/-- `p ≥ 0` on the box `b`. -/
def NonnegOn (p : Arr3) (b : Box3) : Prop := ∀ x y z : ℝ, b.Mem x y z → 0 ≤ eval3 p x y z

/-- `cover` of `BernZ`, except that a box accepted by `okC` needs no Bernstein check. -/
def coverC (p : Arr3) (okC : Box3 → Bool) : ℕ → ℕ → Box3 → Bool
  | 0, _, b => okC b || checkBox p b
  | n + 1, ax, b => okC b || checkBox p b ||
      (coverC p okC n (ax + 1) (splitBox b ax).1 && coverC p okC n (ax + 1) (splitBox b ax).2)

theorem coverC_sound {p : Arr3} {okC : Box3 → Bool} (hC : ∀ b, okC b = true → NonnegOn p b) :
    ∀ {n ax : ℕ} {b : Box3}, coverC p okC n ax b = true → NonnegOn p b
  | 0, _, b, h => by
    simp only [coverC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hC b h
    · exact fun x y z hm => le_of_lt (checkBox_sound h x y z hm)
  | n + 1, ax, b, h => by
    simp only [coverC, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h1, h2⟩
    · exact hC b h
    · exact fun x y z hm => le_of_lt (checkBox_sound h x y z hm)
    · intro x y z hm
      rcases Box3.mem_split ax hm with hm | hm
      · exact coverC_sound hC h1 x y z hm
      · exact coverC_sound hC h2 x y z hm

/-- `coverC` run from the frontier nodes `i, …, j-1` of `frontier d ax b`. -/
def coverCSlice (p : Arr3) (okC : Box3 → Bool) (n d ax : ℕ) (b : Box3) (i j : ℕ) : Bool :=
  (((BernZ.frontier d ax b).drop i).take (j - i)).all fun q => coverC p okC n q.1 q.2

/-- The frontier nodes `i, …, j-1` of `frontier d ax b` are certified (`≥ 0`). -/
def SliceNN (p : Arr3) (d ax : ℕ) (b : Box3) (i j : ℕ) : Prop :=
  ∀ q ∈ ((BernZ.frontier d ax b).drop i).take (j - i), NonnegOn p q.2

theorem coverCSlice_sound {p : Arr3} {okC : Box3 → Bool} (hC : ∀ b, okC b = true → NonnegOn p b)
    {n d ax : ℕ} {b : Box3} {i j : ℕ} (h : coverCSlice p okC n d ax b i j = true) :
    SliceNN p d ax b i j := by
  intro q hq
  simp only [coverCSlice, List.all_eq_true] at h
  exact coverC_sound hC (h q hq)

theorem SliceNN.trans {p : Arr3} {d ax : ℕ} {b : Box3} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (h1 : SliceNN p d ax b i j) (h2 : SliceNN p d ax b j k) : SliceNN p d ax b i k := by
  intro q hq
  have e : ((BernZ.frontier d ax b).drop i).take (k - i) =
      ((BernZ.frontier d ax b).drop i).take (j - i) ++ ((BernZ.frontier d ax b).drop j).take (k - j) := by
    rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
      show i + (j - i) = j by omega]
  rw [e, List.mem_append] at hq
  exact hq.elim (h1 q) (h2 q)

theorem NonnegOn.split {p : Arr3} {b : Box3} (ax : ℕ) (h1 : NonnegOn p (splitBox b ax).1)
    (h2 : NonnegOn p (splitBox b ax).2) : NonnegOn p b :=
  fun x y z hm => (b.mem_split ax hm).elim (h1 x y z) (h2 x y z)

theorem nonnegOn_of_frontier {p : Arr3} :
    ∀ {d ax : ℕ} {b : Box3}, (∀ q ∈ BernZ.frontier d ax b, NonnegOn p q.2) → NonnegOn p b
  | 0, ax, b, h => h (ax, b) (by simp [BernZ.frontier])
  | d + 1, ax, b, h =>
    NonnegOn.split ax
      (nonnegOn_of_frontier (d := d) (ax := ax + 1) fun q hq => h q (by simp [BernZ.frontier, hq]))
      (nonnegOn_of_frontier (d := d) (ax := ax + 1) fun q hq => h q (by simp [BernZ.frontier, hq]))

theorem SliceNN.nonnegOn {p : Arr3} {d ax : ℕ} {b : Box3} (h : SliceNN p d ax b 0 (2 ^ d)) :
    NonnegOn p b := by
  apply nonnegOn_of_frontier
  intro q hq
  apply h
  rw [List.drop_zero, Nat.sub_zero, ← length_frontier d ax b, List.take_length]
  exact hq

/-! ## The origin lemma -/

/-- Near the origin: the negative quartic terms are absorbed into `Ps s²` on the box
`[0,s0] × [0,x0] × [0,z0]`, `x4 x⁴ + z4 z⁴ ≥ 2M x² z²` (`M² ≤ x4 z4`), and the quadratic form
`c1 s² - W s y + c2 y²` in `(s, y = xz)` is positive semidefinite. -/
theorem origin_nonneg {Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 W M s0 x0 z0 s x z : ℝ}
    (hPx : 0 ≤ Px) (hPz : 0 ≤ Pz) (hx4 : 0 ≤ x4) (hz4 : 0 ≤ z4) (hM : 0 ≤ M)
    (hMM : M ^ 2 ≤ x4 * z4)
    (hc1 : 0 ≤ Ps + min s4 0 * s0 ^ 2 + min s2x2 0 * x0 ^ 2 + min s2z2 0 * z0 ^ 2)
    (hc2 : 0 ≤ x2z2 + 2 * M)
    (hWW : W ^ 2 ≤ 4 * (Ps + min s4 0 * s0 ^ 2 + min s2x2 0 * x0 ^ 2 + min s2z2 0 * z0 ^ 2)
      * (x2z2 + 2 * M))
    (hs : 0 ≤ s) (hs0 : s ≤ s0) (hx : 0 ≤ x) (hx0 : x ≤ x0) (hz : 0 ≤ z) (hz0 : z ≤ z0) :
    0 ≤ Ps * s ^ 2 + Px * x ^ 2 + Pz * z ^ 2 + s4 * s ^ 4 + s2x2 * s ^ 2 * x ^ 2
      + s2z2 * s ^ 2 * z ^ 2 + x4 * x ^ 4 + z4 * z ^ 4 + x2z2 * x ^ 2 * z ^ 2 - W * (s * x * z) := by
  set c1 := Ps + min s4 0 * s0 ^ 2 + min s2x2 0 * x0 ^ 2 + min s2z2 0 * z0 ^ 2 with hc1def
  have hss : s ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ hs hs0 2
  have hxx : x ^ 2 ≤ x0 ^ 2 := pow_le_pow_left₀ hx hx0 2
  have hzz : z ^ 2 ≤ z0 ^ 2 := pow_le_pow_left₀ hz hz0 2
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  -- the negative quartic terms
  have t1 : min s4 0 * s0 ^ 2 * s ^ 2 ≤ s4 * s ^ 4 := by
    have m1 : min s4 0 ≤ s4 := min_le_left _ _
    have m2 : min s4 0 ≤ 0 := min_le_right _ _
    have a1 := mul_le_mul_of_nonneg_right m1 (mul_nonneg hs2 hs2)
    have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hss m2) hs2
    have e : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    rw [e]
    linarith
  have t2 : min s2x2 0 * x0 ^ 2 * s ^ 2 ≤ s2x2 * s ^ 2 * x ^ 2 := by
    have m1 : min s2x2 0 ≤ s2x2 := min_le_left _ _
    have m2 : min s2x2 0 ≤ 0 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right m1 (mul_nonneg hs2 (sq_nonneg x)),
      mul_le_mul_of_nonpos_left hxx m2]
  have t3 : min s2z2 0 * z0 ^ 2 * s ^ 2 ≤ s2z2 * s ^ 2 * z ^ 2 := by
    have m1 : min s2z2 0 ≤ s2z2 := min_le_left _ _
    have m2 : min s2z2 0 ≤ 0 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right m1 (mul_nonneg hs2 (sq_nonneg z)),
      mul_le_mul_of_nonpos_left hzz m2]
  -- `x4 X² + z4 Z² ≥ 2 M X Z`
  have t4 : 2 * M * (x ^ 2 * z ^ 2) ≤ x4 * x ^ 4 + z4 * z ^ 4 := by
    have hX : 0 ≤ x ^ 2 := sq_nonneg x
    have hZ : 0 ≤ z ^ 2 := sq_nonneg z
    rcases hx4.lt_or_eq with hpos | h0
    · have key : x4 * (x4 * x ^ 4 + z4 * z ^ 4 - 2 * M * (x ^ 2 * z ^ 2)) =
          (x4 * x ^ 2 - M * z ^ 2) ^ 2 + (x4 * z4 - M ^ 2) * (z ^ 2) ^ 2 := by ring
      have : 0 ≤ x4 * (x4 * x ^ 4 + z4 * z ^ 4 - 2 * M * (x ^ 2 * z ^ 2)) := by
        rw [key]; nlinarith [sq_nonneg (x4 * x ^ 2 - M * z ^ 2), sq_nonneg (z ^ 2)]
      have := (mul_nonneg_iff_of_pos_left hpos).1 this
      linarith
    · have hM0 : M = 0 := by
        rw [← h0, zero_mul] at hMM
        nlinarith [sq_nonneg M]
      rw [hM0, ← h0]
      nlinarith [sq_nonneg (z ^ 2), mul_nonneg hz4 (sq_nonneg (z ^ 2))]
  -- the quadratic form in `(s, y)`
  have t5 : W * (s * (x * z)) ≤ c1 * s ^ 2 + (x2z2 + 2 * M) * (x * z) ^ 2 := by
    set y := x * z
    rcases hc1.lt_or_eq with hpos | h0
    · have key : 4 * c1 * (c1 * s ^ 2 + (x2z2 + 2 * M) * y ^ 2 - W * (s * y)) =
          (2 * c1 * s - W * y) ^ 2 + (4 * c1 * (x2z2 + 2 * M) - W ^ 2) * y ^ 2 := by ring
      have h4 : 0 ≤ 4 * c1 * (c1 * s ^ 2 + (x2z2 + 2 * M) * y ^ 2 - W * (s * y)) := by
        rw [key]; nlinarith [sq_nonneg (2 * c1 * s - W * y), sq_nonneg y]
      have h4' : 0 ≤ c1 * s ^ 2 + (x2z2 + 2 * M) * y ^ 2 - W * (s * y) :=
        (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 4 * c1)).1 h4
      linarith
    · have hW0 : W = 0 := by
        rw [← h0, mul_zero, zero_mul] at hWW
        nlinarith [sq_nonneg W]
      rw [hW0, ← h0]
      nlinarith [mul_nonneg hc2 (sq_nonneg y)]
  have e : s * x * z = s * (x * z) := by ring
  rw [e]
  nlinarith [t1, t2, t3, t4, t5, mul_nonneg hPx (sq_nonneg x), mul_nonneg hPz (sq_nonneg z)]

/-! ## The origin box: Boolean check and soundness -/

namespace ICert

variable (c : ICert)

/-- `D_box² ·` the constant `c1` of `origin_nonneg` on the box `[0,h0/D]×[0,h1/D]×[0,h2/D]` of the
chart (`s ≤ u L ≤ h0 L / D`). -/
def C1 (L : ℤ) (b : Box3) : ℤ :=
  c.Ps * b.D ^ 2 + min c.s4 0 * (b.h0 * L) ^ 2 + min c.s2x2 0 * b.h1 ^ 2 + min c.s2z2 0 * b.h2 ^ 2

/-- The coefficient conditions of `origin_nonneg` (with `M` supplied). -/
def originCoef (M L : ℤ) (b : Box3) : Bool :=
  decide (0 ≤ c.Px) && decide (0 ≤ c.Pz) && decide (0 ≤ c.x4) && decide (0 ≤ c.z4) &&
    decide (0 ≤ M) && decide (M * M ≤ c.x4 * c.z4) && decide (0 ≤ c.C1 L b) &&
    decide (0 ≤ c.x2z2 + 2 * M) &&
    decide (|c.w| ^ 2 * b.D ^ 2 ≤ 4 * c.C1 L b * (c.x2z2 + 2 * M))

/-- The origin box of chart B (`s = u (L - x)`): corner at `0`, and `x ≤ L` on the box. -/
def originB (M L : ℤ) (b : Box3) : Bool :=
  b.a0 == 0 && b.a1 == 0 && b.a2 == 0 && decide (0 < b.D) && decide (0 ≤ b.h0) &&
    decide (0 ≤ b.h1) && decide (0 ≤ b.h2) && decide (0 ≤ L) && decide (b.h1 ≤ L * b.D) &&
    c.originCoef M L b

/-- The origin box of chart A (`s = u (L - z)`): corner at `0`, and `z ≤ L` on the box. -/
def originA (M L : ℤ) (b : Box3) : Bool :=
  b.a0 == 0 && b.a1 == 0 && b.a2 == 0 && decide (0 < b.D) && decide (0 ≤ b.h0) &&
    decide (0 ≤ b.h1) && decide (0 ≤ b.h2) && decide (0 ≤ L) && decide (b.h2 ≤ L * b.D) &&
    c.originCoef M L b

theorem G_nonneg_of_coef {M L : ℤ} {b : Box3} (hD : 0 < b.D) (hc : c.originCoef M L b = true) {s x z : ℝ} (hs : 0 ≤ s)
    (hs0 : s ≤ (b.h0 : ℝ) * L / b.D) (hx : 0 ≤ x) (hx0 : x ≤ (b.h1 : ℝ) / b.D) (hz : 0 ≤ z)
    (hz0 : z ≤ (b.h2 : ℝ) / b.D) : 0 ≤ c.G s x z := by
  simp only [originCoef, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hPx, hPz⟩, hx4⟩, hz4⟩, hM⟩, hMM⟩, hC1⟩, hc2⟩, hWW⟩ := hc
  have hD' : (0 : ℝ) < b.D := by exact_mod_cast hD
  have eC : (c.Ps : ℝ) + min (c.s4 : ℝ) 0 * ((b.h0 : ℝ) * L / b.D) ^ 2
      + min (c.s2x2 : ℝ) 0 * ((b.h1 : ℝ) / b.D) ^ 2 + min (c.s2z2 : ℝ) 0 * ((b.h2 : ℝ) / b.D) ^ 2
      = ((c.C1 L b : ℤ) : ℝ) / (b.D : ℝ) ^ 2 := by
    simp only [C1]
    push_cast
    field_simp
  have hc1 : (0 : ℝ) ≤ ((c.C1 L b : ℤ) : ℝ) / (b.D : ℝ) ^ 2 := by
    apply div_nonneg _ (sq_nonneg _); exact_mod_cast hC1
  have hW : (((|c.w| : ℤ) : ℝ)) ^ 2 ≤ 4 * (((c.C1 L b : ℤ) : ℝ) / (b.D : ℝ) ^ 2)
      * ((c.x2z2 : ℝ) + 2 * M) := by
    have h : ((|c.w| ^ 2 * b.D ^ 2 : ℤ) : ℝ) ≤ ((4 * c.C1 L b * (c.x2z2 + 2 * M) : ℤ) : ℝ) :=
      Int.cast_le.2 hWW
    push_cast at h
    have e : 4 * (((c.C1 L b : ℤ) : ℝ) / (b.D : ℝ) ^ 2) * ((c.x2z2 : ℝ) + 2 * M)
        = (4 * ((c.C1 L b : ℤ) : ℝ) * ((c.x2z2 : ℝ) + 2 * M)) / (b.D : ℝ) ^ 2 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    push_cast
    linarith [h]
  have := origin_nonneg (Ps := c.Ps) (Px := c.Px) (Pz := c.Pz) (s4 := c.s4) (s2x2 := c.s2x2)
    (s2z2 := c.s2z2) (x4 := c.x4) (z4 := c.z4) (x2z2 := c.x2z2) (W := ((|c.w| : ℤ) : ℝ))
    (M := M) (s0 := (b.h0 : ℝ) * L / b.D) (x0 := (b.h1 : ℝ) / b.D) (z0 := (b.h2 : ℝ) / b.D)
    (by exact_mod_cast hPx) (by exact_mod_cast hPz) (by exact_mod_cast hx4)
    (by exact_mod_cast hz4) (by exact_mod_cast hM)
    (by have := Int.cast_le (R := ℝ) |>.2 hMM; push_cast at this; nlinarith [this])
    (by rw [eC]; exact hc1) (by exact_mod_cast hc2) (by rw [eC]; exact hW)
    hs hs0 hx hx0 hz hz0
  simpa [G] using this

theorem originB_sound {M L : ℤ} {b : Box3} (h : c.originB M L b = true) :
    NonnegOn (c.chartB L) b := by
  simp only [originB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, hD⟩, h0⟩, h1⟩, h2⟩, hL⟩, hxL⟩, hc⟩ := h
  intro u x z hm
  obtain ⟨hu1, hu2, hx1, hx2, hz1, hz2⟩ := hm
  rw [ha0] at hu1 hu2; rw [ha1] at hx1 hx2; rw [ha2] at hz1 hz2
  simp only [Int.cast_zero, zero_div, zero_add] at hu1 hu2 hx1 hx2 hz1 hz2
  have hD' : (0 : ℝ) < b.D := by exact_mod_cast hD
  have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hxL' : x ≤ L := by
    have : (b.h1 : ℝ) ≤ L * b.D := by exact_mod_cast hxL
    have := (div_le_iff₀ hD').2 this
    linarith
  rw [eval_chartB]
  apply c.G_nonneg_of_coef hD hc _ _ hx1 hx2 hz1 hz2
  · exact mul_nonneg hu1 (by linarith)
  · have e : (b.h0 : ℝ) * L / b.D = (b.h0 / b.D) * L := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hu2 hL', mul_le_mul_of_nonneg_left (by linarith : (L : ℝ) - x ≤ L) hu1]

theorem originA_sound {M L : ℤ} {b : Box3} (h : c.originA M L b = true) :
    NonnegOn (c.chartA L) b := by
  simp only [originA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, hD⟩, h0⟩, h1⟩, h2⟩, hL⟩, hzL⟩, hc⟩ := h
  intro u x z hm
  obtain ⟨hu1, hu2, hx1, hx2, hz1, hz2⟩ := hm
  rw [ha0] at hu1 hu2; rw [ha1] at hx1 hx2; rw [ha2] at hz1 hz2
  simp only [Int.cast_zero, zero_div, zero_add] at hu1 hu2 hx1 hx2 hz1 hz2
  have hD' : (0 : ℝ) < b.D := by exact_mod_cast hD
  have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hzL' : z ≤ L := by
    have : (b.h2 : ℝ) ≤ L * b.D := by exact_mod_cast hzL
    have := (div_le_iff₀ hD').2 this
    linarith
  rw [eval_chartA]
  apply c.G_nonneg_of_coef hD hc _ _ hx1 hx2 hz1 hz2
  · exact mul_nonneg hu1 (by linarith)
  · have e : (b.h0 : ℝ) * L / b.D = (b.h0 / b.D) * L := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hu2 hL', mul_le_mul_of_nonneg_left (by linarith : (L : ℝ) - z ≤ L) hu1]

/-! ## `hF` from the two chart covers -/

/-- A point `s ∈ [0, q]` is `u q` for some `u ∈ [0, 1]`. -/
theorem exists_u {s q : ℝ} (hs : 0 ≤ s) (hq : s ≤ q) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u * q = s := by
  rcases (hs.trans hq).lt_or_eq with hpos | h0
  · refine ⟨s / q, div_nonneg hs hpos.le, (div_le_one hpos).2 hq, div_mul_cancel₀ s hpos.ne'⟩
  · refine ⟨0, le_refl _, zero_le_one, ?_⟩
    rw [← h0] at hq; linarith

/-- **hF at fixed sizes.** The root box of both charts is `[0,1] × [0,amax] × [0,b]`. -/
theorem hF (hD : 0 < c.D) {a b r amax : ℕ} (ha : a ≤ amax)
    (hB : NonnegOn (c.chartB ((b : ℤ) + r)) ⟨0, 1, 0, amax, 0, b, 1⟩)
    (hA : NonnegOn (c.chartA ((amax : ℤ) + r)) ⟨0, 1, 0, amax, 0, b, 1⟩) :
    ∀ s x z w : ℝ, 0 ≤ s → 0 ≤ x → 0 ≤ z → x ≤ a → z ≤ b → |w| ≤ s * x * z →
      (s + x ≤ (b : ℝ) + r ∨ s + z ≤ (a : ℝ) + r) → 0 ≤ c.toCert.fourier s x z w := by
  intro s x z w hs hx hz hxa hzb hw hdom
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have ha' : (a : ℝ) ≤ amax := by exact_mod_cast ha
  have hG : 0 ≤ c.G s x z := by
    rcases hdom with h | h
    · obtain ⟨u, hu0, hu1, hu⟩ := exists_u hs (by linarith : s ≤ (b : ℝ) + r - x)
      have hm : Box3.Mem ⟨0, 1, 0, amax, 0, b, 1⟩ u x z := by
        simp only [Box3.Mem]; push_cast; simp only [div_one, zero_add]
        exact ⟨hu0, hu1, hx, by linarith, hz, hzb⟩
      have := hB u x z hm
      rw [eval_chartB] at this
      push_cast at this
      rwa [hu] at this
    · obtain ⟨u, hu0, hu1, hu⟩ := exists_u hs (by linarith : s ≤ (amax : ℝ) + r - z)
      have hm : Box3.Mem ⟨0, 1, 0, amax, 0, b, 1⟩ u x z := by
        simp only [Box3.Mem]; push_cast; simp only [div_one, zero_add]
        exact ⟨hu0, hu1, hx, by linarith, hz, hzb⟩
      have := hA u x z hm
      rw [eval_chartA] at this
      push_cast at this
      rwa [hu] at this
  exact le_trans (div_nonneg hG hD'.le) (c.fourier_ge hD hw)

/-! ## `hP`: the finite physical check -/

/-- `D ·` the physical quadratic form. -/
def physZ (σ α β : ℤ) : ℤ :=
  c.s4 * σ ^ 2 + c.s2x2 * σ * α + c.s2z2 * σ * β + c.x4 * α ^ 2 + c.z4 * β ^ 2 + c.x2z2 * α * β

/-- `D ·` the linear bound, with integer indicators. -/
def boundZ (σ α β iS iA iB : ℤ) : ℤ :=
  c.ya * α + c.yb * β + c.yc * σ + c.z0 + c.zA * (iS - 4 * iA) + c.zB * (iS - 4 * iB)
    + c.zD * (iS - 4 * max iA iB)

/-- The check at one integer point (vacuous when the premises of `hP` fail). -/
def physPt (a b σ α β : ℕ) : Bool :=
  !((α == 0 || decide ((b : ℤ) - 3 + 2 * α ≤ σ)) && (β == 0 || decide ((a : ℤ) - 3 + 2 * β ≤ σ))
      && (σ != 0 || (α == 0 && β == 0))) ||
    decide (c.physZ σ α β ≤ c.boundZ σ α β (if 0 < σ then 1 else 0) (if 0 < α then 1 else 0)
      (if 0 < β then 1 else 0))

/-- All integer points of `hP`: `σ ≤ a + b + r`, `α, β ≤ r + 3`. -/
def physOK (a b r : ℕ) : Bool :=
  (List.range (a + b + r + 1)).all fun σ => (List.range (r + 4)).all fun α =>
    (List.range (r + 4)).all fun β => c.physPt a b σ α β

theorem ind_cast (n : ℕ) : (if 0 < n then (1 : ℝ) else 0) = ((if 0 < n then 1 else 0 : ℤ) : ℝ) := by
  split_ifs <;> simp

theorem physOK_sound (hD : 0 < c.D) {a b r : ℕ} (h : c.physOK a b r = true) :
    ∀ σ α β : ℕ, (α : ℤ) ≤ (r : ℤ) + 3 → (β : ℤ) ≤ (r : ℤ) + 3 → σ ≤ a + b + r →
      (0 < α → (b : ℤ) - 3 + 2 * α ≤ σ) → (0 < β → (a : ℤ) - 3 + 2 * β ≤ σ) →
      (σ = 0 → α = 0 ∧ β = 0) →
      c.toCert.phys σ α β ≤ c.toCert.physBound σ α β (if 0 < σ then 1 else 0)
        (if 0 < α then 1 else 0) (if 0 < β then 1 else 0) := by
  intro σ α β hα hβ hσ hA hB h0
  simp only [physOK, List.all_eq_true, List.mem_range] at h
  have hpt := h σ (by omega) α (by omega) β (by omega)
  have prem : ((α == 0 || decide ((b : ℤ) - 3 + 2 * α ≤ σ)) && (β == 0 || decide ((a : ℤ) - 3 + 2 * β ≤ σ))
      && (σ != 0 || (α == 0 && β == 0))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos α with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hA h')
    · rcases Nat.eq_zero_or_pos β with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hB h')
    · by_cases h' : σ = 0
      · exact Or.inr (h0 h')
      · exact Or.inl h'
  simp only [physPt, prem, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hpt
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have hR := Int.cast_le (R := ℝ) |>.2 hpt
  rw [ind_cast σ, ind_cast α, ind_cast β]
  simp only [physZ, boundZ] at hR
  push_cast at hR
  simp only [AdaptiveCert.phys, AdaptiveCert.physBound, toCert]
  rw [← sub_nonneg]
  have e : ∀ (iS iA iB : ℝ), (c.ya : ℝ) / c.D * α + c.yb / c.D * β + c.yc / c.D * σ + c.z0 / c.D
      + c.zA / c.D * (iS - 4 * iA) + c.zB / c.D * (iS - 4 * iB) + c.zD / c.D * (iS - 4 * max iA iB)
      - (c.s4 / c.D * σ ^ 2 + c.s2x2 / c.D * σ * α + c.s2z2 / c.D * σ * β + c.x4 / c.D * α ^ 2
        + c.z4 / c.D * β ^ 2 + c.x2z2 / c.D * α * β)
      = ((c.ya : ℝ) * α + c.yb * β + c.yc * σ + c.z0 + c.zA * (iS - 4 * iA) + c.zB * (iS - 4 * iB)
        + c.zD * (iS - 4 * max iA iB) - (c.s4 * σ ^ 2 + c.s2x2 * σ * α + c.s2z2 * σ * β
        + c.x4 * α ^ 2 + c.z4 * β ^ 2 + c.x2z2 * α * β)) / c.D := by
    intro iS iA iB; field_simp
  rw [e]
  apply div_nonneg _ hD'.le
  push_cast
  linarith [hR]

/-! ## The objective -/

/-- `16 D · objective(θ; a, b, r, P/4)`, an integer. -/
def objZ (a b r P : ℤ) : ℤ :=
  let s := a + b + r
  c.Ps * (4 * P * s - 16 * s ^ 2) + c.Px * (4 * P * a - 16 * a ^ 2) + c.Pz * (4 * P * b - 16 * b ^ 2)
    + 4 * P * (c.physZ s a b + c.ya * (a ^ 2 - a) + c.yb * (b ^ 2 - b) + c.yc * (s ^ 2 - s)
      + (c.zA + c.zB + c.zD) * (3 * (b - a + r) + 3))
    + c.z0 * P * (P - 4)
    - 16 * (c.s4 * s ^ 4 + c.s2x2 * s ^ 2 * a ^ 2 + c.s2z2 * s ^ 2 * b ^ 2 + c.x4 * a ^ 4
      + c.z4 * b ^ 4 + c.x2z2 * a ^ 2 * b ^ 2)
    + c.w * (4 * P * a * b - 16 * a * b * s)

theorem objZ_eq (hD : 0 < c.D) (a b r P : ℤ) :
    ((c.objZ a b r P : ℤ) : ℝ) = 16 * c.D * c.toCert.objective a b r ((P : ℝ) / 4) := by
  have hD' : (c.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [objZ, physZ, AdaptiveCert.objective, AdaptiveCert.phys, toCert]
  push_cast
  field_simp
  ring

/-- The objective at the two ends of the window `63R/4 ≤ p ≤ 230R` (with `P = 4p`), and `z0 ≥ 0`. -/
def objOK (a b r : ℕ) : Bool :=
  decide (c.objZ a b r (63 * ((r : ℤ) + 3)) < 0) && decide (c.objZ a b r (920 * ((r : ℤ) + 3)) < 0)
    && decide (0 ≤ c.z0)

/-- `z0, zA, zB, zD ≥ 0` and `D > 0`. -/
def zOK : Bool :=
  decide (0 < c.D) && decide (0 ≤ c.z0) && decide (0 ≤ c.zA) && decide (0 ≤ c.zB) && decide (0 ≤ c.zD)

end ICert

/-- The objective is a quadratic in `p` with leading coefficient `z0`. -/
theorem objective_interp (θ : AdaptiveCert) (a b r p p1 p2 : ℝ) :
    (p2 - p1) * θ.objective a b r p = (p2 - p) * θ.objective a b r p1
      + (p - p1) * θ.objective a b r p2 + (p2 - p1) * θ.z0 * (p - p1) * (p - p2) := by
  simp only [AdaptiveCert.objective]
  ring

/-- Convexity in `p`: negative at both ends of `[p1, p2]` gives negative on the interval. -/
theorem objective_neg_of_ends (θ : AdaptiveCert) (hz0 : 0 ≤ θ.z0) {a b r p p1 p2 : ℝ}
    (h12 : p1 < p2) (hp1 : p1 ≤ p) (hp2 : p ≤ p2) (o1 : θ.objective a b r p1 < 0)
    (o2 : θ.objective a b r p2 < 0) : θ.objective a b r p < 0 := by
  have e := objective_interp θ a b r p p1 p2
  have k1 : (p2 - p) * θ.objective a b r p1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) o1.le
  have k2 : (p - p1) * θ.objective a b r p2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) o2.le
  have k3 : (p2 - p1) * θ.z0 * (p - p1) * (p - p2) ≤ 0 := by
    have : 0 ≤ (p2 - p1) * θ.z0 * (p - p1) :=
      mul_nonneg (mul_nonneg (by linarith) hz0) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos this (by linarith)
  have k4 : (p2 - p) * θ.objective a b r p1 + (p - p1) * θ.objective a b r p2 < 0 := by
    rcases hp2.lt_or_eq with h | h
    · have := mul_neg_of_pos_of_neg (by linarith : 0 < p2 - p) o1
      linarith
    · rw [h] at k2 ⊢
      have := mul_neg_of_pos_of_neg (by linarith : 0 < p2 - p1) o2
      simp only [sub_self, zero_mul, zero_add]
      linarith
  have : (p2 - p1) * θ.objective a b r p < 0 := by linarith
  by_contra hc
  push Not at hc
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ p2 - p1) hc
  linarith

variable {p : ℕ} [Fact p.Prime]

/-- **One size.** An extremal failure with `|A| = a ≤ |B| = b ≤ |C|`, `trioR = r` and
`63(r+3) ≤ 4p ≤ 4·230(r+3)` is impossible once an integer certificate passes the checks
(`hF` on the box `[0,1] × [0,amax] × [0,b]` of both charts, `amax ≥ a`). -/
theorem Extremal.false_of_icert {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (c : ICert) {a b r amax : ℕ}
    (hA : A.card = a) (hB : B.card = b) (hr : trioR A B C = r)
    (hp1 : 63 * (r + 3) ≤ 4 * p) (hp2 : p ≤ 230 * (r + 3))
    (hz : c.zOK = true) (hP : c.physOK a b r = true) (hO : c.objOK a b r = true) (ha : a ≤ amax)
    (hFB : NonnegOn (c.chartB ((b : ℤ) + r)) ⟨0, 1, 0, amax, 0, b, 1⟩)
    (hFA : NonnegOn (c.chartA ((amax : ℤ) + r)) ⟨0, 1, 0, amax, 0, b, 1⟩) : False := by
  simp only [ICert.zOK, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨hD, hz0⟩, hzA⟩, hzB⟩, hzD⟩ := hz
  simp only [ICert.objOK, Bool.and_eq_true, decide_eq_true_eq] at hO
  obtain ⟨⟨o1, o2⟩, -⟩ := hO
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have hcard := h.card_add
  rw [hA, hB, hr] at hcard
  have hbd := h.adaptive_bound hab hbc c.toCert
    (by simp only [ICert.toCert]; exact div_nonneg (by exact_mod_cast hz0) hD'.le)
    (by simp only [ICert.toCert]; exact div_nonneg (by exact_mod_cast hzA) hD'.le)
    (by simp only [ICert.toCert]; exact div_nonneg (by exact_mod_cast hzB) hD'.le)
    (by simp only [ICert.toCert]; exact div_nonneg (by exact_mod_cast hzD) hD'.le)
    (by
      intro s x z w hs hx hz hxa hzb hw hdom
      rw [hA] at hxa; rw [hB] at hzb
      rw [hA, hB, hr] at hdom
      push_cast at hdom
      exact c.hF hD ha hFB hFA s x z w hs hx hz hxa hzb hw hdom)
    (by
      intro σ α β hα hβ hσ hA' hB' h0
      rw [hr] at hα hβ; rw [hB] at hA'; rw [hA] at hB'
      have hσ' : σ ≤ a + b + r := by omega
      exact c.physOK_sound hD hP σ α β hα hβ hσ' hA' hB' h0)
  rw [hA, hB, hr] at hbd
  push_cast at hbd
  have hz0' : 0 ≤ c.toCert.z0 := by
    simp only [ICert.toCert]; exact div_nonneg (by exact_mod_cast hz0) hD'.le
  have e1 := c.objZ_eq hD a b r (63 * ((r : ℤ) + 3))
  have e2 := c.objZ_eq hD a b r (920 * ((r : ℤ) + 3))
  have n1 : c.toCert.objective a b r (((63 * ((r : ℤ) + 3) : ℤ) : ℝ) / 4) < 0 := by
    have : ((c.objZ a b r (63 * ((r : ℤ) + 3)) : ℤ) : ℝ) < 0 := by exact_mod_cast o1
    rw [e1] at this
    push_cast at this ⊢
    by_contra hc; push Not at hc
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * c.D) hc
    linarith
  have n2 : c.toCert.objective a b r (((920 * ((r : ℤ) + 3) : ℤ) : ℝ) / 4) < 0 := by
    have : ((c.objZ a b r (920 * ((r : ℤ) + 3)) : ℤ) : ℝ) < 0 := by exact_mod_cast o2
    rw [e2] at this
    push_cast at this ⊢
    by_contra hc; push Not at hc
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * c.D) hc
    linarith
  push_cast at n1 n2
  have hp1' : 63 * ((r : ℝ) + 3) / 4 ≤ p := by
    have : (63 * (r + 3) : ℝ) ≤ 4 * p := by exact_mod_cast hp1
    linarith
  have hp2' : (p : ℝ) ≤ 920 * ((r : ℝ) + 3) / 4 := by
    have : (p : ℝ) ≤ 230 * (r + 3) := by exact_mod_cast hp2
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have := objective_neg_of_ends c.toCert hz0' (by linarith) hp1' hp2' n1 n2
  linarith

end EP63
end LowDensity
