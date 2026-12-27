import P.Bridge.Reduce.L6Characters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Finset.Nat
import P.Bridge.Defs

/-!
# Block `Reduce`, layer `L7EditGap`

The parts `EditGap.CosSum`, `EditGap.Fourier`, `EditGap.Coord`, `EditGap.Nontrivial`, `EditGap.Windows`, `EditGap.Main`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `EditGap.CosSum` -/

section

/-!
# Block `Reduce`, 5.1 (E1): a set filling a short progression has a large cosine sum

`sum_cos_ge`: if `I ⊆ [0, L)` has `≥ (α − ε)p` elements and `L ≤ (2α + ε)p` (`0 < α ≤ 1/4`,
`ε ≤ α²/40`, `p ≥ 20/α²`), then `Σ_{i∈I} cos(2π(i − (L−1)/2)/p) ≥ α²p/4`. Points in the middle
(`|θ| ≤ 1/4 − α/4`) contribute `≥ α`, the at most `(α/2 + ε)p + 2` points of the two end strips
contribute `≥ −4ε` (paper w5, Step 4 of Prop. `prop:circle`).
-/

open Real Finset

namespace BridgePlan.EditGap

lemma cos_ge_of_abs_le {η θ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8) (hθ : |θ| ≤ 1 / 4 - η) :
    4 * η ≤ cos (2 * π * θ) := by
  have h1 : cos (2 * π * θ) = cos (2 * π * |θ|) := by
    rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; rw [mul_neg, cos_neg]
  rw [h1]
  have hpi := pi_pos
  have h2 : cos (2 * π * (1 / 4 - η)) ≤ cos (2 * π * |θ|) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    nlinarith
  have h3 : cos (2 * π * (1 / 4 - η)) = sin (2 * π * η) := by
    rw [show 2 * π * (1 / 4 - η) = π / 2 - 2 * π * η by ring, cos_pi_div_two_sub]
  have h4 : 2 / π * (2 * π * η) ≤ sin (2 * π * η) :=
    mul_le_sin (by positivity) (by nlinarith)
  have h5 : 2 / π * (2 * π * η) = 4 * η := by field_simp; ring
  linarith

lemma cos_ge_neg {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : |θ| ≤ 1 / 4 + ε / 2) : -4 * ε ≤ cos (2 * π * θ) := by
  have h1 : cos (2 * π * θ) = cos (2 * π * |θ|) := by
    rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; rw [mul_neg, cos_neg]
  rw [h1]
  have hpi := pi_pos
  have hpi4 : π ≤ 4 := pi_le_four
  by_cases h : |θ| ≤ 1 / 4
  · have : 0 ≤ cos (2 * π * |θ|) := cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_nonneg θ], by nlinarith⟩
    linarith
  · push Not at h
    set δ := |θ| - 1 / 4
    have hδ : 0 < δ := by simp only [δ]; linarith
    have hδ' : δ ≤ ε / 2 := by simp only [δ]; linarith
    have e : cos (2 * π * |θ|) = -sin (2 * π * δ) := by
      rw [show 2 * π * |θ| = 2 * π * δ + π / 2 by simp only [δ]; ring, cos_add_pi_div_two]
    rw [e]
    have := sin_le (show 0 ≤ 2 * π * δ by positivity)
    nlinarith

/-- At most `max 0 (L − 2h) + 2` integers of `[0, L)` lie farther than `h` from the centre. -/
lemma card_far_le (L : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (((range L).filter fun i : ℕ => h < |(i : ℝ) - ((L : ℝ) - 1) / 2|).card : ℝ) ≤
      max 0 (L - 2 * h) + 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp; positivity
  set c : ℝ := ((L : ℝ) - 1) / 2
  have hc : 0 ≤ c := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    simp only [c]; linarith
  set left := (range L).filter fun i : ℕ => (i : ℝ) < c - h
  set right := (range L).filter fun i : ℕ => c + h < (i : ℝ)
  have hsub : ((range L).filter fun i : ℕ => h < |(i : ℝ) - c|) ⊆ left ∪ right := by
    intro i hi
    simp only [mem_filter, mem_union, left, right] at hi ⊢
    rcases lt_abs.1 hi.2 with h1 | h1
    · right; exact ⟨hi.1, by linarith⟩
    · left; exact ⟨hi.1, by linarith⟩
  have hleft : (left.card : ℝ) ≤ max 0 (c - h) + 1 := by
    have : left ⊆ range ⌈c - h⌉₊ := by
      intro i hi
      simp only [mem_filter, left] at hi
      rw [mem_range]
      exact Nat.lt_ceil.2 hi.2
    have h1 := card_le_card this
    rw [card_range] at h1
    have h2 : (left.card : ℝ) ≤ ⌈c - h⌉₊ := by exact_mod_cast h1
    rcases le_or_gt (c - h) 0 with h3 | h3
    · rw [Nat.ceil_eq_zero.2 h3] at h2; simp at h2; rw [h2]; positivity
    · have := Nat.ceil_lt_add_one h3.le
      rw [max_eq_right h3.le]; linarith
  have hright : (right.card : ℝ) ≤ max 0 (L - (c + h)) := by
    have : right ⊆ Ioo ⌊c + h⌋₊ L := by
      intro i hi
      simp only [mem_filter, mem_range, right] at hi
      rw [mem_Ioo]
      exact ⟨Nat.floor_lt (by positivity) |>.2 hi.2, hi.1⟩
    have h1 := card_le_card this
    rw [Nat.card_Ioo] at h1
    have h2 : (right.card : ℝ) ≤ ((L - ⌊c + h⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one (c + h)
    rcases le_or_gt L (⌊c + h⌋₊ + 1) with h4 | h4
    · have : L - ⌊c + h⌋₊ - 1 = 0 := by omega
      rw [this] at h2; simp at h2; rw [h2]; positivity
    · have : ((L - ⌊c + h⌋₊ - 1 : ℕ) : ℝ) = L - ⌊c + h⌋₊ - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this] at h2
      exact h2.trans (le_max_of_le_right (by linarith))
  calc (((range L).filter fun i : ℕ => h < |(i : ℝ) - c|).card : ℝ)
      ≤ ((left ∪ right).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ left.card + right.card := by exact_mod_cast card_union_le _ _
    _ ≤ max 0 (c - h) + 1 + max 0 (L - (c + h)) := add_le_add hleft hright
    _ ≤ max 0 (L - 2 * h) + 2 := by
      simp only [c]
      rcases le_or_gt (((L : ℝ) - 1) / 2 - h) 0 with h1 | h1
      · rw [max_eq_left h1]
        rcases le_or_gt ((L : ℝ) - (((L : ℝ) - 1) / 2 + h)) 0 with h2 | h2
        · rw [max_eq_left h2]; linarith [le_max_left 0 ((L : ℝ) - 2 * h)]
        · rw [max_eq_right h2.le]; linarith [le_max_left 0 ((L : ℝ) - 2 * h)]
      · rw [max_eq_right h1.le, max_eq_right (by linarith : (0 : ℝ) ≤ L - (((L : ℝ) - 1) / 2 + h))]
        linarith [le_max_right 0 ((L : ℝ) - 2 * h)]

/-- **The cosine sum of a set filling a short progression is large.** -/
theorem sum_cos_ge (I : Finset ℕ) (L : ℕ) (hI : I ⊆ range L) {p α ε : ℝ} (hp : 0 < p)
    (hα : 0 < α) (hα4 : α ≤ 1 / 4) (hε : 0 ≤ ε) (hεα : ε ≤ α ^ 2 / 40)
    (hL : (L : ℝ) ≤ (2 * α + ε) * p) (hN : (α - ε) * p ≤ I.card) (hp20 : 20 / α ^ 2 ≤ p) :
    α ^ 2 / 4 * p ≤ ∑ i ∈ I, cos (2 * π * (((i : ℝ) - ((L : ℝ) - 1) / 2) / p)) := by
  set c : ℝ := ((L : ℝ) - 1) / 2
  set h : ℝ := (1 / 4 - α / 4) * p
  have hh : 0 ≤ h := by simp only [h]; nlinarith
  set B := I.filter fun i : ℕ => h < |(i : ℝ) - c|
  set Gd := I.filter fun i : ℕ => ¬ h < |(i : ℝ) - c|
  have hsplit : ∑ i ∈ I, cos (2 * π * (((i : ℝ) - c) / p)) =
      ∑ i ∈ Gd, cos (2 * π * (((i : ℝ) - c) / p)) + ∑ i ∈ B, cos (2 * π * (((i : ℝ) - c) / p)) := by
    rw [add_comm]; exact (sum_filter_add_sum_filter_not I _ _).symm
  have hcard : (Gd.card : ℝ) + B.card = I.card := by
    have h2 : B.card + Gd.card = I.card :=
      card_filter_add_card_filter_not (s := I) (fun i : ℕ => h < |(i : ℝ) - c|)
    rw [add_comm]; exact_mod_cast h2
  -- bounds on the terms
  have hgood : ∀ i ∈ Gd, α ≤ cos (2 * π * (((i : ℝ) - c) / p)) := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    push Not at hi'
    have := cos_ge_of_abs_le (η := α / 4) (by positivity) (by linarith)
      (θ := ((i : ℝ) - c) / p) (by
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; simpa [h] using hi')
    linarith
  have hall : ∀ i ∈ I, -4 * ε ≤ cos (2 * π * (((i : ℝ) - c) / p)) := by
    intro i hi
    have hiL : (i : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 (hI hi)
    apply cos_ge_neg hε
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    simp only [c]
    constructor <;> nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hbad : (B.card : ℝ) ≤ (α / 2 + ε) * p + 2 := by
    have hsub : B ⊆ (range L).filter fun i : ℕ => h < |(i : ℝ) - c| :=
      filter_subset_filter _ hI
    have h1 := card_far_le L hh
    have h2 : (B.card : ℝ) ≤ max 0 (L - 2 * h) + 2 := le_trans (Nat.cast_le.2 (card_le_card hsub)) h1
    have h3 : max 0 ((L : ℝ) - 2 * h) ≤ (α / 2 + ε) * p := by
      apply max_le (by positivity)
      simp only [h]; nlinarith
    linarith
  have hG : (Gd.card : ℝ) * α ≤ ∑ i ∈ Gd, cos (2 * π * (((i : ℝ) - c) / p)) := by
    rw [mul_comm]
    have := card_nsmul_le_sum Gd _ α hgood
    simpa [nsmul_eq_mul, mul_comm] using this
  have hB : (B.card : ℝ) * (-4 * ε) ≤ ∑ i ∈ B, cos (2 * π * (((i : ℝ) - c) / p)) := by
    have := card_nsmul_le_sum B _ (-4 * ε) fun i hi => hall i (mem_filter.1 hi).1
    simpa [nsmul_eq_mul] using this
  rw [hsplit]
  have hGc : (Gd.card : ℝ) * α = (I.card - B.card) * α := by rw [← hcard]; ring
  -- the arithmetic
  have hBnn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have key : α ^ 2 / 4 * p ≤ (I.card - B.card) * α - B.card * (4 * ε) := by
    have hp' : 20 ≤ α ^ 2 * p := by rwa [div_le_iff₀ (by positivity), mul_comm] at hp20
    have hαε : 4 * α * ε ≤ α ^ 2 / 40 := by nlinarith
    have hεε : 4 * ε ^ 2 ≤ α ^ 2 / 1000 := by nlinarith
    nlinarith
  linarith

end BridgePlan.EditGap

end

/-! ## Part `EditGap.Fourier` -/

section

/-!
# Block `Reduce`, 5.1 (E1): a set in a short progression has a large Fourier coefficient

`norm_sum_chi_ge`: if `Y` (with `≥ (α − ε)p` elements) lies in a progression of difference `d ≠ 0`
with at most `(2α + ε)p` terms, then `‖Σ_{y∈Y} χ_{d⁻¹}(y)‖ ≥ α²p/4`.
-/

open Real Finset Complex LowDensity

namespace BridgePlan.EditGap

variable {p : ℕ} [Fact p.Prime]

lemma norm_stdAddChar (x : ZMod p) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma stdAddChar_natCast (i : ℕ) :
    (ZMod.stdAddChar (i : ZMod p) : ℂ) = Complex.exp (2 * π * I * i / p) := by
  have := ZMod.stdAddChar_coe (N := p) (i : ℤ)
  simpa using this

theorem norm_sum_chi_ge {d : ZMod p} (hd : d ≠ 0) {Y : Finset (ZMod p)} {α ε : ℝ}
    (hα : 0 < α) (hα4 : α ≤ 1 / 4) (hε : 0 ≤ ε) (hεα : ε ≤ α ^ 2 / 40) {L : ℤ}
    (hcov : CoveredBy d L Y) (hL : (L : ℝ) ≤ (2 * α + ε) * p) (hN : (α - ε) * p ≤ Y.card)
    (hp20 : 20 / α ^ 2 ≤ p) : α ^ 2 / 4 * p ≤ ‖∑ y ∈ Y, chi d⁻¹ y‖ := by
  obtain ⟨a, n, hnL, hsub⟩ := hcov
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnp : n < p := by
    have h1 : (n : ℝ) ≤ (2 * α + ε) * p := le_trans (by exact_mod_cast hnL) hL
    have h3 : 2 * α + ε < 1 := by nlinarith
    have h2 : (2 * α + ε) * p < p := by nlinarith
    exact_mod_cast h1.trans_lt h2
  set f : ℕ → ZMod p := fun i => a + (i : ZMod p) * d
  have hinj : Set.InjOn f (range n : Set ℕ) := by
    intro i hi j hj hij
    simp only [f, add_right_inj] at hij
    have h1 : ((i : ZMod p) - j) * d = 0 := by rw [sub_mul, hij, sub_self]
    have h2 : (i : ZMod p) = j := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hd)
    have hi' : i < p := (mem_range.1 hi).trans hnp
    have hj' : j < p := (mem_range.1 hj).trans hnp
    exact (ZMod.natCast_eq_natCast_iff' i j p).1 h2 |> fun h => by
      rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h
  set Ix := (range n).filter fun i => f i ∈ Y
  have hYI : Y = Ix.image f := by
    ext y; constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hsub hy)
      exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, hy⟩, rfl⟩
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hi).2
  have hIc : Ix.card = Y.card := by
    rw [hYI, card_image_of_injOn (hinj.mono (fun i hi => (mem_filter.1 hi).1))]
  -- the sum
  have hsum : ∑ y ∈ Y, chi d⁻¹ y = ZMod.stdAddChar (d⁻¹ * a) * ∑ i ∈ Ix, (ZMod.stdAddChar (i : ZMod p) : ℂ) := by
    rw [hYI, sum_image (hinj.mono (fun i hi => (mem_filter.1 hi).1)), mul_sum]
    apply sum_congr rfl fun i _ => ?_
    simp only [chi, f]
    rw [show d⁻¹ * (a + (i : ZMod p) * d) = d⁻¹ * a + (i : ZMod p) by
      rw [mul_add, mul_comm (i : ZMod p) d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]]
    rw [AddChar.map_add_eq_mul]
  rw [hsum, norm_mul, norm_stdAddChar, one_mul]
  set c : ℝ := ((n : ℝ) - 1) / 2
  set u : ℂ := Complex.exp (-(2 * π * I * c / p))
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_exp]
    rw [show (-(2 * ↑π * I * ↑c / ↑p)).re = 0 by simp [Complex.div_re]]; simp
  have hre : ∑ i ∈ Ix, Real.cos (2 * π * (((i : ℝ) - c) / p)) =
      (u * ∑ i ∈ Ix, (ZMod.stdAddChar (i : ZMod p) : ℂ)).re := by
    rw [mul_sum, re_sum]
    apply sum_congr rfl fun i _ => ?_
    rw [stdAddChar_natCast, ← Complex.exp_add]
    rw [show -(2 * ↑π * I * ↑c / ↑p) + 2 * ↑π * I * ↑i / ↑p = ((2 * π * (((i : ℝ) - c) / p) : ℝ) : ℂ) * I by
      push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  have hcos := sum_cos_ge Ix n (filter_subset _ _) hp hα hα4 hε hεα
    (le_trans (by exact_mod_cast hnL) hL) (by rw [hIc]; exact hN) hp20
  calc α ^ 2 / 4 * p ≤ ∑ i ∈ Ix, Real.cos (2 * π * (((i : ℝ) - c) / p)) := hcos
    _ = (u * ∑ i ∈ Ix, (ZMod.stdAddChar (i : ZMod p) : ℂ)).re := hre
    _ ≤ ‖u * ∑ i ∈ Ix, (ZMod.stdAddChar (i : ZMod p) : ℂ)‖ := Complex.re_le_norm _
    _ = ‖∑ i ∈ Ix, (ZMod.stdAddChar (i : ZMod p) : ℂ)‖ := by rw [norm_mul, hu, one_mul]

end BridgePlan.EditGap

end

/-! ## Part `EditGap.Coord` -/

section

/-!
# Block `Reduce`, 5.1 (E2–E3): the inverse differences are a fixed grid frequency

Under the negation of 5.1 (`¬ NoGridWindows`, with differences `k_n`), side `0` has a large Fourier
coefficient at `k_n⁻¹` (`norm_sum_chi_ge`), so by `GoodLimit.spectral` `k_n⁻¹` is one of the first `J`
grid frequencies; by the ultrafilter one index `j₀` works for almost all `n` (`exists_coord`).
-/

open Filter Topology Finset LowDensity

namespace BridgePlan.EditGap

variable {F : FailSeq} (hG : GoodLimit F)

local instance (n : ℕ) : Fact (F.p n).Prime := F.fact n

theorem exists_coord (k : (n : ℕ) → ZMod (F.p n)) (hk : ∀ᶠ n in Uf, k n ≠ 0)
    (hyp : ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3, Constrained hG.α i →
      ∃ Y ⊆ F.X i n, ((F.X i n \ Y).card : ℝ) ≤ ε * F.p n ∧
        CoveredBy (k n) ⌊(2 * hG.α + ε) * F.p n⌋ Y) :
    ∃ j₀ : ℕ, ∀ᶠ n in Uf, hG.L.freq n j₀ = (k n)⁻¹ := by
  set α := hG.α
  have hα := hG.α_range
  have hα0 : 0 < α := by linarith [hα.1]
  set ε₀ : ℝ := α ^ 2 / 80
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨J, hJ⟩ := hG.spectral (α ^ 2 / 8) (by positivity)
  have hsize : ∀ᶠ n in Uf, (α - ε₀) * F.p n ≤ (F.A n).card := by
    have := hG.sizeA.eventually (lt_mem_nhds (show α - ε₀ < α by linarith))
    filter_upwards [this, (tendsto_p_atTop F).eventually_gt_atTop 0] with n hn hp
    rw [lt_div_iff₀ hp] at hn; exact hn.le
  have hbig : ∀ᶠ n in Uf, 20 / α ^ 2 ≤ (F.p n : ℝ) := (tendsto_p_atTop F).eventually_ge_atTop _
  have hev : ∀ᶠ n in Uf, ∃ j ∈ Set.Iio J, hG.L.freq n j = (k n)⁻¹ := by
    filter_upwards [hyp ε₀ hε₀, hsize, hbig, hk, hJ] with n hn hs hb hkn hJn
    obtain ⟨Y, hYX, hcard, hcov⟩ := hn 0 (Or.inl (by decide))
    have hX0 : F.X 0 n = F.A n := rfl
    have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
    have hYc : (α - 2 * ε₀) * F.p n ≤ Y.card := by
      have h1 : ((F.X 0 n \ Y).card : ℝ) + Y.card = (F.X 0 n).card := by
        exact_mod_cast card_sdiff_add_card_eq_card hYX
      rw [hX0] at h1 hcard
      nlinarith
    have hL : ((⌊(2 * α + ε₀) * F.p n⌋ : ℤ) : ℝ) ≤ (2 * α + 2 * ε₀) * F.p n := by
      have := Int.floor_le ((2 * α + ε₀) * (F.p n : ℝ)); nlinarith
    have hlarge := norm_sum_chi_ge (inv_ne_zero hkn |> fun h => by simpa using hkn) (Y := Y)
      (α := α) (ε := 2 * ε₀) hα0 hα.2 (by positivity) (by simp only [ε₀]; nlinarith) hcov hL hYc hb
    -- the coefficient on all of side `0`
    have hsplit : ∑ y ∈ F.X 0 n, chi (k n)⁻¹ y = ∑ y ∈ Y, chi (k n)⁻¹ y + ∑ y ∈ F.X 0 n \ Y, chi (k n)⁻¹ y := by
      rw [add_comm, sum_sdiff hYX]
    have hrest : ‖∑ y ∈ F.X 0 n \ Y, chi (k n)⁻¹ y‖ ≤ ε₀ * F.p n := by
      calc ‖∑ y ∈ F.X 0 n \ Y, chi (k n)⁻¹ y‖ ≤ ∑ y ∈ F.X 0 n \ Y, ‖chi (k n)⁻¹ y‖ := norm_sum_le _ _
        _ = (F.X 0 n \ Y).card := by simp [chi, norm_stdAddChar]
        _ ≤ ε₀ * F.p n := hcard
    have hX : α ^ 2 / 8 * F.p n ≤ ‖∑ y ∈ F.X 0 n, chi (k n)⁻¹ y‖ := by
      rw [hsplit]
      have := norm_sub_norm_le (∑ y ∈ Y, chi (k n)⁻¹ y) (-∑ y ∈ F.X 0 n \ Y, chi (k n)⁻¹ y)
      rw [norm_neg, sub_neg_eq_add] at this
      have h2 : ε₀ * F.p n = α ^ 2 / 80 * F.p n := rfl
      nlinarith
    obtain ⟨j, hj, hjk⟩ := hJn (k n)⁻¹ (inv_ne_zero hkn) ⟨0, hX⟩
    exact ⟨j, hj, hjk⟩
  obtain ⟨j₀, -, hj₀⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio J)).1 hev
  exact ⟨j₀, hj₀⟩

end BridgePlan.EditGap

end

/-! ## Part `EditGap.Nontrivial` -/

section

/-!
# Block `Reduce`, 5.1 (E4): the coordinate character is nontrivial on `G`

If `freq n j₀ = k_n⁻¹ ≠ 0` for almost all `n`, the grid averages of `cos 2π x_{j₀}` are `0` (sum of a
nontrivial additive character), while their limit `∫ cos 2π x_{j₀} dμ` would be `1` if `x_{j₀}`
vanished on `G`.
-/

open Filter Topology Finset LowDensity MeasureTheory

namespace BridgePlan.EditGap

variable {F : FailSeq} (hG : GoodLimit F)

local instance (n : ℕ) : Fact (F.p n).Prime := F.fact n

lemma gridMap_coord (n : ℕ) (j : ℕ) (x : ZMod (F.p n)) :
    hG.L.φ n x j = ZMod.toAddCircle (hG.L.freq n j * x) := rfl

theorem coord_nontrivial {j₀ : ℕ} {k : (n : ℕ) → ZMod (F.p n)} (hk : ∀ᶠ n in Uf, k n ≠ 0)
    (hj : ∀ᶠ n in Uf, hG.L.freq n j₀ = (k n)⁻¹) :
    ∃ g ∈ hG.L.G, Torus.G10.coordChar j₀ g ≠ 0 := by
  by_contra h
  push Not at h
  set f : C(Amb, ℝ) := ⟨fun x => (AddCircle.toCircle (x j₀) : ℂ).re,
    Complex.continuous_re.comp (continuous_subtypeVal.comp
      (AddCircle.continuous_toCircle.comp (continuous_apply j₀)))⟩
  have hint : ∫ x, f x ∂(hG.L.μ : Measure Amb) = 1 := by
    have hae : ∀ᵐ x ∂(hG.L.μ : Measure Amb), f x = 1 := by
      have hG' : ∀ᵐ x ∂(hG.L.μ : Measure Amb), x ∈ hG.L.G :=
        measure_eq_zero_iff_ae_notMem.1 hG.L.carried |>.mono fun x hx => by simpa using hx
      filter_upwards [hG'] with x hx
      have : x j₀ = 0 := h x hx
      simp [f, this, AddCircle.toCircle_zero]
    rw [integral_congr_ae hae]; simp
  have hzero : ∀ᶠ n in Uf, gridAvg (hG.L.φ n) Finset.univ f = 0 := by
    filter_upwards [hk, hj] with n hkn hjn
    unfold gridAvg
    have hsum : ∑ x : ZMod (F.p n), f (hG.L.φ n x) =
        (∑ x : ZMod (F.p n), (ZMod.stdAddChar ((k n)⁻¹ * x) : ℂ)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl fun x _ => ?_
      simp only [f, ContinuousMap.coe_mk, gridMap_coord, hjn, ZMod.stdAddChar_apply]
      rfl
    have h0 : ∑ x : ZMod (F.p n), (ZMod.stdAddChar ((k n)⁻¹ * x) : ℂ) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (F.p n) (inv_ne_zero hkn))
    rw [hsum, h0]; simp
  have hlim := hG.L.equidist f
  rw [hint] at hlim
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm)) hlim
  norm_num at this

end BridgePlan.EditGap

end

/-! ## Part `EditGap.Windows` -/

section

/-!
# Block `Reduce`, 5.1 (E5): the coordinate character puts the constrained cores in windows

* `toAddCircle_prog`: the images `k⁻¹(a + i k)/p` of a progression lie on an arc of length `L/p`.
* `arc_mass_small`: for each `ε`, all but `2ε` of the mass of `1_{D_i} μ` is mapped by `θ = x_{j₀}`
  into an arc of length `2α + 2ε` (portmanteau for open sets).
* `core_in_window`: `θ(X_i)` lies in an arc of length `2α` (compactness, letting `ε → 0`).
-/

open Filter Topology Finset LowDensity MeasureTheory Set

namespace BridgePlan.EditGap

/-- The closed arc `π[c, c + ℓ]` of `𝕋`. -/
def arc (c ℓ : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Icc c (c + ℓ)

lemma isClosed_arc (c ℓ : ℝ) : IsClosed (arc c ℓ) :=
  (isCompact_Icc.image (by fun_prop : Continuous ((↑) : ℝ → UnitAddCircle))).isClosed

lemma arc_mono {c ℓ c' ℓ' : ℝ} (h1 : c' ≤ c) (h2 : c + ℓ ≤ c' + ℓ') : arc c ℓ ⊆ arc c' ℓ' :=
  image_mono (Icc_subset_Icc h1 h2)

lemma coe_sub_int (t : ℝ) (n : ℤ) : (((t - n : ℝ)) : UnitAddCircle) = t := by
  rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩

lemma coe_add_int (t : ℝ) (n : ℤ) : (((t + n : ℝ)) : UnitAddCircle) = t := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩

lemma arc_add_int (c ℓ : ℝ) (n : ℤ) : arc (c + n) ℓ = arc c ℓ := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - n, ⟨by linarith [ht.1], by linarith [ht.2]⟩, coe_sub_int t n⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + n, ⟨by linarith [ht.1], by linarith [ht.2]⟩, coe_add_int t n⟩

variable {p : ℕ} [Fact p.Prime]

/-- The image of a progression of difference `k` under `x ↦ k⁻¹ x / p` lies on an arc. -/
lemma toAddCircle_prog {k : ZMod p} (hk : k ≠ 0) (a : ZMod p) {i L : ℕ} (hi : i < L) :
    ZMod.toAddCircle (k⁻¹ * (a + (i : ZMod p) * k)) ∈ arc (((k⁻¹ * a).val : ℝ) / p) ((L : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [show k⁻¹ * (a + (i : ZMod p) * k) = k⁻¹ * a + (i : ZMod p) by
    rw [mul_add, mul_comm (i : ZMod p) k, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]]
  have h1 : (0 : ℝ) ≤ i / p := by positivity
  have h2 : (i : ℝ) / p ≤ L / p := div_le_div_of_nonneg_right (by exact_mod_cast hi.le) hp.le
  refine ⟨((k⁻¹ * a).val : ℝ) / p + i / p, ⟨by linarith, by linarith⟩, ?_⟩
  rw [map_add, ZMod.toAddCircle_apply, ZMod.toAddCircle_natCast, AddCircle.coe_add]

lemma not_mem_arc_thicken {c ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) {y : UnitAddCircle}
    (hy : y ∉ arc c ℓ) : ∃ δ > 0, y ∉ arc (c - δ) (ℓ + 2 * δ) := by
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  set t := c + Int.fract (t₀ - c)
  have ht : ((t : ℝ) : UnitAddCircle) = (t₀ : UnitAddCircle) := by
    have : t = t₀ - ⌊t₀ - c⌋ := by simp only [t, Int.fract]; ring
    rw [this]; exact coe_sub_int t₀ _
  have hf0 := Int.fract_nonneg (t₀ - c)
  have hf1 := Int.fract_lt_one (t₀ - c)
  have hlo : c + ℓ < t := by
    by_contra h; push Not at h
    exact hy ⟨t, ⟨by simp only [t]; linarith, h⟩, ht⟩
  have hhi : t < c + 1 := by simp only [t]; linarith
  refine ⟨min (t - c - ℓ) (c + 1 - t) / 2, by
    have := lt_min (show 0 < t - c - ℓ by linarith) (show 0 < c + 1 - t by linarith); linarith, ?_⟩
  set δ := min (t - c - ℓ) (c + 1 - t) / 2
  have hδ1 : 2 * δ ≤ t - c - ℓ := by simp only [δ]; linarith [min_le_left (t - c - ℓ) (c + 1 - t)]
  have hδ2 : 2 * δ ≤ c + 1 - t := by simp only [δ]; linarith [min_le_right (t - c - ℓ) (c + 1 - t)]
  have hδ0 : 0 < δ := by
    have := lt_min (show 0 < t - c - ℓ by linarith) (show 0 < c + 1 - t by linarith)
    simp only [δ]; linarith
  rintro ⟨u, hu, hut⟩
  rw [← ht] at hut
  have h0 : ((u - t : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hut, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (n : ℝ) < 0 := by rw [hn]; linarith [hu.2]
  have h2 : (-1 : ℝ) < n := by rw [hn]; linarith [hu.1]
  have h3 : n < 0 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  omega

section Limit

variable {F : FailSeq} (hG : GoodLimit F)

local instance (n : ℕ) : Fact (F.p n).Prime := F.fact n

/-- A bounded sequence in `[0,1]` converges along `Uf`. -/
lemma exists_tendsto_Icc (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, Tendsto s Uf (𝓝 s₀) := by
  obtain ⟨s₀, hs₀, h⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map s (hyperfilter ℕ))
    (by rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        exact Filter.Eventually.of_forall hs)
  exact ⟨s₀, hs₀, h⟩

/-- **Most of the mass of a constrained core is mapped into a short arc.** -/
theorem arc_mass_small {j₀ : ℕ} {k : (n : ℕ) → ZMod (F.p n)} (hk : ∀ᶠ n in Uf, k n ≠ 0)
    (hj : ∀ᶠ n in Uf, hG.L.freq n j₀ = (k n)⁻¹) {i : Fin 3} {ε : ℝ} (hε : 0 < ε)
    (hyp : ∀ᶠ n in Uf, ∃ Y ⊆ F.X i n, ((F.X i n \ Y).card : ℝ) ≤ ε * F.p n ∧
      CoveredBy (k n) ⌊(2 * hG.α + ε) * F.p n⌋ Y) :
    ∃ c : ℝ, (((hG.L.μ : Measure Amb).restrict (hG.Cr.D i))
      ((fun x : Amb => x j₀) ⁻¹' (arc c (2 * hG.α + 2 * ε))ᶜ)).toReal ≤ 2 * ε := by
  set α := hG.α
  -- the data of the progressions
  let Q : (n : ℕ) → ZMod (F.p n) → Prop := fun n a => ∃ (L' : ℕ) (Y : Finset (ZMod (F.p n))),
    Y ⊆ F.X i n ∧ ((F.X i n \ Y).card : ℝ) ≤ ε * F.p n ∧ (L' : ℤ) ≤ ⌊(2 * α + ε) * F.p n⌋ ∧
      Y ⊆ (range L').image (fun j : ℕ => a + (j : ZMod (F.p n)) * k n)
  have hQ : ∀ᶠ n in Uf, ∃ a, Q n a := by
    filter_upwards [hyp] with n ⟨Y, hYX, hcard, a, L', hL', hsub⟩
    exact ⟨a, L', Y, hYX, hcard, hL', hsub⟩
  classical
  let a : (n : ℕ) → ZMod (F.p n) := fun n => if h : ∃ a, Q n a then h.choose else 0
  have ha : ∀ᶠ n in Uf, Q n (a n) := by
    filter_upwards [hQ] with n hn
    simp only [a, dif_pos hn]; exact hn.choose_spec
  set s : ℕ → ℝ := fun n => (((k n)⁻¹ * a n).val : ℝ) / F.p n
  have hs : ∀ n, s n ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hp]; exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨s₀, -, hs₀⟩ := exists_tendsto_Icc s hs
  set c := s₀ - ε / 2
  set B := arc c (2 * α + 2 * ε)
  set θ : Amb → UnitAddCircle := fun x => x j₀
  have hθ : Continuous θ := continuous_apply j₀
  set U := θ ⁻¹' Bᶜ
  have hU : IsOpen U := (isClosed_arc _ _).isOpen_compl.preimage hθ
  have hopen := gcount_open_ge (hG.Cr.weak i) hU (half_pos hε)
  have hnear : ∀ᶠ n in Uf, |s n - s₀| < ε / 2 := by
    have := hs₀.eventually (Metric.ball_mem_nhds s₀ (half_pos hε))
    filter_upwards [this] with n hn; rwa [Real.dist_eq] at hn
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := (hopen.and (ha.and (hnear.and (hk.and hj)))).exists
  refine ⟨c, ?_⟩
  obtain ⟨L', Y, hYX, hcard, hL', hsub⟩ := hn2
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  have hcount : (gcount (hG.L.φ n) (F.X i n) U : ℝ) ≤ ε * F.p n := by
    refine le_trans ?_ hcard
    unfold gcount
    apply Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    refine ⟨hx.1, fun hxY => hx.2 ?_⟩
    obtain ⟨j, hj', rfl⟩ := mem_image.1 (hsub hxY)
    show θ (hG.L.φ n _) ∈ B
    simp only [θ, gridMap_coord, hn5]
    apply arc_mono _ _ (toAddCircle_prog hn4 (a n) (mem_range.1 hj'))
    · simp only [c, s] at hn3 ⊢; rw [abs_lt] at hn3; linarith [hn3.1]
    · have hL'r : (L' : ℝ) ≤ (2 * α + ε) * F.p n :=
        le_trans (by exact_mod_cast hL') (Int.floor_le _)
      have : (L' : ℝ) / F.p n ≤ 2 * α + ε := by rw [div_le_iff₀ hp]; exact hL'r
      simp only [c, s] at hn3 ⊢; rw [abs_lt] at hn3; linarith [hn3.2]
  have h1 : ((F.p n : ℝ))⁻¹ * gcount (hG.L.φ n) (F.X i n) U ≤ ε := by
    rw [inv_mul_le_iff₀ hp]; linarith
  linarith

/-- **A constrained core is mapped into a window of length `2α`.** -/
theorem core_in_window {j₀ : ℕ} {k : (n : ℕ) → ZMod (F.p n)} (hk : ∀ᶠ n in Uf, k n ≠ 0)
    (hj : ∀ᶠ n in Uf, hG.L.freq n j₀ = (k n)⁻¹) {i : Fin 3}
    (hyp : ∀ ε > 0, ∀ᶠ n in Uf, ∃ Y ⊆ F.X i n, ((F.X i n \ Y).card : ℝ) ≤ ε * F.p n ∧
      CoveredBy (k n) ⌊(2 * hG.α + ε) * F.p n⌋ Y) :
    InWindow ((fun x : Amb => x j₀) '' hG.Cr.core i) (2 * hG.α) := by
  set α := hG.α
  have hα := hG.α_range
  set ν := (hG.L.μ : Measure Amb).restrict (hG.Cr.D i)
  set θ : Amb → UnitAddCircle := fun x => x j₀
  have hθ : Continuous θ := continuous_apply j₀
  have hc : ∀ m : ℕ, ∃ c : ℝ, (ν (θ ⁻¹' (arc c (2 * α + 2 * (1 / ((m : ℝ) + 2))))ᶜ)).toReal ≤
      2 * (1 / ((m : ℝ) + 2)) := fun m =>
    arc_mass_small hG hk hj (by positivity) (hyp _ (by positivity))
  choose c hc using hc
  set c' : ℕ → ℝ := fun m => Int.fract (c m)
  have hc' : ∀ m, arc (c' m) (2 * α + 2 * (1 / ((m : ℝ) + 2))) = arc (c m) (2 * α + 2 * (1 / ((m : ℝ) + 2))) := by
    intro m
    have : c' m = c m + ((-⌊c m⌋ : ℤ) : ℝ) := by
      show Int.fract (c m) = _; unfold Int.fract; push_cast; ring
    rw [this, arc_add_int]
  obtain ⟨c₀, -, hc₀⟩ := exists_tendsto_Icc c' fun m => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨c₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hy
  obtain ⟨δ, hδ, hyδ⟩ := not_mem_arc_thicken (by linarith [hα.1]) (by linarith [hα.2]) hy
  set U := θ ⁻¹' (arc (c₀ - δ) (2 * α + 2 * δ))ᶜ
  have hU : IsOpen U := (isClosed_arc _ _).isOpen_compl.preimage hθ
  have hpos : 0 < ν U := (Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hyδ)
  have hposr : 0 < (ν U).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hnear : ∀ᶠ m in Uf, |c' m - c₀| < δ / 2 := by
    have := hc₀.eventually (Metric.ball_mem_nhds c₀ (half_pos hδ))
    filter_upwards [this] with m hm; rwa [Real.dist_eq] at hm
  have hlarge : ∀ᶠ m : ℕ in Uf, 1 / ((m : ℝ) + 2) < min (δ / 4) ((ν U).toReal / 4) := by
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Uf (𝓝 0) := by
      have : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun m => by
          simp [Function.comp]; ring_nf
      exact this.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
    exact h1.eventually (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  obtain ⟨m, hm1, hm2⟩ := (hnear.and hlarge).exists
  have hεm := lt_of_lt_of_le hm2 (min_le_left _ _)
  have hεm' := lt_of_lt_of_le hm2 (min_le_right _ _)
  have hsub : U ⊆ θ ⁻¹' (arc (c m) (2 * α + 2 * (1 / ((m : ℝ) + 2))))ᶜ := by
    intro z hz hz'
    apply hz
    rw [← hc' m] at hz'
    refine arc_mono ?_ ?_ hz'
    · rw [abs_lt] at hm1; linarith [hm1.1]
    · rw [abs_lt] at hm1; linarith [hm1.2]
  have := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hc m)
  linarith

end Limit

end BridgePlan.EditGap

end

/-! ## Part `EditGap.Main` -/

section

/-!
# Block `Reduce`, item 5.1 EDITGAP: no near windows on the grids

`noGridWindows_of_noCoreWindows : NoCoreWindows hG → NoGridWindows hG`. Proof (shorter than the paper's enlarged limit group, using the
interface field `GoodLimit.spectral`): the differences `k_n` give a large Fourier coefficient of
side `0` at `k_n⁻¹`, which is therefore a fixed grid frequency `freq n j₀` (`exists_coord`); the
coordinate character `x ↦ x_{j₀}` is nontrivial on `G` (`coord_nontrivial`) and maps every constrained
core into a window of length `2α` (`core_in_window`), against `NoCoreWindows`.

Consequences: 5.2 (`GridRadius`), 5.3, 5.5 and 5.10 hold under `NoCoreWindows` alone.
-/

open Filter

namespace BridgePlan

variable {F : FailSeq} (hG : GoodLimit F)

/-- **5.1 EDITGAP.** -/
theorem noGridWindows_of_noCoreWindows (hW : NoCoreWindows hG) : NoGridWindows hG := by
  intro k hk hyp
  obtain ⟨j₀, hj⟩ := EditGap.exists_coord hG k hk hyp
  obtain ⟨g, hg, hθg⟩ := EditGap.coord_nontrivial hG hk hj
  exact hW ⟨Torus.G10.coordChar j₀, g, hg, hθg⟩ fun i hi =>
    EditGap.core_in_window hG hk hj (i := i) fun ε hε => (hyp ε hε).mono fun n hn => hn i hi

/-- **5.2** under `NoCoreWindows` alone. -/
theorem gridRadius_of_noCoreWindows (hW : NoCoreWindows hG) : GridRadius hG :=
  gridRadius_of_noGridWindows hG (noGridWindows_of_noCoreWindows hG hW)

/-- **5.5** under `NoCoreWindows` alone. -/
theorem limit_is_torus' (hW : NoCoreWindows hG) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ χs : Fin d → ContinuousAddMonoidHom Amb UnitAddCircle,
      Set.BijOn (fun x i => χs i x) hG.L.G Set.univ :=
  Torus.limit_is_torus_of_gridRadius hG (gridRadius_of_noCoreWindows hG hW)

/-- **The §5 output** from `NoCoreWindows` and the conclusion of 5.7–5.8 only. -/
theorem circleModel_exists_of₁ (hW : NoCoreWindows hG)
    (hcirc : ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle, Set.BijOn χ hG.L.G Set.univ) :
    ∃ M : CircleModel F, M.toGoodLimit = hG :=
  circleModel_exists_of₂ hG hW (noGridWindows_of_noCoreWindows hG) hcirc

end BridgePlan

end
