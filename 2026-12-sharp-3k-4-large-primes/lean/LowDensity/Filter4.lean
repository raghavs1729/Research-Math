/-
Degree-3 Chebyshev filter in ZMod p, with the improved inner-mass bound.

Setting as in `Filter.lean` / `Filter3.lean`: `S, D, M ⊆ ZMod p`, `E = S - S`, `0 ∈ D ⊆ E`,
`D + M ⊆ E`.  With `μ_D` uniform on `D`,
  `Q g (x) = |S|⁻¹ ∑_{z ∈ S} g (x - z)`,  `P g (x) = |S|⁻² ∑_{z,z' ∈ S} g (x - z + z')`,
`K = T₃(1/q) = 4/q³ - 3/q` and `f = K⁻¹ (4 q⁻³ P Q μ_D - 3 q⁻¹ Q μ_D)`:
  mass 1; support in `D + E + S`; `∑ f² ≤ 1/p + (1/|D| - 1/p) / K²`
  (Parseval and `|T₃(u)| ≤ 1` on `[0,1]`).
Inner mass on `E + S`: the lower term is supported in `D + S ⊆ E + S`; a leading sample
`d + (z₁ - z₁') + z₂` lies in `E + S` if `z₁ - z₁' ∈ M`, or `z₂ - z₁' ∈ M`, or `d ∈ T_{z₁}`.
Given `z₁'`, the first two events are independent, each of probability `g(z₁') ≥ ν`, and
`E g = c' ≥ c`; so the failure probability is at most `(1 - τ)(1 - c)(1 - ν)`.
-/
import LowDensity.Filter3

open Finset
open scoped Pointwise

namespace LowDensityLib

variable {p : ℕ} [Fact p.Prime]

/-- `T₃(1/q)`. -/
noncomputable def cheb3 (q : ℝ) : ℝ := 4 / q ^ 3 - 3 / q

/-- Inner-mass threshold for the degree-3 filter. -/
noncomputable def innerMassDeg3 (q c τ ν : ℝ) : ℝ :=
  1 - 4 / (q ^ 3 * cheb3 q) * ((1 - τ) * (1 - c) * (1 - ν))

section Deg3

variable (S : Finset (ZMod p))

/-- Averaging over translates by `z ∈ S`. -/
noncomputable def avg1 (g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  (∑ z ∈ S, g (x - z)) / (S.card : ℝ)

theorem avg1_sum (hS : S.Nonempty) (g : ZMod p → ℝ) : ∑ x, avg1 S g x = ∑ x, g x := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold avg1
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sum_shift, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem avg1_supp (g : ZMod p → ℝ) (A : Finset (ZMod p)) (h : ∀ x, x ∉ A → g x = 0) :
    ∀ x, x ∉ A + S → avg1 S g x = 0 := by
  intro x hx
  unfold avg1
  rw [Finset.sum_eq_zero, zero_div]
  intro z hz
  by_contra hne
  apply hx
  have hA : x - z ∈ A := by
    by_contra hA
    exact hne (h _ hA)
  have : x = (x - z) + z := by ring
  rw [this]
  exact Finset.add_mem_add hA hz

theorem ft_avg1 (g : ZMod p → ℝ) (k : ZMod p) :
    ft (avg1 S g) k = (∑ z ∈ S, chi k z) / ((S.card : ℝ) : ℂ) * ft g k := by
  have key : ∀ a : ZMod p, ∑ x, (g (x - a) : ℂ) * chi k x = chi k a * ft g k := by
    intro a
    unfold ft
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => (g (x - a) : ℂ) * chi k x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right, chi_add]
    ring
  have : ft (avg1 S g) k = (∑ z ∈ S, ∑ x, (g (x - z) : ℂ) * chi k x)
      / ((S.card : ℝ) : ℂ) := by
    unfold ft avg1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    push_cast
    rw [← Finset.sum_mul]
    ring
  rw [this]
  simp only [key]
  rw [← Finset.sum_mul]
  ring

end Deg3

theorem filterDeg3 (S D M : Finset (ZMod p)) (hS : S.Nonempty) (hD0 : (0 : ZMod p) ∈ D)
    (hDE : D ⊆ S - S) (hDM : D + M ⊆ S - S)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ S, chi k z‖ ≤ q * S.card)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ))
    (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hν : ∀ z' ∈ S, ν * (S.card : ℝ) ≤ ((S.filter (fun z => z - z' ∈ M)).card : ℝ))
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hT : ∀ z ∈ S, ∃ T : Finset (ZMod p), T ⊆ D ∧ τ * (D.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ d ∈ T, ∀ z' ∈ S, d + z - z' ∈ S - S) :
    ∃ f : ZMod p → ℝ,
      (∑ x, f x = 1) ∧
      (∀ x, x ∉ D + (S - S) + S → f x = 0) ∧
      (innerMassDeg3 q c τ ν ≤ ∑ x ∈ (S - S) + S, f x) ∧
      (∑ x, f x ^ 2 ≤ 1 / (p : ℝ) + (1 / (D.card : ℝ) - 1 / (p : ℝ)) / cheb3 q ^ 2) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hd : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.2 ⟨0, hD0⟩
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hq3 : 0 < q ^ 3 := by positivity
  have hKe : cheb3 q = (4 - 3 * q ^ 2) / q ^ 3 := by unfold cheb3; field_simp
  have hK : 0 < cheb3 q := by
    rw [hKe]; apply div_pos _ hq3; linarith
  set K := cheb3 q with hKdef
  set E := S - S with hE
  have h0E : (0 : ZMod p) ∈ E := by
    obtain ⟨z, hz⟩ := hS
    have := Finset.sub_mem_sub hz hz
    rwa [sub_self] at this
  set μ : ZMod p → ℝ := fun x => if x ∈ D then 1 / (D.card : ℝ) else 0 with hμ
  have hμ0 : ∀ x, 0 ≤ μ x := by
    intro x; simp only [hμ]; split_ifs
    · positivity
    · exact le_rfl
  have hμsum : ∑ x, μ x = 1 := by
    simp only [hμ]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hμsq : ∑ x, μ x ^ 2 = 1 / (D.card : ℝ) := by
    have : ∀ x, μ x ^ 2 = if x ∈ D then (1 / (D.card : ℝ)) ^ 2 else 0 := by
      intro x; simp only [hμ]; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hμsupp : ∀ x, x ∉ D → μ x = 0 := by
    intro x hx; simp [hμ, hx]
  set g1 := avg1 S μ with hg1
  set g2 := avg S g1 with hg2
  have hg1sum : ∑ x, g1 x = 1 := by rw [hg1, avg1_sum S hS, hμsum]
  have hg2sum : ∑ x, g2 x = 1 := by rw [hg2, avg_sum S hS, hg1sum]
  have hg1supp : ∀ x, x ∉ D + S → g1 x = 0 := avg1_supp S μ D hμsupp
  have hg2supp : ∀ x, x ∉ D + E + S → g2 x = 0 := by
    have := avg_supp S g1 (D + S) hg1supp
    rwa [add_right_comm] at this
  set a : ℝ := 4 / q ^ 3 / K with ha
  set b : ℝ := -(3 / q / K) with hb
  have hab : a + b = 1 := by
    have hKe' : K = 4 / q ^ 3 - 3 / q := rfl
    have : a + b = (4 / q ^ 3 - 3 / q) / K := by rw [ha, hb]; ring
    rw [this, ← hKe', div_self hK.ne']
  refine ⟨fun x => a * g2 x + b * g1 x, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hg2sum, hg1sum]
    linarith
  · intro x hx
    have h1 : x ∉ D + S := fun h => hx (by
      obtain ⟨δ, hδ, z, hz, rfl⟩ := Finset.mem_add.1 h
      have := Finset.add_mem_add (Finset.add_mem_add hδ h0E) hz
      rwa [add_zero] at this)
    simp only [hg2supp x hx, hg1supp x h1]
    ring
  · -- inner mass
    set I := E + S with hI
    have hDSI : D + S ⊆ I := Finset.add_subset_add_right hDE
    have hg1I : ∑ x ∈ I, g1 x = 1 := by
      rw [← hg1sum]
      exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hg1supp x (fun h => hx (hDSI h)))
    set Q := S ×ˢ S with hQ
    set u : ZMod p × ZMod p → ℝ := fun w => if w.1 - w.2 ∈ M then 1 else 0 with hu
    have hu01 : ∀ w, 0 ≤ u w ∧ u w ≤ 1 := by
      intro w; simp only [hu]; split_ifs <;> simp
    set m : ℝ := ∑ w ∈ Q, u w with hm
    have hmcard : m = ((Q.filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ) := by
      rw [hm]; simp only [hu]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcm : c * (S.card : ℝ) ^ 2 ≤ m := by rw [hmcard]; exact hc
    set B : ZMod p → ℝ := fun z' => ∑ z ∈ S, (1 - u (z, z')) with hB
    have hB0 : ∀ z', 0 ≤ B z' := fun z' =>
      Finset.sum_nonneg (fun z _ => sub_nonneg.2 (hu01 _).2)
    have hBle : ∀ z' ∈ S, B z' ≤ (1 - ν) * S.card := by
      intro z' hz'
      have e : B z' = S.card - ((S.filter (fun z => z - z' ∈ M)).card : ℝ) := by
        simp only [hB, hu]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [e]; linarith [hν z' hz']
    have hBsum : ∑ z' ∈ S, B z' = (S.card : ℝ) ^ 2 - m := by
      simp only [hB]
      rw [hm, hQ, Finset.sum_product_right]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    set G : ZMod p × ZMod p → ZMod p → ℝ :=
      fun w z => ∑ x ∈ I, μ (x - (w.1 - w.2) - z) with hG
    have hGge : ∀ w ∈ Q, ∀ z ∈ S, 1 - (1 - τ) * ((1 - u w) * (1 - u (z, w.2))) ≤ G w z := by
      intro w hw z hz
      rw [Finset.mem_product] at hw
      have hGnn : 0 ≤ G w z := Finset.sum_nonneg (fun _ _ => hμ0 _)
      have hfull : (w.1 - w.2 ∈ M ∨ z - w.2 ∈ M) → G w z = 1 := by
        intro hor
        rw [hG]
        simp only
        rw [← hμsum, ← sum_shift μ ((w.1 - w.2) + z)]
        simp only [← sub_sub]
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hμsupp _ (fun h => hx ?_))
        rcases hor with h1 | h1
        · have e : x = ((x - (w.1 - w.2) - z) + (w.1 - w.2)) + z := by ring
          rw [e]
          exact Finset.add_mem_add (hDM (Finset.add_mem_add h h1)) hz
        · have e : x = ((x - (w.1 - w.2) - z) + (z - w.2)) + w.1 := by ring
          rw [e]
          exact Finset.add_mem_add (hDM (Finset.add_mem_add h h1)) hw.1
      by_cases h1 : w.1 - w.2 ∈ M
      · rw [hfull (Or.inl h1)]; simp [hu, h1]
      · by_cases h2 : z - w.2 ∈ M
        · rw [hfull (Or.inr h2)]; simp [hu, h2]
        · have hτG : τ ≤ G w z := by
            obtain ⟨T, hTD, hTc, hTE⟩ := hT w.1 hw.1
            set a0 : ZMod p := (w.1 - w.2) + z with ha0
            have hsubI : T.image (fun δ => δ + a0) ⊆ I := by
              intro x hx
              obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hx
              have e : δ + a0 = (δ + w.1 - w.2) + z := by rw [ha0]; ring
              rw [e]
              exact Finset.add_mem_add (hTE δ hδ w.2 hw.2) hz
            have hle : ∑ x ∈ T.image (fun δ => δ + a0), μ (x - (w.1 - w.2) - z)
                ≤ G w z :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => hμ0 _)
            rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)] at hle
            have hval : ∑ δ ∈ T, μ (δ + a0 - (w.1 - w.2) - z)
                = (T.card : ℝ) / D.card := by
              have : ∀ δ ∈ T, μ (δ + a0 - (w.1 - w.2) - z) = 1 / (D.card : ℝ) := by
                intro δ hδ
                have e : δ + a0 - (w.1 - w.2) - z = δ := by rw [ha0]; ring
                rw [e]; simp [hμ, hTD hδ]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
            rw [hval] at hle
            refine le_trans ?_ hle
            rw [le_div_iff₀ hd]; exact hTc
          simp [hu, h1, h2]; linarith
    have hg2I : ∑ x ∈ I, g2 x = (∑ w ∈ Q, ∑ z ∈ S, G w z) / ((S.card : ℝ) * (S.card : ℝ) ^ 2) := by
      simp only [hg2, hg1, avg, avg1, hG]
      rw [← Finset.sum_div]
      simp only [← Finset.sum_div]
      rw [div_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.sum_comm]
    have hsum : ∑ w ∈ Q, ∑ z ∈ S, (1 - (1 - τ) * ((1 - u w) * (1 - u (z, w.2))))
        = (S.card : ℝ) * (S.card : ℝ) ^ 2 - (1 - τ) * ∑ z' ∈ S, B z' ^ 2 := by
      have e1 : ∀ w : ZMod p × ZMod p, ∑ z ∈ S, (1 - (1 - τ) * ((1 - u w) * (1 - u (z, w.2))))
          = S.card - (1 - τ) * ((1 - u w) * B w.2) := by
        intro w
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      simp only [e1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hQ,
        Finset.card_product, Finset.sum_product_right]
      have e2 : ∀ z' : ZMod p, ∑ z ∈ S, (1 - u (z, z')) * B z' = B z' ^ 2 := by
        intro z'
        rw [← Finset.sum_mul, sq]
      simp only [e2]
      push_cast; ring
    have hBsq : ∑ z' ∈ S, B z' ^ 2 ≤ (1 - ν) * (1 - c) * ((S.card : ℝ) * (S.card : ℝ) ^ 2) := by
      have h1 : ∑ z' ∈ S, B z' ^ 2 ≤ ∑ z' ∈ S, (1 - ν) * S.card * B z' := by
        refine Finset.sum_le_sum (fun z' hz' => ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hBle z' hz') (hB0 z')
      rw [← Finset.mul_sum, hBsum] at h1
      have h2 : (S.card : ℝ) ^ 2 - m ≤ (1 - c) * (S.card : ℝ) ^ 2 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (sub_nonneg.2 hν1) hs.le)
      linarith
    have hg2ge : 1 - (1 - τ) * (1 - c) * (1 - ν) ≤ ∑ x ∈ I, g2 x := by
      rw [hg2I, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_trans (le_of_eq hsum.symm)
        (Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun z hz => hGge w hw z hz))))
      have h4 := mul_le_mul_of_nonneg_left hBsq (sub_nonneg.2 hτ1)
      linarith
    have ha0 : 0 < a := by rw [ha]; positivity
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg1I]
    have : innerMassDeg3 q c τ ν = a * (1 - (1 - τ) * (1 - c) * (1 - ν)) + b * 1 := by
      unfold innerMassDeg3
      rw [← hKdef]
      have : b * 1 = 1 - a := by linarith
      rw [this, ha]; field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hg2ge ha0.le
    linarith
  · set f : ZMod p → ℝ := fun x => a * g2 x + b * g1 x with hf
    have hfsum : ∑ x, f x = 1 := by
      simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, hg2sum, hg1sum]
      linarith
    set A : ZMod p → ℂ := fun k => ∑ z ∈ S, chi k z with hA
    set r : ZMod p → ℝ := fun k => ‖A k‖ ^ 2 / (S.card : ℝ) ^ 2 with hr
    have hft : ∀ k, ft f k = ((a * r k + b : ℝ) : ℂ) * (A k / ((S.card : ℝ) : ℂ)) * ft μ k := by
      intro k
      have e1 : ft g1 k = A k / ((S.card : ℝ) : ℂ) * ft μ k := ft_avg1 S μ k
      have e2 : ft g2 k = (r k : ℂ) * ft g1 k := ft_avg S g1 k
      rw [hf, ft_add (fun x => a * g2 x) (fun x => b * g1 x), ft_smul, ft_smul, e2, e1]
      push_cast
      ring
    have hbound : ∀ k, k ≠ 0 → ‖ft f k‖ ^ 2 ≤ ‖ft μ k‖ ^ 2 / K ^ 2 := by
      intro k hk
      set t := ‖A k‖ / (q * S.card) with ht
      have hqs : 0 < q * S.card := by positivity
      have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hqs.le
      have ht1 : t ≤ 1 := by rw [ht, div_le_one hqs]; exact hspec k hk
      have hAt : ‖A k‖ = t * (q * S.card) := by rw [ht]; field_simp
      have hcoef : (a * r k + b) * (‖A k‖ / S.card) = (4 * t ^ 3 - 3 * t) / K := by
        simp only [hr]
        rw [hAt, ha, hb]; field_simp; ring
      have hsq : (4 * t ^ 3 - 3 * t) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) (by linarith : (0:ℝ) ≤ 1 + t))
          (sq_nonneg (4 * t ^ 2 - 1))]
      have hn : ‖ft f k‖ = |a * r k + b| * (‖A k‖ / S.card) * ‖ft μ k‖ := by
        rw [hft k, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs]
      have hn2 : ‖ft f k‖ ^ 2 = ((4 * t ^ 3 - 3 * t) / K) ^ 2 * ‖ft μ k‖ ^ 2 := by
        rw [hn, ← hcoef, mul_pow, mul_pow, mul_pow, sq_abs]
      rw [hn2, div_pow]
      have hK2 : 0 < K ^ 2 := by positivity
      calc _ ≤ 1 / K ^ 2 * ‖ft μ k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq hK2.le) (sq_nonneg _)
        _ = _ := by ring
    have hPf := parseval f
    have hPμ := parseval μ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at hPf hPμ
    rw [ft_zero, hfsum] at hPf
    rw [ft_zero, hμsum, hμsq] at hPμ
    simp only [Complex.ofReal_one, norm_one, one_pow] at hPf hPμ
    have hle : ∑ k ∈ Finset.univ.erase (0 : ZMod p), ‖ft f k‖ ^ 2
        ≤ (∑ k ∈ Finset.univ.erase (0 : ZMod p), ‖ft μ k‖ ^ 2) / K ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun k hk => hbound k (Finset.ne_of_mem_erase hk))
    have hK2 : 0 < K ^ 2 := by positivity
    have e : ∑ k ∈ Finset.univ.erase (0 : ZMod p), ‖ft μ k‖ ^ 2 = (p : ℝ) * (1 / D.card) - 1 := by
      linarith
    rw [e] at hle
    have hfin : (p : ℝ) * ∑ x, f x ^ 2 ≤ 1 + ((p : ℝ) * (1 / D.card) - 1) / K ^ 2 := by linarith
    have : 1 / (p : ℝ) + (1 / (D.card : ℝ) - 1 / (p : ℝ)) / K ^ 2
        = (1 + ((p : ℝ) * (1 / D.card) - 1) / K ^ 2) / p := by
      field_simp
    rw [this, le_div_iff₀ hp]
    linarith

theorem engineDeg3 (S D M : Finset (ZMod p)) (hS : S.Nonempty) (hD0 : (0 : ZMod p) ∈ D)
    (hDE : D ⊆ S - S) (hDM : D + M ⊆ S - S)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ S, chi k z‖ ≤ q * S.card)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ))
    (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hν : ∀ z' ∈ S, ν * (S.card : ℝ) ≤ ((S.filter (fun z => z - z' ∈ M)).card : ℝ))
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hT : ∀ z ∈ S, ∃ T : Finset (ZMod p), T ⊆ D ∧ τ * (D.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ d ∈ T, ∀ z' ∈ S, d + z - z' ∈ S - S)
    (W H : ℝ) (hW : 0 < W) (hWH : W < H)
    (hIn : (((S - S) + S).card : ℝ) ≤ W)
    (hOut : ((D + (S - S) + S).card : ℝ) ≤ H) :
    1 + (max 0 (innerMassDeg3 q c τ ν * H - W)) ^ 2 / (W * (H - W)) ≤
      H * (1 / (p : ℝ) + (1 / (D.card : ℝ) - 1 / (p : ℝ)) / cheb3 q ^ 2) := by
  classical
  obtain ⟨f, hmass, hsupp, hin, hl2⟩ := filterDeg3 S D M hS hD0 hDE hDM q hq0 hq1 hspec c hc0 hc1 hc
    ν hν0 hν1 hν τ hτ0 hτ1 hT
  have hq3 : 0 < q ^ 3 := by positivity
  have hK : 0 < cheb3 q := by
    have hKe : cheb3 q = (4 - 3 * q ^ 2) / q ^ 3 := by unfold cheb3; field_simp
    rw [hKe]; apply div_pos _ hq3; nlinarith
  have hv1 : innerMassDeg3 q c τ ν ≤ 1 := by
    unfold innerMassDeg3
    have h1 := sub_nonneg.2 hτ1
    have h2 := sub_nonneg.2 hc1
    have h3 := sub_nonneg.2 hν1
    have : 0 ≤ 4 / (q ^ 3 * cheb3 q) * ((1 - τ) * (1 - c) * (1 - ν)) := by positivity
    linarith
  have hsub : (S - S) + S ⊆ D + (S - S) + S := by
    apply Finset.add_subset_add_right
    intro x hx
    have := Finset.add_mem_add hD0 hx
    rwa [zero_add] at this
  have key := nested_support f ((S - S) + S) (D + (S - S) + S) hsub hsupp hmass
    (innerMassDeg3 q c τ ν) W H hin hv1 hW hWH hIn hOut
  exact key.trans (mul_le_mul_of_nonneg_left hl2 (hW.trans hWH).le)

end LowDensityLib

#print axioms LowDensityLib.engineDeg3
