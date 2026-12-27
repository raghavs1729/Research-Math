/-
Degree-4 filter with an improved inner-mass bound.

Extra observation: if for every `z ∈ S` there is a set `T ⊆ D` of density at least `τ` in `D`
with `d + z - z' ∈ S - S` for all `d ∈ T`, `z' ∈ S`, then a leading sample
`d + (z₁ - z₁') + (z₂ - z₂')` already lies in `2(S - S)` whenever `d ∈ T_{z₁}`, independently of
the two pairs.  So the failure probability gains the factor `(1 - τ)`.
(In the application `S = Y + V`, `D = Y - Y`: for `z = y₀ + v₀` take `T = Y - y₀`, `τ = |Y| / |D|`.)
-/
import LowDensity.Filter

open Finset
open scoped Pointwise

namespace LowDensityLib

variable {p : ℕ} [Fact p.Prime]

/-- Inner-mass threshold with the extra factor `(1 - τ)`. -/
noncomputable def innerMass3 (q c τ : ℝ) : ℝ :=
  1 - 8 / (q ^ 4 * cheb4 q) * ((1 - τ) * (1 - c) ^ 2)

theorem filter43 (S D M : Finset (ZMod p)) (hS : S.Nonempty) (hD0 : (0 : ZMod p) ∈ D)
    (hDE : D ⊆ S - S) (hDM : D + M ⊆ S - S)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ S, chi k z‖ ≤ q * S.card)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ))
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hT : ∀ z ∈ S, ∃ T : Finset (ZMod p), T ⊆ D ∧ τ * (D.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ d ∈ T, ∀ z' ∈ S, d + z - z' ∈ S - S) :
    ∃ f : ZMod p → ℝ,
      (∑ x, f x = 1) ∧
      (∀ x, x ∉ D + (S - S) + (S - S) → f x = 0) ∧
      (innerMass3 q c τ ≤ ∑ x ∈ (S - S) + (S - S), f x) ∧
      (∑ x, f x ^ 2 ≤ 1 / (p : ℝ) + (1 / (D.card : ℝ) - 1 / (p : ℝ)) / cheb4 q ^ 2) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hd : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.2 ⟨0, hD0⟩
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hq4 : 0 < q ^ 4 := by positivity
  have hK1 : 1 < cheb4 q := by
    unfold cheb4
    have : 8 / q ^ 4 - 8 / q ^ 2 = 8 * (1 - q ^ 2) / q ^ 4 := by field_simp
    have h2 : 0 < 8 * (1 - q ^ 2) / q ^ 4 := by
      apply div_pos _ hq4; linarith
    linarith
  have hK : 0 < cheb4 q := by linarith
  set K := cheb4 q with hKdef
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
  set g1 := avg S μ with hg1
  set g2 := avg S g1 with hg2
  have hg1sum : ∑ x, g1 x = 1 := by rw [hg1, avg_sum S hS, hμsum]
  have hg2sum : ∑ x, g2 x = 1 := by rw [hg2, avg_sum S hS, hg1sum]
  have hg1supp : ∀ x, x ∉ D + E → g1 x = 0 := avg_supp S μ D hμsupp
  have hg2supp : ∀ x, x ∉ D + E + E → g2 x = 0 := avg_supp S g1 (D + E) hg1supp
  have hg1nn : ∀ x, 0 ≤ g1 x := avg_nonneg S μ hμ0
  set a : ℝ := 8 / q ^ 4 / K with ha
  set b : ℝ := -(8 / q ^ 2 / K) with hb
  have hab : a + b + 1 / K = 1 := by
    have hKe : K = 8 / q ^ 4 - 8 / q ^ 2 + 1 := rfl
    have : a + b + 1 / K = (8 / q ^ 4 - 8 / q ^ 2 + 1) / K := by rw [ha, hb]; ring
    rw [this, ← hKe, div_self hK.ne']
  refine ⟨fun x => a * g2 x + (b * g1 x + 1 / K * μ x), ?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hg2sum, hg1sum, hμsum]
    linarith
  · intro x hx
    have h1 : x ∉ D + E := fun h => hx (by
      have := Finset.add_mem_add h h0E
      rwa [add_zero] at this)
    have h2 : x ∉ D := fun h => h1 (by
      have := Finset.add_mem_add h h0E
      rwa [add_zero] at this)
    simp only [hg2supp x hx, hg1supp x h1, hμsupp x h2]
    ring
  · -- inner mass
    set I := E + E with hI
    have hDI : D ⊆ I := by
      intro x hx
      have := Finset.add_mem_add (hDE hx) h0E
      rwa [add_zero] at this
    have hDEI : D + E ⊆ I := Finset.add_subset_add_right hDE
    have hμI : ∑ x ∈ I, μ x = 1 := by
      rw [← hμsum]
      exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hμsupp x (fun h => hx (hDI h)))
    have hg1I : ∑ x ∈ I, g1 x = 1 := by
      rw [← hg1sum]
      exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hg1supp x (fun h => hx (hDEI h)))
    -- G
    set Q := S ×ˢ S with hQ
    set u : ZMod p × ZMod p → ℝ := fun w => if w.1 - w.2 ∈ M then 1 else 0 with hu
    have hu01 : ∀ w, 0 ≤ u w ∧ u w ≤ 1 := by
      intro w; simp only [hu]; split_ifs <;> simp
    set m : ℝ := ∑ w ∈ Q, u w with hm
    have hmcard : m = ((Q.filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ) := by
      rw [hm]; simp only [hu]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hQcard : (Q.card : ℝ) = (S.card : ℝ) ^ 2 := by
      rw [hQ, Finset.card_product]; push_cast; ring
    have hmle : m ≤ (S.card : ℝ) ^ 2 := by
      rw [hmcard, ← hQcard]
      exact_mod_cast Finset.card_filter_le _ _
    have hcm : c * (S.card : ℝ) ^ 2 ≤ m := by rw [hmcard]; exact hc
    set G : ZMod p × ZMod p → ZMod p × ZMod p → ℝ :=
      fun w w' => ∑ x ∈ I, μ (x - (w.1 - w.2) - (w'.1 - w'.2)) with hG
    have hGge : ∀ w ∈ Q, ∀ w' ∈ Q, 1 - (1 - τ) * ((1 - u w) * (1 - u w')) ≤ G w w' := by
      intro w hw w' hw'
      have hGnn : 0 ≤ G w w' := Finset.sum_nonneg (fun _ _ => hμ0 _)
      have hfull : (w.1 - w.2 ∈ M ∨ w'.1 - w'.2 ∈ M) → G w w' = 1 := by
        intro hor
        rw [hG]
        simp only
        rw [← hμsum, ← sum_shift μ ((w.1 - w.2) + (w'.1 - w'.2))]
        simp only [← sub_sub]
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hμsupp _ (fun h => hx ?_))
        rw [Finset.mem_product] at hw hw'
        rcases hor with h1 | h1
        · have e : x = ((x - (w.1 - w.2) - (w'.1 - w'.2)) + (w.1 - w.2)) + (w'.1 - w'.2) := by ring
          rw [e]
          exact Finset.add_mem_add (hDM (Finset.add_mem_add h h1)) (Finset.sub_mem_sub hw'.1 hw'.2)
        · have e : x = ((x - (w.1 - w.2) - (w'.1 - w'.2)) + (w'.1 - w'.2)) + (w.1 - w.2) := by ring
          rw [e]
          exact Finset.add_mem_add (hDM (Finset.add_mem_add h h1)) (Finset.sub_mem_sub hw.1 hw.2)
      by_cases h1 : w.1 - w.2 ∈ M
      · rw [hfull (Or.inl h1)]; simp [hu, h1]
      · by_cases h2 : w'.1 - w'.2 ∈ M
        · rw [hfull (Or.inr h2)]; simp [hu, h2]
        · have hτG : τ ≤ G w w' := by
            rw [Finset.mem_product] at hw hw'
            obtain ⟨T, hTD, hTc, hTE⟩ := hT w.1 hw.1
            set a0 : ZMod p := (w.1 - w.2) + (w'.1 - w'.2) with ha0
            have hsubI : T.image (fun δ => δ + a0) ⊆ I := by
              intro x hx
              obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hx
              have e : δ + a0 = (δ + w.1 - w.2) + (w'.1 - w'.2) := by rw [ha0]; ring
              rw [e]
              exact Finset.add_mem_add (hTE δ hδ w.2 hw.2) (Finset.sub_mem_sub hw'.1 hw'.2)
            have hle : ∑ x ∈ T.image (fun δ => δ + a0), μ (x - (w.1 - w.2) - (w'.1 - w'.2))
                ≤ G w w' :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => hμ0 _)
            rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)] at hle
            have hval : ∑ δ ∈ T, μ (δ + a0 - (w.1 - w.2) - (w'.1 - w'.2))
                = (T.card : ℝ) / D.card := by
              have : ∀ δ ∈ T, μ (δ + a0 - (w.1 - w.2) - (w'.1 - w'.2)) = 1 / (D.card : ℝ) := by
                intro δ hδ
                have e : δ + a0 - (w.1 - w.2) - (w'.1 - w'.2) = δ := by rw [ha0]; ring
                rw [e]; simp [hμ, hTD hδ]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
            rw [hval] at hle
            refine le_trans ?_ hle
            rw [le_div_iff₀ hd]; exact hTc
          simp [hu, h1, h2]; linarith
    have hg2I : ∑ x ∈ I, g2 x = (∑ w ∈ Q, ∑ w' ∈ Q, G w w') / ((S.card : ℝ) ^ 2) ^ 2 := by
      simp only [hg2, hg1, avg, hG]
      rw [← Finset.sum_div]
      simp only [← Finset.sum_div]
      rw [div_div, ← sq]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.sum_comm]
    have hsum : ∑ w ∈ Q, ∑ w' ∈ Q, (1 - (1 - τ) * ((1 - u w) * (1 - u w')))
        = ((S.card : ℝ) ^ 2) ^ 2 - (1 - τ) * ((S.card : ℝ) ^ 2 - m) ^ 2 := by
      have e1 : ∑ w ∈ Q, (1 - u w) = (S.card : ℝ) ^ 2 - m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hQcard]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1,
        Finset.sum_const, nsmul_eq_mul, mul_one, hQcard]
      ring
    have hg2ge : 1 - (1 - τ) * (1 - c) ^ 2 ≤ ∑ x ∈ I, g2 x := by
      rw [hg2I, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_trans (le_of_eq hsum.symm)
        (Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun w' hw' => hGge w hw w' hw'))))
      have hN : 0 < (S.card : ℝ) ^ 2 := by positivity
      have h1 : 0 ≤ (S.card : ℝ) ^ 2 - m := by linarith
      have h2 : (S.card : ℝ) ^ 2 - m ≤ (1 - c) * (S.card : ℝ) ^ 2 := by linarith
      have h3 : ((S.card : ℝ) ^ 2 - m) ^ 2 ≤ ((1 - c) * (S.card : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hτ1)
      nlinarith
    have ha0 : 0 < a := by rw [ha]; positivity
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hg1I, hμI]
    have : innerMass3 q c τ = a * (1 - (1 - τ) * (1 - c) ^ 2) + (b * 1 + 1 / K * 1) := by
      unfold innerMass3
      rw [← hKdef]
      have : b * 1 + 1 / K * 1 = 1 - a := by linarith
      rw [this, ha]; field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hg2ge ha0.le
    linarith
  · set f : ZMod p → ℝ := fun x => a * g2 x + (b * g1 x + 1 / K * μ x) with hf
    have hfsum : ∑ x, f x = 1 := by
      simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, hg2sum, hg1sum, hμsum]
      linarith
    set r : ZMod p → ℝ := fun k => ‖∑ z ∈ S, chi k z‖ ^ 2 / (S.card : ℝ) ^ 2 with hr
    have hft : ∀ k, ft f k = ((a * r k ^ 2 + b * r k + 1 / K : ℝ) : ℂ) * ft μ k := by
      intro k
      have e1 : ft g1 k = (r k : ℂ) * ft μ k := ft_avg S μ k
      have e2 : ft g2 k = (r k : ℂ) * ft g1 k := ft_avg S g1 k
      rw [hf, ft_add (fun x => a * g2 x) (fun x => b * g1 x + 1 / K * μ x),
        ft_add (fun x => b * g1 x) (fun x => 1 / K * μ x), ft_smul, ft_smul, ft_smul, e2, e1]
      push_cast
      ring
    have hbound : ∀ k, k ≠ 0 → ‖ft f k‖ ^ 2 ≤ ‖ft μ k‖ ^ 2 / K ^ 2 := by
      intro k hk
      have hr0 : 0 ≤ r k := by simp only [hr]; positivity
      have hrq : r k ≤ q ^ 2 := by
        simp only [hr]
        rw [div_le_iff₀ (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hspec k hk) 2
      set t := r k / q ^ 2 with ht
      have hq2' : 0 < q ^ 2 := by positivity
      have ht0 : 0 ≤ t := div_nonneg hr0 hq2'.le
      have ht1 : t ≤ 1 := by rw [ht, div_le_one hq2']; exact hrq
      have hrt : r k = t * q ^ 2 := by rw [ht]; field_simp
      have hcoef : a * r k ^ 2 + b * r k + 1 / K = (8 * t ^ 2 - 8 * t + 1) / K := by
        rw [hrt, ha, hb]; field_simp; ring
      have habs : |a * r k ^ 2 + b * r k + 1 / K| ≤ 1 / K := by
        rw [hcoef, abs_div, abs_of_pos hK]
        apply div_le_div_of_nonneg_right _ hK.le
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * t - 1)]
      rw [hft k, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have h1 : |a * r k ^ 2 + b * r k + 1 / K| ^ 2 ≤ (1 / K) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc _ ≤ (1 / K) ^ 2 * ‖ft μ k‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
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

theorem engine3 (S D M : Finset (ZMod p)) (hS : S.Nonempty) (hD0 : (0 : ZMod p) ∈ D)
    (hDE : D ⊆ S - S) (hDM : D + M ⊆ S - S)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ S, chi k z‖ ≤ q * S.card)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ))
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hT : ∀ z ∈ S, ∃ T : Finset (ZMod p), T ⊆ D ∧ τ * (D.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ d ∈ T, ∀ z' ∈ S, d + z - z' ∈ S - S)
    (W H : ℝ) (hW : 0 < W) (hWH : W < H)
    (hIn : (((S - S) + (S - S)).card : ℝ) ≤ W)
    (hOut : ((D + (S - S) + (S - S)).card : ℝ) ≤ H) :
    1 + (max 0 (innerMass3 q c τ * H - W)) ^ 2 / (W * (H - W)) ≤
      H * (1 / (p : ℝ) + (1 / (D.card : ℝ) - 1 / (p : ℝ)) / cheb4 q ^ 2) := by
  classical
  obtain ⟨f, hmass, hsupp, hin, hl2⟩ := filter43 S D M hS hD0 hDE hDM q hq0 hq1 hspec c hc0 hc1 hc τ hτ0 hτ1 hT
  have hq4 : 0 < q ^ 4 := by positivity
  have hK : 0 < cheb4 q := by
    unfold cheb4
    have : 8 / q ^ 4 - 8 / q ^ 2 = 8 * (1 - q ^ 2) / q ^ 4 := by field_simp
    have h2 : 0 < 8 * (1 - q ^ 2) / q ^ 4 := by
      apply div_pos _ hq4; nlinarith
    linarith
  have hv1 : innerMass3 q c τ ≤ 1 := by
    unfold innerMass3
    have : 0 ≤ 8 / (q ^ 4 * cheb4 q) * ((1 - τ) * (1 - c) ^ 2) := by
      have := sub_nonneg.2 hτ1
      positivity
    linarith
  have hsub : (S - S) + (S - S) ⊆ D + (S - S) + (S - S) := by
    apply Finset.add_subset_add_right
    intro x hx
    have := Finset.add_mem_add hD0 hx
    rwa [zero_add] at this
  have key := nested_support f ((S - S) + (S - S)) (D + (S - S) + (S - S)) hsub hsupp hmass
    (innerMass3 q c τ) W H hin hv1 hW hWH hIn hOut
  exact key.trans (mul_le_mul_of_nonneg_left hl2 (hW.trans hWH).le)

end LowDensityLib

#print axioms LowDensityLib.engine3
