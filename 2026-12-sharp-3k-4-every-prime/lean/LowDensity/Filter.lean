/-
Degree-4 Chebyshev filter in ZMod p (steps S16 and S18 of PROOF-OUTLINE; working note SHELL,
"Two nested supports", specialised to i = 4, combined with `nested_support`).

Setting: `S, D, M ⊆ ZMod p`, `E = S - S`, with `0 ∈ D ⊆ E` and `D + M ⊆ E`.
Spectral hypothesis: every nontrivial character sum of `S` is at most `q |S|` in modulus.
`c` is a lower bound for the probability that `z - z' ∈ M` for independent uniform `z, z' ∈ S`.
With `μ_D` uniform on `D`, `P g (x) = |S|⁻² ∑_{z,z' ∈ S} g (x - z + z')`, `K = T₄(1/q) = 8/q⁴ - 8/q² + 1`
and `f = K⁻¹ (8 q⁻⁴ P² μ_D - 8 q⁻² P μ_D + μ_D)`:
  mass 1; support in `D + 2E`; mass on `2E` at least `v = 1 - 8 (1-c)² / (q⁴ K)`;
  `∑ f² ≤ 1/p + (1/|D| - 1/p) / K²`  (Parseval and `|T₄(u)| ≤ 1` on `[0,1]`).
-/
import LowDensity.Nested
import LowDensity.Arcs

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- `T₄(1/q)`. -/
noncomputable def cheb4 (q : ℝ) : ℝ := 8 / q ^ 4 - 8 / q ^ 2 + 1

/-- The inner-mass threshold `v`. -/
noncomputable def innerMass (q c : ℝ) : ℝ := 1 - 8 / (q ^ 4 * cheb4 q) * (1 - c) ^ 2

section Helpers

variable (S : Finset (ZMod p))

/-- Averaging over the differences `z - z'`, `z, z' ∈ S`. -/
noncomputable def avg (g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  (∑ w ∈ S ×ˢ S, g (x - (w.1 - w.2))) / (S.card : ℝ) ^ 2

/-- Finite Fourier transform. -/
noncomputable def ft (g : ZMod p → ℝ) (k : ZMod p) : ℂ := ∑ x, (g x : ℂ) * chi k x

theorem sum_shift (g : ZMod p → ℝ) (a : ZMod p) : ∑ x, g (x - a) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.subRight a) g

theorem avg_sum (hS : S.Nonempty) (g : ZMod p → ℝ) : ∑ x, avg S g x = ∑ x, g x := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold avg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sum_shift, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  push_cast
  field_simp

theorem avg_supp (g : ZMod p → ℝ) (A : Finset (ZMod p)) (h : ∀ x, x ∉ A → g x = 0) :
    ∀ x, x ∉ A + (S - S) → avg S g x = 0 := by
  intro x hx
  unfold avg
  rw [Finset.sum_eq_zero, zero_div]
  intro w hw
  rw [Finset.mem_product] at hw
  by_contra hne
  apply hx
  have hA : x - (w.1 - w.2) ∈ A := by
    by_contra hA
    exact hne (h _ hA)
  have : x = (x - (w.1 - w.2)) + (w.1 - w.2) := by ring
  rw [this]
  exact Finset.add_mem_add hA (Finset.sub_mem_sub hw.1 hw.2)

theorem avg_nonneg (g : ZMod p → ℝ) (h : ∀ x, 0 ≤ g x) (x : ZMod p) : 0 ≤ avg S g x := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => h _)) (sq_nonneg _)

theorem chi_add (k a b : ZMod p) : chi k (a + b) = chi k a * chi k b := by
  unfold chi
  rw [mul_add, AddChar.map_add_eq_mul]

theorem chi_sub (k a b : ZMod p) : chi k (a - b) = chi k a * (starRingEnd ℂ) (chi k b) := by
  unfold chi
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

theorem ft_zero (g : ZMod p → ℝ) : ft g 0 = ((∑ x, g x : ℝ) : ℂ) := by
  unfold ft chi
  simp

theorem ft_add (g h : ZMod p → ℝ) (k : ZMod p) :
    ft (fun x => g x + h x) k = ft g k + ft h k := by
  unfold ft
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  push_cast; ring

theorem ft_smul (a : ℝ) (g : ZMod p → ℝ) (k : ZMod p) :
    ft (fun x => a * g x) k = (a : ℂ) * ft g k := by
  unfold ft
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  push_cast; ring

theorem ft_avg (g : ZMod p → ℝ) (k : ZMod p) :
    ft (avg S g) k = ((‖∑ z ∈ S, chi k z‖ ^ 2 / (S.card : ℝ) ^ 2 : ℝ) : ℂ) * ft g k := by
  have key : ∀ a : ZMod p, ∑ x, (g (x - a) : ℂ) * chi k x = chi k a * ft g k := by
    intro a
    unfold ft
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => (g (x - a) : ℂ) * chi k x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right, chi_add]
    ring
  have hA : ∑ w ∈ S ×ˢ S, chi k (w.1 - w.2) = ((‖∑ z ∈ S, chi k z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_product]
    simp only [chi_sub]
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj']
    push_cast; rfl
  have : ft (avg S g) k = (∑ w ∈ S ×ˢ S, ∑ x, (g (x - (w.1 - w.2)) : ℂ) * chi k x)
      / ((S.card : ℝ) ^ 2 : ℝ) := by
    unfold ft avg
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    push_cast
    rw [← Finset.sum_mul]
    ring
  rw [this]
  simp only [key]
  rw [← Finset.sum_mul, hA]
  push_cast
  ring

theorem parseval (g : ZMod p → ℝ) :
    ∑ k, ‖ft g k‖ ^ 2 = (p : ℝ) * ∑ x, g x ^ 2 := by
  have hc : ((∑ k, ‖ft g k‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ) * ∑ x, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ k : ZMod p, ((‖ft g k‖ : ℂ)) ^ 2 =
        ∑ x, ∑ y, (g x : ℂ) * (g y : ℂ) * ZMod.stdAddChar (k * (x - y)) := by
      intro k
      rw [← Complex.mul_conj']
      unfold ft
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      have := chi_sub k x y
      unfold chi at this ⊢
      rw [this]
      simp only [map_mul, Complex.conj_ofReal]
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : ZMod p, ∑ k : ZMod p, ∑ y, (g x : ℂ) * (g y : ℂ) * ZMod.stdAddChar (k * (x - y))
        = (p : ℂ) * (g x : ℂ) ^ 2 := by
      intro x
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
        ZMod.card, sub_eq_zero]
      simp
      ring
    simp only [h2, Finset.mul_sum]
  exact_mod_cast hc

end Helpers

theorem filter4 (S D M : Finset (ZMod p)) (hS : S.Nonempty) (hD0 : (0 : ZMod p) ∈ D)
    (hDE : D ⊆ S - S) (hDM : D + M ⊆ S - S)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ S, chi k z‖ ≤ q * S.card)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ)) :
    ∃ f : ZMod p → ℝ,
      (∑ x, f x = 1) ∧
      (∀ x, x ∉ D + (S - S) + (S - S) → f x = 0) ∧
      (innerMass q c ≤ ∑ x ∈ (S - S) + (S - S), f x) ∧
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
    have hGge : ∀ w ∈ Q, ∀ w' ∈ Q, 1 - (1 - u w) * (1 - u w') ≤ G w w' := by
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
        · simp [hu, h1, h2]; exact hGnn
    have hg2I : ∑ x ∈ I, g2 x = (∑ w ∈ Q, ∑ w' ∈ Q, G w w') / ((S.card : ℝ) ^ 2) ^ 2 := by
      simp only [hg2, hg1, avg, hG]
      rw [← Finset.sum_div]
      simp only [← Finset.sum_div]
      rw [div_div, ← sq]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.sum_comm]
    have hsum : ∑ w ∈ Q, ∑ w' ∈ Q, (1 - (1 - u w) * (1 - u w'))
        = ((S.card : ℝ) ^ 2) ^ 2 - ((S.card : ℝ) ^ 2 - m) ^ 2 := by
      have e1 : ∑ w ∈ Q, (1 - u w) = (S.card : ℝ) ^ 2 - m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hQcard]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1,
        Finset.sum_const, nsmul_eq_mul, mul_one, hQcard]
      ring
    have hg2ge : 1 - (1 - c) ^ 2 ≤ ∑ x ∈ I, g2 x := by
      rw [hg2I, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_trans (le_of_eq hsum.symm)
        (Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun w' hw' => hGge w hw w' hw'))))
      have hN : 0 < (S.card : ℝ) ^ 2 := by positivity
      have h1 : 0 ≤ (S.card : ℝ) ^ 2 - m := by linarith
      have h2 : (S.card : ℝ) ^ 2 - m ≤ (1 - c) * (S.card : ℝ) ^ 2 := by linarith
      have h3 : ((S.card : ℝ) ^ 2 - m) ^ 2 ≤ ((1 - c) * (S.card : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      nlinarith
    have ha0 : 0 < a := by rw [ha]; positivity
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hg1I, hμI]
    have : innerMass q c = a * (1 - (1 - c) ^ 2) + (b * 1 + 1 / K * 1) := by
      unfold innerMass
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

/-- The engine: filter plus nested supports.  `W`, `H` are any upper bounds for `|2E|`, `|D + 2E|`. -/
theorem engine (S D M : Finset (ZMod p)) (hS : S.Nonempty) (hD0 : (0 : ZMod p) ∈ D)
    (hDE : D ⊆ S - S) (hDM : D + M ⊆ S - S)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ S, chi k z‖ ≤ q * S.card)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun zz => zz.1 - zz.2 ∈ M)).card : ℝ))
    (W H : ℝ) (hW : 0 < W) (hWH : W < H)
    (hIn : (((S - S) + (S - S)).card : ℝ) ≤ W)
    (hOut : ((D + (S - S) + (S - S)).card : ℝ) ≤ H) :
    1 + (max 0 (innerMass q c * H - W)) ^ 2 / (W * (H - W)) ≤
      H * (1 / (p : ℝ) + (1 / (D.card : ℝ) - 1 / (p : ℝ)) / cheb4 q ^ 2) := by
  classical
  obtain ⟨f, hmass, hsupp, hin, hl2⟩ := filter4 S D M hS hD0 hDE hDM q hq0 hq1 hspec c hc0 hc1 hc
  have hq4 : 0 < q ^ 4 := by positivity
  have hK : 0 < cheb4 q := by
    unfold cheb4
    have : 8 / q ^ 4 - 8 / q ^ 2 = 8 * (1 - q ^ 2) / q ^ 4 := by field_simp
    have h2 : 0 < 8 * (1 - q ^ 2) / q ^ 4 := by
      apply div_pos _ hq4; nlinarith
    linarith
  have hv1 : innerMass q c ≤ 1 := by
    unfold innerMass
    have : 0 ≤ 8 / (q ^ 4 * cheb4 q) * (1 - c) ^ 2 := by positivity
    linarith
  have hsub : (S - S) + (S - S) ⊆ D + (S - S) + (S - S) := by
    apply Finset.add_subset_add_right
    intro x hx
    have := Finset.add_mem_add hD0 hx
    rwa [zero_add] at this
  have key := nested_support f ((S - S) + (S - S)) (D + (S - S) + (S - S)) hsub hsupp hmass
    (innerMass q c) W H hin hv1 hW hWH hIn hOut
  exact key.trans (mul_le_mul_of_nonneg_left hl2 (hW.trans hWH).le)

end LowDensity

#print axioms LowDensity.engine
