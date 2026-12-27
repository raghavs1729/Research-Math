import P.Curve.Library

/-!
# L7, algebraic part: a valuation subring of an algebraic extension is determined by its center

* `isIntegral_of_adjoin_inv`: an element of `A[x] ∩ A[x⁻¹]` is integral over `A`;
* `exists_div_of_mem` (Kaplansky): if `L/K'` is algebraic and `x ∈ O` (a valuation subring of `L`,
  `A = O ∩ K'`), then `x = b/s` with `b, s` integral over `A` and `s` a unit of `O`;
* `le_of_center`: two valuation subrings of `L` with the same `A = O ∩ K'` and the same nonunits on the
  integral closure of `A` are equal (one inclusion; apply twice).
-/

open Polynomial

namespace CirclePlan.Curve

variable {L : Type*} [Field L]

theorem isIntegral_of_adjoin_inv (A : Subring L) {x y : L} (hx : x ≠ 0) (P Q : A[X])
    (hP : aeval x P = y) (hQ : aeval x⁻¹ Q = y) : IsIntegral A y := by
  set N := P.natDegree
  set M := Q.natDegree
  let S : Submodule A L := Submodule.span A (Set.range fun i : Fin (N + M + 1) => x ^ (i : ℕ))
  have hgen : ∀ j : ℕ, j ≤ N + M → x ^ j ∈ S := fun j hj =>
    Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
  have hmul : ∀ j : ℕ, j ≤ N + M → y * x ^ j ∈ S := by
    intro j hj
    by_cases hjM : M ≤ j
    · rw [← hQ, aeval_eq_sum_range, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [smul_mul_assoc, inv_pow, mul_comm, ← pow_sub₀ x hx (by omega)]
      exact Submodule.smul_mem _ _ (hgen _ (by omega))
    · rw [← hP, aeval_eq_sum_range, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [smul_mul_assoc, ← pow_add]
      exact Submodule.smul_mem _ _ (hgen _ (by omega))
  refine isIntegral_of_smul_mem_submodule S ?_ (Submodule.fg_span (Set.finite_range _)) y ?_
  · intro h
    have := hgen 0 (Nat.zero_le _)
    rw [h, pow_zero, Submodule.mem_bot] at this
    exact one_ne_zero this
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hmul i (by omega)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
    | smul a b _ hb => rw [smul_comm]; exact S.smul_mem a hb

theorem isIntegral_of_mem_adjoin_inv (A : Subring L) {x y : L} (hx : x ≠ 0)
    (h1 : y ∈ Algebra.adjoin A {x}) (h2 : y ∈ Algebra.adjoin A {x⁻¹}) : IsIntegral A y := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h1 h2
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  exact isIntegral_of_adjoin_inv A hx P Q hP hQ

/-- integral elements over a subring of a valuation subring lie in it -/
theorem valuation_le_one_of_isIntegral (O : ValuationSubring L) (A : Subring L)
    (hA : ∀ a ∈ A, O.valuation a ≤ 1) {y : L} (hy : IsIntegral A y) : O.valuation y ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hy
  by_contra hlt
  push Not at hlt
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm; exact hm
    rw [Polynomial.eval₂_C, hc, map_one] at hf
    exact one_ne_zero hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun O.valuation at hf
  simp only [Valuation.map_neg, map_pow] at hf
  refine absurd hf (ne_of_lt (O.valuation.map_sum_lt ?_ ?_))
  · simp [hn, (hlt.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    exact mul_lt_of_le_one_of_lt (hA _ (f.coeff i).2) (pow_lt_pow_right₀ hlt hi)

variable (K' : Subfield L) (O : ValuationSubring L)

/-- `A = O ∩ K'` -/
def ringA : Subring L := O.toSubring ⊓ K'.toSubring

theorem mem_ringA {a : L} : a ∈ ringA K' O ↔ a ∈ O ∧ a ∈ K' := Iff.rfl

/-- **Kaplansky**: `x ∈ O` algebraic over `K'` is `b/s` with `b, s` integral over `O ∩ K'`, `s` a unit of `O` -/
theorem exists_div_of_mem {x : L} (hxO : x ∈ O) (halg : ∃ p : K'[X], p ≠ 0 ∧ aeval x p = 0) :
    ∃ b s : L, IsIntegral (ringA K' O) b ∧ IsIntegral (ringA K' O) s ∧ O.valuation s = 1 ∧
      x = b / s := by
  by_cases hx0 : x = 0
  · exact ⟨0, 1, isIntegral_zero, isIntegral_one, map_one _, by rw [hx0, zero_div]⟩
  obtain ⟨p, hp0, hpx⟩ := halg
  set v := O.valuation
  set n := p.natDegree
  let c : ℕ → L := fun i => (p.coeff i : L)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image p.support (fun i => v (c i))
    (Polynomial.support_nonempty.mpr hp0)
  have hc0 : c i₀ ≠ 0 := by
    have := Polynomial.mem_support_iff.mp hi₀
    simpa [c] using this
  let a : ℕ → L := fun i => c i / c i₀
  have haK : ∀ i, a i ∈ K' := fun i => K'.div_mem (p.coeff i).2 (p.coeff i₀).2
  have hale : ∀ i, v (a i) ≤ 1 := by
    intro i
    by_cases hi : i ∈ p.support
    · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff v).mpr hc0)]; exact hmax i hi
    · have : c i = 0 := by simpa [c] using Polynomial.notMem_support_iff.mp hi
      simp [a, this]
  have haA : ∀ i, a i ∈ ringA K' O := fun i => ⟨(O.valuation_le_one_iff _).mp (hale i), haK i⟩
  have hi₀n : i₀ ≤ n := Polynomial.le_natDegree_of_mem_supp i₀ hi₀
  have hrel : ∑ i ∈ Finset.range (n + 1), a i * x ^ i = 0 := by
    have h := hpx
    rw [aeval_eq_sum_range] at h
    have : ∑ i ∈ Finset.range (n + 1), a i * x ^ i =
        (∑ i ∈ Finset.range (n + 1), p.coeff i • x ^ i) / c i₀ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, c, Algebra.smul_def]
      rw [div_mul_eq_mul_div]; rfl
    rw [this, h, zero_div]
  set U := (Finset.range (n + 1)).filter (fun i => v (a i) = 1)
  have hi₀U : i₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by simp [a, div_self hc0]⟩
  set k := U.max' ⟨i₀, hi₀U⟩
  have hkU : k ∈ U := U.max'_mem _
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkU).1)
  have hvk : v (a k) = 1 := (Finset.mem_filter.mp hkU).2
  have hgt : ∀ i ∈ Finset.range (n + 1), k < i → v (a i) < 1 := by
    intro i hi hki
    refine lt_of_le_of_ne (hale i) fun h => ?_
    have : i ≤ k := U.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩)
    omega
  have hvx : v x ≤ 1 := (O.valuation_le_one_iff x).mpr hxO
  set S := (Finset.range (n + 1)).filter (fun i => k ≤ i)
  set T := (Finset.range (n + 1)).filter (fun i => ¬ k ≤ i)
  set s := ∑ i ∈ S, a i * x ^ (i - k)
  set t := ∑ i ∈ T, a i * x ^ i
  have hst : x ^ k * s + t = 0 := by
    rw [← hrel, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => k ≤ i), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' this]
  -- `v s = 1`
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩
  have hvs : v s = 1 := by
    have hsplit : s = a k * x ^ (k - k) + ∑ i ∈ S.erase k, a i * x ^ (i - k) := by
      show ∑ i ∈ S, a i * x ^ (i - k) = _
      rw [← Finset.add_sum_erase S _ hkS]
    rw [hsplit, Nat.sub_self, pow_zero, mul_one]
    rw [Valuation.map_add_eq_of_lt_left _ ?_]
    · exact hvk
    · rw [hvk]
      refine v.map_sum_lt one_ne_zero fun i hi => ?_
      have hiS := Finset.mem_of_mem_erase hi
      have hki : k < i := lt_of_le_of_ne (Finset.mem_filter.mp hiS).2 (Finset.ne_of_mem_erase hi).symm
      rw [map_mul, map_pow]
      exact mul_lt_one_of_lt_of_le (hgt i (Finset.mem_filter.mp hiS).1 hki) (pow_le_one₀ zero_le hvx)
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hvs; exact zero_ne_one hvs
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have hT : T = ∅ := by
      ext i; simp [T, hk0]
    have ht0 : t = 0 := by show ∑ i ∈ T, a i * x ^ i = 0; rw [hT, Finset.sum_empty]
    rw [ht0, add_zero, hk0, pow_zero, one_mul] at hst
    exact hs0 hst
  -- `s ∈ A[x] ∩ A[x⁻¹]`, `x s ∈ A[x] ∩ A[x⁻¹]`
  have hmemA : ∀ i, a i ∈ Algebra.adjoin (ringA K' O) {x} ∧ a i ∈ Algebra.adjoin (ringA K' O) {x⁻¹} :=
    fun i => ⟨Subalgebra.algebraMap_mem _ (⟨a i, haA i⟩ : ringA K' O),
      Subalgebra.algebraMap_mem _ (⟨a i, haA i⟩ : ringA K' O)⟩
  have hxA : x ∈ Algebra.adjoin (ringA K' O) {x} := Algebra.subset_adjoin rfl
  have hxiA : x⁻¹ ∈ Algebra.adjoin (ringA K' O) {x⁻¹} := Algebra.subset_adjoin rfl
  have hs1 : s ∈ Algebra.adjoin (ringA K' O) {x} :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hmemA i).1 (Subalgebra.pow_mem _ hxA _)
  have hsinv : s = -∑ i ∈ T, a i * x⁻¹ ^ (k - i) := by
    have h1 : s = -t * x⁻¹ ^ k := by
      have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx0
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ hxk, mul_comm, ← add_eq_zero_iff_eq_neg.mp hst]
    rw [h1, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := by have := (Finset.mem_filter.mp hi).2; omega
    have hsplit : x⁻¹ ^ k = x⁻¹ ^ (k - i) * x⁻¹ ^ i := by rw [← pow_add, Nat.sub_add_cancel hik.le]
    rw [hsplit, mul_assoc, mul_left_comm (x ^ i), ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
  have hs2 : s ∈ Algebra.adjoin (ringA K' O) {x⁻¹} := by
    rw [hsinv]
    exact Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (hmemA i).2 (Subalgebra.pow_mem _ hxiA _))
  have hxs2 : x * s ∈ Algebra.adjoin (ringA K' O) {x⁻¹} := by
    have : x * s = -∑ i ∈ T, a i * x⁻¹ ^ (k - 1 - i) := by
      rw [hsinv, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := by have := (Finset.mem_filter.mp hi).2; omega
      rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]
      field_simp
    rw [this]
    exact Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (hmemA i).2 (Subalgebra.pow_mem _ hxiA _))
  refine ⟨x * s, s, isIntegral_of_mem_adjoin_inv _ hx0 (Subalgebra.mul_mem _ hxA hs1) hxs2,
    isIntegral_of_mem_adjoin_inv _ hx0 hs1 hs2, hvs, ?_⟩
  rw [mul_div_assoc, div_self hs0, mul_one]

/-- two valuation subrings with the same `O ∩ K'` and the same center on the integral closure:
one inclusion -/
theorem le_of_center (O₁ O₂ : ValuationSubring L) (hA : ringA K' O₁ = ringA K' O₂)
    (hcenter : ∀ y, IsIntegral (ringA K' O₁) y → (O₁.valuation y < 1 ↔ O₂.valuation y < 1))
    (halg : ∀ x : L, ∃ p : K'[X], p ≠ 0 ∧ aeval x p = 0) : O₁ ≤ O₂ := by
  intro x hx
  obtain ⟨b, s, hb, hs, hvs, rfl⟩ := exists_div_of_mem K' O₁ hx (halg x)
  have hA2 : ∀ a ∈ ringA K' O₁, O₂.valuation a ≤ 1 := fun a ha => by
    rw [hA] at ha; exact (O₂.valuation_le_one_iff a).mpr ha.1
  have hb2 := valuation_le_one_of_isIntegral O₂ _ hA2 hb
  have hs2 := valuation_le_one_of_isIntegral O₂ _ hA2 hs
  have hs2' : O₂.valuation s = 1 := by
    refine le_antisymm hs2 (not_lt.mp fun hlt => ?_)
    have := (hcenter s hs).mpr hlt
    rw [hvs] at this
    exact lt_irrefl _ this
  rw [← O₂.valuation_le_one_iff, map_div₀, hs2', div_one]
  exact hb2

/-- **equality from the center** -/
theorem eq_of_center (O₁ O₂ : ValuationSubring L) (hA : ringA K' O₁ = ringA K' O₂)
    (hcenter : ∀ y, IsIntegral (ringA K' O₁) y → (O₁.valuation y < 1 ↔ O₂.valuation y < 1))
    (halg : ∀ x : L, ∃ p : K'[X], p ≠ 0 ∧ aeval x p = 0) : O₁ = O₂ :=
  le_antisymm (le_of_center K' O₁ O₂ hA hcenter halg)
    (le_of_center K' O₂ O₁ hA.symm (fun y hy => (hcenter y (hA ▸ hy)).symm) halg)

end CirclePlan.Curve
