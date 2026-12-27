import P.S3.OrdRoots

/-!
# S45/G3Newton — the polar shape of a characteristic polynomial, and its transfer between valued fields

Generic algebra for G3 in the T-form (clause (b) of `PolarPairVal0TH`).

* `coeffs_of_roots`: if `a_t` (with weights `2d_t`) satisfy `v(a_t) ≤ 1` for `t ≠ i₀`, `d_{i₀} = 1` and
  `v(s a_{i₀} − G) < 1` with `v(G) = 1`, `v(s) < 1`, then `P = ∏(X − a_t)^{2d_t}` has
  `s^{N−k} P_k ≡ [X^{N−2}(X − G)²]_k` and `v(s² P_k) ≤ 1` (the converse of `roots_polar`).
* `transfer_polar`: two ring maps `ρ : K → Ω₁`, `ε : K → Ω₂` with the same valuation ring on `K`
  (`w(ρ y) ≤ 1 ↔ v(ε y) ≤ 1`); if the coefficient elements `s^{N−k} y_k` have the polar shape after `ε` and
  `ρ(y_k)` are the coefficients of `∏(X − a_t)^{2d_t}` over `Ω₁`, then exactly one `a_{i₀}` (`d_{i₀} = 1`) has
  `w(a_{i₀}) w(ρ s) = 1` and all other `a_t` (`d_t ≠ 0`) are integral. (the proof of `polar_at_datum`,
  made abstract: the reference value is `g' = −ρ(s y_{N−1})/2`.)
-/

open Polynomial

noncomputable section

namespace Circle

namespace S45

namespace G3

theorem lt_one_iff_not_inv_le' {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {x : F} (hx : x ≠ 0) : v x < 1 ↔ ¬ v x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hx)), not_le]

theorem isEquiv_le_one' {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation F Γ} {v' : Valuation F Γ'} (h : v.IsEquiv v') (x : F) :
    v x ≤ 1 ↔ v' x ≤ 1 := by
  have := h x 1; rwa [map_one, map_one] at this

theorem isEquiv_lt_one' {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation F Γ} {v' : Valuation F Γ'} (h : v.IsEquiv v') (x : F) :
    v x < 1 ↔ v' x < 1 := by
  have := h 1 x; rw [map_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem isEquiv_eq_one' {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation F Γ} {v' : Valuation F Γ'} (h : v.IsEquiv v') (x : F) :
    v x = 1 ↔ v' x = 1 := by
  have h1 := h x 1; have h2 := h 1 x
  rw [map_one, map_one] at h1 h2
  rw [le_antisymm_iff, le_antisymm_iff, h1, h2]

theorem coeff_ref' {F : Type*} [Field F] (N : ℕ) (hN : 2 ≤ N) (g : F) (k : ℕ) :
    (X ^ (N - 2) * (X - C g) ^ 2 : F[X]).coeff k =
      if k = N then 1 else if k = N - 1 then -2 * g else if k = N - 2 then g ^ 2 else 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hs1 : M + 2 - 1 = M + 1 := by omega
  have hs2 : M + 2 - 2 = M := by omega
  rw [hs1, hs2]
  have e : (X ^ M * (X - C g) ^ 2 : F[X]) =
      X ^ (M + 2) - C (2 * g) * X ^ (M + 1) + C (g ^ 2) * X ^ M := by
    simp only [map_mul, map_pow, C_ofNat]
    ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

section cong

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- coefficientwise integral and congruent -/
def PCong (p q : K[X]) : Prop :=
  (∀ k, v (p.coeff k) ≤ 1) ∧ (∀ k, v (q.coeff k) ≤ 1) ∧ ∀ k, v (p.coeff k - q.coeff k) < 1

variable {v}

theorem PCong.mul {p q p' q' : K[X]} (h : PCong v p p') (h' : PCong v q q') : PCong v (p * q) (p' * q') := by
  obtain ⟨hp, hp', hpp⟩ := h
  obtain ⟨hq, hq', hqq⟩ := h'
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by rw [map_mul]; exact mul_le_one' (hp _) (hq _)
  · rw [coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by rw [map_mul]; exact mul_le_one' (hp' _) (hq' _)
  · rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun x _ => ?_
    have e : p.coeff x.1 * q.coeff x.2 - p'.coeff x.1 * q'.coeff x.2 =
        (p.coeff x.1 - p'.coeff x.1) * q.coeff x.2 + p'.coeff x.1 * (q.coeff x.2 - q'.coeff x.2) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hq _)) (hpp _)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hp' _)) (hqq _)

theorem PCong.one : PCong v (1 : K[X]) 1 := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [coeff_one]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp
  · rw [sub_self, map_zero]; exact zero_lt_one

theorem PCong.pow {p p' : K[X]} (h : PCong v p p') (n : ℕ) : PCong v (p ^ n) (p' ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact PCong.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem PCong.prod {ι : Type*} (S : Finset ι) (f g : ι → K[X]) (h : ∀ i ∈ S, PCong v (f i) (g i)) :
    PCong v (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact PCong.one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PCong.X_sub_C {α β : K} (hα : v α ≤ 1) (hβ : v β ≤ 1) (h : v (α - β) < 1) :
    PCong v (X - C α) (X - C β) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> split_ifs <;> simp [hα]
  · rw [coeff_sub, coeff_X, coeff_C]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> split_ifs <;> simp [hβ]
  · have e : (X - C α : K[X]) - (X - C β) = C (β - α) := by rw [map_sub]; ring
    rw [← coeff_sub, e, coeff_C]
    split_ifs
    · rw [← Valuation.map_neg, neg_sub]; exact h
    · rw [map_zero]; exact zero_lt_one

theorem PCong.add {p q p' q' : K[X]} (h : PCong v p p') (h' : PCong v q q') : PCong v (p + q) (p' + q') := by
  obtain ⟨hp, hp', hpp⟩ := h
  obtain ⟨hq, hq', hqq⟩ := h'
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [coeff_add]; exact le_trans (Valuation.map_add _ _ _) (max_le (hp k) (hq k))
  · rw [coeff_add]; exact le_trans (Valuation.map_add _ _ _) (max_le (hp' k) (hq' k))
  · rw [coeff_add, coeff_add, add_sub_add_comm]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hpp k) (hqq k))

theorem PCong.C' {c : K} (hc : v c ≤ 1) : PCong v (C c) (C c) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => by rw [sub_self, map_zero]; exact zero_lt_one⟩ <;>
  · rw [coeff_C]; split_ifs
    · exact hc
    · rw [map_zero]; exact zero_le

theorem PCong.X' : PCong v (X : K[X]) X := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => by rw [sub_self, map_zero]; exact zero_lt_one⟩ <;>
  · rw [coeff_X]; split_ifs
    · rw [map_one]
    · rw [map_zero]; exact zero_le

end cong

section roots

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- **the polar shape from the roots** (converse of `roots_polar`) -/
theorem coeffs_of_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K) (d : ι → ℕ) {s G : K}
    (hs : v s ≤ 1) (hG : v G ≤ 1) (i₀ : ι) (hd₀ : d i₀ = 1) (hpol : v (s * a i₀ - G) < 1)
    (hint : ∀ i, i ≠ i₀ → v (a i) ≤ 1) (hs1 : v s < 1) :
    (∀ k ≤ ∑ i, 2 * d i, v (s ^ (∑ i, 2 * d i - k) * (∏ i, (X - C (a i)) ^ (2 * d i)).coeff k -
        (X ^ (∑ i, 2 * d i - 2) * (X - C G) ^ 2 : K[X]).coeff k) < 1) ∧
    (∀ k ≤ ∑ i, 2 * d i, v (s ^ 2 * (∏ i, (X - C (a i)) ^ (2 * d i)).coeff k) ≤ 1) := by
  classical
  set N := ∑ i, 2 * d i with hNdef
  set P : K[X] := ∏ i, (X - C (a i)) ^ (2 * d i) with hP
  have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hPdeg : P.natDegree = N := by
    rw [hP, natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact hNdef.symm
  have hN0 : 2 ≤ N := by
    rw [hNdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hd₀]; omega
  have hsa : v (s * a i₀) ≤ 1 := by
    have : s * a i₀ = (s * a i₀ - G) + G := by ring
    rw [this]; exact le_trans (Valuation.map_add _ _ _) (max_le hpol.le hG)
  -- `Q = scaleRoots P s`
  have hQc : ∀ k, (P.scaleRoots s).coeff k = s ^ (N - k) * P.coeff k := fun k => by
    rw [coeff_scaleRoots, hPdeg, mul_comm]
  have hQprod : P.scaleRoots s = ∏ i, (X - C (a i * s)) ^ (2 * d i) := by
    rw [hP, S3.PV.scaleRoots_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_scaleRoots' _ _ _ (by rw [(monic_X_sub_C _).leadingCoeff, one_pow]; exact one_ne_zero),
      X_sub_C_scaleRoots]
  set b : ι → K := fun i => if i = i₀ then G else 0 with hb
  have hRef : (∏ i, (X - C (b i)) ^ (2 * d i) : K[X]) = X ^ (N - 2) * (X - C G) ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have e1 : (X - C (b i₀)) ^ (2 * d i₀) = (X - C G) ^ 2 := by simp [hb, hd₀]
    have e2 : ∏ i ∈ Finset.univ.erase i₀, (X - C (b i)) ^ (2 * d i) =
        ∏ i ∈ Finset.univ.erase i₀, (X : K[X]) ^ (2 * d i) :=
      Finset.prod_congr rfl fun i hi => by simp [hb, Finset.ne_of_mem_erase hi]
    rw [e1, e2, Finset.prod_pow_eq_pow_sum, mul_comm]
    congr 2
    rw [hNdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hd₀]; omega
  have hcong : PCong v (P.scaleRoots s) (X ^ (N - 2) * (X - C G) ^ 2) := by
    rw [hQprod, ← hRef]
    refine PCong.prod _ _ _ fun i _ => PCong.pow (PCong.X_sub_C ?_ ?_ ?_) _
    · by_cases hi : i = i₀
      · subst hi; rw [mul_comm]; exact hsa
      · rw [map_mul]; exact mul_le_one' (hint i hi) hs
    · by_cases hi : i = i₀ <;> simp [hb, hi, hG]
    · by_cases hi : i = i₀
      · subst hi; simp only [hb, if_true]; rw [mul_comm]; exact hpol
      · simp only [hb, hi, if_false, sub_zero]
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint i hi)) hs1
  refine ⟨fun k _ => ?_, fun k _ => ?_⟩
  · rw [← hQc]; exact hcong.2.2 k
  · -- `C(s²) P = (C s X − C(s a₀))² R` with integral factors
    set R : K[X] := ∏ i ∈ Finset.univ.erase i₀, (X - C (a i)) ^ (2 * d i) with hR
    have hPR : P = (X - C (a i₀)) ^ 2 * R := by
      rw [hP, hR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hd₀]
    have hRint : ∀ k, v (R.coeff k) ≤ 1 := by
      have := PCong.prod (v := v) (Finset.univ.erase i₀) (fun i => (X - C (a i)) ^ (2 * d i))
        (fun i => (X - C (a i)) ^ (2 * d i)) fun i hi =>
          PCong.pow (PCong.X_sub_C (hint i (Finset.ne_of_mem_erase hi)) (hint i (Finset.ne_of_mem_erase hi))
            (by rw [sub_self, map_zero]; exact zero_lt_one)) _
      exact this.1
    have hB : C (s ^ 2) * (X - C (a i₀)) ^ 2 = (C s * X - C (s * a i₀)) ^ 2 := by
      simp only [map_mul, map_pow]; ring
    have hBint : ∀ k, v (((C s * X - C (s * a i₀)) ^ 2 : K[X]).coeff k) ≤ 1 := by
      have h1 : PCong v (C s * X - C (s * a i₀)) (C s * X - C (s * a i₀)) := by
        have e : (C s * X - C (s * a i₀) : K[X]) = C s * X + C (-(s * a i₀)) := by rw [map_neg]; ring
        rw [e]
        exact ((PCong.C' hs).mul PCong.X').add (PCong.C' (by rw [Valuation.map_neg]; exact hsa))
      exact (h1.pow 2).1
    have hprod : PCong v ((C s * X - C (s * a i₀)) ^ 2 * R) ((C s * X - C (s * a i₀)) ^ 2 * R) :=
      PCong.mul ⟨hBint, hBint, fun k => by rw [sub_self, map_zero]; exact zero_lt_one⟩
        ⟨hRint, hRint, fun k => by rw [sub_self, map_zero]; exact zero_lt_one⟩
    have e : s ^ 2 * P.coeff k = ((C s * X - C (s * a i₀)) ^ 2 * R).coeff k := by
      rw [← coeff_C_mul, hPR, ← mul_assoc, hB]
    rw [e]; exact hprod.1 k

end roots

section transfer

variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] {Γ₁ Γ₂ : Type*}
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- **transfer of the polar shape** -/
theorem transfer_polar (ρ : K →+* Ω₁) (w : Valuation Ω₁ Γ₁) (ε : K →+* Ω₂) (v : Valuation Ω₂ Γ₂)
    (tr : ∀ y : K, w (ρ y) ≤ 1 ↔ v (ε y) ≤ 1) (h2 : v (ε 2) = 1)
    {N : ℕ} (hN2 : 2 ≤ N) (sK : K) (y : ℕ → K) (G : Ω₂) (hG : v G = 1)
    (hreg : ∀ k ≤ N, v (ε (sK ^ (N - k) * y k)) ≤ 1 ∧
      v (ε (sK ^ (N - k) * y k) - (X ^ (N - 2) * (X - C G) ^ 2 : Ω₂[X]).coeff k) < 1)
    (hint : ∀ k ≤ N, v (ε (sK ^ 2 * y k)) ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Ω₁) (d : ι → ℕ) (hNsum : ∑ i, 2 * d i = N)
    (hP : ∀ k, (∏ i, (X - C (a i)) ^ (2 * d i)).coeff k = ρ (y k)) (hπlt : w (ρ sK) < 1) :
    ∃ i₀, d i₀ = 1 ∧ w (a i₀) * w (ρ sK) = 1 ∧ ∀ i, i ≠ i₀ → d i ≠ 0 → w (a i) ≤ 1 := by
  classical
  have hε0 : ∀ y : K, y ≠ 0 → ε y ≠ 0 := fun y hy => (map_ne_zero ε).2 hy
  have hρ0 : ∀ y : K, y ≠ 0 → ρ y ≠ 0 := fun y hy => (map_ne_zero ρ).2 hy
  have tr_lt : ∀ y : K, v (ε y) < 1 → w (ρ y) < 1 := by
    intro y hy
    by_cases h0 : y = 0
    · subst h0; simp
    rw [lt_one_iff_not_inv_le' _ (hε0 y h0)] at hy
    rw [lt_one_iff_not_inv_le' _ (hρ0 y h0)]
    have key := tr y⁻¹
    simp only [map_inv₀] at key hy ⊢
    rwa [key]
  have tr_eq : ∀ y : K, v (ε y) = 1 → w (ρ y) = 1 := by
    intro y hy
    have h0 : y ≠ 0 := by rintro rfl; simp at hy
    refine le_antisymm ((tr y).2 hy.le) ?_
    have h2' : v (ε y⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, hy, inv_one]
    have h3 := (tr y⁻¹).2 h2'
    rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero w).2 (hρ0 y h0)))] at h3
    exact h3
  set P : Ω₁[X] := ∏ i, (X - C (a i)) ^ (2 * d i) with hPdef
  set π : Ω₁ := ρ sK with hπdef
  have hw2 : w (2 : Ω₁) = 1 := by
    have := tr_eq 2 h2; rwa [map_ofNat] at this
  have h2Ω : (2 : Ω₁) ≠ 0 := fun h => by rw [h, map_zero] at hw2; exact zero_ne_one hw2
  have hv2 : v (2 : Ω₂) = 1 := by rwa [map_ofNat] at h2
  -- the reference value
  set e1 : K := sK ^ (N - (N - 1)) * y (N - 1) with he1def
  set B : Ω₁ := ρ e1 with hBdef
  have href1 : (X ^ (N - 2) * (X - C G) ^ 2 : Ω₂[X]).coeff (N - 1) = -2 * G := by
    rw [coeff_ref' N hN2]; simp only [show N - 1 ≠ N by omega, if_false, if_true]
  have hX1 := hreg (N - 1) (by omega)
  rw [href1] at hX1
  have h2G : v (-2 * G) = 1 := by rw [map_mul, Valuation.map_neg, hv2, hG, one_mul]
  have hvalB : v (ε e1) = 1 := by
    rw [← h2G]; exact Valuation.map_eq_of_sub_lt _ (by rw [h2G]; exact hX1.2)
  have hwB : w B = 1 := tr_eq e1 hvalB
  set g' : Ω₁ := -B / 2 with hg'def
  have hwg' : w g' = 1 := by rw [hg'def, map_div₀, Valuation.map_neg, hwB, hw2, div_one]
  set A := w.valuationSubring
  have hE : w.IsEquiv A.valuation := Valuation.isEquiv_valuation_valuationSubring w
  have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hPdeg : P.natDegree = N := by
    rw [hPdef, natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact hNsum
  have hPk : ∀ e k, π ^ e * P.coeff k = ρ (sK ^ e * y k) := fun e k => by
    rw [hP, map_mul, map_pow]
  have h1 : ∀ k ≤ N, w (π ^ (N - k) * P.coeff k - (X ^ (N - 2) * (X - C g') ^ 2 : Ω₁[X]).coeff k) < 1 := by
    intro k hk
    rw [coeff_ref' N hN2]
    by_cases hkN : k = N
    · subst hkN
      rw [if_pos rfl, Nat.sub_self, pow_zero, one_mul, ← hPdeg, hPm.coeff_natDegree, sub_self, map_zero]
      exact zero_lt_one
    rw [if_neg hkN]
    by_cases hk1 : k = N - 1
    · subst hk1
      rw [if_pos rfl, hPk, ← he1def, ← hBdef, hg'def]
      have : B - -2 * (-B / 2) = 0 := by field_simp; ring
      rw [this, map_zero]; exact zero_lt_one
    rw [if_neg hk1]
    by_cases hk2 : k = N - 2
    · subst hk2
      rw [if_pos rfl, hPk]
      set e2 : K := sK ^ (N - (N - 2)) * y (N - 2) with he2def
      have hX2 := hreg (N - 2) (by omega)
      have href2 : (X ^ (N - 2) * (X - C G) ^ 2 : Ω₂[X]).coeff (N - 2) = G ^ 2 := by
        rw [coeff_ref' N hN2]
        simp only [show N - 2 ≠ N by omega, show N - 2 ≠ N - 1 by omega, if_false, if_true]
      rw [href2] at hX2
      have hy : v (ε (e2 - e1 ^ 2 / 4)) < 1 := by
        set X1 := ε e1
        set X2 := ε e2
        set cc := -2 * G
        have h4 : ε (4 : K) = 4 := map_ofNat ε 4
        have h40 : (4 : Ω₂) ≠ 0 := by
          have : (4 : Ω₂) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero (fun h => by rw [h, map_zero] at hv2; exact zero_ne_one hv2)
            (fun h => by rw [h, map_zero] at hv2; exact zero_ne_one hv2)
        have e : ε (e2 - e1 ^ 2 / 4) = (X2 - G ^ 2) - (X1 - cc) * ((X1 + cc) * (1 / 4)) := by
          rw [map_sub, map_div₀, map_pow, h4]
          have : G ^ 2 = cc ^ 2 / 4 := by simp only [cc]; field_simp; ring
          rw [this]; field_simp; ring
        rw [e]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hX2.2 ?_)
        rw [map_mul]
        have hc1 : v (X1 + cc) ≤ 1 :=
          le_trans (Valuation.map_add _ _ _) (max_le hX1.1 h2G.le)
        have h14 : v ((1 : Ω₂) / 4) ≤ 1 := by
          have : (4 : Ω₂) = 2 * 2 := by norm_num
          rw [map_div₀, map_one, this, map_mul, hv2, mul_one, div_one]
        calc v (X1 - cc) * v ((X1 + cc) * (1 / 4)) ≤ v (X1 - cc) * 1 := by
              gcongr; rw [map_mul]; exact mul_le_one' hc1 h14
          _ < 1 := by rw [mul_one]; exact hX1.2
      have := tr_lt _ hy
      have e' : ρ (e2 - e1 ^ 2 / 4) = ρ e2 - g' ^ 2 := by
        rw [hg'def, map_sub, map_div₀, map_pow, ← hBdef]
        have h4 : ρ (4 : K) = 4 := map_ofNat ρ 4
        rw [h4, div_pow, neg_sq]; norm_num
      rwa [e'] at this
    rw [if_neg hk2]
    have hX := hreg k hk
    have hrefk : (X ^ (N - 2) * (X - C G) ^ 2 : Ω₂[X]).coeff k = 0 := by
      rw [coeff_ref' N hN2]; simp only [hkN, hk1, hk2, if_false]
    rw [hrefk, sub_zero] at hX
    rw [sub_zero, hPk]
    exact tr_lt _ hX.2
  have h2' : ∀ k ≤ N, w (π ^ 2 * P.coeff k) ≤ 1 := by
    intro k hk
    rw [hPk]; exact (tr _).2 (hint k hk)
  -- the indices with `d ≠ 0`
  have hP' : (∏ i : {i : ι // d i ≠ 0}, (X - C (a i.1)) ^ (2 * d i.1)) = P := by
    rw [hPdef, ← Finset.prod_subtype (Finset.univ.filter fun i => d i ≠ 0) (p := fun i => d i ≠ 0)
      (by simp) (fun i => (X - C (a i)) ^ (2 * d i))]
    refine Finset.prod_filter_of_ne fun i _ hi => ?_
    intro h0; apply hi; rw [h0, mul_zero, pow_zero]
  have hN' : (∑ i : {i : ι // d i ≠ 0}, 2 * d i.1) = N := by
    rw [← hNsum, ← Finset.sum_subtype (Finset.univ.filter fun i => d i ≠ 0) (p := fun i => d i ≠ 0)
      (by simp) (fun i => 2 * d i)]
    refine Finset.sum_filter_of_ne fun i _ hi => ?_
    intro h0; apply hi; rw [h0, mul_zero]
  obtain ⟨i₀, hdi, hsi, hoth⟩ := S3.PV.roots_polar A (fun i : {i : ι // d i ≠ 0} => a i.1)
    (fun i => d i.1) (fun i => Nat.one_le_iff_ne_zero.2 i.2) (s := π) (g := g')
    ((isEquiv_lt_one' hE π).1 hπlt) ((isEquiv_eq_one' hE g').1 hwg') (by rw [hN']; exact hN2)
    (fun k hk => (isEquiv_lt_one' hE _).1 (by rw [hN'] at hk ⊢; rw [hP']; exact h1 k hk))
    (fun k hk => (isEquiv_le_one' hE _).1 (by rw [hN'] at hk; rw [hP']; exact h2' k hk))
  refine ⟨i₀.1, hdi, ?_, fun i hi hd' => (isEquiv_le_one' hE _).2
    (hoth ⟨i, hd'⟩ fun h => hi (congrArg Subtype.val h))⟩
  have hsa : A.valuation (π * a i₀) = 1 := by
    rw [← (isEquiv_eq_one' hE g').1 hwg']
    exact Valuation.map_eq_of_sub_lt _ (by rw [(isEquiv_eq_one' hE g').1 hwg']; exact hsi)
  have := (isEquiv_eq_one' hE _).2 hsa
  rw [map_mul, mul_comm] at this
  exact this

end transfer

end G3

end S45

end Circle
