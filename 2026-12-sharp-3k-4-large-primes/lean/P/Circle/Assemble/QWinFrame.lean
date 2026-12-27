import P.QD.QSectWin

/-!
# Circle/Assemble/QWinFrame — the reduced frame of `windowSection`

`windowFrame`: the frame that the proof of `windowSection` (QD/QSectWin.lean, phases 1 and 2 with `reduce`)
builds, returned whole: rows in the Laurent span of `w`, exponents `≥ B a` and `≤ d j + E a`, `∑ d ≤ 0`, a nonzero
Plücker coordinate. The proof is the section argument's, verbatim up to its degree inequality.
-/

open LaurentPolynomial

noncomputable section

namespace CirclePlan.Assemble.QNG

open Circle.QSect Circle.QC

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem windowFrame : 0 < r →
    ∀ (w : Fin r → ι → K[T;T⁻¹]) (B E : ι → ℤ),
    (∃ I : {I : Finset ι // I.card = r}, pl w I ≠ 0) →
    (∀ I I' : {I : Finset ι // I.card = r}, pl w I ≠ 0 → pl w I' ≠ 0 →
      0 ≤ (lo (pl w I) - ∑ v ∈ I.1, B v) + (∑ v ∈ I'.1, E v - hi (pl w I'))) →
    ∃ (u : Fin r → ι → K[T;T⁻¹]) (d : Fin r → ℤ),
      (∀ j, ∃ g : Fin r → K[T;T⁻¹], u j = fun a => ∑ i, g i * w i a) ∧
      (∀ j a k, k < B a → (u j a).coeff k = 0) ∧
      (∀ j a k, d j + E a < k → (u j a).coeff k = 0) ∧
      ∑ j, d j ≤ 0 ∧ ∃ I : {I : Finset ι // I.card = r}, pl u I ≠ 0 := by
  intro hr w B E hne H
  obtain ⟨I₀, hI₀⟩ := hne
  -- phase 1: reduction at `0`
  let P₁ : (ι → K[T;T⁻¹]) → Prop := fun y => ∃ g : Fin r → K[T;T⁻¹], y = fun a => ∑ j, g j * w j a
  have hP₁ : ∀ (c : Fin r → K) (n : Fin r → ℕ) (u : Fin r → ι → K[T;T⁻¹]), (∀ j, P₁ (u j)) →
      P₁ (fun a => ∑ j, C (c j) * T ((-1 : ℤ) * n j) * u j a) := fun c n u hu =>
    span_closed w _ u hu
  have hw : ∀ j, P₁ (w j) := fun j => ⟨fun i => if i = j then 1 else 0, by funext a; simp⟩
  obtain ⟨d0, hd0⟩ := exists_levels (ε := -1) (Or.inr rfl) (fun a => -B a) w
  obtain ⟨k₀, hk₀⟩ := exists_coeff_ne hI₀
  obtain ⟨N1, hN1⟩ := exists_nat_gt' (∑ j, d0 j + ∑ v ∈ I₀.1, -B v - (-1) * k₀)
  obtain ⟨u1, d1, c1, hc1, hpl1, hu1, hb1, I₁, hI₁⟩ :=
    reduce (ε := -1) (Or.inr rfl) (fun a => -B a) P₁ hP₁ I₀ N1 w d0 hw hd0 k₀ hk₀ hN1
  -- normalisation of the levels
  set S1 : ℤ := ∑ j, d1 j with hS1
  let u2 : Fin r → ι → K[T;T⁻¹] := fun j a => T (d1 j) * u1 j a
  have hpl2 : ∀ I k, (pl u2 I).coeff k = c1 * (pl w I).coeff (k - S1) := by
    intro I k
    have : pl u2 I = (∏ j, T (d1 j)) * pl u1 I := pl_scale_rows u1 _ I
    rw [this, T_sum, coeff_T_mul, hpl1, coeff_C_mul]
  -- phase 2: reduction at `∞`
  let P₂ : (ι → K[T;T⁻¹]) → Prop := fun y =>
    (∃ g : Fin r → K[T;T⁻¹], y = fun a => ∑ j, g j * w j a) ∧ ∀ a k, k < B a → (y a).coeff k = 0
  have hP₂ : ∀ (c : Fin r → K) (n : Fin r → ℕ) (u : Fin r → ι → K[T;T⁻¹]), (∀ j, P₂ (u j)) →
      P₂ (fun a => ∑ j, C (c j) * T ((1 : ℤ) * n j) * u j a) := by
    intro c n u hu
    refine ⟨span_closed w _ u fun j => (hu j).1, fun a k hk => ?_⟩
    rw [coeff_comb]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := Int.natCast_nonneg (n j)
    rw [(hu j).2 a _ (by linarith), mul_zero]
  have hu2 : ∀ j, P₂ (u2 j) := by
    intro j
    obtain ⟨g, hg⟩ := hu1 j
    refine ⟨⟨fun i => T (d1 j) * g i, ?_⟩, fun a k hk => ?_⟩
    · funext a
      simp only [u2, hg, Finset.mul_sum, mul_assoc]
    · simp only [u2]
      rw [coeff_T_mul]
      exact hb1 j a _ (by linarith)
  obtain ⟨d2, hd2⟩ := exists_levels (ε := 1) (Or.inl rfl) E u2
  have hk2 : (pl u2 I₀).coeff (k₀ + S1) ≠ 0 := by
    rw [hpl2, add_sub_cancel_right]; exact mul_ne_zero hc1 hk₀
  obtain ⟨N2, hN2⟩ := exists_nat_gt' (∑ j, d2 j + ∑ v ∈ I₀.1, E v - 1 * (k₀ + S1))
  obtain ⟨u3, d3, c3, hc3, hpl3, hu3, hb3, I', hI'⟩ :=
    reduce (ε := 1) (Or.inl rfl) E P₂ hP₂ I₀ N2 u2 d2 hu2 hd2 (k₀ + S1) hk2 hN2
  -- the degree inequality
  have hA : (pl w I₁).coeff ((-1) * (S1 + ∑ v ∈ I₁.1, -B v)) ≠ 0 := by
    rw [hpl1, coeff_C_mul] at hI₁
    exact right_ne_zero_of_mul hI₁
  have hB : (pl w I').coeff (1 * (∑ j, d3 j + ∑ v ∈ I'.1, E v) - S1) ≠ 0 := by
    rw [hpl3, coeff_C_mul, hpl2] at hI'
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hI')
  have hH := H I₁ I' (ne_zero_of_coeff_ne hA) (ne_zero_of_coeff_ne hB)
  have hlo := lo_le_of_coeff_ne hA
  have hhi := le_hi_of_coeff_ne hB
  rw [Finset.sum_neg_distrib] at hlo
  have hS3 : ∑ j, d3 j ≤ 0 := by linarith
  refine ⟨u3, d3, fun j => (hu3 j).1, fun j a k hk => (hu3 j).2 a k hk, fun j a k hk => hb3 j a k (by linarith),
    hS3, I', ne_zero_of_coeff_ne hI'⟩

end CirclePlan.Assemble.QNG
