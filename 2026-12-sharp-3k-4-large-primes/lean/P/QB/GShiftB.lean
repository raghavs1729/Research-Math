import P.QB.GShiftA

/-!
# QB/GShiftB — Q39 core, part B: `G_v = Σ_β E_β w^{r_v(β)} x^β` and the shift arithmetic

`E = D(1,x) B(x)` where `F(1,x) = u B`. For `v` on the list, `atOne G_v = E` (`atOne_G`) and Step B give
the exponent function `r v β` (`Gform`). `stepE`: for `β, γ ∈ supp E` whose positions `d β·b`, `d γ·b` are
within `c₀` mod 1 (witness `z`), `r v β − r v γ = −z` for every `v` on the list (reduced.md l.71–82).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

namespace RedCtx

variable (R : RedCtx m₁ m₂ m₃)

/-- `B` with `F(1,x) = u B` -/
def B : MvPolynomial (Idx m₁ m₂ m₃) ℂ := Classical.choose R.h6.hu

lemma hB : atOne R.F = uPoly R.l * R.B := Classical.choose_spec R.h6.hu

/-- `E = D(1,x) B(x)` -/
def E : MvPolynomial (Idx m₁ m₂ m₃) ℂ := atOne R.Dp * R.B

lemma atOne_G' (v : Idx m₁ m₂ m₃) (hv : listOf v = R.l) : atOne (R.G v) = R.E :=
  atOne_G R.T R.d R.l R.F R.hFp R.D R.e R.c _ R.h6 R.B R.hB v hv

/-- a term of `G_v` gives the coefficient of `E` at its `x`-part -/
theorem G_coeff (v : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (c : ZX m₁ m₂ m₃ →₀ ℕ)
    (hc : c ∈ (R.G v).support) : R.E.coeff c.some = (R.G v).coeff c := by
  classical
  rw [← R.atOne_G' v hv, coeff_atOne, Finset.sum_eq_single (c none)]
  · rw [optionElim_some_none]
  · intro i _ hi
    by_contra hne
    have h := R.stepB v _ c (mem_support_iff.2 hne) hc (by rw [some_optionElim])
    apply hi
    have := congrArg (fun f => f none) h
    simpa using this
  · intro hn
    exfalso
    apply hn
    rw [Polynomial.mem_support_iff]
    intro h0
    have := congrArg (fun q : MvPolynomial (Idx m₁ m₂ m₃) ℂ => q.coeff c.some) h0
    simp only [optionEquivLeft_coeff_coeff, optionElim_some_none] at this
    rw [show (0 : MvPolynomial (Idx m₁ m₂ m₃) ℂ).coeff c.some = 0 from rfl] at this
    exact (mem_support_iff.1 hc) this

lemma exists_of_mem_E (v : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (β : Idx m₁ m₂ m₃ →₀ ℕ)
    (hβ : β ∈ R.E.support) : ∃ i : ℕ, (R.G v).coeff (β.optionElim i) ≠ 0 := by
  rw [mem_support_iff, ← R.atOne_G' v hv, coeff_atOne] at hβ
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  exact ⟨i, hi⟩

open Classical in
/-- the power of `w` at the `x`-monomial `β` of `G_v` -/
def r (v : Idx m₁ m₂ m₃) (β : Idx m₁ m₂ m₃ →₀ ℕ) : ℕ :=
  if h : ∃ i : ℕ, (R.G v).coeff (β.optionElim i) ≠ 0 then Classical.choose h else 0

lemma r_spec (v : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (β : Idx m₁ m₂ m₃ →₀ ℕ)
    (hβ : β ∈ R.E.support) : (R.G v).coeff (β.optionElim (R.r v β)) ≠ 0 := by
  have h := R.exists_of_mem_E v hv β hβ
  simp only [r, dif_pos h]
  exact Classical.choose_spec h

/-- **the shape of `G_v`** -/
theorem Gform (v : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (β : Idx m₁ m₂ m₃ →₀ ℕ) (i : ℕ) :
    (R.G v).coeff (β.optionElim i) =
      if β ∈ R.E.support ∧ i = R.r v β then R.E.coeff β else 0 := by
  classical
  by_cases h : (R.G v).coeff (β.optionElim i) = 0
  · rw [h]
    split_ifs with h'
    · exfalso
      have := R.r_spec v hv β h'.1
      rw [← h'.2] at this
      exact this h
    · rfl
  · have hc : β.optionElim i ∈ (R.G v).support := mem_support_iff.2 h
    have hE := R.G_coeff v hv _ hc
    rw [some_optionElim] at hE
    have hβ : β ∈ R.E.support := mem_support_iff.2 (by rw [hE]; exact h)
    have hr := R.stepB v _ _ hc (mem_support_iff.2 (R.r_spec v hv β hβ))
      (by rw [some_optionElim, some_optionElim])
    have hi : i = R.r v β := by
      have := congrArg (fun f => f none) hr
      simpa using this
    rw [if_pos ⟨hβ, hi⟩, hE]

/-- position `d β·b` of an `x`-monomial -/
def pos (β : Idx m₁ m₂ m₃ →₀ ℕ) : ℝ := R.d * ∑ a, (β a : ℝ) * R.T.startOf a

/-- adjacency: positions within `c₀` modulo one -/
def Adj (β γ : Idx m₁ m₂ m₃ →₀ ℕ) : Prop := ∃ z : ℤ, |R.pos β - R.pos γ - z| ≤ R.c₀

/-- **Step E** -/
theorem stepE (v : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (β γ : Idx m₁ m₂ m₃ →₀ ℕ)
    (hβ : β ∈ R.E.support) (hγ : γ ∈ R.E.support) (z : ℤ) (hz : |R.pos β - R.pos γ - z| ≤ R.c₀) :
    (R.r v β : ℤ) - R.r v γ = -z := by
  have b1 := R.leftBound v _ (mem_support_iff.2 (R.r_spec v hv β hβ))
  have b2 := R.leftBound v _ (mem_support_iff.2 (R.r_spec v hv γ hγ))
  rw [R.sW_eq, some_optionElim] at b1 b2
  simp only [Finsupp.optionElim_apply_none] at b1 b2
  have hlen := R.hiI_sub_loI
  have hW := R.hWF
  have hc := R.c₀_le
  have hlam : 0 < (R.d : ℝ) * (R.T.endOf v - R.T.startOf v) :=
    mul_pos (Nat.cast_pos.2 R.hd) (sub_pos.2 (R.startOf_lt_endOf v))
  have hpb : R.pos β = R.d * ∑ a, (β a : ℝ) * R.T.startOf a := rfl
  have hpg : R.pos γ = R.d * ∑ a, (γ a : ℝ) * R.T.startOf a := rfl
  rw [← hpb] at b1
  rw [← hpg] at b2
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  set m : ℤ := z + R.r v β - R.r v γ
  have hm1 : (m : ℝ) < 1 := by push_cast [m]; linarith [b1.1, b1.2, b2.1, b2.2]
  have hm2 : (-1 : ℝ) < m := by push_cast [m]; linarith [b1.1, b1.2, b2.1, b2.2]
  have : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast hm1
    have h2 : -1 < m := by exact_mod_cast hm2
    omega
  simp only [m] at this
  omega

end RedCtx

end Circle.QB
