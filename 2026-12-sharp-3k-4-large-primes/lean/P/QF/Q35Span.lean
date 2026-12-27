import P.QF.Q35Fi
import P.QF.SqKey

/-!
# QF/Q35Span — the named input of `Q35Fi` as the source's spanning claim

The source's proof of `lem:w3-inj` claims: the values `h(η) = A ∘ (G(η)ᵗ)^{⊗b}` (`η ∈ Ω`) span the space of
symmetric `b`-forms on `ℂ^m`. In polynomial language: the polynomials `H_η(y) = f(1, G(η)ᵗ y)` span the
homogeneous polynomials of degree `b` in `y` (`SpanClaim35`). Then the derivative functional
`H ↦ dH(p)[c]` vanishes on all of them (chain rule: `dH_η(p)[c] = d_x f(1, G(η)ᵗp)[G(η)ᵗc]`), and testing it on
`y_{i₀}^{b−1} y_j` (`p_{i₀} ≠ 0`) gives `c = 0`. So `SpanInputQ35` follows from `SpanClaimQ35`, which is the
source's claim verbatim (for the grid data of every large admissible `Q`).
-/

open MvPolynomial Circle.QC

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF

open Circle.QB

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3}

/-- `H_n(y) = f(1, G(q^n)ᵗ y)` -/
def Hpol (G : LGrid T Q l) (n : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (ListIdx m₁ m₂ m₃ l) ℂ :=
  aeval (linPoly G (zq Q ^ (n : ℤ))) (atOne f)

/-- **the spanning claim** of the source's proof of `lem:w3-inj` -/
def SpanClaim35 (G : LGrid T Q l) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (b : ℕ) : Prop :=
  ∀ H : MvPolynomial (ListIdx m₁ m₂ m₃ l) ℂ, H.IsHomogeneous b →
    H ∈ Submodule.span ℂ ((fun n => Hpol G n f) '' {n | G.R ≤ n ∧ n < Q})

/-- the spanning claim for large admissible `Q` (named input) -/
def SpanClaimQ35 : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3),
    1 / 2 < width QM.T 1 (S3.f l) → Fi1 S3 l →
    ∃ q₁ Q₁ : ℕ, 0 < q₁ ∧ ∀ Q, Admissible q₁ Q → Q₁ ≤ Q → ∀ G : LGrid QM.T Q l, ∀ b : ℕ,
      (∀ c ∈ (S3.f l).support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = b) → SpanClaim35 G (S3.f l) b

/-- chain rule for `pderiv` and `aeval` -/
lemma pderiv_aeval_mv {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ] (i : τ)
    (L : σ → MvPolynomial τ ℂ) (A : MvPolynomial σ ℂ) :
    pderiv i (aeval L A) = ∑ a, aeval L (pderiv a A) * pderiv i (L a) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h1 : ∀ a, aeval L (pderiv a (p * X j)) =
        aeval L p * (if a = j then 1 else 0) + L j * aeval L (pderiv a p) := by
      intro a
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : a = j
      · subst h; simp
      · simp [Ne.symm h, h]
    simp only [h1, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, aeval_X, Finset.mul_sum]
    simp only [mul_assoc]

/-- the derivative functional -/
def dfun {ι : Type*} [Fintype ι] (p c : ι → ℂ) : MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
  ∑ i, c i • ((MvPolynomial.aeval p).toLinearMap ∘ₗ (pderiv i).toLinearMap)

lemma dfun_apply {ι : Type*} [Fintype ι] (p c : ι → ℂ) (H : MvPolynomial ι ℂ) :
    dfun p c H = ∑ i, c i * MvPolynomial.eval p (pderiv i H) := by
  simp [dfun, LinearMap.sum_apply]

lemma dfun_test {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (p c : ι → ℂ) (i₀ j : ι) :
    ∑ i, c i * MvPolynomial.eval p (pderiv i (X i₀ ^ (b - 1) * X j)) =
      c j * p i₀ ^ (b - 1) + c i₀ * ((b - 1 : ℕ) * p i₀ ^ (b - 1 - 1) * p j) := by
  have h1 : ∀ i, MvPolynomial.eval p (pderiv i (X i₀ ^ (b - 1) * X j)) =
      p i₀ ^ (b - 1) * (if i = j then 1 else 0) + p j * ((b - 1 : ℕ) * p i₀ ^ (b - 1 - 1) * (if i = i₀ then 1 else 0)) := by
    intro i
    rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_X]
    simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, eval_X, map_natCast, Pi.single_apply]
    by_cases hj : i = j
    · subst hj
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    · by_cases hi : i = i₀
      · subst hi; simp [hj, Ne.symm hj]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]
  simp only [h1, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- `dfun` kills all forms of degree `b ≥ 1` only if `c = 0` -/
lemma eq_zero_of_dfun {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (hb : 1 ≤ b) {p c : ι → ℂ}
    (hp : p ≠ 0) (h : ∀ H : MvPolynomial ι ℂ, H.IsHomogeneous b → dfun p c H = 0) : c = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, p i₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact hp (funext hc)
  have hval : ∀ j, dfun p c (X i₀ ^ (b - 1) * X j) =
      c j * p i₀ ^ (b - 1) + c i₀ * ((b - 1 : ℕ) * p i₀ ^ (b - 1 - 1) * p j) := by
    intro j
    rw [dfun_apply]
    exact dfun_test p c i₀ j
  have hhom : ∀ j, (X i₀ ^ (b - 1) * X j : MvPolynomial ι ℂ).IsHomogeneous b := by
    intro j
    have := ((isHomogeneous_X ℂ i₀).pow (b - 1)).mul (isHomogeneous_X ℂ j)
    rwa [one_mul, Nat.sub_add_cancel hb] at this
  have hp1 : p i₀ ^ (b - 1) ≠ 0 := pow_ne_zero _ hi₀
  have hc0 : c i₀ = 0 := by
    have h1 := h _ (hhom i₀)
    rw [hval] at h1
    have h2 : c i₀ * (p i₀ ^ (b - 1) * b) = 0 := by
      rw [← h1]
      rcases Nat.lt_or_ge b 2 with hb2 | hb2
      · have : b = 1 := by omega
        subst this; simp
      · have : p i₀ ^ (b - 1) = p i₀ ^ (b - 1 - 1) * p i₀ := by
          rw [← pow_succ]; congr 1; omega
        rw [this]
        have hb' : ((b - 1 : ℕ) : ℂ) = (b : ℂ) - 1 := by push_cast [Nat.cast_sub hb]; ring
        rw [hb']; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exfalso; exact mul_ne_zero hp1 (Nat.cast_ne_zero.2 (by omega)) h3
  funext j
  have h1 := h _ (hhom j)
  rw [hval, hc0, zero_mul, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_right hp1

/-- `Σ_i c_i ∂_i (linPoly t v) = (G(t)ᵗ c)_v` -/
lemma sum_pderiv_linPoly (G : LGrid T Q l) (t : ℂ) (v : Idx m₁ m₂ m₃) (p c : ListIdx m₁ m₂ m₃ l → ℂ) :
    ∑ i, c i * MvPolynomial.eval p (pderiv i (linPoly G t v)) = Xt G c t v := by
  classical
  rw [← eval_linPoly G t v c]
  unfold linPoly
  split_ifs with hv
  · simp only [map_sum, map_mul, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
      pderiv_X, eval_C, eval_X, map_add, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single a']
    · simp; ring
    · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
    · simp
  · simp

/-- **the reduction**: the spanning claim gives `SpanInput35` -/
theorem spanInput35_of_claim (G : LGrid T Q l) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {b : ℕ} (hb : 1 ≤ b)
    (hS : SpanClaim35 G f b) : SpanInput35 G f := by
  classical
  intro p c hp hJ
  apply eq_zero_of_dfun hb hp
  intro H hH
  have hmem := hS H hH
  have hker : Submodule.span ℂ ((fun n => Hpol G n f) '' {n | G.R ≤ n ∧ n < Q}) ≤
      LinearMap.ker (dfun p c) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, ⟨hn1, hn2⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, dfun_apply]
    simp only [Hpol, pderiv_aeval_mv, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 := hJ n hn1 hn2
    rw [← h1, ← Fintype.sum_subtype_add_sum_subtype (fun a : Idx m₁ m₂ m₃ => listOf a = l)]
    have h0 : ∑ a : {a : Idx m₁ m₂ m₃ // ¬ listOf a = l}, ∑ i, c i *
        (MvPolynomial.eval p (aeval (linPoly G (zq Q ^ (n : ℤ))) (pderiv a.1 (atOne f))) *
          MvPolynomial.eval p (pderiv i (linPoly G (zq Q ^ (n : ℤ)) a.1))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
      have : linPoly G (zq Q ^ (n : ℤ)) a.1 = 0 := by simp [linPoly, a.2]
      rw [this, map_zero, map_zero, mul_zero, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : ∀ i, c i * (MvPolynomial.eval p (aeval (linPoly G (zq Q ^ (n : ℤ))) (pderiv a.1 (atOne f))) *
        MvPolynomial.eval p (pderiv i (linPoly G (zq Q ^ (n : ℤ)) a.1))) =
        MvPolynomial.eval (Xt G p (zq Q ^ (n : ℤ))) (pderiv a.1 (atOne f)) *
          (c i * MvPolynomial.eval p (pderiv i (linPoly G (zq Q ^ (n : ℤ)) a.1))) := by
      intro i
      rw [eval_aeval_mv]
      rw [show (fun v => MvPolynomial.eval p (linPoly G (zq Q ^ (n : ℤ)) v)) = Xt G p (zq Q ^ (n : ℤ)) from
        funext fun v => eval_linPoly G _ v p]
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, sum_pderiv_linPoly]
  exact hker hmem

/-- **`SpanInputQ35` from the source's spanning claim** -/
theorem spanInputQ35_of_claim (hC : SpanClaimQ35) : SpanInputQ35 := by
  intro hQU m₁ m₂ m₃ QM S3 l hW hfi
  obtain ⟨q₁, Q₁, hq₁, hc⟩ := hC hQU QM S3 l hW hfi
  refine ⟨q₁, Q₁, hq₁, fun Q hQ hQ1 G => ?_⟩
  obtain ⟨b, hb⟩ := (S3.hf l).2.2.2
  obtain ⟨-, hirr, hLP, -⟩ := S3.hf l
  -- `b ≥ 1`: `f` involves some `x_v`
  obtain ⟨v, s, hs, hsv⟩ := exists_x_var hirr hLP.1 hLP.2
  have hb1 : 1 ≤ b := by
    rw [← hb s hs]
    exact le_trans (Nat.one_le_iff_ne_zero.2 hsv)
      (Finset.single_le_sum (f := fun a : Idx m₁ m₂ m₃ => s (some a)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v))
  exact spanInput35_of_claim G hb1 (hc Q hQ hQ1 G b hb)

/-- **`Q35Fi` from the source's spanning claim** -/
theorem q35Fi_of_claim (hC : SpanClaimQ35) : Q35Fi := q35Fi_of_span (spanInputQ35_of_claim hC)

end Circle.QF
