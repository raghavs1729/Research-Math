import P.QB.UpperWidth
import P.QB.DigitsFull
import P.Linalg.TensorFacts

/-!
# QB/Q38Reduce — `Q38DegreeZero` from the bundle input (paper part w3-roots, "The contraction")

Source: paper part w3-roots, proof of `thm:w3-roots` ("The contraction"); quarter/roots.md l.244–265.

Named input `Q38Section` (the bundle part: `Σ` is a nonzero section of `det ℋ`, so `deg ℋ ≥ 0`
(Lemma `lem:w3-detH` with `lem:w2-window`), and a bundle on `ℙ¹` of degree `≥ 0` and rank `p_H ≥ 2` has a
global section not proportional to the input (Grothendieck's splitting theorem and `h⁰(𝒪(d)) = d + 1`)):
for data of Q37 there is a tuple `y` on the full digits of all lists with `ω(t^Q, X(t)) Y(t) = 0` for all
`t ≠ 0`, not a constant multiple of `x`.

Proved here (**`q38DegreeZero_of`**): from such `y`, the tangency at the unmarked roots ((c) of
`QuarterMarkedData`) and (3) give `y = c x` on list `l`; `y' = y − c x` is in the kernel
(`contract_mulVec_self`: `ω(t) X(t) = 0`); at the `Q`-th roots of unity `τ_1 = J`, so the list sums of `Y'(ζ)`
are proportional to those of `X(ζ)` (`listSums_zero_of_J`); by (d) they vanish; Fourier inversion
(`section_zero_of_sums'`) gives `y' = 0` on all full digits, a contradiction.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma tauZ_one (T : Trio m₁ m₂ m₃) : T.tauZ (1 : ℂ) = Jform := by
  funext a b c
  simp [Trio.tauZ, Jform]

lemma altExtend_swap13 (g : Fin m₁ → Fin m₂ → Fin m₃ → ℂ) (a b c : Idx m₁ m₂ m₃) :
    altExtend g a b c = -altExtend g c b a := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtend]

/-- `ι_x τ` kills `x` -/
lemma contract_mulVec_self (g : Fin m₁ → Fin m₂ → Fin m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    contract (altExtend g) x *ᵥ x = 0 := by
  funext v
  simp only [mulVec, dotProduct, contract, Pi.zero_apply, Finset.sum_mul]
  set S := ∑ w, ∑ u, x u * altExtend g u v w * x w
  have h1 : S = ∑ w, ∑ u, x w * altExtend g w v u * x u := Finset.sum_comm
  have h2 : ∑ w, ∑ u, x w * altExtend g w v u * x u = -S := by
    simp only [S, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    rw [altExtend_swap13 g w v u]; ring
  have h3 : (2 : ℂ) * S = 0 := by linear_combination h1 + h2
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- at `z = 1` (`τ_1 = J`): a kernel vector of `ι_a J` whose `l`-sum vanishes, with `u_l(a) ≠ 0`, has all list
sums zero -/
lemma listSums_zero_of_J (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {a h : Idx m₁ m₂ m₃ → ℂ}
    (hω : contract Jform a *ᵥ h = 0) {l : Fin 3} (hl : listSum l h = 0) (ha : listSum l a ≠ 0) :
    ∀ k, listSum k h = 0 := by
  have key : ∀ k : Fin 3, uvec a ⬝ᵥ ((Pi.single k (1 : ℂ) : Fin 3 → ℂ) ⨯₃ uvec h) = 0 := by
    intro k
    rw [← uvec_single k (rep h₁ h₂ h₃ k) (listOf_rep h₁ h₂ h₃ k), ← dot_contract_Jform, hω,
      dotProduct_zero]
  have e : ∀ x : Idx m₁ m₂ m₃ → ℂ, ∀ k, uvec x k = listSum k x := fun _ _ => rfl
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, e] at k0 k1 k2
  simp at k0 k1 k2
  intro k
  fin_cases l <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hl ha ⊢ <;>
    simp only [hl, mul_zero, zero_mul, neg_zero, add_zero, zero_add, neg_eq_zero, mul_eq_zero, ha,
      false_or, or_false] at k0 k1 k2 ⊢ <;> assumption

/-- **the bundle input of Q38** (paper part w3-roots, proof of `thm:w3-roots`: `Σ` is a nonzero section of
`det ℋ` by `lem:w3-detH`/`lem:w2-window` and the rank drop at the marked points, so `deg ℋ ≥ 0`; by
Grothendieck's splitting theorem `ℋ ≅ ⊕ 𝒪(d_j)` has `≥ Σ max(0, d_j + 1) ≥ p_H ≥ 2` independent global
sections, which are tuples on the full digits in the kernel of the contraction): for data of Q37 there is
a kernel tuple on the full digits that is not a constant multiple of the input. -/
def Q38Section : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → Q₀ ≤ Q →
      ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ), QuarterMarkedData QM S3 l Q x tm →
        ∃ y : Idx m₁ m₂ m₃ → ℤ → ℂ,
          (∀ t : ℂ, t ≠ 0 → omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t) *ᵥ evalArr QM.T Q y t = 0) ∧
          ¬ ∃ c : ℂ, ∀ v, ∀ u ∈ fullDigits QM.T Q v, y v u = c * x v u

lemma evalArr_sub_smul (T : Trio m₁ m₂ m₃) (Q : ℕ) (x y : Idx m₁ m₂ m₃ → ℤ → ℂ) (c t : ℂ) :
    evalArr T Q (fun v u => y v u - c * x v u) t = evalArr T Q y t - c • evalArr T Q x t := by
  funext v
  simp only [evalArr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Q38 from the bundle input** -/
theorem q38DegreeZero_of (hsec : Q38Section) : Q38DegreeZero := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨q₀, Q₀, hq₀, h⟩ := hsec hQU QM S3 l hW
  refine ⟨q₀, Q₀, hq₀, fun Q hQ hQ0 x tm hmd => ?_⟩
  obtain ⟨y, hker, hnp⟩ := h Q hQ hQ0 x tm hmd
  have hQpos : 0 < Q := hQ.1
  obtain ⟨hm₁, hm₂, hm₃⟩ := QM.counts
  -- (1) `y = c x` on list `l`
  classical
  set yl : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u => if listOf v = l then y v u else 0 with hyl
  have hyl_off : ∀ v, listOf v ≠ l → ∀ u, yl v u = 0 := fun v hv u => by simp [yl, hv]
  have hyl_eval : ∀ t v, listOf v = l → evalArr QM.T Q yl t v = evalArr QM.T Q y t v := by
    intro t v hv; simp [evalArr, yl, hv]
  obtain ⟨c, hc⟩ := hmd.eq3 yl hyl_off fun t ht0 hroot hnot => by
    rw [← (hmd.unmarked t ht0 hroot hnot).2 (evalArr QM.T Q y t) (hker t ht0)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hyl_eval t v (Finset.mem_filter.1 hv).2]
  -- (2) `y' = y − c x` is a kernel tuple vanishing on list `l`
  set y' : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u => y v u - c * x v u with hy'
  have hker' : ∀ t : ℂ, t ≠ 0 →
      omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t) *ᵥ evalArr QM.T Q y' t = 0 := by
    intro t ht
    rw [evalArr_sub_smul, mulVec_sub, mulVec_smul, hker t ht, omegaAt, Trio.tauZ,
      contract_mulVec_self, smul_zero, sub_zero]
  have hy'l : ∀ v, listOf v = l → ∀ u ∈ fullDigits QM.T Q v, y' v u = 0 := by
    intro v hv u hu
    have := hc v hv u hu
    simp only [yl, hv, ite_true] at this
    simp [y', this]
  -- (3) at the `Q`-th roots of unity all list sums of `Y'` vanish
  have hsums : ∀ ζ : ℂ, ζ ^ Q = 1 → ∀ k, listSum k (evalArr QM.T Q y' ζ) = 0 := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      rintro rfl; rw [zero_pow hQpos.ne'] at hζ; exact zero_ne_one hζ
    have hω := hker' ζ hζ0
    rw [omegaAt, hζ, tauZ_one] at hω
    refine listSums_zero_of_J (by omega) (by omega) (by omega) hω ?_ (hmd.sum_ne ζ hζ)
    simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, evalArr]
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => ?_
    rw [hy'l v (Finset.mem_filter.1 hv).2 u hu, zero_mul]
  -- (4) Fourier inversion on every list
  refine hnp ⟨c, fun v u hu => ?_⟩
  have h0 := section_zero_of_sums' QM.T hQpos (listOf v) y' (fun ζ hζ => hsums ζ hζ _) v rfl u hu
  simp only [y'] at h0
  linear_combination h0

end Circle.QB
