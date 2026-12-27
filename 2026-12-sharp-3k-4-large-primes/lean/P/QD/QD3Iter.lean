import P.QD.QD3Shift

/-!
# QD/QD3Iter — the translates `σ^j(p)` (stage 3 of `QuarterTranslatesForm`)

`σ_{ζ^j}(p) = δ⁻¹ A p` with degrees `≤ Dseq |Idx| j`, `Dseq n 0 = 0`, `Dseq n (j+1) = 1 + n · Dseq n j` (independent of
`Q`), from `sigma_pOfX_rep` and `σ_{ζ^{j+1}} = σ_{ζ^j} ∘ σ_ζ`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kf" => Kzx m₁ m₂ m₃

theorem sigmaK_congr {ζ ζ' : ℂ} (h : ζ = ζ') (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (x : Kf) :
    sigmaK ζ hζ x = sigmaK ζ' hζ' x := by subst h; rfl

theorem sigmaK_comp {ζ ξ : ℂ} (hζ : ζ ≠ 0) (hξ : ξ ≠ 0) (x : Kf) :
    sigmaK ξ hξ (sigmaK ζ hζ x) = sigmaK (ζ * ξ) (mul_ne_zero hζ hξ) x := by
  have : (sigmaK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ξ hξ).comp (sigmaK ζ hζ) = sigmaK (ζ * ξ) (mul_ne_zero hζ hξ) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒜)
    ext f
    · simp only [RingHom.comp_apply]
      rw [sigmaK_algebraMap, sigmaK_algebraMap, sigmaK_algebraMap, rotA_rotA]
    · simp only [RingHom.comp_apply]
      rw [sigmaK_algebraMap, sigmaK_algebraMap, sigmaK_algebraMap, rotA_rotA]
  exact congrArg (fun φ => φ x) this

theorem sigmaK_one (x : Kf) : sigmaK 1 one_ne_zero x = x := by
  have : (sigmaK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1 one_ne_zero) = RingHom.id Kf := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒜)
    ext f <;> simp [sigmaK_algebraMap, rotA_one]
  exact congrArg (fun φ => φ x) this

theorem sigmaK_aeval {ξ : ℂ} (hξ : ξ ≠ 0) (P : Polynomial ℂ) :
    sigmaK ξ hξ (Polynomial.aeval (Trio.varT : Kf) P) =
      Polynomial.aeval (Trio.varT : Kf) (P.comp (Polynomial.C ξ * Polynomial.X)) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, Polynomial.add_comp, hp, hr]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow, sigmaK_algebraMap_C,
      sigmaK_varT, Polynomial.aeval_C, Polynomial.aeval_X, mul_pow]

theorem natDegree_comp_CX_le (P : Polynomial ℂ) (ξ : ℂ) :
    (P.comp (Polynomial.C ξ * Polynomial.X)).natDegree ≤ P.natDegree := by
  refine Polynomial.natDegree_comp_le.trans ?_
  have : (Polynomial.C ξ * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  nlinarith [Nat.zero_le P.natDegree]

theorem comp_CX_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) {ξ : ℂ} (hξ : ξ ≠ 0) :
    P.comp (Polynomial.C ξ * Polynomial.X) ≠ 0 := by
  intro h
  have := congrArg (fun R => R.comp (Polynomial.C ξ⁻¹ * Polynomial.X)) h
  simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.zero_comp] at this
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hξ, Polynomial.C_1, one_mul, Polynomial.comp_X] at this
  exact hP this

/-- the degree bound of the `j`-th translate -/
def Dseq (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 1 + n * Dseq n j

/-- **`σ_{ζ^j}(p) = δ⁻¹ A p`** with degrees `≤ Dseq |Idx| j` -/
theorem sigma_pow_pOfX_rep (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hgrid : ∀ l, ListGrid QM Q l)
    (j : ℕ) :
    PolyLinRep (Dseq (Fintype.card (Idx m₁ m₂ m₃)) j)
      (fun a => sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j) (QM.T.pOfX Q (fun _ => true) a))
      (QM.T.pOfX Q (fun _ => true)) := by
  classical
  set n := Fintype.card (Idx m₁ m₂ m₃)
  induction j with
  | zero =>
    intro i
    refine ⟨1, fun j => if j = i then 1 else 0, one_ne_zero, by simp [Dseq], fun j => by beta_reduce; split_ifs <;> simp [Dseq],
      ?_⟩
    beta_reduce
    rw [sigmaK_congr (pow_zero _) _ one_ne_zero, sigmaK_one]
    simp
  | succ j ih =>
    intro i
    obtain ⟨δ, A, hδ0, hδd, hAd, hi⟩ := sigma_pOfX_rep QM Q hgrid i
    choose δ' A' hδ0' hδd' hAd' hb using ih
    set ξ := zeta Q ^ j
    have hξ : ξ ≠ 0 := zeta_pow_ne_zero Q j
    let cmp : Polynomial ℂ → Polynomial ℂ := fun R => R.comp (Polynomial.C ξ * Polynomial.X)
    refine ⟨cmp δ * ∏ b, δ' b, fun c => ∑ b, cmp (A b) * (∏ b' ∈ Finset.univ.erase b, δ' b') * A' b c,
      mul_ne_zero (comp_CX_ne_zero hδ0 hξ) (Finset.prod_ne_zero_iff.2 fun b _ => hδ0' b), ?_, fun c => ?_, ?_⟩
    · refine (Polynomial.natDegree_mul_le).trans ?_
      refine (add_le_add ((natDegree_comp_CX_le δ ξ).trans hδd) (Polynomial.natDegree_prod_le _ _)).trans ?_
      refine (add_le_add le_rfl (Finset.sum_le_sum fun b _ => hδd' b)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      simp only [Dseq]
      rw [show Fintype.card (Idx m₁ m₂ m₃) = n from rfl]
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        ((natDegree_comp_CX_le _ ξ).trans (hAd b)) (Polynomial.natDegree_prod_le _ _))) (hAd' b c)).trans ?_
      have h1 : ∑ b' ∈ Finset.univ.erase b, (δ' b').natDegree ≤ (n - 1) * Dseq n j := by
        refine (Finset.sum_le_sum fun b' _ => hδd' b').trans ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, smul_eq_mul]
      have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨b⟩
      simp only [Dseq]
      have : (n - 1) * Dseq n j + Dseq n j = n * Dseq n j := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      omega
    · beta_reduce
      have hζ := zeta_ne_zero' Q
      beta_reduce at hi hb
      rw [sigmaK_congr (show zeta Q ^ (j + 1) = zeta Q * ξ by rw [pow_succ']) _ (mul_ne_zero hζ hξ),
        ← sigmaK_comp hζ hξ, hi]
      simp only [map_mul, map_inv₀, map_sum, sigmaK_aeval]
      have hZ0 : ∀ b, Polynomial.aeval (Trio.varT : Kf) (δ' b) ≠ 0 := fun b => aeval_varT_ne_zero (hδ0' b)
      have hX0 : Polynomial.aeval (Trio.varT : Kf) (cmp δ) ≠ 0 := aeval_varT_ne_zero (comp_CX_ne_zero hδ0 hξ)
      have hZ : ∀ b, (Polynomial.aeval (Trio.varT : Kf) (δ' b))⁻¹ =
          (∏ b', Polynomial.aeval (Trio.varT : Kf) (δ' b'))⁻¹ *
            ∏ b' ∈ Finset.univ.erase b, Polynomial.aeval (Trio.varT : Kf) (δ' b') := by
        intro b
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
        have : ∏ b' ∈ Finset.univ.erase b, Polynomial.aeval (Trio.varT : Kf) (δ' b') ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun b' _ => hZ0 b'
        field_simp
      have hsb : ∀ b, sigmaK ξ hξ (QM.T.pOfX Q (fun _ => true) b) =
          (Polynomial.aeval (Trio.varT : Kf) (δ' b))⁻¹ *
            ∑ c, Polynomial.aeval (Trio.varT : Kf) (A' b c) * QM.T.pOfX Q (fun _ => true) c :=
        fun b => hb b
      simp only [hsb, hZ, Polynomial.aeval_prod, map_prod, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [cmp]
      ring

end Circle.QD3
