import P.S3.ProjEqProof
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# B3.18, first half: `u_l ∣ f_l(1, ·)` (w2-a6.tex Proposition `w2-planes`(c), first line of the proof)

"`j ≥ 1` because `f_i(1, ·)` vanishes on the limit `{u_i = 0}` of the graph."

Steps:
* `f_l(1, v) = 0` for `v ∈ E` near `v₀`: limit `t → 0⁺` along real graph points
  `(e^t, e^{t b} y(t, v)) → (1, v)`.
* The identity theorem on `E = zeroSum` gives it on all of `E`.
* `f_l` only involves `z` and list `l`, so it vanishes on `{u_l = 0}`.
* `u_l` is irreducible (total degree 1), hence prime, and the Nullstellensatz gives `u_l ∣ f_l(1, ·)`.

The second half (`u_l ∤ B_l`) needs Lemma `w2-mstar` and the polar field (Proposition `w2-planes`(b)).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- the list sum `u_l` as a polynomial -/
def uPol (l : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), X a

theorem eval_uL (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) :
    eval x (uPol l) = ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), x a := by
  simp [uPol]

theorem prime_uL {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) : Prime (uPol (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := by
  classical
  have hc : ∀ a, listOf a = l → (uPol (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).coeff (Finsupp.single a 1) = 1 := by
    intro a ha
    rw [uPol, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
    · rw [coeff_X, if_pos rfl]
    · intro b _ hb; rw [coeff_X, if_neg]; intro h; exact hb (Finsupp.single_left_injective one_ne_zero h.symm)
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) h
  have hdeg : (uPol (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).totalDegree = 1 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
      rw [totalDegree_X]
    · have h1 := le_totalDegree (s := Finsupp.single a₀ 1) (p := uPol l) (by
        rw [MvPolynomial.mem_support_iff, hc a₀ ha₀]; exact one_ne_zero)
      simpa using h1
  exact (irreducible_of_totalDegree_eq_one hdeg fun x hx => by
    have := hx (Finsupp.single a₀ 1); rw [hc a₀ ha₀] at this; exact isUnit_of_dvd_one this).prime

/-- **`u_l ∣ f_l(1, ·)`** (`u_l` = `uPol l`, `u` in `specialization_five`) -/
theorem uPol_dvd_spec (T : Trio m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : IsProjEq (G.graphPoints T) l f) {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    uPol l ∣ aeval (fun o => Option.elim o 1 X) f := by
  classical
  obtain ⟨hv₀, hε, hρ, hhol, -, -, -⟩ := hG
  set F : (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun x => eval (fun o => Option.elim o 1 x) f with hF
  have hFc : Continuous fun p : ℂ × (Idx m₁ m₂ m₃ → ℂ) => evalZX p f := by
    have : (fun p : ℂ × (Idx m₁ m₂ m₃ → ℂ) => evalZX p f) =
        (fun q => eval q f) ∘ fun p => (fun o => Option.elim o p.1 p.2) := rfl
    rw [this]
    refine (MvPolynomial.continuous_eval f).comp (continuous_pi fun o => ?_)
    rcases o with _ | a
    · exact continuous_fst
    · exact (continuous_apply a).comp continuous_snd
  -- step 1: near `v₀` on `E`
  have h1 : ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ → F v = 0 := by
    intro v hv hvr
    set γ : ℝ → ℂ × (Idx m₁ m₂ m₃ → ℂ) := fun t =>
      (Complex.exp t, fun a => Complex.exp ((t : ℂ) * (T.startOf a : ℂ)) * G.y t v a)
    have hpc : ContinuousAt (fun t : ℂ => G.p t v) 0 := by
      have hd : DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) (0, v) :=
        hhol.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self hε, by rw [Metric.mem_ball, dist_eq_norm]; exact hvr⟩)
      exact hd.continuousAt.comp (f := fun t : ℂ => (t, v)) (by fun_prop)
    have hγ : ContinuousAt γ 0 := by
      have hy : ContinuousAt (fun t : ℝ => G.y t v) 0 := by
        have : (fun t : ℝ => G.y t v) = fun t : ℝ => v + (t : ℂ) • ∑ l, G.p t v l • eVec l := rfl
        rw [this]
        have hp' : ContinuousAt (fun t : ℝ => G.p t v) 0 :=
          (show ContinuousAt (fun t : ℂ => G.p t v) ((0 : ℝ) : ℂ) by simpa using hpc).comp
            Complex.continuous_ofReal.continuousAt
        refine continuousAt_const.add (Complex.continuous_ofReal.continuousAt.smul ?_)
        exact tendsto_finsetSum _ fun l _ => ((continuous_apply l).continuousAt.comp hp').smul continuousAt_const
      refine (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.prodMk ?_
      exact continuousAt_pi.2 fun a => ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).continuousAt).mul ((continuous_apply a).continuousAt.comp hy)
    have hγ0 : γ 0 = (1, v) := by
      simp only [γ, Complex.ofReal_zero, Complex.exp_zero, zero_mul, one_mul, Prod.mk.injEq, true_and]
      funext a
      simp [FocalChart.y]
    have hlim : Tendsto (fun t => evalZX (γ t) f) (𝓝[>] 0) (𝓝 (evalZX (1, v) f)) := by
      rw [← hγ0]
      exact ((hFc.continuousAt).comp hγ).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), evalZX (γ t) f = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      refine ((hf.2 f hf.1).2 dvd_rfl) _ ⟨t, v, ?_, ?_, hv, hvr, rfl⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.1
      · rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))
    exact this
  -- step 2: on all of `E`
  set E := (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
  have h2 : ∀ v ∈ E, F v = 0 := by
    have hd : DifferentiableOn ℂ (fun w : E => F w) Set.univ := by
      have : (fun w : E => F w) = (fun q => eval q f) ∘ fun w : E => (fun o => Option.elim o 1 (w : Idx m₁ m₂ m₃ → ℂ)) :=
        rfl
      rw [this]
      refine ((contDiff_eval 1 f).differentiable one_ne_zero).comp_differentiableOn ?_
      refine (differentiable_pi.2 fun o => ?_).differentiableOn
      rcases o with _ | a
      · exact differentiable_const _
      · exact (differentiable_apply a).comp E.subtypeL.differentiable
    have hnear : (fun w : E => F w) =ᶠ[𝓝 (⟨G.v₀, hv₀⟩ : E)] 0 := by
      have ho : IsOpen {w : E | ‖(w : Idx m₁ m₂ m₃ → ℂ) - G.v₀‖ < G.ρ} :=
        isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const
      filter_upwards [ho.mem_nhds (by simp [hρ])] with w hw
      exact h1 w w.2 hw
    intro v hv
    exact eqOn_zero' isOpen_univ isPreconnected_univ hd (Set.mem_univ _) hnear ⟨v, hv⟩ (Set.mem_univ _)
  -- step 3: on `{u_l = 0}`
  obtain ⟨f', rfl⟩ := exists_rename_of_onlyList l hf.1
  have h3 : ∀ x : Idx m₁ m₂ m₃ → ℂ, eval x (uPol l) = 0 → F x = 0 := by
    intro x hx
    set x' : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = l then x a else 0
    have hx' : x' ∈ E := by
      simp only [E, zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
      intro l'
      show ∑ a ∈ Finset.univ.filter (fun a => listOf a = l'), x' a = 0
      by_cases hl : l' = l
      · subst hl; rw [eval_uL] at hx; rw [← hx]
        exact Finset.sum_congr rfl fun a ha => if_pos (Finset.mem_filter.1 ha).2
      · exact Finset.sum_eq_zero fun a ha => if_neg (by rw [(Finset.mem_filter.1 ha).2]; exact hl)
    have := h2 x' hx'
    simp only [hF, eval_rename] at this ⊢
    rw [← this]
    congr 2
    refine _root_.funext fun p => ?_
    obtain ⟨o, ho⟩ := p
    rcases o with _ | a
    · rfl
    · exact (if_pos ho).symm
  -- step 4: the Nullstellensatz
  have hmem : aeval (fun o => Option.elim o 1 X) (rename Subtype.val f') ∈
      vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {uPol (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hux : eval x (uPol l) = 0 := (mem_zeroLocus_iff.1 hx) _ (Ideal.mem_span_singleton_self _)
    show eval x _ = 0
    rw [eval_aeval']
    have := h3 x hux
    simp only [hF] at this
    rw [← this]
    congr 2
    refine _root_.funext fun o => ?_
    rcases o with _ | a <;> simp
  rw [vanishingIdeal_zeroLocus_eq_radical,
    ((Ideal.span_singleton_prime (prime_uL ha₀).ne_zero).2 (prime_uL ha₀)).radical,
    Ideal.mem_span_singleton] at hmem
  exact hmem

end S3
