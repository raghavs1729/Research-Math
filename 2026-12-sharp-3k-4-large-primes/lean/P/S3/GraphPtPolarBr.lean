import P.S3.GraphPtSeedSel
import P.S3.Graph16Lift

/-!
# S3/GraphPtPolarBr — from `RegRed` to analytic bounds on the polar chart

* `eval_polarSubE`: `eval q (polarSubE P) = eval (polarPt q) P`;
* `eval_baseQ`: `eval (baseQ vt) P = eval vt (red0 P)`;
* `regRed_cross`: a `RegRed` witness `(N, Dn)` of `polarSubE A / polarSubE B` gives the polynomial identity
  `polarSubE A * Dn = N * polarSubE B`;
* `regRed_bounded`: such a quotient is locally bounded near generic base points `baseQ vt` (where it is defined);
* `regRed_tendsto`: and it tends there to the value `N₀(vt) / D₀(vt)` of the reduction `g = N₀ / D₀`.
-/

open MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.GPt

open S3.G16

variable {m₁ m₂ m₃ : ℕ}

theorem aeval_eq_eval' {σ : Type*} (f : σ → ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval f P = MvPolynomial.eval f P := rfl

theorem eval_polarSubE (q : SV m₁ m₂ m₃ → ℂ) (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval q (polarSubE P) = MvPolynomial.eval (polarPt q) P := by
  have : ((MvPolynomial.aeval q : MvPolynomial (SV m₁ m₂ m₃) ℂ →ₐ[ℂ] ℂ).comp polarSubE) =
      (MvPolynomial.aeval (polarPt q) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] ℂ) := by
    apply MvPolynomial.algHom_ext
    intro o
    rw [AlgHom.comp_apply, aeval_X, aeval_eq_eval']
    rfl
  have h := congrArg (fun F => F P) this
  exact h

theorem eval_baseQ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (P : MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval (baseQ vt) P = MvPolynomial.eval vt (red0 P) := by
  have : (MvPolynomial.aeval (baseQ vt) : MvPolynomial (SV m₁ m₂ m₃) ℂ →ₐ[ℂ] ℂ) =
      (MvPolynomial.aeval vt : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ →ₐ[ℂ] ℂ).comp red0 := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · rw [AlgHom.comp_apply, aeval_X, red0, aeval_X]
      simp only [baseQ, Option.elim, map_zero]
    · rw [AlgHom.comp_apply, aeval_X, red0, aeval_X]
      simp only [baseQ, Option.elim, aeval_X]
  have h := congrArg (fun F => F P) this
  exact h

theorem continuous_evalSV (P : MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    Continuous fun q : SV m₁ m₂ m₃ → ℂ => MvPolynomial.eval q P :=
  MvPolynomial.continuous_eval P

/-- the polynomial identity behind a `RegRed` witness of a quotient of substituted polynomials -/
theorem regRed_cross (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hB : B ≠ 0)
    (N Dn : MvPolynomial (SV m₁ m₂ m₃) ℂ)
    (h : algebraMap _ (Kst m₁ m₂ m₃) (polarSubE A) / algebraMap _ (Kst m₁ m₂ m₃) (polarSubE B) *
      algebraMap _ _ Dn = algebraMap _ _ N) :
    polarSubE A * Dn = N * polarSubE B := by
  have hpB : polarSubE B ≠ 0 := fun h0 => hB (S3.PV.polarSubE_injective (by rw [h0, map_zero]))
  have hAB : algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) (polarSubE B) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hpB
  apply IsFractionRing.injective (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)
  rw [map_mul, map_mul, ← h]
  field_simp

/-- evaluated form: `A(p) Dn(q) = N(q) B(p)` at `p = polarPt q` -/
theorem regRed_cross_eval (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hB : B ≠ 0)
    (N Dn : MvPolynomial (SV m₁ m₂ m₃) ℂ)
    (h : algebraMap _ (Kst m₁ m₂ m₃) (polarSubE A) / algebraMap _ (Kst m₁ m₂ m₃) (polarSubE B) *
      algebraMap _ _ Dn = algebraMap _ _ N) (q : SV m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval (polarPt q) A * MvPolynomial.eval q Dn =
      MvPolynomial.eval q N * MvPolynomial.eval (polarPt q) B := by
  have := congrArg (MvPolynomial.eval q) (regRed_cross A B hB N Dn h)
  simpa [eval_polarSubE] using this

/-- **limit at a base point**, for explicit witnesses `(N, Dn)` -/
theorem regRed_tendsto_wit (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hB : B ≠ 0)
    (N Dn : MvPolynomial (SV m₁ m₂ m₃) ℂ)
    (h : algebraMap _ (Kst m₁ m₂ m₃) (polarSubE A) / algebraMap _ (Kst m₁ m₂ m₃) (polarSubE B) *
      algebraMap _ _ Dn = algebraMap _ _ N)
    (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (hvt : MvPolynomial.eval vt (red0 Dn) ≠ 0) :
    Tendsto (fun q => MvPolynomial.eval (polarPt q) A / MvPolynomial.eval (polarPt q) B)
      (𝓝[{q | MvPolynomial.eval (polarPt q) B ≠ 0}] (baseQ vt))
      (𝓝 (MvPolynomial.eval vt (red0 N) / MvPolynomial.eval vt (red0 Dn))) := by
  have hD0 : MvPolynomial.eval (baseQ vt) Dn ≠ 0 := by rw [eval_baseQ]; exact hvt
  have hcont : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => MvPolynomial.eval q N / MvPolynomial.eval q Dn)
      (baseQ vt) :=
    (continuous_evalSV N).continuousAt.div (continuous_evalSV Dn).continuousAt hD0
  have hlim : Tendsto (fun q : SV m₁ m₂ m₃ → ℂ => MvPolynomial.eval q N / MvPolynomial.eval q Dn)
      (𝓝[{q | MvPolynomial.eval (polarPt q) B ≠ 0}] (baseQ vt))
      (𝓝 (MvPolynomial.eval vt (red0 N) / MvPolynomial.eval vt (red0 Dn))) := by
    have := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {q | MvPolynomial.eval (polarPt q) B ≠ 0}))
    rwa [eval_baseQ, eval_baseQ] at this
  refine hlim.congr' ?_
  have hDn : ∀ᶠ q in 𝓝[{q | MvPolynomial.eval (polarPt q) B ≠ 0}] (baseQ vt),
      MvPolynomial.eval q Dn ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_evalSV Dn).continuousAt.eventually_ne hD0)
  filter_upwards [hDn, self_mem_nhdsWithin] with q hq hqB
  have := regRed_cross_eval A B hB N Dn h q
  field_simp
  linear_combination -this

/-- **Lemma 1**: a quotient `A / B` whose polar substitution is regular at `s = 0` is locally bounded near the
generic base points `baseQ vt`, on the set where `B ≠ 0`. -/
theorem regRed_bounded (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hB : B ≠ 0) (g : Kvt m₁ m₂ m₃)
    (h : RegRed (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE A) / algebraMap _ (Kst m₁ m₂ m₃) (polarSubE B)) g) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧ ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ,
      MvPolynomial.eval vt c ≠ 0 → ∃ U ∈ nhds (G16.baseQ vt), ∃ M : ℝ, ∀ q ∈ U,
        MvPolynomial.eval (G16.polarPt q) B ≠ 0 →
          ‖MvPolynomial.eval (G16.polarPt q) A / MvPolynomial.eval (G16.polarPt q) B‖ ≤ M := by
  obtain ⟨N, Dn, hDn, hf, -⟩ := h
  refine ⟨red0 Dn, hDn, fun vt hvt => ?_⟩
  have hD0 : MvPolynomial.eval (baseQ vt) Dn ≠ 0 := by rw [eval_baseQ]; exact hvt
  have hcont : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => MvPolynomial.eval q N / MvPolynomial.eval q Dn)
      (baseQ vt) :=
    (continuous_evalSV N).continuousAt.div (continuous_evalSV Dn).continuousAt hD0
  set L := MvPolynomial.eval (baseQ vt) N / MvPolynomial.eval (baseQ vt) Dn
  have h1 : ∀ᶠ q in 𝓝 (baseQ vt), ‖MvPolynomial.eval q N / MvPolynomial.eval q Dn‖ < ‖L‖ + 1 :=
    hcont.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ q in 𝓝 (baseQ vt), MvPolynomial.eval q Dn ≠ 0 :=
    (continuous_evalSV Dn).continuousAt.eventually_ne hD0
  refine ⟨_, h1.and h2, ‖L‖ + 1, fun q hq hqB => ?_⟩
  obtain ⟨hq1, hq2⟩ := hq
  have hx := regRed_cross_eval A B hB N Dn hf q
  have : MvPolynomial.eval (polarPt q) A / MvPolynomial.eval (polarPt q) B =
      MvPolynomial.eval q N / MvPolynomial.eval q Dn := by
    field_simp
    linear_combination hx
  rw [this]; exact hq1.le

/-- **companion of Lemma 1 (limit)**: with the same hypotheses, `g = N₀ / D₀` for polynomials `N₀`, `D₀ ≠ 0` in
`(v, t)`, and `A / B` tends to `N₀(vt) / D₀(vt)` at every base point with `D₀(vt) ≠ 0`, along `B ≠ 0`. -/
theorem regRed_tendsto (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hB : B ≠ 0) (g : Kvt m₁ m₂ m₃)
    (h : RegRed (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE A) / algebraMap _ (Kst m₁ m₂ m₃) (polarSubE B)) g) :
    ∃ N₀ D₀ : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, D₀ ≠ 0 ∧
      g = algebraMap _ (Kvt m₁ m₂ m₃) N₀ / algebraMap _ (Kvt m₁ m₂ m₃) D₀ ∧
      ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt D₀ ≠ 0 →
        Tendsto (fun q => MvPolynomial.eval (polarPt q) A / MvPolynomial.eval (polarPt q) B)
          (𝓝[{q | MvPolynomial.eval (polarPt q) B ≠ 0}] (baseQ vt))
          (𝓝 (MvPolynomial.eval vt N₀ / MvPolynomial.eval vt D₀)) := by
  obtain ⟨N, Dn, hDn, hf, hg⟩ := h
  have hD : algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃) (red0 Dn) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hDn
  exact ⟨red0 N, red0 Dn, hDn, by rw [← hg, mul_div_cancel_right₀ _ hD],
    fun vt hvt => regRed_tendsto_wit A B hB N Dn hf vt hvt⟩

end S3.GPt

#print axioms S3.GPt.regRed_bounded
#print axioms S3.GPt.regRed_tendsto
