import P.S3.Charts3Active
import P.S45.SepPolar
import P.LibBundle.PuiseuxOne
import P.QD.QGChartSpec
import P.QD.QGTangentE

/-!
# QD/QGAdapters — the main-case results that landed for the item-1 inputs and the value at one, at the quarter

* `QuarterActiveGraphInput` from `QuarterActiveGraphVanish` (the named input `S3.ActiveGraphVanish`,
, `P/S3/Charts3Active.lean` copied unchanged with `Charts3Van`, `Charts3Chart`; owner of the input:
  the spectral graph), the definition and proof of `S3.activeGraphInput_proof` with `MM.T ↦ QM.T` (script; the matched minimum
  entered only through `MM.T` and `nonempty3_of_MM`). Source: `w2-a7.tex` l.547–552, at the quarter by
  `w3-norm.tex` l.21–55.
* `QuarterPolarEInput` from `QuarterPolarII`: conclusion (ii) of section 3's polar pair at `𝒰 = quarterU ED Δ`
  (`Sep.PolarIIAt QM.T S3.Rsp (quarterU ED Δ)`), by the adapter `Sep.polarEBody_of_II` (`P/S45/SepPolar.lean` copied unchanged): `QPolarE ED Δ` is `PolarEBody (quarterU ED Δ)`. Source:
  `w3-orbit.tex` l.265–286 (`lem:w3-response`), l.120–123 (`lem:w3-polar` (a)).
* `PuiseuxAtOne` proved by the bundle (`LibBundle.puiseuxAtOne`,, files `HahnDer`, `PuiseuxField`,
  `PuiseuxOne` copied unchanged): `quarterOne_of_spec` gives `QuarterOneInput` from `QuarterChartSpecInput` and
  `ResidueBridge` only.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- **named input** (the source's `y ∈ H₀ = ker ℓ` at graph points; B3.16): see the module docstring -/
def QActiveGraphVanish (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
    v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
    ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ ∧
      ∀ s ∈ Δ, ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField QM.T Y ∧
        ∃ (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ), p none = Complex.exp t ∧
          (∀ a, eval p (Y a) = Complex.exp (t * (QM.T.startOf a : ℂ)) * S3.G.y t v a) ∧
          BranchValY ED Y p L ∧ L s = 0

/-- **`ActiveGraphInput` (graph step of B4.7 (b))**, `S45.ActiveGraphInput MM S3 ED Δ` at the quarter (
P/S45/TangentAssembly.lean:51) unfolded verbatim, from the named input `ActiveGraphVanish` -/
theorem q_activeGraphInput_proof (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (hV : QActiveGraphVanish QM S3 ED Δ) :
    ∀ (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : Fin ED.n → ℕ),
      (∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
        polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) →
      (∃ s ∈ Δ, n s ≠ 0) → ∀ pt ∈ S3.G.graphPoints QM.T, evalZX pt D = 0 := by
  intro D n hprod ⟨s, hsΔ, hns⟩
  have hn := Circle.QD.quarter_nonempty3 QM
  set G := S3.G
  obtain ⟨-, hε, hρ, hhol, -, -, -⟩ := S3.hG
  obtain ⟨t₀, v₀, r, hr, hv₀, hV⟩ := hV
  -- vanishing at the graph points near `(t₀, v₀)`
  have hloc : ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      evalZX (Complex.exp t, fun a => Complex.exp (t * (QM.T.startOf a : ℂ)) * G.y t v a) D = 0 := by
    intro t v ht hv hvr
    obtain ⟨-, -, -, hY⟩ := hV t v ht hv hvr
    obtain ⟨Y, hYk, p, L, hpz, hpY, hL, hLs⟩ := hY s hsΔ
    have h1 := hL _ (prodRel_zero ED D Y hYk n hprod)
    rw [prodRel, map_sub, map_mul, eval_rename, eval_rename, map_prod] at h1
    simp only [map_pow, eval_X, Sum.elim_inr] at h1
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hLs, zero_pow hns]), mul_zero, sub_zero] at h1
    rw [← h1, evalZX, eval_aeval_c3]
    refine congrArg (fun f => eval f D) ?_
    funext o; rcases o with _ | a
    · show Complex.exp t = eval (Sum.elim p L ∘ Sum.inl) (X none)
      rw [eval_X]; exact hpz.symm
    · show Complex.exp (t * (QM.T.startOf a : ℂ)) * G.y t v a = eval (Sum.elim p L ∘ Sum.inl) (Y a)
      rw [← hpY a]; rfl
  -- the identity theorem on the parameter domain
  set h : ℂ × (NRi hn → ℂ) → ℂ := fun q => eval (gMap QM.T hn G q) D with hh
  have hdiff : DifferentiableOn ℂ h (gU hn G) :=
    ((contDiff_eval 1 D).differentiable one_ne_zero).comp_differentiableOn
      (differentiableOn_gMap QM.T hn G hhol)
  set w₀ : NRi hn → ℂ := fun b => v₀ b.1
  have hw₀ : gE hn ℂ *ᵥ w₀ = v₀ := gE_mulVec_restrict hn hv₀
  obtain ⟨h0, h1, h2, -⟩ := hV t₀ v₀ (by simpa using hr) hv₀ (by simpa using hr)
  set q₀ : ℂ × (NRi hn → ℂ) := (t₀, w₀)
  have hq₀ : q₀ ∈ gU hn G := ⟨h0, h1, by show ‖gE hn ℂ *ᵥ w₀ - G.v₀‖ < G.ρ; rw [hw₀]; exact h2⟩
  have hL : Continuous fun q : ℂ × (NRi hn → ℂ) => gE hn ℂ *ᵥ q.2 :=
    continuous_const.matrix_mulVec continuous_snd
  have hO : IsOpen {q : ℂ × (NRi hn → ℂ) | ‖q.1 - t₀‖ < r ∧ ‖gE hn ℂ *ᵥ q.2 - v₀‖ < r} :=
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (hL.sub continuous_const).norm continuous_const)
  have hq₀O : q₀ ∈ {q : ℂ × (NRi hn → ℂ) | ‖q.1 - t₀‖ < r ∧ ‖gE hn ℂ *ᵥ q.2 - v₀‖ < r} :=
    ⟨by simpa [q₀] using hr, by show ‖gE hn ℂ *ᵥ w₀ - v₀‖ < r; rw [hw₀, sub_self, norm_zero]; exact hr⟩
  have hz : h =ᶠ[𝓝 q₀] 0 := by
    filter_upwards [hO.mem_nhds hq₀O] with q hq
    exact hloc q.1 (gE hn ℂ *ᵥ q.2) hq.1 (gE_mulVec_mem hn _) hq.2
  have hall := eqOn_zero' (isOpen_gU hn G) (isPreconnected_gU hn G) hdiff hq₀ hz
  rintro _ ⟨t, v, ht0, ht, hv, hvr, rfl⟩
  have hu : ((t, fun b => v b.1) : ℂ × (NRi hn → ℂ)) ∈ gU hn G := by
    refine ⟨ht0, ht, ?_⟩
    show ‖gE hn ℂ *ᵥ (fun b => v b.1) - G.v₀‖ < G.ρ
    rw [gE_mulVec_restrict hn hv]; exact hvr
  have h1 := hall _ hu
  have e : gMap QM.T hn G (t, fun b => v b.1) =
      fun o => Option.elim o (Complex.exp t)
        (fun a => Complex.exp (t * (QM.T.startOf a : ℂ)) * G.y t v a) := by
    funext o; rcases o with _ | a
    · rfl
    · show Complex.exp (t * (QM.T.startOf a : ℂ)) * G.y t (gE hn ℂ *ᵥ fun b => v b.1) a = _
      rw [gE_mulVec_restrict hn hv]; rfl
  rw [evalZX_eq]
  simp only [hh, e] at h1
  exact h1

end S3

namespace Circle.QD

variable {m₁ m₂ m₃ : ℕ}

/-- **named input (quarter)**: `QActiveGraphVanish` at every active quarter orbit -/
def QuarterActiveGraphVanish : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → _root_.S3.QActiveGraphVanish QM S3 ED Δ

/-- **`QuarterActiveGraphInput`** from `QuarterActiveGraphVanish` -/
theorem quarterActiveGraph_of (h : QuarterActiveGraphVanish) : QuarterActiveGraphInput :=
  fun QM S3 ED Δ hΔ => _root_.S3.q_activeGraphInput_proof QM S3 ED Δ (h QM S3 ED Δ hΔ)

/-- **named input (quarter)**: conclusion (ii) of the polar pair at `𝒰` (`lem:w3-response`) -/
def QuarterPolarII : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → S45.Sep.PolarIIAt QM.T S3.Rsp (quarterU ED Δ)

/-- **`QuarterPolarEInput`** from `QuarterPolarII` (the adapter) -/
theorem quarterPolarE_of (h : QuarterPolarII) : QuarterPolarEInput :=
  fun QM S3 ED Δ hΔ => S45.Sep.polarEBody_of_II QM.T S3.Rsp (quarterU ED Δ) (h QM S3 ED Δ hΔ)

/-- **`QuarterOneInput`** from the quarter specialization data and `ResidueBridge` (`PuiseuxAtOne` proved) -/
theorem quarterOne_of_spec (hC : QuarterChartSpecInput) (hR : ∀ m₁ m₂ m₃ : ℕ, S45.ResidueBridge m₁ m₂ m₃) :
    QuarterOneInput :=
  quarterOne_of_bridge (quarterChartAtOne_of_spec hC) LibBundle.puiseuxAtOne hR

end Circle.QD
