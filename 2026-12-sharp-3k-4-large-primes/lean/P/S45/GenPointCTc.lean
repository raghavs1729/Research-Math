import P.S45.GenPointCTa
import P.S45.GenPointCore

/-!
# S45/GenPointCTc — CORE over `ChartTrio`

Bridge to the quarter model: theorems of the graph-point (B6) and root-pin cone restated over a trio `T` with
`ChartTrio T` (`P/S45/ChartTrio.lean`) instead of a matched minimum: same proofs, `MM.T ↦ T`, `nonempty3_of_MM MM ↦
hT.ne3` (or a binder `hn3 : Nonempty3` where the original has no `UnitaryRankBound`), `jointDecomp_proof MM ↦
hT.joint`, `hU MM ↦ hT.rank`, section 3 sub-chart theorems by `_trio` versions (`P/QD/QGChart*.lean`,
`QGTangency.lean`), `GraphPt MM ↦ S3.M17.GraphPtT`; the pass-through `StripTheorem` binder is dropped. Names: `<original>_ct`.
The originals are untouched.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

section

open MvPolynomial Matrix Filter Topology
open S3

set_option maxHeartbeats 40000000 in
/-- `core_vanish` over a trio (bridge to the quarter model) -/
theorem core_vanish_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) :
    ∃ (r : ℕ) (u : Fin r → Idx m₁ m₂ m₃ → 𝕂), (∀ j, u j ∈ jointSpace 𝕂 T (ED.lam s₀)) ∧
      (∀ j, nvec N.ν (u j) i = 0) ∧
      ∀ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ, OnlyList i F →
        (∀ c : Fin r → ℂ, MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
          Option.elim o (zF 𝕂 T) (fun a => ∑ j, algebraMap ℂ 𝕂 (c j) * u j a)) F = 0) →
        ∀ t v, G.Pt t v → evalZX (Complex.exp t, shiftV T t (G.y t v)) F = 0 := by
  classical
  have hHol := AlgBranch.holFDeriv
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  obtain ⟨j₀, hj₀⟩ := exists_nvec_ne N (b s₀) (hbsp s₀) i
  set β := nvec N.ν (b s₀ j₀) i with hβdef
  set ξ := nvec N.ν (xF 𝕂 T) i with hξdef
  set u0 : Idx m₁ m₂ m₃ → 𝕂 := fun a => β * xF 𝕂 T a - ξ * b s₀ j₀ a with hu0
  set us : Fin _ → Idx m₁ m₂ m₃ → 𝕂 := fun j a => β * b s₀ j a - nvec N.ν (b s₀ j) i * b s₀ j₀ a with hus
  have hxK : xF 𝕂 T ∈ jointSpace 𝕂 T (ED.lam s₀) := x_mem_K s₀
  have hnsub : ∀ (c d : 𝕂) (p q : Idx m₁ m₂ m₃ → 𝕂),
      nvec N.ν (fun a => c * p a - d * q a) i = c * nvec N.ν p i - d * nvec N.ν q i := by
    intro c d p q
    simp only [nvec, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨_, Fin.cons u0 us, fun j => ?_, fun j => ?_, fun F hFl hyp => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ β hxK) (Submodule.smul_mem _ ξ (hbK s₀ j₀))
    · rw [Fin.cons_succ]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ β (hbK s₀ j))
        (Submodule.smul_mem _ (nvec N.ν (b s₀ j) i) (hbK s₀ j₀))
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero, hu0, hnsub]; ring
    · rw [Fin.cons_succ]; simp only [hus]; rw [hnsub]; ring
  -- the family
  set γi := β⁻¹ with hγidef
  set Lf := famAll N (b s₀) ++ (γi :: L)
  set f := listFam Lf
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hγf : γi ∈ specAlg f := mem_specAlg_listFam (List.mem_append_right _ List.mem_cons_self)
  have hmemC : ∀ x ∈ chartFam N (b s₀), x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlam : ∀ s a, lamC ED s a ∈ specAlg f := fun s a =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
  have hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hρ : N.ρ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hν : ∀ i a, N.ν i a ∈ specAlg f := fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  have hxm : ∀ a, xF 𝕂 T a ∈ specAlg f := fun a => xF_mem (T := T) a
  have hβm : β ∈ specAlg f := nvec_mem hν (hb s₀ j₀) i
  have hξm : ξ ∈ specAlg f := nvec_mem hν hxm i
  have hnm : ∀ j, nvec N.ν (b s₀ j) i ∈ specAlg f := fun j => nvec_mem hν (hb s₀ j) i
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (hT.joint ED)
  have hA := curveKerMax_of_ct hHol hT.ne3 S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v => PtFactsA T G t v ∧ PtFactsB T G t v
  have hΦG : OnGenSub G Φ := onGenSub_and (onGenSub_ptFactsA_ct hHol hT S3d.Rsp G hG hsep)
    (onGenSub_ptFactsB_ct hHol hT S3d.Rsp G hG hsep)
  have hCB := chartCurveBranchG_of_ct (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) hT.ne3 S3d G hG hsep
    ED sℓ hGP s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.2)
  obtain ⟨c₀, hc₀, hcur⟩ := chartCurves_dense_ct hHol hT S3d.Rsp G hG hsep f (b s₀) (hb s₀) hΦG hCB
  set Ψ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun t w => evalZX (Complex.exp t, shiftV T t (G.y t w)) F with hΨ
  -- Step S: at the points of the chart curves
  have hS : ∀ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
      (H : CurveHom f (chartCurve T G v kc) ε),
      (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) →
      (∀ s ∈ Set.Ioo (0 : ℝ) ε, Φ (s : ℂ) v) →
      (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b s₀ j a, hb s₀ j a⟩)) →
      ∀ s ∈ Set.Ioo (0 : ℝ) ε, Ψ (s : ℂ) v = 0 := by
    intro v kc ε H h2 hΦc h5 s hs
    obtain ⟨-, ρc, hF⟩ := hΦc s hs
    set φ := H.hom s
    have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ =
        Option.elim o (Complex.exp (s : ℂ)) (shiftV T (s : ℂ) (G.y (s : ℂ) v + kc s)) := H.coord s hs
    have hμy := core_point N φ hφ hρ hν hzi (b s₀) (hb s₀) (fun j => hbK s₀ j) hF (h5 s hs) i
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h5 s hs (kc s) (h2 s hs).2)
    set νh := nuV N φ hν
    set Bh : Fin _ → Idx m₁ m₂ m₃ → ℂ := fun j => pvV φ (b s₀ j) (hb s₀ j)
    have hxh : pvV φ (xF 𝕂 T) hxm = shiftV T (s : ℂ) (G.y (s : ℂ) v + kc s) := by
      funext a; exact hφ (some a)
    have hβh : φ ⟨β, hβm⟩ = nvecC νh (Bh j₀) i := pv_nvec φ hν (hb s₀ j₀) i
    have hξh : φ ⟨ξ, hξm⟩ = nvecC νh (pvV φ (xF 𝕂 T) hxm) i := pv_nvec φ hν hxm i
    have hnh : ∀ j, φ ⟨nvec N.ν (b s₀ j) i, hnm j⟩ = nvecC νh (Bh j) i := fun j => pv_nvec φ hν (hb s₀ j) i
    have hβ0 : φ ⟨β, hβm⟩ ≠ 0 := pv_ne_zero_of_inv φ β hβm hj₀ hγf
    have hadd : shiftV T (s : ℂ) (G.y (s : ℂ) v + kc s) =
        shiftV T (s : ℂ) (G.y (s : ℂ) v) + shiftV T (s : ℂ) (kc s) := by
      funext a; simp [shiftV, mul_add]
    have hkcs : shiftV T (s : ℂ) (kc s) = ∑ j, cc j • Bh j := hcc.symm
    -- (F2)
    have hF2 : φ ⟨ξ, hξm⟩ = ∑ j, cc j * nvecC νh (Bh j) i := by
      rw [hξh, hxh, hadd, hkcs]
      have e1 : nvecC νh (shiftV T (s : ℂ) (G.y (s : ℂ) v) + ∑ j, cc j • Bh j) i =
          nvecCL νh (shiftL T (s : ℂ) (G.y (s : ℂ) v)) i + ∑ j, cc j * nvecCL νh (Bh j) i := by
        show nvecCL νh (shiftV T (s : ℂ) (G.y (s : ℂ) v) + ∑ j, cc j • Bh j) i = _
        rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [e1, hμy, zero_add]
      rfl
    -- the constant coefficients
    set c : Fin _ → ℂ := Fin.cons (φ ⟨β, hβm⟩)⁻¹ (fun j => -cc j * (φ ⟨β, hβm⟩)⁻¹) with hcdef
    set Yv : ZX m₁ m₂ m₃ → 𝕂 := fun o =>
      Option.elim o (zF 𝕂 T) (fun a => ∑ j, algebraMap ℂ 𝕂 (c j) * (Fin.cons u0 us : Fin _ → _) j a) with hYv
    have hu0m : ∀ a, u0 a ∈ specAlg f := fun a =>
      sub_mem (mul_mem hβm (hxm a)) (mul_mem hξm (hb s₀ j₀ a))
    have husm : ∀ j a, us j a ∈ specAlg f := fun j a =>
      sub_mem (mul_mem hβm (hb s₀ j a)) (mul_mem (hnm j) (hb s₀ j₀ a))
    have hYe : ∀ a, Yv (some a) = algebraMap ℂ 𝕂 (c 0) * u0 a + ∑ j, algebraMap ℂ 𝕂 (c j.succ) * us j a := by
      intro a
      show ∑ j, algebraMap ℂ 𝕂 (c j) * (Fin.cons u0 us : Fin _ → _) j a = _
      rw [Fin.sum_univ_succ]; rfl
    have hYsm : ∀ a, algebraMap ℂ 𝕂 (c 0) * u0 a + ∑ j, algebraMap ℂ 𝕂 (c j.succ) * us j a ∈ specAlg f :=
      fun a => add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (hu0m a))
        (Subalgebra.sum_mem _ fun j _ => mul_mem (Subalgebra.algebraMap_mem _ _) (husm j a))
    have hYm : ∀ o, Yv o ∈ specAlg f := by
      intro o
      rcases o with _ | a
      · exact gco_mem f none
      · rw [hYe]; exact hYsm a
    obtain ⟨hr', hev⟩ := hom_aeval (specAlg f) φ Yv hYm F
    have hzero : φ ⟨_, hr'⟩ = 0 := by
      have : (⟨_, hr'⟩ : specAlg f) = 0 := Subtype.ext (hyp c)
      rw [this, map_zero]
    rw [hev] at hzero
    show evalZX (Complex.exp (s : ℂ), shiftV T (s : ℂ) (G.y (s : ℂ) v)) F = 0
    rw [evalZX, ← hzero]
    refine (eval_congr_onlyList hFl (hφ none) fun a ha => ?_).symm
    -- the value of the combination
    have e0 : (⟨Yv (some a), hYm (some a)⟩ : specAlg f) =
        algebraMap ℂ (specAlg f) (c 0) * (⟨β, hβm⟩ * ⟨xF 𝕂 T a, hxm a⟩ - ⟨ξ, hξm⟩ * ⟨b s₀ j₀ a, hb s₀ j₀ a⟩)
          + ∑ j, algebraMap ℂ (specAlg f) (c j.succ) *
            (⟨β, hβm⟩ * ⟨b s₀ j a, hb s₀ j a⟩ - ⟨nvec N.ν (b s₀ j) i, hnm j⟩ * ⟨b s₀ j₀ a, hb s₀ j₀ a⟩) := by
      refine Subtype.ext ?_
      show Yv (some a) = ((_ : specAlg f) : 𝕂)
      rw [hYe a]
      simp [hu0, hus]
    rw [e0]
    simp only [map_add, map_mul, map_sub, map_sum, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have hxa : φ ⟨xF 𝕂 T a, hxm a⟩ =
        shiftV T (s : ℂ) (G.y (s : ℂ) v) a + ∑ j, cc j * Bh j a := by
      have := congrFun hxh a
      rw [hadd, hkcs] at this
      rw [show φ ⟨xF 𝕂 T a, hxm a⟩ = pvV φ (xF 𝕂 T) hxm a from rfl, this]
      simp [Finset.sum_apply]
    have hBa : ∀ j, φ ⟨b s₀ j a, hb s₀ j a⟩ = Bh j a := fun j => rfl
    rw [hxa, hF2]
    simp only [hBa, hnh, hβh]
    rw [← hβh]
    set βh := φ ⟨β, hβm⟩
    have e1 : ∑ j, c j.succ * (βh * Bh j a - nvecC νh (Bh j) i * Bh j₀ a) =
        -(βh⁻¹ * βh) * ∑ j, cc j * Bh j a + βh⁻¹ * Bh j₀ a * ∑ j, cc j * nvecC νh (Bh j) i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hcdef, Fin.cons_succ]
      ring
    rw [e1]
    simp only [hcdef, Fin.cons_zero]
    have hfin := core_arith βh (shiftV T (s : ℂ) (G.y (s : ℂ) v) a) (∑ j, cc j * Bh j a)
      (∑ j, cc j * nvecC νh (Bh j) i) (Bh j₀ a) hβ0
    show _ = shiftV T (s : ℂ) (G.y (s : ℂ) v) a
    linear_combination hfin
  refine graph_vanish_of_dense hG F hc₀ fun x hx1 hx3 η hη => ?_
  obtain ⟨v, kc, ε, H, hε, hvE, hvη, h2, hΦc, h5⟩ := hcur x hx1 hx3 η hη
  exact ⟨v, ε, hε, hvη, (h2 (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1.2.2.2, fun s hs => (h2 s hs).1.2.1,
    hS v kc ε H h2 hΦc h5⟩

end

end S45

end Circle
