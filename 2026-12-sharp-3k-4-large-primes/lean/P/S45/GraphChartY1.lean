import P.S45.GraphChartPt
import P.S45.RootChartZero
import P.S45.RootChartZeroExp

/-!
# S45/GraphChartY1 — (Y1) for the graph point at the generic point (block A2b, assembly B5)

`GaussFibreAt T G F i t v` — **chart input (B4), not proved here**: the polynomial `F` vanishes on the linear Gauss
fibre through the graph point: `F(e^t, e^{tb}(y(t, v) + h)) = 0` for every `h ∈ K = ker L_t(y(t, v))` with
`ν_i(h) = 0`. Source: w2-a6.tex, proof of `lem:w2-tangency` (a) ("If `w ∈ K` and `ν_i w = 0` … `y_i + w_i ∈ X_i`"),
used in the proof of `prop:w2-planes` (b) l.1019–1022. For `h = 0` it is the vanishing of `F` on the graph.

`graphY1_of_gauss`: if `F` involves only `z` and list `i` and `GaussFibreAt` holds on generic sub-charts, then for
EVERY `g ∈ K_{s₀}` with `ν_i(g) ≠ 0` the vector `y = listPart i (x − (ν_i(x)/ν_i(g)) g)` satisfies `F(z, y) = 0`
in `𝕂`. (`ν = N.ν` for any `DistNormal`; the ratio `ν_i(x)/ν_i(g)` does not depend on the normalization of `ν_i`.)
(The coefficients of `g` in the spanning family of `exists_ptData` are put into the family `f`.)

Proof: zero test along the curves (`eq_zero_of_curveHom`, `chartCurves_of_branchG_phi`), `y1_point` at each
point of a curve.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **chart input (B4)**: `F` vanishes on the linear Gauss fibre `y_i + P_i(K ∩ ker ν_i)` at the chart point `(t, v)` -/
def GaussFibreAt (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (i : Fin 3)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ h ∈ G.Kker T t v, G.nu t v h i = 0 → evalZX (Complex.exp t, shiftV T t (G.y t v + h)) F = 0

/-- the candidate graph point of list `i`: `listPart i (x − (ν_i(x)/ν_i(g)) g)` -/
def graphVec (T : Trio m₁ m₂ m₃) (ν : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) :
    Idx m₁ m₂ m₃ → 𝕂 :=
  fun a => if listOf a = i then xF 𝕂 T a - nvec ν (xF 𝕂 T) i * (nvec ν g i)⁻¹ * g a else 0

/-- a polynomial in `z` and list `i` sees only those coordinates -/
theorem eval_congr_onlyList {i : Fin 3} {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : OnlyList i F)
    {p p' : ZX m₁ m₂ m₃ → ℂ} (h0 : p none = p' none) (h1 : ∀ a, listOf a = i → p (some a) = p' (some a)) :
    MvPolynomial.eval p F = MvPolynomial.eval p' F := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun o ho => ?_
  rcases o with _ | a
  · rw [h0]
  · rw [h1 a (hF d hd a (Finsupp.mem_support_iff.1 ho))]

theorem aeval_mem_subalg {σ A : Type*} [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A)
    (Y : σ → A) (hY : ∀ o, Y o ∈ S) (F : MvPolynomial σ ℂ) : MvPolynomial.aeval Y F ∈ S := by
  rw [show MvPolynomial.aeval Y F = ((MvPolynomial.aeval fun o => (⟨Y o, hY o⟩ : S)) F : A) from
    Subalgebra.mvPolynomial_aeval_coe S (fun o => (⟨Y o, hY o⟩ : S)) F]
  exact Subtype.property _

/-- values of polynomial expressions under a homomorphism of a subalgebra -/
theorem hom_aeval {σ A : Type*} [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) (φ : S →ₐ[ℂ] ℂ)
    (Y : σ → A) (hY : ∀ o, Y o ∈ S) (F : MvPolynomial σ ℂ) :
    ∃ h : MvPolynomial.aeval Y F ∈ S, φ ⟨_, h⟩ = MvPolynomial.eval (fun o => φ ⟨Y o, hY o⟩) F := by
  have e : MvPolynomial.aeval Y F = ((MvPolynomial.aeval fun o => (⟨Y o, hY o⟩ : S)) F : A) :=
    (Subalgebra.mvPolynomial_aeval_coe S (fun o => (⟨Y o, hY o⟩ : S)) F)
  refine ⟨e ▸ Subtype.property _, ?_⟩
  have e2 : (⟨MvPolynomial.aeval Y F, e ▸ Subtype.property _⟩ : S) =
      (MvPolynomial.aeval fun o => (⟨Y o, hY o⟩ : S)) F := Subtype.ext e
  rw [e2]
  have h := congrArg (fun ψ : MvPolynomial σ ℂ →ₐ[ℂ] ℂ => ψ F)
    (MvPolynomial.aeval_unique (φ.comp (MvPolynomial.aeval fun o => (⟨Y o, hY o⟩ : S))))
  simp only [AlgHom.comp_apply, Function.comp_def, MvPolynomial.aeval_X] at h
  rw [h]
  exact RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval _) F

/-- some member of a spanning family of `K_{s₀}` has `ν_i ≠ 0` -/
theorem exists_nvec_ne {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hbsp : jointSpace 𝕂 T (ED.lam s₀) ≤ Submodule.span 𝕂 (Set.range b)) (i : Fin 3) :
    ∃ j, nvec N.ν (b j) i ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨h, hh, hνh⟩ := N.onto i
  have key : ∀ h ∈ Submodule.span 𝕂 (Set.range b), nvec N.ν h i = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hne j
    | zero => simp [nvec]
    | add x y _ _ hx hy =>
      have : nvec N.ν (x + y) i = nvec N.ν x i + nvec N.ν y i := by
        simp [nvec, mul_add, Finset.sum_add_distrib]
      rw [this, hx, hy, add_zero]
    | smul c x _ hx =>
      have : nvec N.ν (c • x) i = c * nvec N.ν x i := by
        simp only [nvec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hx, mul_zero]
  have := key h (hbsp hh)
  rw [hνh] at this
  simp at this

set_option maxHeartbeats 4000000 in
/-- **(Y1) at the generic point, from the Gauss fibre input** -/
theorem graphY1_of_gauss (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hFl : OnlyList i F)
    (hGF : OnGenSub G (GaussFibreAt MM.T G F i)) :
    ∀ g ∈ jointSpace 𝕂 MM.T (ED.lam s₀), nvec N.ν g i ≠ 0 →
      MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (zF 𝕂 MM.T) (graphVec MM.T N.ν i g)) F = 0 := by
  classical
  intro g hgK hj
  have hHol := AlgBranch.holFDeriv
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1 (hbsp s₀ hgK)
  set γi := (nvec N.ν g i)⁻¹ with hγidef
  set Lf := famAll N (b s₀) ++ (γi :: (List.ofFn cf ++ L))
  set f := listFam Lf
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
  have hγf : γi ∈ specAlg f := mem_specAlg_listFam (List.mem_append_right _ List.mem_cons_self)
  have hmemC : ∀ x ∈ chartFam N (b s₀), x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlam : ∀ s a, lamC ED s a ∈ specAlg f := fun s a =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
  have hzi : (zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hρ : N.ρ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hν : ∀ i a, N.ν i a ∈ specAlg f := fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  have hcm : ∀ j, cf j ∈ specAlg f := fun j =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      ((List.mem_ofFn' cf (cf j)).2 ⟨j, rfl⟩))))
  have hga : ∀ a, g a = ∑ j, cf j * b s₀ j a := fun a => by
    rw [← hcf]; simp [Finset.sum_apply]
  have hgm : ∀ a, g a ∈ specAlg f := fun a => by
    rw [hga a]; exact Subalgebra.sum_mem _ fun j _ => mul_mem (hcm j) (hb s₀ j a)
  -- (B)
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (S45.jointDecomp_proof MM ED)
  -- (A)
  have hA := curveKerMax_of hHol MM S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v =>
    (PtFactsA MM.T G t v ∧ PtFactsB MM.T G t v) ∧ GaussFibreAt MM.T G F i t v
  have hΦG : OnGenSub G Φ :=
    onGenSub_and (onGenSub_and (onGenSub_ptFactsA hHol hU hstrip MM S3d.Rsp G hG hsep)
      (onGenSub_ptFactsB hHol hU hstrip MM S3d.Rsp G hG hsep)) hGF
  have hCB := chartCurveBranchG_of (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) MM S3d G hG hsep ED sℓ hGP
    s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.1.2)
  obtain ⟨hS, hcur⟩ := chartCurves_of_branchG_phi hHol hU hstrip MM S3d.Rsp G hG hsep N f
      hzi hρ hν (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (b s₀) (hb s₀) (fun j => hbK s₀ j) hΦG hCB
  -- the vector and its membership
  set Yv : ZX m₁ m₂ m₃ → 𝕂 := fun o => Option.elim o (zF 𝕂 MM.T) (graphVec MM.T N.ν i g) with hYv
  have hE : ∀ a, xF 𝕂 MM.T a - nvec N.ν (xF 𝕂 MM.T) i * (nvec N.ν g i)⁻¹ * g a ∈ specAlg f :=
    fun a => sub_mem (xF_mem (T := MM.T) a)
      (mul_mem (mul_mem (nvec_mem hν (fun a => xF_mem (T := MM.T) a) i) hγf) (hgm a))
  have hYm : ∀ o, Yv o ∈ specAlg f := by
    intro o
    rcases o with _ | a
    · exact gco_mem f none
    · show graphVec MM.T N.ν i g a ∈ specAlg f
      unfold graphVec
      split_ifs
      · exact hE a
      · exact zero_mem _
  have hr : MvPolynomial.aeval Yv F ∈ specAlg f := aeval_mem_subalg (specAlg f) Yv hYm F
  refine eq_zero_of_curveHom_exp f hr fun c hc => ?_
  obtain ⟨v, kc, ε, H, hε, h1, h2, hΦc, h3, h4, h5, h6⟩ := hcur c hc
  refine ⟨chartCurve MM.T G v kc, v + kc 0, ε, H, hε, fun s hs => rfl, h4, h3, fun s hs => ?_⟩
  obtain ⟨⟨-, ρc, hF⟩, hGs⟩ := hΦc s hs
  set φ := H.hom s
  have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ =
      Option.elim o (Complex.exp (s : ℂ)) (shiftV MM.T (s : ℂ) (G.y (s : ℂ) v + kc s)) := H.coord s hs
  obtain ⟨k'', hk'', hν'', hval⟩ := y1_point N φ hφ hρ hν hzi (b s₀) (hb s₀) (fun j => hbK s₀ j) hF (h2 s hs).2
    (h5 s hs) i hgm (by
      have e : pvV φ g hgm = ∑ j, pv φ (cf j) (hcm j) • pvV φ (b s₀ j) (hb s₀ j) := by
        funext a
        show pv φ (g a) (hgm a) = _
        rw [pv_congr φ (hga a) (hgm a) (Subalgebra.sum_mem _ fun j _ => mul_mem (hcm j) (hb s₀ j a)),
          pv_sum φ _ _ (fun j => mul_mem (hcm j) (hb s₀ j a)), Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => pv_mul φ _ _ (hcm j) (hb s₀ j a)
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hj hγf
  obtain ⟨hr', hev⟩ := hom_aeval (specAlg f) φ Yv hYm F
  show φ ⟨_, hr⟩ = 0
  rw [show (⟨_, hr⟩ : specAlg f) = ⟨_, hr'⟩ from rfl, hev]
  have := hGs k'' hk'' hν''
  rw [evalZX] at this
  rw [← this]
  refine eval_congr_onlyList hFl (hφ none) fun a ha => ?_
  show φ ⟨graphVec MM.T N.ν i g a, hYm (some a)⟩ = shiftV MM.T (s : ℂ) (G.y (s : ℂ) v + k'') a
  rw [← hval a]
  show pv φ _ _ = pv φ _ _
  refine pv_congr φ ?_ _ _
  unfold graphVec
  simp only [ha, if_true]

/-- existential form: some `g ∈ K_{s₀}` with `ν_i(g) ≠ 0` (it exists by `N.onto`) -/
theorem exists_graphY1 (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hFl : OnlyList i F)
    (hGF : OnGenSub G (GaussFibreAt MM.T G F i)) :
    ∃ g ∈ jointSpace 𝕂 MM.T (ED.lam s₀), nvec N.ν g i ≠ 0 ∧
      MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (zF 𝕂 MM.T) (graphVec MM.T N.ν i g)) F = 0 := by
  obtain ⟨h, hh, hνh⟩ := N.onto i
  have hne : nvec N.ν h i ≠ 0 := by rw [hνh]; simp
  exact ⟨h, hh, hne, graphY1_of_gauss hU hstrip MM S3d G hG hsep hR2 hGP hs₀ N i F hFl hGF h hh hne⟩

end S45

end Circle
