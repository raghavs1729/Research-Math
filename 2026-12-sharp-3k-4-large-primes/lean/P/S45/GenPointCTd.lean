import P.S45.GenPointCTb
import P.S45.GenPointCTc
import P.S45.GenPointFinal
import P.S45.RootChartExists

/-!
# S45/GenPointCTd — the B6 frame and the root pin over `ChartTrio`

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

open MvPolynomial
open S3 GenPoint

set_option maxHeartbeats 2000000 in
/-- `exists_generic_u` over a trio (bridge to the quarter model) -/
theorem exists_generic_u_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (S3d : S3Data T) (hsep : S3.G16.ChartSep S3d.G)
    (hR2 : twoR T = twoK T + 2) {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx) :
    ∃ u ∈ jointSpace 𝕂 T (ED.lam s₀), nvec N.ν u i = 0 ∧ ∃ a₀ : Idx m₁ m₂ m₃, listOf a₀ = i ∧
      ∃ vv : Kap i a₀ → Idx m₁ m₂ m₃ → 𝕂, ∀ l l' : Kap i a₀,
        ∑ b, vv l b * Dx b (u l'.1) = if l = l' then 1 else 0 := by
  classical
  obtain ⟨r, uu, huK, huν, hcore⟩ := core_vanish_ct hT S3d S3d.G S3d.hG hsep hR2 hGP hs₀ N i
  have hG := S3d.hG
  obtain ⟨hproj, hirr, -⟩ := S3d.hf i
  have hf0 : S3d.f i ≠ 0 := hirr.ne_zero
  -- a variable of list `i` occurring in `f_i`
  obtain ⟨a₀, ha₀, hdeg⟩ := exists_var_of_vanish i hf0 hproj.1
    (Z := (fun s : ℝ => Complex.exp (s : ℂ)) '' Set.Ioo 0 S3d.G.ε)
    ((Set.Ioo_infinite hG.2.1).image fun s _ s' _ h => by
      have h2 : ((Real.exp s : ℝ) : ℂ) = ((Real.exp s' : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp]; exact h
      exact Real.exp_injective (Complex.ofReal_injective h2))
    (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨fun a => Complex.exp ((s : ℂ) * (T.startOf a : ℂ)) * S3d.G.y (s : ℂ) S3d.G.v₀ a, ?_⟩
      refine (hproj.2 _ hproj.1).2 dvd_rfl _ ⟨(s : ℂ), S3d.G.v₀, ?_, ?_, hG.1, ?_, rfl⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      · rw [sub_self, norm_zero]; exact hG.2.2.1)
  -- the hypothesis of `exists_generic_point`
  have H : ∀ P : MvPolynomial (Kap i a₀) (Nz m₁ m₂ m₃), P ≠ 0 →
      ∃ c : Fin r → ℂ, aeval (fun l : Kap i a₀ => ∑ j, algebraMap ℂ 𝕂 (c j) * uu j l.1) P ≠ 0 := by
    intro P hP
    by_contra hcon
    have hcon' : ∀ c : Fin r → ℂ,
        aeval (fun l : Kap i a₀ => ∑ j, algebraMap ℂ 𝕂 (c j) * uu j l.1) P = 0 := fun c => by
      by_contra h; exact hcon ⟨c, h⟩
    obtain ⟨F, hF0, hFl, hFdeg, d, hFev⟩ := clear_denominators hDx i a₀ P hP
    have hv := hcore F hFl (fun c => by
      have := hFev (fun a => ∑ j, algebraMap ℂ 𝕂 (c j) * uu j a)
      rw [hcon' c, mul_zero] at this
      exact this)
    have hdvd : S3d.f i ∣ F := (hproj.2 F hFl).1 (fun pt hpt => by
      obtain ⟨t, v, h1, h2, h3, h4, rfl⟩ := hpt
      exact hv t v ⟨h1, h2, h3, h4⟩)
    obtain ⟨g, rfl⟩ := hdvd
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hF0
    rw [degreeOf_mul_eq hf0 hg0] at hFdeg
    omega
  obtain ⟨θ, v, hθ⟩ := GenPoint.exists_generic_point (Nz m₁ m₂ m₃) Dx (fun b c hc => Dx_Nz hDx b c hc)
    (fun a => xBar a) (fun b c => by rw [pd_x hDx]; exact if_congr eq_comm rfl rfl)
    (Sep.isAlgebraic_adjoin_xBar (Nz m₁ m₂ m₃) (fun c => algebraMap_mem_Nz c) zBar_mem_Nz)
    (Fintype.card_subtype_le _) (fun j l => uu j l.1) H
  refine ⟨fun a => ∑ j, θ j * uu j a, ?_, ?_, a₀, ha₀, v, hθ⟩
  · have e : (fun a => ∑ j, θ j * uu j a) = ∑ j, θ j • uu j := by
      funext a; simp [Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (huK j)
  · simp only [nvec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := huν j
    simp only [nvec] at h
    calc ∑ a, N.ν i a * (θ j * uu j a) = θ j * ∑ a, N.ν i a * uu j a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [h, mul_zero]

end

namespace Sep

section

open MvPolynomial



/-! ### over a trio (bridge to the quarter model): the same statements and proofs with `MM.T ↦ T` -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

theorem potKer_le_gaussSpace_ct {AF : ActiveForm ED Δ Dx s₀} {i : Fin 3} {p : Idx m₁ m₂ m₃ → 𝕂}
    (hp : p ∈ potKer AF i) (hnp : ∑ a, AF.nv i a * p a = 0) : p ∈ gaussSpace Dx i (AF.nv i) := by
  obtain ⟨hpl, hq⟩ := hp
  have hα : ∑ a, alphaLog 𝕂 T AF.nv i a * p a = 0 := by
    simp only [alphaLog, div_mul_eq_mul_div, ← Finset.sum_div, hnp, zero_div]
  refine ⟨eq_listPart_iff.1 hpl, hnp, fun b => ?_⟩
  have h := hq b
  simp only [hα, zero_smul, sub_zero] at h
  exact h




/-! ### over a trio (bridge to the quarter model): the same statements and proofs with `MM.T ↦ T` -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

theorem graphPt_mem_potKer_ct (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ)
    (hγ : ∑ a, alphaLog 𝕂 T AF.nv i a * g a ≠ 0) :
    graphPt i g (∑ a, alphaLog 𝕂 T AF.nv i a * g a) ∈ potKer AF i ∧
      ∑ a, AF.nv i a * graphPt i g (∑ a, alphaLog 𝕂 T AF.nv i a * g a) a = 0 := by
  classical
  obtain ⟨hG, -, hL⟩ := dualPotential_of hDx AF hS hlog hsub
  obtain ⟨L, hLc, -⟩ := hL i
  set γ := ∑ a, alphaLog 𝕂 T AF.nv i a * g a
  set N := ∑ a, AF.nv i a * xBar a
  have hN : N ≠ 0 := by
    intro h0
    apply hS
    simp only [Sval]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [sum_filter_nv]; exact h0
  have hal : ∀ p : Idx m₁ m₂ m₃ → 𝕂,
      ∑ a, alphaLog 𝕂 T AF.nv i a * p a = (∑ a, AF.nv i a * p a) / N := by
    intro p
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [alphaLog, sum_filter_nv, div_mul_eq_mul_div]
  have hnvp : ∀ p : Idx m₁ m₂ m₃ → 𝕂, ∑ a, AF.nv i a * listPart i p a = ∑ a, AF.nv i a * p a := by
    intro p
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : listOf a = i
    · simp [listPart, h]
    · simp [listPart, h, nv_off AF i a h]
  set xi : Idx m₁ m₂ m₃ → 𝕂 := listPart i (fun a => xBar a)
  have h1 : ∑ a, alphaLog 𝕂 T AF.nv i a * xi a = 1 := by
    rw [hal, hnvp, div_self hN]
  have hx : xi ∈ potKer AF i := by
    show xi = listPart i xi ∧ ∀ b, ∑ a, Dx b (AF.nv i a) *
      (xi - (∑ a, alphaLog 𝕂 T AF.nv i a * xi a) • xi) a = 0
    refine ⟨?_, fun b => ?_⟩
    · funext a; simp only [xi, listPart]; split_ifs <;> rfl
    · rw [h1, one_smul, sub_self]; simp
  have hgL : listPart i g ∈ L := by rw [← SetLike.mem_coe, hLc]; exact hG g hg i
  have hxL : xi ∈ L := by rw [← SetLike.mem_coe, hLc]; exact hx
  have hy_eq : graphPt i g γ = xi - γ⁻¹ • listPart i g := by
    funext a
    simp only [graphPt, xi, listPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hy_eq]
  set y : Idx m₁ m₂ m₃ → 𝕂 := xi - γ⁻¹ • listPart i g
  have hyL : y ∈ potKer AF i := by rw [← hLc]; exact L.sub_mem hxL (L.smul_mem _ hgL)
  have hng : ∑ a, AF.nv i a * g a ≠ 0 := fun h => hγ (by rw [show γ = _ from hal g, h, zero_div])
  refine ⟨hyL, ?_⟩
  have e : ∑ a, AF.nv i a * y a = ∑ a, AF.nv i a * xi a - γ⁻¹ * ∑ a, AF.nv i a * listPart i g a := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  rw [e, hnvp, hnvp, show γ = (∑ a, AF.nv i a * g a) / N from hal g]
  field_simp
  ring

theorem graphPoint_alg_ct (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ)
    (hγ : ∑ a, alphaLog 𝕂 T AF.nv i a * g a ≠ 0) :
    let y := graphPt i g (∑ a, alphaLog 𝕂 T AF.nv i a * g a)
    y = listPart i y ∧ ∑ a, AF.nv i a * y a = 0 ∧ ∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0 := by
  intro y
  obtain ⟨hk, hn⟩ := graphPt_mem_potKer_ct hDx AF hS hlog hsub i hg hγ
  refine ⟨graphPt_listPart _ _ _, hn, fun b => ?_⟩
  have hW := potKer_le_gaussSpace_ct hk hn
  have h := congrArg (Dx b) hn
  rw [map_sum, map_zero] at h
  simp only [Derivation.leibniz, smul_eq_mul] at h
  rw [Finset.sum_add_distrib] at h
  have h3 : ∑ a, y a * Dx b (AF.nv i a) = 0 :=
    (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans (hW.2.2 b)
  rw [h3, add_zero] at h
  exact h

end

end Sep

section

open MvPolynomial
open S3 GenPoint

/-- `nv_AF_smul` over a trio (bridge to the quarter model) -/
theorem nv_AF_smul_ct {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {T : Trio m₁ m₂ m₃} (hn3 : S3.Nonempty3 m₁ m₂ m₃) (ED : EigenData T) {Δ : Finset (Fin ED.n)}
    (horb : ED.IsOrbit ↑Δ) (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) :
    ∃ c : 𝕂, c ≠ 0 ∧ AF.nv i = c • N.ν i := by
  have hJ := jointDecomp_of ED hn3.h₁ hn3.h₂ hn3.h₃
  have hU : ConormalUnique' ED s₀ := N.conormalUnique hJ
  have hnd : ∃ h ∈ jointSpace 𝕂 T (ED.lam s₀), ∃ l ∈ jointSpace 𝕂 T (ED.lam s₀), ∃ p,
      tauF 𝕂 T h l p ≠ 0 := by
    obtain ⟨h0, -, hν0⟩ := N.onto 0
    obtain ⟨h1, hh1, hν1⟩ := N.onto 1
    obtain ⟨h2, hh2, hν2⟩ := N.onto 2
    refine ⟨h1, hh1, h2, hh2, h0, ?_⟩
    rw [← T3_eq_tauF, N.sf hh1 hh2, hν0, hν1, hν2, (single_cross_dot _).2.1]
    simpa using N.ρ_ne
  let AF₀ : ActiveForm ED Δ Dx s₀ := N.toAF hDx hJ horb hs₀ hC
  obtain ⟨c, hc, -⟩ := forms_relate hU hnd AF₀ AF
  refine ⟨c i, ?_, hc i⟩
  intro h0
  have := AF.normed i
  rw [hc i, h0, zero_smul] at this
  simp at this

set_option maxHeartbeats 2000000 in
/-- `exists_graphPoint_frame` over a trio (bridge to the quarter model) -/
theorem exists_graphPoint_frame_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (hb4 : bDs T = bEs T) (S3d : S3Data T)
    (hsep : S3.G16.ChartSep S3d.G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hsΔ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) :
    ∃ y : Idx m₁ m₂ m₃ → 𝕂, y = listPart i y ∧ (∑ a, AF.nv i a * y a = 0) ∧
      (∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0) ∧
      (∀ u : Idx m₁ m₂ m₃ → 𝕂, u = listPart i u → ∑ a, AF.nv i a * u a = 0 →
        ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a) ∧
      ∀ (w : 𝕂) (d : ℕ), w ^ d = polyBar (X none) →
        MvPolynomial.aeval (Circle.S45.Sep.ptY w i y) (Circle.coverSubst d (S3d.f i)) = 0 := by
  classical
  obtain ⟨u, huK, huν, a₀, ha₀, vv, hvv⟩ := exists_generic_u_ct hT S3d hsep hR2 hGP hs₀ N i hDx
  obtain ⟨c, hc0, hc⟩ := nv_AF_smul_ct hT.ne3 ED horb hDx hsΔ N hC AF i
  set g : Idx m₁ m₂ m₃ → 𝕂 := fun a => xBar a - u a with hg
  have hgK : g ∈ jointSpace 𝕂 T (ED.lam s₀) := Submodule.sub_mem _ (x_mem_K s₀) huK
  have hξ : nvec N.ν (xF 𝕂 T) i ≠ 0 := N.at_x i
  have hνg : nvec N.ν g i = nvec N.ν (xF 𝕂 T) i := by
    have h := huν
    simp only [nvec] at h ⊢
    simp only [hg, mul_sub, Finset.sum_sub_distrib, h, sub_zero]
    rfl
  -- `γ_i = 1`
  set Nn := ∑ a, AF.nv i a * xBar a with hNn
  have hsm : ∀ p : Idx m₁ m₂ m₃ → 𝕂, ∑ a, AF.nv i a * p a = c * nvec N.ν p i := by
    intro p
    simp only [hc, Pi.smul_apply, smul_eq_mul, nvec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hNn0 : Nn ≠ 0 := by
    rw [hNn, hsm]; exact mul_ne_zero hc0 hξ
  have hng : ∑ a, AF.nv i a * g a = Nn := by
    rw [hsm, hνg, hNn, hsm]; rfl
  have hγ1 : ∑ a, alphaLog 𝕂 T AF.nv i a * g a = 1 := by
    have hal : ∀ a, alphaLog 𝕂 T AF.nv i a = AF.nv i a / Nn := fun a => by
      rw [alphaLog, sum_filter_nv]
    simp only [hal, div_mul_eq_mul_div]
    rw [← Finset.sum_div, hng, div_self hNn0]
  obtain ⟨h1, h2, h3⟩ := Circle.S45.Sep.graphPoint_alg_ct hDx AF hS hlog hsub i (jointSpace_le_Gsp ED hsΔ hgK)
    (by rw [hγ1]; exact one_ne_zero)
  set y := Circle.S45.Sep.graphPt i g (∑ a, alphaLog 𝕂 T AF.nv i a * g a) with hy
  have hyu : ∀ a, listOf a = i → y a = u a := by
    intro a ha
    have e : y a = xBar a - (∑ a, alphaLog 𝕂 T AF.nv i a * g a)⁻¹ * g a := by
      simp only [hy, Circle.S45.Sep.graphPt, listPart, ha, if_true]
    rw [e, hγ1, inv_one, one_mul]
    simp only [hg]
    ring
  refine ⟨y, h1, h2, h3, ?_, fun w d hw => ?_⟩
  · exact submersion_of_leftInverse i (AF.nv i) y (AF.e i) (AF.e_list i) (AF.normed i) h1 h3 a₀ ha₀ vv
      (fun l l' => by rw [hyu l'.1 l'.2.1]; exact hvv l l')
  · have hY1 := graphY1_cover_S3_ct hT hb4 S3d hsep hR2 hGP hs₀ N i hgK (by rw [hνg]; exact hξ) hw
    have hpt : Circle.S45.Sep.ptY w i y = Circle.S45.Sep.ptY w i (graphVec T N.ν i g) := by
      funext o
      rcases o with _ | a
      · rfl
      · simp only [Circle.S45.Sep.ptY, Option.elim]
        split_ifs with h
        · rw [hyu a h]
          have e : graphVec T N.ν i g a =
              xF 𝕂 T a - nvec N.ν (xF 𝕂 T) i * (nvec N.ν g i)⁻¹ * g a := by
            simp only [graphVec, h, if_true]
          rw [e, hνg, mul_inv_cancel₀ hξ, one_mul]
          show u a = xBar a - (xBar a - u a)
          ring
        · rfl
    rw [hpt]
    exact hY1

end

namespace Sep

section

open MvPolynomial Filter Topology

set_option maxHeartbeats 4000000 in
/-- `exists_rootAtChart` over a trio (bridge to the quarter model) -/
theorem exists_rootAtChart_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hs₀Δ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) {w₀ : 𝕂} (hw₀ : w₀ ^ Δ.card = polyBar (X none)) :
    ∃ j, RootAtChart G AF (algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w₀) := by
  classical
  have hd : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀Δ⟩
  set d := Δ.card with hddef
  have hSeq : Sval 𝕂 T AF.ρ AF.nv = Sval 𝕂 T N.ρ N.ν := sval_chart_ct hT.ne3 ED horb hDx hs₀Δ N hC AF
  have hHol := AlgBranch.holFDeriv
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  set Lf := famAll N (b s₀) ++ (w₀ :: L)
  set f := listFam Lf
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hw₀f : w₀ ∈ specAlg f := mem_specAlg_listFam (List.mem_append_right _ List.mem_cons_self)
  have hmemC : ∀ x ∈ chartFam N (b s₀), x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlam : ∀ s a, lamC ED s a ∈ specAlg f := fun s a =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
  have hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  -- (B)
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (hT.joint ED)
  -- (A)
  have hA := curveKerMax_of_ct hHol hT.ne3 S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v => PtFactsA T G t v ∧ PtFactsB T G t v
  have hΦG : OnGenSub G Φ :=
    onGenSub_and (onGenSub_ptFactsA_ct hHol hT S3d.Rsp G hG hsep)
      (onGenSub_ptFactsB_ct hHol hT S3d.Rsp G hG hsep)
  have hCB := chartCurveBranchG_of_ct (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) hT.ne3 S3d G hG hsep ED sℓ hGP
    s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.2)
  obtain ⟨hS, hcur⟩ := chartCurves_of_branchG_ct hHol hT S3d.Rsp G hG hsep N f
      hzi (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)) (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (b s₀) (hb s₀) (fun j => hbK s₀ j) hΦG hCB
  -- the curves ending at `x`, with the limit `ζ^j` of the branch of `w₀`
  set Q : ℕ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun j x =>
    ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ) (H : CurveHom f (chartCurve T G v kc) ε),
      v + kc 0 = x ∧ 0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
      (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) ∧
      Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
      (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker T s v, shiftV T s h ∈
        Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b s₀ j a, hb s₀ j a⟩)) ∧
      Tendsto (fun s => H.hom s ⟨_, hS⟩) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun s => H.hom s ⟨w₀, hw₀f⟩) (𝓝[>] 0) (𝓝 (zetaPow d j)) with hQ
  have hz : (⟨w₀, hw₀f⟩ : specAlg f) ^ d = ⟨gco none, gco_mem f none⟩ := Subtype.ext hw₀
  have key : ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 → ∃ j < d, ∃ x, MvPolynomial.eval x c ≠ 0 ∧ Q j x := by
    intro c hc
    obtain ⟨v, kc, ε, H, hε, h1, h2, h3, h4, h5, h6⟩ := hcur c hc
    have hpow : ∀ s ∈ Set.Ioo 0 ε, (H.hom s ⟨w₀, hw₀f⟩) ^ d = Complex.exp s := by
      intro s hs
      rw [← map_pow, hz, H.coord s hs none]
      rfl
    have hexp : Tendsto (fun s : ℝ => Complex.exp s) (𝓝[>] 0) (𝓝 1) := by
      have h : Tendsto (fun s : ℝ => Complex.exp s) (𝓝 0) (𝓝 (Complex.exp ((0 : ℝ) : ℂ))) :=
        (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, Complex.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hlimd : Tendsto (fun s => (H.hom s ⟨w₀, hw₀f⟩) ^ d) (𝓝[>] 0) (𝓝 1) := by
      refine hexp.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with s hs
      exact (hpow s hs).symm
    obtain ⟨ζ, hζ, hlim⟩ := tendsto_root_of_pow hd hε (H.cont ⟨w₀, hw₀f⟩) hlimd
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨j, hj, hjζ⟩ := (zetaPow_primitive hd).eq_pow_of_pow_eq_one hζ
    refine ⟨j, hj, v + kc 0, h3, v, kc, ε, H, rfl, hε, h1, h2, h4, h5, h6, ?_⟩
    rw [zetaPow_eq, hjζ]
    exact hlim
  obtain ⟨j, hj, hall⟩ := pigeon_poly d Q key
  refine ⟨d - j, ?_⟩
  set ζ' : ℂ := zetaPow d (d - j) with hζ'
  have hw : algebraMap ℂ 𝕂 ζ' * w₀ ∈ specAlg f := mul_mem (Subalgebra.algebraMap_mem _ _) hw₀f
  have hS' : Sval 𝕂 T AF.ρ AF.nv / uProd m₁ m₂ m₃ ∈ specAlg f := by rw [hSeq]; exact hS
  have hSS : (⟨_, hS'⟩ : specAlg f) = ⟨_, hS⟩ := Subtype.ext (congrArg (· / uProd m₁ m₂ m₃) hSeq)
  have hww : (⟨algebraMap ℂ 𝕂 ζ' * w₀, hw⟩ : specAlg f) = algebraMap ℂ (specAlg f) ζ' * ⟨w₀, hw₀f⟩ :=
    Subtype.ext rfl
  have hone : ζ' * zetaPow d j = 1 := by
    rw [hζ', zetaPow_eq d (d - j), zetaPow_eq d j, ← pow_add, Nat.sub_add_cancel hj.le]
    exact (zetaPow_primitive hd).pow_eq_one
  refine ⟨_, f, _, b s₀, hb s₀, hS', hw, fun j => hbK s₀ j, fun c hc => ?_⟩
  obtain ⟨x, hx, v, kc, ε, H, rfl, hε, h1, h2, h4, h5, h6, h7⟩ := hall c hc
  refine ⟨v, kc, ε, H, hε, h1, h2, hx, h4, h5, ?_, ?_⟩
  · rw [hSS]; exact h6
  · rw [hww]
    simp only [map_mul, AlgHom.commutes]
    have := (tendsto_const_nhds (x := ζ')).mul h7
    rw [hone] at this
    exact this

end

end Sep

end S45

end Circle
