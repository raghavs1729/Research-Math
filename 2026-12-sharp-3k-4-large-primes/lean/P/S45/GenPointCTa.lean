import P.S45.ChartOneAll
import P.S45.ChartOne
import P.S45.GenPointCurves
import P.S45.DistOne
import P.S45.ChartTrio
import P.QD.QGChart
import P.QD.QGChartOne
import P.S3.Mult17GActive

/-!
# S45/GenPointCTa — chart theorems over `ChartTrio`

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


/-- the three lists are nonempty (replaces `S3.nonempty3_of_MM`) -/
theorem ChartTrio.ne3 {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) : S3.Nonempty3 m₁ m₂ m₃ :=
  ⟨hT.pos.1, hT.pos.2.1, hT.pos.2.2⟩

/-- the joint decomposition (replaces `S45.jointDecomp_proof`) -/
theorem ChartTrio.joint {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (ED : EigenData T) :
    ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤ :=
  jointDecomp_of ED hT.pos.1 hT.pos.2.1 hT.pos.2.2

end

section

open MvPolynomial Matrix Filter Topology

/-- `onGenSub_ptFactsA` over a trio with `ChartTrio` -/
theorem onGenSub_ptFactsA_ct (hHol : S3.HolFDeriv) {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    OnGenSub G (PtFactsA T G) := by
  obtain ⟨c₁, hc₁, H1⟩ := S3.normalMaps_generic_trio hHol T hT.rank hT.ne3 Rsp G hG hsep
  obtain ⟨c₂, hc₂, H2⟩ := S3.kernelStructure_generic_trio T hT.rank hT.ne3 Rsp G hG
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x hx hxρ => ?_⟩
  rw [map_mul] at hx
  obtain ⟨δ₁, hδ₁, -, ρ, -, -, H1'⟩ := H1 x (left_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₂, hδ₂, H2'⟩ := H2 x (right_ne_zero_of_mul hx) hxρ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v hpt => ?_⟩
  have p1 := sub_pt_mono (min_le_left δ₁ δ₂) hpt
  have p2 := sub_pt_mono (min_le_right δ₁ δ₂) hpt
  obtain ⟨-, hsurj, hii, -⟩ := H1' t v p1
  exact ⟨⟨ρ t v, fun p h hh l hl => hii p h hh l hl⟩, fun c => hsurj c, (H2' t v p2).2.1⟩

/-- `curveKerMax_of` over a trio with nonempty lists -/
theorem curveKerMax_of_ct (hHol : S3.HolFDeriv) {T : Trio m₁ m₂ m₃} (hn3 : S3.Nonempty3 m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hR2 : twoR T = twoK T + 2) :
    CurveKerMaxG (PtFactsA T G) T G := by
  obtain ⟨P, hP, hPr⟩ := exists_rank_minor T
  obtain ⟨c', hc', hz1⟩ := eventually_ne_of_z1 P hP
  have hn := hn3
  refine ⟨c' * uPoly m₁ m₂ m₃, mul_ne_zero hc' (uPoly_ne hn), ?_⟩
  intro v kc ε₀ hε₀ hkc hcurve hΦ hcA
  rw [map_mul] at hcA
  have hc'0 := left_ne_zero_of_mul hcA
  have hu0 := right_ne_zero_of_mul hcA
  have hpt₀ := (hcurve (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩).1
  have hv0 : ((0 : ℂ), v) ∈ S3.box G := (S3.mem_box_iff G _).2
    ⟨by simpa using lt_trans hpt₀.1 hpt₀.2.1, hpt₀.2.2.2⟩
  have hbox : ∀ s ∈ Set.Ico (0 : ℝ) ε₀, ((s : ℂ), v) ∈ S3.box G := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; simpa using hv0
    · exact S3.pt_mem_box G (hcurve s ⟨h, hs.2⟩).1
  have hcont := chartCurve_continuousOn hG hbox hkc
  have hIco : Set.Ico (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio ε₀, isOpen_Iio, hε₀, fun x hx => ⟨le_of_lt hx.2, hx.1⟩⟩
  have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio ε₀, isOpen_Iio, hε₀, fun x hx => ⟨hx.2, hx.1⟩⟩
  have hγ0 : chartCurve T G v kc 0 = fun o => Option.elim o 1 (v + kc 0) := by
    funext o; cases o <;> simp [chartCurve, shiftV, FocalChart.y]
  have htend : Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) := by
    rw [← hγ0]; exact ((hcont 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco).tendsto
  have hzne : ∀ᶠ s in 𝓝[>] (0 : ℝ), chartCurve T G v kc s none ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    show Complex.exp (s : ℂ) ≠ 1
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, Ne, Complex.ofReal_inj, Real.exp_eq_one_iff]
    exact ne_of_gt hs
  have hmin := hz1 _ _ htend hzne hc'0
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 := (hkc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco
  have hvz : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hpt₀.2.2.1
  have hl0 : listSum 0 (kc 0) ≠ 0 := by
    rw [eval_uPoly] at hu0
    have := Finset.prod_ne_zero_iff.1 hu0 0 (Finset.mem_univ _)
    have hv0' : listSum 0 v = 0 := (Submodule.mem_iInf _).1 hvz 0
    rwa [map_add, hv0', zero_add] at this
  have hl0' : G.nu ((0 : ℝ) : ℂ) v (kc 0) 0 ≠ 0 := by simpa [FocalChart.nu] using hl0
  have hnu := (cwa_nu hHol hG hv0 hkcw 0).tendsto.eventually_ne hl0'
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ h, T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 T s v, ∃ c : ℂ, h = h₀ + c • kc s := by
    filter_upwards [hIoo, hmin, hnu] with s hs hm hnn
    refine ker_eq_of_pt (hΦ s hs) (hcurve s hs).2 (fun h => hnn (congrFun h 0)) ?_
    rw [← hR2, rank_Lt_eq]
    exact hPr (Complex.exp s) (Complex.exp_ne_zero _) (shiftV T s (G.y s v + kc s)) hm
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  exact ⟨u, hu, fun s hs => hsub hs⟩

end

section

open MvPolynomial Matrix Filter Topology
open S3

set_option maxHeartbeats 8000000 in
/-- `chartCurveBranchG_of` over a trio (bridge to the quarter model) -/
theorem chartCurveBranchG_of_ct {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv) (hHom : HomExists m₁ m₂ m₃) (hPath : PathBranch m₁ m₂ m₃)
    {T : Trio m₁ m₂ m₃} (hn3 : S3.Nonempty3 m₁ m₂ m₃) (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (ED : EigenData T) (sℓ : Fin ED.n)
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (s₀ : Fin ED.n) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (hA : CurveKerMaxG Φ T G) {k : ℕ} (f : Fin k → 𝕂) (hzi : (zF 𝕂 T)⁻¹ ∈ specAlg f)
    (hlam : ∀ s a, lamC ED s a ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hB : PtJointSpanG Φ T G ED s₀ f hlam b hb) :
    ChartCurveBranchG Φ T G f b hb := by
  classical
  have hn := hn3
  -- distinguishing fields and the enlarged family
  set Yd : Fin ED.n → Fin ED.n → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun u u' =>
    if h : u ≠ u' then Classical.choose (exists_field_ne ED h) else 0 with hYd
  have hYdK : ∀ u u', u ≠ u' → PolyKernelField T (Yd u u') := fun u u' h => by
    simp only [hYd, dif_pos h]; exact (Classical.choose_spec (exists_field_ne ED h)).1
  have hYdne : ∀ u u', u ≠ u' →
      ED.lam u (fieldBar (Yd u u')) - ED.lam u' (fieldBar (Yd u u')) ≠ 0 := fun u u' h => by
    simp only [hYd, dif_pos h]; exact sub_ne_zero.2 (Classical.choose_spec (exists_field_ne ED h)).2
  set rr : Fin ED.n → Fin ED.n → 𝕂 := fun u u' =>
    ED.lam u (fieldBar (Yd u u')) - ED.lam u' (fieldBar (Yd u u'))
  set L₁ : List 𝕂 := List.ofFn f ++ (List.ofFn fun u => List.ofFn fun u' => (rr u u')⁻¹).flatten
  set F := listFam (galClos (listFam L₁))
  have hL₁F : ∀ x ∈ L₁, x ∈ specAlg F := fun x hx => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hx
    exact mem_specAlg_listFam (mem_galClos (listFam L₁) j)
  have hfF : ∀ i, f i ∈ specAlg F := fun i =>
    hL₁F _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hle : specAlg f ≤ specAlg F := specAlg_le hfF
  have hziF : (zF 𝕂 T)⁻¹ ∈ specAlg F := hle hzi
  have hlamF : ∀ s a, lamC ED s a ∈ specAlg F := fun s a => hle (hlam s a)
  have hrinv : ∀ u u', (rr u u')⁻¹ ∈ specAlg F := fun u u' =>
    hL₁F _ (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨u, rfl⟩,
      List.mem_ofFn.2 ⟨u', rfl⟩⟩))
  have hrr : ∀ u u', rr u u' ∈ specAlg F := fun u u' =>
    sub_mem (lam_field_mem ED hlamF u _) (lam_field_mem ED hlamF u' _)
  -- the polynomials
  obtain ⟨cP, hcP, HP⟩ := curveHom_of_path hPath F
  obtain ⟨cH, hcH, HH⟩ := hHom F
  obtain ⟨cZ, hcZ, HZ⟩ := hGP G hG hsep
  obtain ⟨cA, hcA, HA⟩ := hA
  obtain ⟨cB, hcB, HBt⟩ := hB
  obtain ⟨dP, hdP, DP⟩ := eventually_ne_of_z1 cP hcP
  obtain ⟨dH, hdH, DH⟩ := eventually_ne_of_z1 cH hcH
  obtain ⟨dZ, hdZ, DZ⟩ := eventually_ne_of_z1 cZ hcZ
  obtain ⟨dB, hdB, DB⟩ := eventually_ne_of_z1 cB hcB
  refine ⟨cA * dP * dH * dZ * dB * uPoly m₁ m₂ m₃,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcA hdP) hdH) hdZ) hdB) (uPoly_ne hn), ?_⟩
  intro v kc ε₀ hε₀ hkc hcurve hΦc hx₀
  simp only [map_mul] at hx₀
  obtain ⟨⟨⟨⟨⟨hxA, hxP⟩, hxH⟩, hxZ⟩, hxB⟩, hxU⟩ :=
    (⟨⟨⟨⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hx₀)))),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hx₀))))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀)))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀))⟩,
      right_ne_zero_of_mul (left_ne_zero_of_mul hx₀)⟩, right_ne_zero_of_mul hx₀⟩ :
      ((((MvPolynomial.eval (v + kc 0) cA ≠ 0 ∧ MvPolynomial.eval (v + kc 0) dP ≠ 0) ∧
        MvPolynomial.eval (v + kc 0) dH ≠ 0) ∧ MvPolynomial.eval (v + kc 0) dZ ≠ 0) ∧
        MvPolynomial.eval (v + kc 0) dB ≠ 0) ∧ MvPolynomial.eval (v + kc 0) (uPoly m₁ m₂ m₃) ≠ 0)
  set γ := chartCurve T G v kc
  set x₀ := v + kc 0
  -- the chart box along the curve
  have hmid : G.Pt ((ε₀ / 2 : ℝ) : ℂ) v := (hcurve _ ⟨half_pos hε₀, half_lt_self hε₀⟩).1
  have hvE : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hmid.2.2.1
  have hbox : ∀ s ∈ Set.Ico (0 : ℝ) ε₀, ((s : ℂ), v) ∈ box G := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0; exact (mem_box_iff G _).2 ⟨by simpa using hG.2.1, hmid.2.2.2⟩
    · exact pt_mem_box G (hcurve s ⟨hpos, hs.2⟩).1
  have hv0box : ((0 : ℂ), v) ∈ box G := by simpa using hbox 0 ⟨le_rfl, hε₀⟩
  have hγc : ContinuousOn γ (Set.Ico 0 ε₀) := chartCurve_continuousOn hG hbox hkc
  have hγ0 : γ 0 = fun o => Option.elim o 1 x₀ := by
    funext o; rcases o with _ | a
    · simp [γ, chartCurve]
    · simp [γ, chartCurve, shiftV, FocalChart.y, x₀]
  have hIco : Set.Ico (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) Set.Ioo_subset_Ico_self
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    have := ((hγc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco).tendsto
    rwa [hγ0] at this
  have hz1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s none ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    show Complex.exp (s : ℂ) ≠ 1
    rw [← Complex.ofReal_exp]
    have hs' : (0 : ℝ) < s := hs
    have h1 : 1 < Real.exp s := by have := Real.add_one_lt_exp (ne_of_gt hs'); linarith
    exact fun h => h1.ne' (Complex.ofReal_injective (by simpa using h))
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 :=
    (hkc 0 ⟨le_rfl, hε₀⟩).mono_of_mem_nhdsWithin hIco
  -- good points near `0`
  obtain ⟨εA, hεA, hAker⟩ := HA v kc ε₀ hε₀ hkc hcurve hΦc hxA
  have hnu0 : ∀ i, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), G.nu (s : ℂ) v (kc s) i ≠ 0 := by
    intro i
    have h := (cwa_nu hHol hG hv0box hkcw i).tendsto
    refine h.eventually_ne ?_
    have e : G.nu ((0 : ℝ) : ℂ) v (kc 0) i = listSum i x₀ := by
      have : listSum i v = 0 := (Submodule.mem_iInf _).mp hvE i
      simp [FocalChart.nu, x₀, map_add, this]
    rw [e]
    intro h0
    rw [eval_uPoly] at hxU
    exact hxU (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hgood : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 ε₀ ∧ s < εA ∧
      MvPolynomial.eval (γ s) cP ≠ 0 ∧ MvPolynomial.eval (γ s) cH ≠ 0 ∧
      MvPolynomial.eval (γ s) cZ ≠ 0 ∧ MvPolynomial.eval (γ s) cB ≠ 0 ∧ ∀ i, G.nu (s : ℂ) v (kc s) i ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hεA, DP γ x₀ hlim hz1 hxP, DH γ x₀ hlim hz1 hxH,
      DZ γ x₀ hlim hz1 hxZ, DB γ x₀ hlim hz1 hxB, Filter.eventually_all.2 hnu0] with s h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2.2, h3, h4, h5, h6, h7⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hgood
  set ε' := ε₁ / 2
  have hε' : 0 < ε' := half_pos hε₁
  have hIoc : ∀ s ∈ Set.Ioc 0 ε', s ∈ Set.Ioo 0 ε₁ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 (half_lt_self hε₁)⟩
  have good : ∀ s ∈ Set.Ioc 0 ε', _ := fun s hs => hsub (hIoc s hs)
  have hε'0 : ε' < ε₀ := lt_of_le_of_lt (le_refl ε') (good ε' ⟨hε', le_rfl⟩).1.2
  -- a branch homomorphism along the curve
  obtain ⟨ψ₀, hψ₀⟩ := HH (γ ε') (good ε' ⟨hε', le_rfl⟩).2.2.2.1
  obtain ⟨H''⟩ := HP γ ε' hε'
    (hγc.mono fun s hs => ⟨hs.1.le, lt_of_le_of_lt hs.2 hε'0⟩) (fun s hs => (good s hs).2.2.1) ψ₀ hψ₀
  have hIooIoc : ∀ s ∈ Set.Ioo 0 ε', s ∈ Set.Ioc 0 ε' := fun s hs => ⟨hs.1, hs.2.le⟩
  -- the data at a good point
  have hPt : ∀ s ∈ Set.Ioo 0 ε', G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v := fun s hs =>
    hcurve s (good s (hIooIoc s hs)).1
  have hker : ∀ s ∈ Set.Ioo 0 ε', ∀ h, T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 T s v, ∃ c : ℂ, h = h₀ + c • kc s := fun s hs =>
    hAker s ⟨hs.1, (good s (hIooIoc s hs)).2.1⟩
  have hptOf : ∀ s : ℝ, S3.GPt.ptOf T s (G.y s v + kc s) = γ s := fun s => rfl
  -- matched indices
  let M : {u // u ∈ S3.O15.orbitSet ED sℓ} → ℝ → Prop := fun u s =>
    ∀ h₀ ∈ G.H0 T s v, ∀ β : ℂ,
      ∑ a, lamV ED hlamF (H''.hom s) u.1 a * S3.G16.Zt T s (h₀ + β • kc s) a = β
  have hcov : ∀ s ∈ Set.Ioo 0 ε', ∃ u, M u s := by
    intro s hs
    have hg := good s (hIooIoc s hs)
    obtain ⟨u, hu, hmu⟩ := HZ s v (kc s) (hPt s hs).1 (hPt s hs).2 hg.2.2.2.2.2.2 (hker s hs)
      (by rw [hptOf]; exact hg.2.2.2.2.1) (lamV ED hlamF (H''.hom s))
      (by rw [hptOf]; exact branchVal_of_hom ED hlamF (H''.hom s) (H''.coord s hs))
    exact ⟨⟨u, hu⟩, hmu⟩
  -- the key identity: a matched index takes the chart value on the distinguishing fields
  set Bv : Fin ED.n → Fin ED.n → ℝ → ℂ := fun u u' s =>
    G.nu s v (shiftV T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u u' a))) 0 / G.nu s v (kc s) 0
  have hkey : ∀ s ∈ Set.Ioo 0 ε', ∀ (w : {u // u ∈ S3.O15.orbitSet ED sℓ}) (u u' : Fin ED.n), u ≠ u' → M w s →
      H''.hom s ⟨_, lam_field_mem ED hlamF w.1 (Yd u u')⟩ = Bv u u' s := by
    intro s hs w u u' huu hw
    have hg := good s (hIooIoc s hs)
    have hK := kernel_of_field (H''.hom s) (H''.coord s hs) hziF (hYdK u u' huu)
    have hL := lt_kernel_of_contract T s (G.y s v + kc s) _ hK
    obtain ⟨h₀, hh₀, c, hc⟩ := (hker s hs _).1 hL
    have hY : ∀ a, MvPolynomial.eval (γ s) (Yd u u' a) = S3.G16.Zt T s (h₀ + c • kc s) a := by
      intro a
      have := congrFun hc a
      simp only [shiftV, S3.G16.Zt] at this ⊢
      rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
    rw [pv_lam_field (H''.hom s) (H''.coord s hs) ED hlamF w.1 (Yd u u')]
    simp only [hY]
    rw [hw h₀ hh₀ c]
    have hν0 : G.nu s v h₀ = 0 := hh₀.2
    have hsh : shiftV T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u u' a)) = h₀ + c • kc s := by
      funext a; simp only [shiftV]; rw [hY a]; simp only [S3.G16.Zt]; rw [← mul_assoc, ← Complex.exp_add]; simp
    show c = G.nu s v (shiftV T (-(s : ℂ)) _) 0 / G.nu s v (kc s) 0
    rw [hsh, ← nuL_apply, map_add, map_smul, nuL_apply, nuL_apply, hν0]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    rw [mul_div_assoc, div_self (hg.2.2.2.2.2.2 0), mul_one]
  -- local exclusion
  have hexcl : ∀ s₁ ∈ Set.Ioo 0 ε', ∀ u, M u s₁ → ∀ u', u' ≠ u → ∀ᶠ s in 𝓝 s₁, ¬ M u' s := by
    intro s₁ hs₁ u hu u' huu'
    have hne : u.1 ≠ u'.1 := fun h => huu' (Subtype.ext h.symm)
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    simp only [not_not] at hcon
    have hIoo : ∀ᶠ s in 𝓝 s₁, s ∈ Set.Ioo 0 ε' := Ioo_mem_nhds hs₁.1 hs₁.2
    have hfreq : ∃ᶠ s in 𝓝 s₁, H''.hom s ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩ = Bv u.1 u'.1 s :=
      (hcon.and_eventually hIoo).mono fun s ⟨hm, hs⟩ => hkey s hs u' u.1 u'.1 hne hm
    have hA' : ContinuousAt (fun s => H''.hom s ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩) s₁ :=
      (H''.cont _ s₁ hs₁).continuousAt (Ioo_mem_nhds hs₁.1 hs₁.2)
    have hγa : ContinuousAt γ s₁ := (hγc s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩).continuousAt
      (Ico_mem_nhds hs₁.1 (lt_of_lt_of_le hs₁.2 hε'0.le))
    have hbox₁ : ((s₁ : ℂ), v) ∈ box G := hbox s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩
    have hwY : ContinuousAt (fun s : ℝ => shiftV T (-(s : ℂ)) (fun a => MvPolynomial.eval (γ s) (Yd u.1 u'.1 a)))
        s₁ := by
      refine continuousAt_pi.2 fun a => ?_
      simp only [shiftV]
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)).continuousAt).mul
        ((MvPolynomial.continuous_eval _).continuousAt.comp hγa)
    have hkca : ContinuousAt kc s₁ := (hkc s₁ ⟨hs₁.1.le, lt_of_lt_of_le hs₁.2 hε'0.le⟩).continuousAt
      (Ico_mem_nhds hs₁.1 (lt_of_lt_of_le hs₁.2 hε'0.le))
    have hBc : ContinuousAt (Bv u.1 u'.1) s₁ :=
      (ca_nu hHol hG hbox₁ hwY 0).div (ca_nu hHol hG hbox₁ hkca 0) ((good s₁ (hIooIoc s₁ hs₁)).2.2.2.2.2.2 0)
    have heq := tendsto_nhds_unique_of_frequently_eq hA' hBc hfreq
    beta_reduce at heq
    have heq' := hkey s₁ hs₁ u u.1 u'.1 hne hu
    -- `ψ(r) = 0`, but `r` is a unit of the subalgebra
    have hr0 : H''.hom s₁ ⟨rr u.1 u'.1, hrr u.1 u'.1⟩ = 0 := by
      have e : (⟨rr u.1 u'.1, hrr u.1 u'.1⟩ : specAlg F) =
          ⟨_, lam_field_mem ED hlamF u.1 (Yd u.1 u'.1)⟩ - ⟨_, lam_field_mem ED hlamF u'.1 (Yd u.1 u'.1)⟩ :=
        Subtype.ext rfl
      rw [e, map_sub, heq', heq, sub_self]
    have hone : H''.hom s₁ ⟨rr u.1 u'.1, hrr u.1 u'.1⟩ * H''.hom s₁ ⟨_, hrinv u.1 u'.1⟩ = 1 := by
      rw [← map_mul, ← map_one (H''.hom s₁)]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ (hYdne u.1 u'.1 hne))
    rw [hr0, zero_mul] at hone
    exact zero_ne_one hone
  obtain ⟨u, hu⟩ := index_const hε' M hcov hexcl
  -- the twist
  have hus₀ : u.1 ∈ S3.O15.orbitSet ED s₀ := S3.O15.orbit_trans (S3.O15.orbit_symm hs₀) u.2
  obtain ⟨σ, hσ⟩ := hus₀
  let hom : ℝ → (specAlg f →ₐ[ℂ] ℂ) := fun s => restrictHom hfF (twistHom (H''.hom s) σ)
  have hcoord : ∀ s ∈ Set.Ioo 0 ε', ∀ o, hom s ⟨gco o, gco_mem f o⟩ = γ s o := by
    intro s hs o
    show twistHom (H''.hom s) σ ⟨gco o, _⟩ = _
    rw [twistHom_gco]; exact H''.coord s hs o
  have hcont : ∀ r' : specAlg f, ContinuousOn (fun s => hom s r') (Set.Ioo 0 ε') := fun r' =>
    H''.cont ⟨σ r'.1, gal_mem_specAlg (listFam L₁) σ (hle r'.2)⟩
  refine ⟨ε', ⟨hε', hε'0.le⟩, ⟨hom, hcoord, hcont⟩, fun s hs h hh => ?_⟩
  have hg := good s (hIooIoc s hs)
  refine HBt s v (kc s) (hPt s hs).1 (hΦc s hg.1) (hPt s hs).2 hg.2.2.2.2.2.2 (hker s hs)
    (by rw [hptOf]; exact hg.2.2.2.2.2.1) (hom s) (by rw [hptOf]; exact hcoord s hs) ?_ h hh
  intro Y hY h₀ hh₀ β hYp
  rw [hptOf] at hYp ⊢
  -- the twisted homomorphism on `F`
  set φ' := twistHom (H''.hom s) σ
  have hφ' : ∀ o, φ' ⟨gco o, gco_mem F o⟩ = γ s o := fun o => by rw [twistHom_gco]; exact H''.coord s hs o
  have h1 := pv_lam_field φ' hφ' ED hlamF s₀ Y (lam_field_mem ED hlamF s₀ Y)
  have h2 : φ' ⟨_, lam_field_mem ED hlamF s₀ Y⟩ = H''.hom s ⟨_, lam_field_mem ED hlamF u.1 Y⟩ := by
    rw [twistHom_apply]; congr 1; exact Subtype.ext (hσ _ hY).symm
  have h3 := pv_lam_field (H''.hom s) (H''.coord s hs) ED hlamF u.1 Y (lam_field_mem ED hlamF u.1 Y)
  have h4 : ∑ a, lamV ED hlamF (H''.hom s) u.1 a * MvPolynomial.eval (γ s) (Y a) = β := by
    simp only [hYp]; exact hu s hs h₀ hh₀ β
  show ∑ a, lamV ED hlamF φ' s₀ a * MvPolynomial.eval (γ s) (Y a) = β
  rw [← h1, h2, h3, h4]

end

section

open MvPolynomial

/-- `onGenSub_ptFactsB` over a trio (bridge to the quarter model) -/
theorem onGenSub_ptFactsB_ct (hHol : S3.HolFDeriv) {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    OnGenSub G (PtFactsB T G) := by
  obtain ⟨c, hc, H⟩ := S3.normalMaps_generic_trio hHol T hT.rank hT.ne3 Rsp G hG hsep
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, -, -, hpts⟩ := H x hx hxρ
  refine ⟨δ, hδ, fun t v hpt => ?_⟩
  obtain ⟨hρ0, hi, hii, -, hiv, hv, -⟩ := hpts t v hpt
  exact ⟨ρ t v, ⟨norm_pos_iff.1 hpt.1, hρ0, hi, hii, hiv, hv⟩⟩

end

section

open MvPolynomial

/-- `sval_chart` over a trio (bridge to the quarter model) -/
theorem sval_chart_ct {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {T : Trio m₁ m₂ m₃} (hn3 : S3.Nonempty3 m₁ m₂ m₃) (ED : EigenData T) {Δ : Finset (Fin ED.n)}
    (horb : ED.IsOrbit ↑Δ) (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) :
    Sval 𝕂 T AF.ρ AF.nv = Sval 𝕂 T N.ρ N.ν := by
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
  obtain ⟨c, hc, hρ⟩ := forms_relate hU hnd AF₀ AF
  have e := sval_eq_of_relate AF₀ AF c hc hρ
  exact e

end

section

open MvPolynomial Filter Topology
open S3

set_option maxHeartbeats 4000000 in
/-- `chartCurves_of_branchG_phi` over a trio (bridge to the quarter model) -/
theorem chartCurves_of_branchG_phi_ct {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv)
    {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ T G f b hb) :
    ∃ hS : Sval 𝕂 T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f,
      ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 → ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
        (H : CurveHom f (chartCurve T G v kc) ε), 0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) ε, Φ (s : ℂ) v) ∧
        MvPolynomial.eval (v + kc 0) c ≠ 0 ∧
        Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) ∧
        Tendsto (fun s => H.hom s ⟨_, hS⟩) (𝓝[>] 0) (𝓝 1) := by
  classical
  have hn := hT.ne3
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn.h₁, hn.h₂, hn.h₃⟩
  obtain ⟨cN, hcN, HN⟩ := normalMaps_generic_trio hHol T hT.rank hT.ne3 Rsp G hG hsep
  obtain ⟨cC, hcC, HC⟩ := chartCont_generic_trio T hT.rank hT.ne3 Rsp G hG
  obtain ⟨c₁, hc₁, HB⟩ := hB
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦG
  have hS : Sval 𝕂 T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f := by
    rw [div_eq_mul_inv]; exact mul_mem (sval_mem N hρ hν) hUi
  refine ⟨hS, fun c hc => ?_⟩
  -- a generic base point
  obtain ⟨x, hxO, hxc⟩ : ∃ x, ‖projE' x - G.v₀‖ < G.ρ ∧ MvPolynomial.eval x (cN * cC * cΦ) ≠ 0 := by
    have hO : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt ((continuous_projE'.sub continuous_const).norm) continuous_const
    have hv₀ : G.v₀ ∈ {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} := by
      show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hG.1, sub_self, norm_zero]; exact hG.2.2.1
    obtain ⟨x, hx1, hx2⟩ := (dense_eval_ne_zero (mul_ne_zero (mul_ne_zero hcN hcC) hcΦ)).inter_open_nonempty _ hO ⟨_, hv₀⟩
    exact ⟨x, hx1, hx2⟩
  rw [map_mul, map_mul] at hxc
  obtain ⟨δN, hδN, hPtN, ρf, hρd, hρ1, hpts⟩ := HN x (left_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δC0, w, ⟨hδC0, hwd0, hwK0, hws0⟩, hPtC0⟩ := HC x (right_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δΦ, hδΦ, hΦ⟩ := HΦ x (right_ne_zero_of_mul hxc) hxO
  set δC := min δC0 δΦ with hδCdef
  have hδC : 0 < δC := lt_min hδC0 hδΦ
  have hwd : ∀ l, DifferentiableOn ℂ (fun z => w z l) (Metric.ball 0 δC ×ˢ Metric.ball (projE' x) δC) :=
    fun l => (hwd0 l).mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _)))
  have hwK : ∀ t v, (G.sub (projE' x) δC).Pt t v → ∀ l, w (t, v) l ∈ G.Kker T t v :=
    fun t v h => hwK0 t v (sub_pt_mono (min_le_left _ _) h)
  have hws : ∀ v, ‖v - projE' x‖ < δC → ∀ l, lsums (w (0, v) l) = Pi.single l 1 :=
    fun v h => hws0 v (lt_of_lt_of_le h (min_le_left _ _))
  have hPtC : ∀ t v, (G.sub (projE' x) δC).Pt t v → G.Pt t v :=
    fun t v h => hPtC0 t v (sub_pt_mono (min_le_left _ _) h)
  have hΦδ : ∀ t v, (G.sub (projE' x) δC).Pt t v → Φ t v :=
    fun t v h => hΦ t v (sub_pt_mono (min_le_right _ _) h)
  set v₁ := projE' x
  have hv₁E : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  set δ := min δN δC
  have hδ : 0 < δ := lt_min hδN hδC
  -- the lifts at `t = 0`
  set W : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun l v => w ((0 : ℂ), v) l
  have hWd : ∀ l, DifferentiableOn ℂ (W l) (Metric.ball v₁ δC) := fun l => by
    have hm : Set.MapsTo (fun v : Idx m₁ m₂ m₃ → ℂ => ((0 : ℂ), v)) (Metric.ball v₁ δC)
        (Metric.ball 0 δC ×ˢ Metric.ball v₁ δC) := fun v hv => ⟨by simpa using hδC, hv⟩
    exact (hwd l).comp ((differentiableOn_const _).prodMk differentiableOn_id) hm
  have hWs : ∀ l, lsums (W l v₁) = Pi.single l 1 := fun l => hws v₁ (by simpa using hδC) l
  -- the end point
  set ctot := c * c₁ * uPoly m₁ m₂ m₃
  have hctot : ctot ≠ 0 := mul_ne_zero (mul_ne_zero hc hc₁) (uPoly_ne hn)
  obtain ⟨v, hvE, hvδ, a, hva⟩ := exists_endpoint hHol hn hv₁E hδC W hWd hWs hctot hδ
  set x₀ := v + ∑ l, a l • W l v
  rw [map_mul, map_mul] at hva
  have hx₀c : MvPolynomial.eval x₀ c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀c₁ : MvPolynomial.eval x₀ c₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀U : ∏ i, listSum i x₀ ≠ 0 := by rw [← eval_uPoly]; exact right_ne_zero_of_mul hva
  -- the curve
  set kc : ℝ → Idx m₁ m₂ m₃ → ℂ := fun s => ∑ l, a l • w ((s : ℂ), v) l
  have hvδN : ‖v - v₁‖ < δN := lt_of_lt_of_le hvδ (min_le_left _ _)
  have hvδC : ‖v - v₁‖ < δC := lt_of_lt_of_le hvδ (min_le_right _ _)
  have hmemW : ∀ s : ℝ, 0 ≤ s → s < δ → ((s : ℂ), v) ∈ Metric.ball (0 : ℂ) δC ×ˢ Metric.ball v₁ δC :=
    fun s hs0 hsδ => ⟨by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact lt_of_lt_of_le hsδ (min_le_right _ _), by rw [Metric.mem_ball, dist_eq_norm]; exact hvδC⟩
  have hkc : ContinuousOn kc (Set.Ico 0 δ) := by
    intro s hs
    have hcw : ∀ l, ContinuousWithinAt (fun s : ℝ => w ((s : ℂ), v) l) (Set.Ico 0 δ) s := fun l => by
      have h1 : ContinuousAt (fun z => w z l) ((s : ℂ), v) :=
        ((hwd l _ (hmemW s hs.1 hs.2)).differentiableAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hmemW s hs.1 hs.2))).continuousAt
      exact (ContinuousAt.comp (g := fun z => w z l) (f := fun s : ℝ => ((s : ℂ), v)) h1
        (Complex.continuous_ofReal.prodMk continuous_const).continuousAt).continuousWithinAt
    exact tendsto_finsetSum _ fun l _ => (hcw l).const_smul (a l)
  have hsubPt : ∀ s ∈ Set.Ioo (0 : ℝ) δ, (G.sub v₁ δ).Pt (s : ℂ) v := fun s hs =>
    ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1,
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2, hvE, hvδ⟩
  have hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) δ, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v := by
    intro s hs
    have hpC := sub_pt_mono (min_le_right δN δC) (hsubPt s hs)
    refine ⟨hPtC _ _ hpC, ?_⟩
    have hK := fun l => hwK _ _ hpC l
    show Matrix.mulVec (T.Lt s (G.y s v)) (kc s) = 0
    simp only [kc, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show Matrix.mulVec (T.Lt s (G.y s v)) (w ((s : ℂ), v) l) = 0 from hK l, smul_zero]
  have hkc0 : v + kc 0 = x₀ := by simp [kc, x₀, W]
  obtain ⟨ε, ⟨hε0, hεδ⟩, H, hspan⟩ := HB v kc δ hδ hkc hcurve
    (fun s hs => hΦδ _ _ (sub_pt_mono (min_le_right δN δC) (hsubPt s hs))) (by rw [hkc0]; exact hx₀c₁)
  -- continuity facts at `0`
  have hv0box : ((0 : ℂ), v) ∈ box G := (mem_box_iff G _).2
    ⟨by simpa using hG.2.1, by
      -- `G.Pt` at a point of the sub-chart over `v`
      have hp := hPtN _ _ (sub_pt_mono (min_le_left δN δC) (hsubPt (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩))
      exact hp.2.2.2⟩
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 :=
    (hkc 0 ⟨le_rfl, hδ⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) Set.Ioo_subset_Ico_self)
  have hXw : ContinuousWithinAt (fun s : ℝ => shiftV T s (G.y s v + kc s)) (Set.Ioi 0) 0 :=
    cwa_shiftV ((cwa_y hG hv0box).add hkcw)
  have hX0 : shiftV T (0 : ℝ) (G.y (0 : ℝ) v + kc 0) = x₀ := by
    rw [← hkc0]; funext a; simp [shiftV, FocalChart.y]
  -- the curve spec
  have hlim : Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    refine tendsto_pi_nhds.2 fun o => ?_
    cases o with
    | none =>
      show Tendsto (fun s : ℝ => Complex.exp s) (𝓝[>] 0) (𝓝 1)
      have h : Tendsto (fun s : ℝ => Complex.exp s) (𝓝 0) (𝓝 (Complex.exp ((0 : ℝ) : ℂ))) :=
        (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, Complex.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    | some a =>
      show Tendsto (fun s : ℝ => shiftV T s (G.y s v + kc s) a) (𝓝[>] 0) (𝓝 (x₀ a))
      have h := hXw.tendsto
      rw [hX0] at h
      exact (continuous_apply a).continuousAt.tendsto.comp h
  refine ⟨v, kc, ε, H, hε0, hkc.mono (Set.Ico_subset_Ico_right hεδ),
    fun s hs => hcurve s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩,
    fun s hs => hΦδ _ _ (sub_pt_mono (min_le_right δN δC) (hsubPt s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩)),
    by rw [hkc0]; exact hx₀c, by rw [hkc0]; exact hlim,
    hspan, ?_⟩
  -- the value of `S/U` along the curve
  set Q : ℝ → ℂ := fun s => ρf s v * (∏ i, G.nu s v (kc s) i) *
    (∏ i, listSum i (shiftV T s (G.y s v + kc s)))⁻¹
  have hval : ∀ s ∈ Set.Ioo 0 ε, H.hom s ⟨_, hS⟩ = Q s := by
    intro s hs
    have hsδ : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩
    have hpN := sub_pt_mono (min_le_left δN δC) (hsubPt s hsδ)
    obtain ⟨hρ0, hi, hii, -, hiv, -⟩ := hpts _ _ hpN
    set φ := H.hom s
    have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = chartCurve T G v kc s o := H.coord s hs
    set Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (T.Lt s (G.y s v)).mulVecLin
    have hKc : ∀ h, h ∈ Kc ↔ h ∈ G.Kker T s v := fun h => Iff.rfl
    have hS1 := sval_pv_eq N φ hφ hρ hν hzi b hb hbK Kc (shiftL T s)
      (fun i q hq a ha => by simp [shiftL_apply, shiftV, hq a ha])
      (fun h hh => hspan s hs h ((hKc h).1 hh))
      (nuL G s v) hρ0
      (fun i q hq => nu_support i q hq)
      (fun j => by
        obtain ⟨h, hh, hνh⟩ := hi (Pi.single j 1)
        exact ⟨h, (hKc h).2 hh, hνh⟩)
      (fun h hh l hl q => tau_chart hii ((hKc h).1 hh) ((hKc l).1 hl) q)
      (G.y s v + kc s) rfl
    -- `ν(y) = 0`
    have hy0 : G.nu s v (G.y s v) = 0 := hiv.2
    have hnu : ∀ i, G.nu s v (G.y s v + kc s) i = G.nu s v (kc s) i := fun i => by
      rw [← nuL_apply, map_add, nuL_apply, nuL_apply, hy0, zero_add]
    have hUval := pv_uProd φ hφ
    have e1 : (⟨Sval 𝕂 T N.ρ N.ν / uProd m₁ m₂ m₃, hS⟩ : specAlg f) =
        ⟨Sval 𝕂 T N.ρ N.ν, sval_mem N hρ hν⟩ * ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ := by
      apply Subtype.ext; simp [div_eq_mul_inv]
    rw [e1, map_mul]
    have e2 : φ ⟨Sval 𝕂 T N.ρ N.ν, sval_mem N hρ hν⟩ = ρf s v * ∏ i, G.nu s v (kc s) i := by
      have := hS1; simp only [nuL_apply, hnu] at this; exact this
    have e3 : φ ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ = (∏ i, listSum i (shiftV T s (G.y s v + kc s)))⁻¹ := by
      have := pv_inv φ _ uProd_mem (uProd_ne hpos) hUi
      rw [hUval] at this
      exact this
    rw [e2, e3]
  -- the limit of `Q`
  have hρw : ContinuousWithinAt (fun s : ℝ => ρf s v) (Set.Ioi 0) 0 := by
    have hz : ((0 : ℂ), v) ∈ Metric.ball (0 : ℂ) δN ×ˢ Metric.ball v₁ δN :=
      ⟨by simpa using hδN, by rw [Metric.mem_ball, dist_eq_norm]; exact hvδN⟩
    have h1 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρf z.1 z.2) ((0 : ℂ), v) :=
      ((hρd _ hz).differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz)).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρf z.1 z.2)
      (f := fun s : ℝ => ((s : ℂ), v)) h1 (cwa_ofReal.prodMk continuousWithinAt_const)
  have hP1 : ContinuousWithinAt (fun s : ℝ => ∏ i, G.nu s v (kc s) i) (Set.Ioi 0) 0 :=
    tendsto_finsetProd _ fun i _ => cwa_nu hHol hG hv0box hkcw i
  have hP2 : ContinuousWithinAt (fun s : ℝ => ∏ i, listSum i (shiftV T s (G.y s v + kc s))) (Set.Ioi 0) 0 :=
    tendsto_finsetProd _ fun i _ => (continuous_listSum i).continuousAt.comp_continuousWithinAt hXw
  have hP20 : ∏ i, listSum i (shiftV T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)) ≠ 0 := by
    rw [hX0]; exact hx₀U
  have hQw : ContinuousWithinAt Q (Set.Ioi 0) 0 := (hρw.mul hP1).mul (hP2.inv₀ hP20)
  have hQ0 : Q 0 = 1 := by
    show ρf ((0 : ℝ) : ℂ) v * (∏ i, G.nu ((0 : ℝ) : ℂ) v (kc 0) i) *
      (∏ i, listSum i (shiftV T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)))⁻¹ = 1
    rw [hX0, Complex.ofReal_zero, hρ1 v (by simpa [FocalChart.sub] using hvδN)]
    have hnu0 : ∀ i, G.nu 0 v (kc 0) i = listSum i x₀ := fun i => by
      rw [← hkc0, map_add]
      have : listSum i v = 0 := (Submodule.mem_iInf _).mp hvE i
      simp [FocalChart.nu, this]
    simp only [hnu0, one_mul]
    exact mul_inv_cancel₀ hx₀U
  have hlimQ : Tendsto Q (𝓝[>] 0) (𝓝 1) := by rw [← hQ0]; exact hQw.tendsto
  refine hlimQ.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε0] with s hs
  exact (hval s hs).symm

end

section

open MvPolynomial Filter Topology
open S3

/-- `chartCurves_of_branchG` over a trio (bridge to the quarter model) -/
theorem chartCurves_of_branchG_ct {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv)
    {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ T G f b hb) :
    ∃ hS : Sval 𝕂 T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f,
      ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 → ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
        (H : CurveHom f (chartCurve T G v kc) ε), 0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) ∧
        MvPolynomial.eval (v + kc 0) c ≠ 0 ∧
        Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) ∧
        Tendsto (fun s => H.hom s ⟨_, hS⟩) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hS, h⟩ := chartCurves_of_branchG_phi_ct hHol hT Rsp G hG hsep N f hzi hρ hν hUi b hb hbK hΦG hB
  refine ⟨hS, fun c hc => ?_⟩
  obtain ⟨v, kc, ε, H, h1, h2, h3, -, h4, h5, h6, h7⟩ := h c hc
  exact ⟨v, kc, ε, H, h1, h2, h3, h4, h5, h6, h7⟩

end

section

open MvPolynomial Filter Topology
open S3

set_option maxHeartbeats 1000000 in
/-- `chartCurves_dense` over a trio (bridge to the quarter model) -/
theorem chartCurves_dense_ct {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv)
    {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {k : ℕ} (f : Fin k → 𝕂) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f)
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ T G f b hb) :
    ∃ c₀ : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c₀ ≠ 0 ∧ ∀ x, ‖projE' x - G.v₀‖ < G.ρ →
      MvPolynomial.eval x c₀ ≠ 0 → ∀ η : ℝ, 0 < η →
      ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
        (H : CurveHom f (chartCurve T G v kc) ε), 0 < ε ∧
        v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ ‖v - projE' x‖ < η ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) ε, Φ (s : ℂ) v) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) := by
  classical
  have hn := hT.ne3
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn.h₁, hn.h₂, hn.h₃⟩
  obtain ⟨cN, hcN, HN⟩ := normalMaps_generic_trio hHol T hT.rank hT.ne3 Rsp G hG hsep
  obtain ⟨cC, hcC, HC⟩ := chartCont_generic_trio T hT.rank hT.ne3 Rsp G hG
  obtain ⟨c₁, hc₁, HB⟩ := hB
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦG
  refine ⟨cN * cC * cΦ, mul_ne_zero (mul_ne_zero hcN hcC) hcΦ, fun x hxO hxc η hη => ?_⟩
  let c : MvPolynomial (Idx m₁ m₂ m₃) ℂ := 1
  have hc : c ≠ 0 := one_ne_zero
  rw [map_mul, map_mul] at hxc
  obtain ⟨δN, hδN, hPtN, ρf, hρd, hρ1, hpts⟩ := HN x (left_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δC0, w, ⟨hδC0, hwd0, hwK0, hws0⟩, hPtC0⟩ := HC x (right_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δΦ, hδΦ, hΦ⟩ := HΦ x (right_ne_zero_of_mul hxc) hxO
  set δC := min δC0 δΦ with hδCdef
  have hδC : 0 < δC := lt_min hδC0 hδΦ
  have hwd : ∀ l, DifferentiableOn ℂ (fun z => w z l) (Metric.ball 0 δC ×ˢ Metric.ball (projE' x) δC) :=
    fun l => (hwd0 l).mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _)))
  have hwK : ∀ t v, (G.sub (projE' x) δC).Pt t v → ∀ l, w (t, v) l ∈ G.Kker T t v :=
    fun t v h => hwK0 t v (sub_pt_mono (min_le_left _ _) h)
  have hws : ∀ v, ‖v - projE' x‖ < δC → ∀ l, lsums (w (0, v) l) = Pi.single l 1 :=
    fun v h => hws0 v (lt_of_lt_of_le h (min_le_left _ _))
  have hPtC : ∀ t v, (G.sub (projE' x) δC).Pt t v → G.Pt t v :=
    fun t v h => hPtC0 t v (sub_pt_mono (min_le_left _ _) h)
  have hΦδ : ∀ t v, (G.sub (projE' x) δC).Pt t v → Φ t v :=
    fun t v h => hΦ t v (sub_pt_mono (min_le_right _ _) h)
  set v₁ := projE' x
  have hv₁E : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  set δ := min (min δN δC) η
  have hδ : 0 < δ := lt_min (lt_min hδN hδC) hη
  -- the lifts at `t = 0`
  set W : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun l v => w ((0 : ℂ), v) l
  have hWd : ∀ l, DifferentiableOn ℂ (W l) (Metric.ball v₁ δC) := fun l => by
    have hm : Set.MapsTo (fun v : Idx m₁ m₂ m₃ → ℂ => ((0 : ℂ), v)) (Metric.ball v₁ δC)
        (Metric.ball 0 δC ×ˢ Metric.ball v₁ δC) := fun v hv => ⟨by simpa using hδC, hv⟩
    exact (hwd l).comp ((differentiableOn_const _).prodMk differentiableOn_id) hm
  have hWs : ∀ l, lsums (W l v₁) = Pi.single l 1 := fun l => hws v₁ (by simpa using hδC) l
  -- the end point
  set ctot := c * c₁ * uPoly m₁ m₂ m₃
  have hctot : ctot ≠ 0 := mul_ne_zero (mul_ne_zero hc hc₁) (uPoly_ne hn)
  obtain ⟨v, hvE, hvδ, a, hva⟩ := exists_endpoint hHol hn hv₁E hδC W hWd hWs hctot hδ
  set x₀ := v + ∑ l, a l • W l v
  rw [map_mul, map_mul] at hva
  have hx₀c : MvPolynomial.eval x₀ c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀c₁ : MvPolynomial.eval x₀ c₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀U : ∏ i, listSum i x₀ ≠ 0 := by rw [← eval_uPoly]; exact right_ne_zero_of_mul hva
  -- the curve
  set kc : ℝ → Idx m₁ m₂ m₃ → ℂ := fun s => ∑ l, a l • w ((s : ℂ), v) l
  have hvδN : ‖v - v₁‖ < δN := lt_of_lt_of_le hvδ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hvδC : ‖v - v₁‖ < δC := lt_of_lt_of_le hvδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hmemW : ∀ s : ℝ, 0 ≤ s → s < δ → ((s : ℂ), v) ∈ Metric.ball (0 : ℂ) δC ×ˢ Metric.ball v₁ δC :=
    fun s hs0 hsδ => ⟨by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact lt_of_lt_of_le hsδ (le_trans (min_le_left _ _) (min_le_right _ _)), by rw [Metric.mem_ball, dist_eq_norm]; exact hvδC⟩
  have hkc : ContinuousOn kc (Set.Ico 0 δ) := by
    intro s hs
    have hcw : ∀ l, ContinuousWithinAt (fun s : ℝ => w ((s : ℂ), v) l) (Set.Ico 0 δ) s := fun l => by
      have h1 : ContinuousAt (fun z => w z l) ((s : ℂ), v) :=
        ((hwd l _ (hmemW s hs.1 hs.2)).differentiableAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hmemW s hs.1 hs.2))).continuousAt
      exact (ContinuousAt.comp (g := fun z => w z l) (f := fun s : ℝ => ((s : ℂ), v)) h1
        (Complex.continuous_ofReal.prodMk continuous_const).continuousAt).continuousWithinAt
    exact tendsto_finsetSum _ fun l _ => (hcw l).const_smul (a l)
  have hsubPt : ∀ s ∈ Set.Ioo (0 : ℝ) δ, (G.sub v₁ δ).Pt (s : ℂ) v := fun s hs =>
    ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1,
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2, hvE, hvδ⟩
  have hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) δ, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v := by
    intro s hs
    have hpC := sub_pt_mono (le_trans (min_le_left _ _) (min_le_right δN δC)) (hsubPt s hs)
    refine ⟨hPtC _ _ hpC, ?_⟩
    have hK := fun l => hwK _ _ hpC l
    show Matrix.mulVec (T.Lt s (G.y s v)) (kc s) = 0
    simp only [kc, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show Matrix.mulVec (T.Lt s (G.y s v)) (w ((s : ℂ), v) l) = 0 from hK l, smul_zero]
  have hkc0 : v + kc 0 = x₀ := by simp [kc, x₀, W]
  obtain ⟨ε, ⟨hε0, hεδ⟩, H, hspan⟩ := HB v kc δ hδ hkc hcurve
    (fun s hs => hΦδ _ _ (sub_pt_mono (le_trans (min_le_left _ _) (min_le_right δN δC)) (hsubPt s hs)))
    (by rw [hkc0]; exact hx₀c₁)
  exact ⟨v, kc, ε, H, hε0, hvE, lt_of_lt_of_le hvδ (min_le_right _ _),
    fun s hs => hcurve s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩,
    fun s hs => hΦδ _ _ (sub_pt_mono (le_trans (min_le_left _ _) (min_le_right δN δC))
      (hsubPt s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩)), hspan⟩

end

end S45

end Circle
