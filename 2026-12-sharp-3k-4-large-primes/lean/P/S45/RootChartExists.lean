import P.S45.RootChartDefs
import P.S45.RootChartLimit
import P.S45.ChartOneAll

/-!
# S45/RootChartExists — every root of the power cover has a rotation at `1` on the distinguished chart

`exists_rootAtChart`: under the hypotheses of `distOne_of_graphPt_full` (and of `sval_chart`), for every
`w₀` with `w₀^{|Δ|} = z` there is `j` with `RootAtChart G AF (ζ^j w₀)`.

Proof. Put `w₀` into the family of `distOne_of_graphPt_full`. the curves (`chartCurves_of_branchG`) carry
branch homomorphisms `φ_s` identified with the chart, with `S/U → 1`. Along each curve `φ_s(w₀)` is continuous and
`φ_s(w₀)^d = φ_s(z) = e^s → 1`, so `φ_s(w₀)` tends to a `d`-th root of unity `ζ^j` (`tendsto_root_of_pow`). The index
`j` may depend on the curve; since end points avoiding any given hypersurface exist, one `j` works for curves with
end points off every hypersurface (`pigeon_poly`). Then `ζ^{d-j} w₀ → 1`.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- pigeonhole over finitely many indices for points off hypersurfaces -/
theorem pigeon_poly {σ : Type*} (d : ℕ) (Q : ℕ → (σ → ℂ) → Prop)
    (h : ∀ c : MvPolynomial σ ℂ, c ≠ 0 → ∃ j < d, ∃ x, MvPolynomial.eval x c ≠ 0 ∧ Q j x) :
    ∃ j < d, ∀ c : MvPolynomial σ ℂ, c ≠ 0 → ∃ x, MvPolynomial.eval x c ≠ 0 ∧ Q j x := by
  classical
  by_contra hne
  have hc : ∀ j, ∃ c : MvPolynomial σ ℂ, c ≠ 0 ∧ (j < d → ∀ x, MvPolynomial.eval x c ≠ 0 → ¬ Q j x) := by
    intro j
    by_cases hj : j < d
    · by_contra hcon
      refine hne ⟨j, hj, fun c hc => ?_⟩
      by_contra hx
      exact hcon ⟨c, hc, fun _ x hxc hQ => hx ⟨x, hxc, hQ⟩⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hj⟩
  choose c hc0 hcQ using hc
  have hC : (∏ j ∈ Finset.range d, c j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hc0 j
  obtain ⟨j, hj, x, hx, hQ⟩ := h _ hC
  rw [map_prod] at hx
  exact hcQ j hj x (Finset.prod_ne_zero_iff.1 hx j (Finset.mem_range.2 hj)) hQ

set_option maxHeartbeats 4000000 in
/-- **existence of the root at `1` on the distinguished chart**: for every root `w₀` of `z` some `ζ^j w₀` has
`RootAtChart` -/
theorem exists_rootAtChart (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hs₀Δ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) {w₀ : 𝕂} (hw₀ : w₀ ^ Δ.card = polyBar (X none)) :
    ∃ j, RootAtChart G AF (algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w₀) := by
  classical
  have hd : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀Δ⟩
  set d := Δ.card with hddef
  have hSeq : Sval 𝕂 MM.T AF.ρ AF.nv = Sval 𝕂 MM.T N.ρ N.ν := sval_chart MM ED horb hDx hs₀Δ N hC AF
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
  have hzi : (zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  -- (B)
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (S45.jointDecomp_proof MM ED)
  -- (A)
  have hA := curveKerMax_of hHol MM S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v => PtFactsA MM.T G t v ∧ PtFactsB MM.T G t v
  have hΦG : OnGenSub G Φ :=
    onGenSub_and (onGenSub_ptFactsA hHol hU hstrip MM S3d.Rsp G hG hsep)
      (onGenSub_ptFactsB hHol hU hstrip MM S3d.Rsp G hG hsep)
  have hCB := chartCurveBranchG_of (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) MM S3d G hG hsep ED sℓ hGP
    s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.2)
  obtain ⟨hS, hcur⟩ := chartCurves_of_branchG hHol hU hstrip MM S3d.Rsp G hG hsep N f
      hzi (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)) (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (b s₀) (hb s₀) (fun j => hbK s₀ j) hΦG hCB
  -- the curves ending at `x`, with the limit `ζ^j` of the branch of `w₀`
  set Q : ℕ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun j x =>
    ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ) (H : CurveHom f (chartCurve MM.T G v kc) ε),
      v + kc 0 = x ∧ 0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
      (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v) ∧
      Tendsto (chartCurve MM.T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
      (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker MM.T s v, shiftV MM.T s h ∈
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
  have hS' : Sval 𝕂 MM.T AF.ρ AF.nv / uProd m₁ m₂ m₃ ∈ specAlg f := by rw [hSeq]; exact hS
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

end Sep

end S45

end Circle
