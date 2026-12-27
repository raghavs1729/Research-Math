import P.S3.Graph16Form2

/-!
# S3/Graph16Final — B3.16, both forms with the same index (`GraphInput2CR`)

`graphInput2CR_proof`: from `UnitaryRankBound` (the tree's `hU`), the library fact `HolFDeriv`, the analytic chart
input `ChartNearZeroR` (polar chart near `s = 0` with right inverse) and the chart input `CentralInput`
(Lemma `w2-central`: `ν(K_y) = ℂ³`, `τ(g₀, k, ·) = 0` for `g₀ ∈ H₀`, `k ∈ K_y`), for every `MM`, `S3`, `ED` with all
`d ≥ 1` there is `sℓ` with `GraphPolar` (Form 1) and `GraphChartCR` (Form 2, corrected, with right inverse).

Route: the polar section `Y'` with `g = 1` (`polar_section`) and its polar index `sℓ` (`polar_cases`,
`graphPolar_of_good`); at chart points with `cZ ≠ 0`: the kernel `ker L_t(y + w) = H₀ ⊕ ℂ w` and the singular minors
(`pt_chart`), the root argument (`pt_root`) with the separating witness `Y'(q)`: the scaled orbit product over the
complement of the orbit of `sℓ` equals `Σ_k ψ_k(q) (s ℓ)^k` for every branch value (`orbit_at_q`), and tends to `1`
(`psi_regRed`, `limit_X`).
-/

open Matrix MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "RZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

set_option maxHeartbeats 4000000 in
/-- **B3.16, both forms, for one `MM, S3, ED`** -/
theorem graphChartCR_of (hU : UnitaryRankBound) (hHol : S3.HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃)
    (S3 : S3Data MM.T) (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (hNZ : ∀ G, IsFocalChart MM.T S3.Rsp G → ChartSep G → ChartNearZeroR MM.T S3.Rsp G)
    (hCI : ∀ G, IsFocalChart MM.T S3.Rsp G → ChartSep G → CentralInput G MM.T) :
    ∃ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ ∧ GraphChartCR MM S3 ED sℓ := by
  classical
  have hn := nonempty3_of_MM MM
  have hUT := hU MM
  obtain ⟨htwo, -⟩ := pencil_poly MM.T hn hUT S3.Rsp S3.hR
  obtain ⟨Y', hG⟩ := polar_section MM.T hn hUT S3.Rsp S3.hR
  obtain ⟨sℓ, hP⟩ := (polar_cases MM.T hn hUT S3.Rsp S3.hR ED hG).2 one_ne_zero
  refine ⟨sℓ, graphPolar_of_good MM.T hn hUT S3.Rsp S3.hR ED hG one_ne_zero hP, ?_⟩
  intro G hGc hSep
  -- a principal minor of `ω`, the Schur basis, the orbit product
  obtain ⟨J, hJc, hdet⟩ := exists_principal_det_ne_zero (omegaGen MM.T)
    (fun a b => contract_tauZ_skew MM.T _ _ a b)
  have hdet' : ((omegaGen MM.T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := hdet
  have hJc' : J.card = (omegaGen MM.T).rank := hJc
  have hβH : ∀ b, schurB MM.T J b ∈ Hgen MM.T := fun b => schur_kernel (omegaGen MM.T) J hJc'.symm hdet' b
  have hstab := orbitCompl_stable ED hd J hJc' hdet' sℓ (schurB MM.T J) hβH
  obtain ⟨Φ, hΦ⟩ := orbitPoly_descends ED (orbitCompl ED sℓ) (schurB MM.T J) hstab
  obtain ⟨Nm, Dm, hDm, hND⟩ := exists_denoms Φ
  obtain ⟨hdP, hdPpt⟩ := detP_facts MM.T J hdet'
  set cZ : RZ := ((omegaP MM.T).submatrix (Subtype.val : J → _) Subtype.val).det * ∏ m ∈ Φ.support, Dm m with hcZdef
  have hcZ : cZ ≠ 0 := mul_ne_zero hdP (Finset.prod_ne_zero_iff.2 fun m _ => hDm m)
  -- regularity data
  choose yb hyb using hG.2.1
  choose NA DA hDA hgA hnearA using fun a => regRed_near (hyb a)
  have hsumR : ∀ l, RegRed (usumE Y' l) (rRespE MM.T S3.Rsp l) := fun l => by simpa using hG.2.2 l
  have hDn := denP_ne MM.T hn S3.Rsp S3.hR
  choose Du hDu hnearU using fun l => usum_near MM.T S3.Rsp hDn (hsumR l)
  set Kset := Φ.support.image (fun m => m none) with hKset
  set R := orbitCompl ED sℓ with hRdef
  have hpsiR : ∀ k, RegRed (psiK MM.T J Y' Φ k)
      (algebraMap ℂ (Kvt m₁ m₂ m₃) (if k = R.card then 1 else 0)) := by
    intro k
    have := psi_regRed hJc' hdet' hd hG hP Φ hΦ k
    split_ifs at this ⊢ <;> simpa using this
  choose Dk hDk hnearK using fun k => regRed_const_near (hpsiR k)
  obtain ⟨cN, hcN, hNZG⟩ := hNZ G hGc hSep
  have hD0 : D0 S3.Rsp ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hDn l
  set c : Rvt m₁ m₂ m₃ := cN * (∏ a, red0 (DA a)) * (∏ l, Du l) * (∏ k ∈ Kset, Dk k) * D0 S3.Rsp *
    ∏ i, rnumP MM.T S3.Rsp i with hcdef
  have hc : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcN ?_) ?_) ?_) hD0) ?_
    · exact Finset.prod_ne_zero_iff.2 fun a _ => hDA a
    · exact Finset.prod_ne_zero_iff.2 fun l _ => hDu l
    · exact Finset.prod_ne_zero_iff.2 fun k _ => hDk k
    · exact Finset.prod_ne_zero_iff.2 fun i _ => rnumP_ne MM.T hn S3.Rsp S3.hR i
  refine ⟨cZ, hcZ, c, hc, fun vt hvt hρ => ?_⟩
  -- the factors at `vt`
  rw [hcdef, map_mul, map_mul, map_mul, map_mul, map_mul] at hvt
  obtain ⟨h5, hvR⟩ := mul_ne_zero_iff.1 hvt
  obtain ⟨h4, hvD0⟩ := mul_ne_zero_iff.1 h5
  obtain ⟨h3, hvK⟩ := mul_ne_zero_iff.1 h4
  obtain ⟨h2, hvU⟩ := mul_ne_zero_iff.1 h3
  obtain ⟨hvN, hvA⟩ := mul_ne_zero_iff.1 h2
  rw [map_prod] at hvA hvU hvK hvR
  have hvA' : ∀ a, eval vt (red0 (DA a)) ≠ 0 := fun a => Finset.prod_ne_zero_iff.1 hvA a (Finset.mem_univ a)
  have hvU' : ∀ l, eval vt (Du l) ≠ 0 := fun l => Finset.prod_ne_zero_iff.1 hvU l (Finset.mem_univ l)
  have hvK' : ∀ k ∈ Kset, eval vt (Dk k) ≠ 0 := fun k hk => Finset.prod_ne_zero_iff.1 hvK k hk
  have hvR' : ∀ i, eval vt (rnumP MM.T S3.Rsp i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hvR i (Finset.mem_univ i)
  have hden : ∀ l, eval (wOf vt) (S3.Rsp.den l) ≠ 0 := by
    intro l' h0
    apply hvD0
    simp only [D0, map_prod, eval_denP]
    exact Finset.prod_eq_zero (Finset.mem_univ l') h0
  have hr : ∀ i, pOf MM.T vt i + S3.Rsp.F i (wOf vt) ≠ 0 := by
    intro i h0
    apply hvR' i
    rw [eval_rnum MM.T S3.Rsp vt hden i, h0, mul_zero]
  -- the chart near `s = 0`
  obtain ⟨N₀, hN₀, vc, wc, βc, hvcd, hwcd, hβc, hvc0, hwc0, hβ0, hRI, hcl⟩ := hNZG vt hvN hρ
  set b := baseQ vt with hbdef
  have hvcC : ContinuousAt vc b := hvcd.continuousOn.continuousAt hN₀
  have hβC : ContinuousAt βc b := hβc.continuousAt hN₀
  have hβb : ∀ i, βc b i = pOf MM.T vt i + S3.Rsp.F i (wOf vt) := fun i => by rw [hβ0]; rfl
  -- the values of the polar section
  set ys : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun q a => eval q (NA a) / eval q (DA a) with hysdef
  have hysC : ∀ a, ContinuousAt (fun q => ys q a) b := fun a => (hnearA a vt (hvA' a)).1
  have hysS : ∀ᶠ q in 𝓝 b, ∀ a, SpecAt eSV q (Y' a) (ys q a) :=
    Filter.eventually_all.2 fun a => (hnearA a vt (hvA' a)).2.2
  obtain ⟨Fu, -, hUv, hUs⟩ := hnearU 0 vt (hvU' 0) hvD0
  have hlist : listSum 0 (ys b) = pOf MM.T vt 0 + S3.Rsp.F 0 (wOf vt) := by
    rw [← hUv]
    have e1 : SpecAt eSV b (usumE Y' 0) (listSum 0 (ys b)) := by
      simp only [usumE, listSum, LinearMap.coe_mk, AddHom.coe_mk]
      exact SpecAt.sum _ fun a _ => hysS.self_of_nhds a
    exact e1.unique (compat_SV b) hUs.self_of_nhds
  have hX := limit_X hHol hGc hρ hvcC hvc0 hβC hysC hlist (hβb 0) (hr 0)
  -- the coefficients `ψ_k`
  have hK' : ∀ k, ∃ F : (SV m₁ m₂ m₃ → ℂ) → ℂ, k ∈ Kset → (ContinuousAt F b ∧
      F b = (if k = R.card then 1 else 0) ∧ ∀ᶠ q in 𝓝 b, SpecAt eSV q (psiK MM.T J Y' Φ k) (F q)) := by
    intro k
    by_cases hk : k ∈ Kset
    · obtain ⟨F, hF⟩ := hnearK k vt (hvK' k hk)
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose Fk hFk using hK'
  have hcard : R.card ∈ Kset := by
    have h1 := hpsiR R.card
    rw [if_pos rfl, map_one] at h1
    have hne : psiK MM.T J Y' Φ R.card ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact one_ne_zero (regRed_unique h1 regRed_zero)
    obtain ⟨m, hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact Finset.mem_image.2 ⟨m, (Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2⟩
  set X' : (SV m₁ m₂ m₃ → ℂ) → ℂ := fun q => G.nu (Complex.log (1 + q none)) (vc q)
    (ZtInv MM.T (Complex.log (1 + q none)) (ys q)) 0 / βc q 0 with hX'def
  have hFlim : Tendsto (fun q => ∑ k ∈ Kset, Fk k q * X' q ^ k) (𝓝 b) (𝓝 1) := by
    have h := tendsto_finsetSum Kset fun k hk =>
      ((hFk k hk).1.tendsto).mul (hX.pow k)
    have e : ∑ k ∈ Kset, Fk k b * (1 : ℂ) ^ k = 1 := by
      simp only [one_pow, mul_one]
      rw [Finset.sum_congr rfl fun k hk => (hFk k hk).2.1, Finset.sum_ite_eq' Kset R.card, if_pos hcard]
    rw [e] at h
    exact h
  have hF'ev : ∀ᶠ q in 𝓝 b, ∑ k ∈ Kset, Fk k q * X' q ^ k ≠ 0 := hFlim.eventually_ne one_ne_zero
  have hq1ev : ∀ᶠ q in 𝓝 b, 1 + q none ≠ 0 := by
    have hc1 : Continuous fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none := continuous_const.add (continuous_apply none)
    exact hc1.continuousAt.eventually_ne (by simp [hbdef, baseQ])
  have hβev : ∀ᶠ q in 𝓝 b, ∀ i, βc q i ≠ 0 :=
    Filter.eventually_all.2 fun i =>
      ((continuous_apply i).continuousAt.comp hβC).eventually_ne (by simp only [Function.comp_apply, hβb]; exact hr i)
  have hpsiev : ∀ᶠ q in 𝓝 b, ∀ k ∈ Kset, SpecAt eSV q (psiK MM.T J Y' Φ k) (Fk k q) :=
    (Filter.eventually_all_finset Kset).2 fun k hk => (hFk k hk).2.2
  set Ev : Set (SV m₁ m₂ m₃ → ℂ) := {q | (1 + q none ≠ 0) ∧ (∀ i, βc q i ≠ 0) ∧
    (∀ a, SpecAt eSV q (Y' a) (ys q a)) ∧ (∀ k ∈ Kset, SpecAt eSV q (psiK MM.T J Y' Φ k) (Fk k q)) ∧
    ∑ k ∈ Kset, Fk k q * X' q ^ k ≠ 0} with hEvdef
  have hEv : Ev ∈ 𝓝 b := by
    filter_upwards [hq1ev, hβev, hysS, hpsiev, hF'ev] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨N₀ ∩ interior Ev, Filter.inter_mem hN₀ (interior_mem_nhds.2 hEv), vc, wc,
    hvcd.mono Set.inter_subset_left, hwcd.mono Set.inter_subset_left, hvc0, hwc0,
    rightInv_inter hRI isOpen_interior, fun q hq hs => ?_⟩
  obtain ⟨hpt, hwK, hpx, hnu⟩ := hcl q hq.1 hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := interior_subset hq.2
  have hrk := hGc.2.2.2.2.2.1 _ _ hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2
  refine ⟨hpt, hwK, hpx, fun i => by rw [hnu]; exact mul_ne_zero hs (h2 i), fun hcZp => ?_⟩
  have hpz : polarPt q none ≠ 0 := by rw [polarPt_none]; exact h1
  rw [hcZdef, map_mul, map_prod] at hcZp
  obtain ⟨hA1, hA2⟩ := mul_ne_zero_iff.1 hcZp
  have hJp := hdPpt _ hpz hA1
  have hDp : ∀ m ∈ Φ.support, eval (polarPt q) (Dm m) ≠ 0 := fun m hm => Finset.prod_ne_zero_iff.1 hA2 m hm
  exact branch_clause ED (hCI G hGc hSep) htwo hG.1 hJc' Φ hΦ Nm Dm hND hs h1 hpt hrk hwK hpx hnu h2 hJp hDp h3
    (fun k => Fk k q) h4 h5

/-- **B3.16, both forms with the same index** (corrected chart form with right inverse), from the named inputs -/
theorem graphInput2CR_proof (hU : UnitaryRankBound) (hHol : S3.HolFDeriv)
    (hNZ : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T S3.Rsp G → ChartSep G → ChartNearZeroR MM.T S3.Rsp G)
    (hCI : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T S3.Rsp G → ChartSep G → CentralInput G MM.T) :
    GraphInput2CR := fun MM S3 ED hd => graphChartCR_of hU hHol MM S3 ED hd (hNZ MM S3) (hCI MM S3)

/-- the corrected two-form statement without the right inverse -/
theorem graphInput2C_proof (hU : UnitaryRankBound) (hHol : S3.HolFDeriv)
    (hNZ : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T S3.Rsp G → ChartSep G → ChartNearZeroR MM.T S3.Rsp G)
    (hCI : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T S3.Rsp G → ChartSep G → CentralInput G MM.T) :
    GraphInput2C := fun MM S3 ED hd => by
  obtain ⟨sℓ, h1, h2⟩ := graphInput2CR_proof hU hHol hNZ hCI MM S3 ED hd
  exact ⟨sℓ, h1, h2.toGraphChartC⟩

end S3.G16
