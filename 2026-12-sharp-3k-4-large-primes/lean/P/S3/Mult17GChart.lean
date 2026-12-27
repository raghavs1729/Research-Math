import P.S3.TanPkg
import P.S3.Chart0MainR
import P.S3.GraphPtContC
import P.S3.Mult17GActiveW
import P.S3.Graph16Gen

/-!
# S3/Mult17GChart — the weak chart input `ActiveChartInputW` (for D2)

`activeChartInputW_of` (hypotheses of the tangency proof's set-up: `HolFDeriv`, `UnitaryRankBound`, `StripTheorem`,
claim (4) `bDs = bEs`): the chart `H = G.star v₁ δs` (separation, same graph as `S3.G` near `v₁`, good points on a
sub-chart, `y ∈ H₀`); for a nonzero polynomial `bad`:
* (S1) `polarSubE_ne_zero`: the polar substitution is injective on polynomials (it is onto `{z ≠ 1}`);
* (S2) a point `q₁` of the chart near `s = 0` (`_root_.S3.CZ.chartNearZero_of`) with `s ≠ 0` and `bad(polarPt q₁) ≠ 0`,
  i.e. `(t₁, v₁', w10)` with `w10 ∈ K` and `bad(e^{t₁}, Z_{t₁}(y + w10)) ≠ 0`;
* a correction `w₁ = w10 + εk` (`ν(k) = (1,1,1)`) with all `ν_i(w₁) ≠ 0` and still `bad ≠ 0` (finitely many bad `ε`);
* (S3) the kernel frame `κ_J(t, v) e₁` through `w₁` (`S3.GPt.local_frame`) keeps `w ∈ K`, `ν_i(w) ≠ 0` and
  `bad ≠ 0` on a ball of `(t, v)` (continuity).
-/

open Polynomial Circle Matrix Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- a polynomial vanishing on a nonempty open set is zero -/
theorem eq_zero_of_open' {ι : Type*} [Fintype ι] (D : MvPolynomial ι ℂ) (U : Set (ι → ℂ)) (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ p ∈ U, MvPolynomial.eval p D = 0) : D = 0 := by
  by_contra hD
  obtain ⟨p, hp, hpD⟩ := exists_eval_ne_zero_of_open D hD U hU hne
  exact hpD (h p hp)

theorem eval_polarPt (q : SV m₁ m₂ m₃ → ℂ) (bad : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval q (polarSubE bad) = MvPolynomial.eval (polarPt q) bad := by
  have e : polarSubE bad = MvPolynomial.aeval (fun o => polarSubE (MvPolynomial.X o)) bad := by
    conv_lhs => rw [MvPolynomial.aeval_unique (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    rfl
  rw [e, eval_aeval_q]
  rfl

/-- **(S1) the polar substitution is injective** -/
theorem polarSubE_ne_zero {bad : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hbad : bad ≠ 0) : polarSubE bad ≠ 0 := by
  classical
  intro h0
  apply hbad
  refine eq_zero_of_open' bad {P | P none ≠ 1} (isOpen_ne_fun (continuous_apply none) continuous_const)
    ⟨fun _ => 0, by simp⟩ fun P hP => ?_
  have hs : P none - 1 ≠ 0 := sub_ne_zero.2 hP
  set q : SV m₁ m₂ m₃ → ℂ := fun o => match o with
    | none => P none - 1
    | some (Sum.inl a) => P (some a)
    | some (Sum.inr l) => (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), P (some b)) /
        (P none - 1)
  have hq : polarPt q = P := by
    funext o
    rcases o with _ | a
    · simp [polarPt, polarSubE, q]
    · simp only [polarPt, polarSubE, MvPolynomial.aeval_X, map_add, map_mul, map_sub, map_sum,
        MvPolynomial.eval_X, MvPolynomial.eval_C, q]
      field_simp
      ring
  rw [← hq, ← eval_polarPt, h0, map_zero]

set_option maxHeartbeats 4000000 in
/-- **the weak chart input**, from the tangency set-up -/
theorem activeChartInputW_of (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T) : ActiveChartInputW S3 := by
  classical
  have hn := nonempty3_of_MM MM
  set G := S3.G
  have hG := S3.hG
  have hprod : FocalProduct G := focalProduct_proof hU MM S3.Rsp hb4.le G hG
  obtain ⟨c, hc, hpkT⟩ := generic_package_T hHol hU hstrip MM hb4
  obtain ⟨hv₀, hε, hρ, -, -, -, δL, hδL, hloc⟩ := hG
  set ρ' := min (G.ρ / 2) (δL / 2)
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < ρ' := by
    have hd := dense_eval_ne_zero hc
    have hcont : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => Fuchs.projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < ρ'} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < ρ'
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hρ'⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hx1 : ‖v₁ - G.v₀‖ < G.ρ / 2 := lt_of_lt_of_le hxv (min_le_left _ _)
  have hx2 : ‖v₁ - G.v₀‖ < δL / 2 := lt_of_lt_of_le hxv (min_le_right _ _)
  have hlocR : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < δL / 2 → (MM.T.Lt t y').rank ≤ twoK MM.T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v := by
    intro t y' ht0 ht hy hr
    refine hloc t y' ht0 ht ?_ hr
    calc ‖y' - G.v₀‖ = ‖(y' - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
      _ ≤ ‖y' - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < δL := by linarith
  set δs := min G.ε (min (G.ρ / 4) (δL / 2))
  have hδs : 0 < δs := lt_min hε (lt_min (by linarith) (by linarith))
  have hok : StarOK G v₁ δs := ⟨hv₁, hδs, min_le_left _ _, by
    have : δs ≤ G.ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith⟩
  have hδR : δs ≤ δL / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set H := G.star v₁ δs
  have hH : IsFocalChart MM.T S3.Rsp H := isFocalChart_star hn S3.hG hprod hv₁ hlocR hok hδR
  have hsepH : Sep H := sep_star G v₁ δs
  obtain ⟨δ₀, hδ₀, hpk⟩ := hpkT S3.Rsp H hH hsepH x hx (by
    show ‖projE' x - v₁‖ < δs
    rw [sub_self, norm_zero]; exact hδs)
  refine ⟨H, hH, hsepH, fun bad hbad => ?_⟩
  set δ₁ := min δ₀ δs / 4
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁0 : δ₁ ≤ δ₀ / 4 := by simp only [δ₁]; gcongr; exact min_le_left _ _
  have hδ₁s : δ₁ ≤ δs / 4 := by simp only [δ₁]; gcongr; exact min_le_right _ _
  -- (S2) the chart near `s = 0`
  obtain ⟨cN, hcN, HN⟩ := _root_.S3.CZ.chartNearZero_of hn hH
  obtain ⟨vt, hvtc, hvtw⟩ : ∃ vt, MvPolynomial.eval vt cN ≠ 0 ∧ ‖wOf vt - v₁‖ < δ₁ := by
    have hd := dense_eval_ne_zero hcN
    have hcont : Continuous (fun vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ => wOf vt) :=
      continuous_pi fun a => MvPolynomial.continuous_eval _
    have ho : IsOpen {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ | ‖wOf vt - v₁‖ < δ₁} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    obtain ⟨vt, hvt, hvt'⟩ := hd.inter_open_nonempty _ ho ⟨Sum.elim v₁ 0, by
      show ‖wOf (Sum.elim v₁ 0) - v₁‖ < δ₁
      have hl : ∀ l, listSum l v₁ = 0 := fun l => by
        have := hv₁; simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at this; exact this l
      rw [wOf_of_mem hl, sub_self, norm_zero]; exact hδ₁⟩
    exact ⟨vt, hvt', hvt⟩
  have hvtρ : ‖wOf vt - H.v₀‖ < H.ρ := by
    show ‖wOf vt - v₁‖ < δs; linarith
  obtain ⟨N, hN, vc, wc, βc, hvcd, hwcd, -, hvc0, -, -, HNq⟩ := HN vt hvtc hvtρ
  set q₀ := baseQ vt
  have hvcc : ContinuousAt vc q₀ := (hvcd.differentiableAt hN).continuousAt
  have hsc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => q none) q₀ := (continuous_apply none).continuousAt
  have hq₀n : q₀ none = 0 := rfl
  have hlogc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => Complex.log (1 + q none)) q₀ := by
    have h1 : ContinuousAt Complex.log ((fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) q₀) := by
      show ContinuousAt Complex.log (1 + q₀ none)
      rw [hq₀n, add_zero]
      exact continuousAt_clog Complex.one_mem_slitPlane
    exact ContinuousAt.comp (g := Complex.log) (f := fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) h1
      (continuousAt_const.add hsc)
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ N ∧ ‖q none‖ < 1 ∧ ‖Complex.log (1 + q none)‖ < δ₁ ∧ ‖vc q - wOf vt‖ < δ₁ := by
    have e2 : ∀ᶠ q in 𝓝 q₀, ‖q none‖ < 1 :=
      hsc.norm.eventually_lt continuousAt_const (by rw [hq₀n, norm_zero]; exact one_pos)
    have e3 : ∀ᶠ q in 𝓝 q₀, ‖Complex.log (1 + q none)‖ < δ₁ :=
      hlogc.norm.eventually_lt continuousAt_const (by
        show ‖Complex.log (1 + q₀ none)‖ < δ₁
        rw [hq₀n, add_zero, Complex.log_one, norm_zero]; exact hδ₁)
    have e4 : ∀ᶠ q in 𝓝 q₀, ‖vc q - wOf vt‖ < δ₁ :=
      (hvcc.sub continuousAt_const).norm.eventually_lt continuousAt_const
        (by show ‖vc q₀ - wOf vt‖ < δ₁; rw [hvc0, sub_self, norm_zero]; exact hδ₁)
    filter_upwards [hN, e2, e3, e4] with q h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨O, hOsub, hOo, hq₀O⟩ := eventually_nhds_iff.1 hev
  set O' := O ∩ {q : SV m₁ m₂ m₃ → ℂ | q none ≠ 0}
  have hO'o : IsOpen O' := hOo.inter (isOpen_ne_fun (continuous_apply none) continuous_const)
  have hO'ne : O'.Nonempty := by
    -- points `q₀ + σ e_none` with small `σ ≠ 0`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo q₀ hq₀O
    refine ⟨Function.update q₀ none (ε / 2), hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro o
      rcases o with _ | a
      · simp [hq₀n, abs_of_pos hε]; linarith
      · simp [hε]
    · show Function.update q₀ none (ε / 2 : ℂ) none ≠ 0
      simp; exact hε.ne'
  obtain ⟨q₁, ⟨hq₁O, hq₁s⟩, hq₁bad⟩ := exists_eval_ne_zero_of_open _ (polarSubE_ne_zero hbad) O' hO'o hO'ne
  rw [eval_polarPt] at hq₁bad
  obtain ⟨hq₁N, hq₁1, hq₁log, hq₁vc⟩ := hOsub q₁ hq₁O
  obtain ⟨hPt₁, hw₁K, hpol, -⟩ := HNq q₁ hq₁N hq₁s
  set s₁ := q₁ none
  set t₁ := Complex.log (1 + s₁)
  set v₁' := vc q₁
  set w10 := wc q₁
  have h1s : (1 : ℂ) + s₁ ≠ 0 := by
    intro h; have : s₁ = -1 := by linear_combination h
    rw [this] at hq₁1; simp at hq₁1
  have hexp : Complex.exp t₁ = 1 + s₁ := Complex.exp_log h1s
  have ht₁0 : t₁ ≠ 0 := by
    intro h; apply hq₁s; have := hexp; rw [h, Complex.exp_zero] at this; linear_combination -this
  have hpt₁ : ptOf MM.T t₁ (H.y t₁ v₁' + w10) = polarPt q₁ := by
    funext o; rcases o with _ | a
    · show Complex.exp t₁ = polarPt q₁ none
      rw [hexp]; simp [polarPt, polarSubE, s₁]
    · exact (hpol a).symm
  have hbad₁ : MvPolynomial.eval (ptOf MM.T t₁ (H.y t₁ v₁' + w10)) bad ≠ 0 := by rw [hpt₁]; exact hq₁bad
  -- the sub-chart point
  have hv₁'v₁ : ‖v₁' - v₁‖ < 2 * δ₁ := by
    calc ‖v₁' - v₁‖ = ‖(v₁' - wOf vt) + (wOf vt - v₁)‖ := by congr 1; abel
      _ ≤ ‖v₁' - wOf vt‖ + ‖wOf vt - v₁‖ := norm_add_le _ _
      _ < 2 * δ₁ := by linarith
  have hsub₁ : (H.sub v₁ δ₀).Pt t₁ v₁' :=
    ⟨norm_pos_iff.2 ht₁0, by show ‖t₁‖ < δ₀; linarith, hPt₁.2.2.1, by show ‖v₁' - v₁‖ < δ₀; linarith⟩
  obtain ⟨-, Q₁, -⟩ := hpk t₁ v₁' hsub₁
  -- the correction `w₁ = w10 + ε k`
  obtain ⟨k, hkK, hkν⟩ := Q₁.hi (fun _ => 1)
  set P : Polynomial ℂ := lineC bad (Complex.exp t₁) (Zt MM.T t₁ (H.y t₁ v₁' + w10)) (Zt MM.T t₁ k)
  have hPe : ∀ ε : ℂ, P.eval ε = MvPolynomial.eval (ptOf MM.T t₁ (H.y t₁ v₁' + (w10 + ε • k))) bad := by
    intro ε
    rw [eval_lineC]
    refine congrArg (fun q => MvPolynomial.eval q bad) ?_
    funext o; rcases o with _ | a
    · rfl
    · simp only [ptZX, ptOf, Option.elim, Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hP0 : P ≠ 0 := by
    intro h; apply hbad₁
    have := hPe 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact this.symm
  have hfin : ({ε : ℂ | P.IsRoot ε} ∪ ⋃ i : Fin 3, {ε : ℂ | H.nu t₁ v₁' w10 i + ε = 0}).Finite := by
    refine Set.Finite.union ?_ (Set.finite_iUnion fun i => ?_)
    · exact (P.roots.toFinset.finite_toSet).subset fun ε hε => by
        simpa [Multiset.mem_toFinset, mem_roots hP0] using hε
    · refine Set.Subsingleton.finite fun a ha b hb => ?_
      simp only [Set.mem_setOf_eq] at ha hb; linear_combination ha - hb
  obtain ⟨ε, hε⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists] at hε
  set w₁ := w10 + ε • k
  have hw₁ : w₁ ∈ H.Kker MM.T t₁ v₁' := GoodPt.Kker_add hw₁K (GoodPt.Kker_smul ε hkK)
  have hν₁ : ∀ i, H.nu t₁ v₁' w₁ i ≠ 0 := by
    intro i
    rw [← nuL_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, nuL_apply, nuL_apply, hkν, smul_eq_mul,
      mul_one]
    exact hε.2 i
  have hbadw : MvPolynomial.eval (ptOf MM.T t₁ (H.y t₁ v₁' + w₁)) bad ≠ 0 := by
    rw [← hPe]; exact hε.1
  -- (S3) the kernel frame through `w₁`
  set b : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (t₁, v₁')
  obtain ⟨hbOm, hprojb⟩ := Om_of_pt hPt₁
  obtain ⟨J, rJ, hrJ, hballOm, hframe⟩ := local_frame hn hH hbOm
  obtain ⟨e₁, he₁⟩ := (hframe b (Metric.mem_ball_self hrJ)).2 w₁ (by rw [hprojb]; exact hw₁)
  set W : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun b' => kapF MM.T hn J H (b', e₁)
  have hbbox : b ∈ _root_.S3.box H := pt_mem_box H hPt₁
  have hpiEb : _root_.S3.GPt.piE b = b := Prod.ext rfl hprojb
  have hWd : DifferentiableAt ℂ W b := by
    have := differentiableAt_kapF hn J hH (x := (b, e₁)) (by rw [show (b, e₁).1 = b from rfl, hpiEb]; exact hbbox)
    exact DifferentiableAt.comp (g := kapF MM.T hn J H) (f := fun b' => (b', e₁)) b this
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hWb : W b = w₁ := he₁.symm
  have hνc : ∀ i, ContinuousAt (fun b' : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.nu b'.1 b'.2 (W b') i) b := fun i =>
    (differentiableAt_nu hHol hH hbbox hWd i).continuousAt
  have hbadc : ContinuousAt (fun b' : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      MvPolynomial.eval (chartPt MM.T H b' (W b')) bad) b := by
    have hcp : ContinuousAt (fun b' : ℂ × (Idx m₁ m₂ m₃ → ℂ) => chartPt MM.T H b' (W b')) b :=
      continuousAt_pi.2 fun o =>
        (differentiableAt_chartPt (zf := id) hH hbbox differentiableAt_id hWd o).continuousAt
    exact (MvPolynomial.continuous_eval bad).continuousAt.comp hcp
  have hevb : ∀ᶠ b' in 𝓝 b, b' ∈ Metric.ball b rJ ∧ (∀ i, H.nu b'.1 b'.2 (W b') i ≠ 0) ∧
      MvPolynomial.eval (chartPt MM.T H b' (W b')) bad ≠ 0 := by
    refine Filter.Eventually.and (Metric.ball_mem_nhds b hrJ) ((eventually_all.2 fun i => (hνc i).eventually_ne ?_).and
      (hbadc.eventually_ne ?_))
    · show H.nu t₁ v₁' (W b) i ≠ 0; rw [hWb]; exact hν₁ i
    · show MvPolynomial.eval (ptOf MM.T t₁ (H.y t₁ v₁' + W b)) bad ≠ 0; rw [hWb]; exact hbadw
  obtain ⟨r₀, hr₀, hr₀b⟩ := Metric.eventually_nhds_iff.1 hevb
  set r := min r₀ (min (‖t₁‖ / 2) δ₁)
  have ht₁pos : 0 < ‖t₁‖ := norm_pos_iff.2 ht₁0
  have hr : 0 < r := lt_min hr₀ (lt_min (by linarith) hδ₁)
  refine ⟨t₁, v₁', r, hr, hPt₁.2.2.1, fun t v ht hv hvr => ?_⟩
  have hr1 : r ≤ r₀ := min_le_left _ _
  have hr2 : r ≤ ‖t₁‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hdist : dist (t, v) b < r₀ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hbJ, hνv, hbadv⟩ := hr₀b hdist
  -- bounds
  have ht0 : 0 < ‖t‖ := by
    have : ‖t₁‖ ≤ ‖t‖ + ‖t - t₁‖ := by
      calc ‖t₁‖ = ‖t - (t - t₁)‖ := by congr 1; abel
        _ ≤ ‖t‖ + ‖t - t₁‖ := norm_sub_le _ _
    linarith
  have htδ : ‖t‖ < 2 * δ₁ := by
    have : ‖t‖ ≤ ‖t₁‖ + ‖t - t₁‖ := by
      calc ‖t‖ = ‖t₁ + (t - t₁)‖ := by congr 1; abel
        _ ≤ ‖t₁‖ + ‖t - t₁‖ := norm_add_le _ _
    have : ‖t₁‖ < δ₁ := hq₁log
    linarith
  have hvv₁ : ‖v - v₁‖ < 3 * δ₁ := by
    calc ‖v - v₁‖ = ‖(v - v₁') + (v₁' - v₁)‖ := by congr 1; abel
      _ ≤ ‖v - v₁'‖ + ‖v₁' - v₁‖ := norm_add_le _ _
      _ < 3 * δ₁ := by linarith
  have hsub : (H.sub v₁ δ₀).Pt t v := ⟨ht0, by show ‖t‖ < δ₀; linarith, hv, by show ‖v - v₁‖ < δ₀; linarith⟩
  obtain ⟨hPt, Q, -⟩ := hpk t v hsub
  have hts : ‖t‖ < δs := by linarith
  have hvs : ‖v - v₁‖ < δs := by linarith
  refine ⟨⟨ht0, lt_of_lt_of_le hts hok.hδε, hok.ball' hvs⟩, hPt, hok.y_eq hprod hts hv hvs,
    ⟨Q.y_mem_K, Q.νy⟩, W (t, v), ?_, hνv, hbadv⟩
  have := (hframe (t, v) hbJ).1 e₁
  rwa [projE'_of_mem hv] at this

/-- **D2 from `RootAll` and the tangency set-up**: `S3.ActiveGraphVanish` (verbatim copy) for the orbit of the graph
eigenform -/
theorem activeGraphVanish_of_rootAll_tan (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} (hb4 : bDs MM.T = bEs MM.T) {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAll MM S3 ED sℓ) :
    ActiveGraphVanishQ MM S3 ED (orbitFinset ED sℓ) :=
  activeGraphVanish_of_rootAllW hd hR (activeChartInputW_of hHol hU hstrip MM S3 hb4)

end S3.M17
