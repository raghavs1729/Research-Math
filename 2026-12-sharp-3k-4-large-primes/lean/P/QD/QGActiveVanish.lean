import P.S3.Mult17GChart
import P.QD.QGSeedFinal
import P.QD.QGBranchRank

/-!
# QD/QGActiveVanish — `QActiveGraphVanish` at every active quarter orbit with a polar pair (all `d ≥ 1`)

Port of `activeGraphVanish_of_rootAll_tan` (P/S3/Mult17GChart.lean:301) to
the quarter trio `QM.T`. Its two parts use the matched minimum only through `MM.T`, the unitary bound and
`nonempty3_of_MM`; they are restated over a trio (`activeChartInputW_trio`, `activeGraphVanishT_of_rootAllW`; bodies
copied, `MM.T` replaced by `T`). At the quarter: unitary bound `QA.quarterUnitaryRankBound`, `bD = bE` (Q16),
`quarter_nonempty3`; `RootAll` at `QM.T` from the proved seed (`q_rootSeedB_proved`, `q_rootAllB_of_rootSeedB`).
The orbit of the graph eigenform is the whole active set `Δ`: it lies in `Δ` (`orbit_subset_active`, with the polar
pair at `quarterU`), and `Δ` lies in one orbit (`IsOrbit`).

Statement finding (as for `QuarterTangentEInputPD`): the result is stated with the premises `∀ s, 1 ≤ ED.d s` and
`PolarAt QM.T S3.Rsp (quarterU ED Δ)` (`QuarterActiveGraphVanishPD`), not for every `IsQuarterActive Δ`.
-/

open Polynomial Circle Matrix Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `RootAll` over a trio (`RootAll MM S3 ED sℓ` is this with `T = MM.T`) -/
def RootAllT {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (ED : EigenData T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G → ChartSep G →
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v → (∀ i, G.nu t v w i ≠ 0) →
      ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
        RootR ED sℓ (GPt.ptOf T t (G.y t v + w)) (Zt T t (h₀ + β • w)) β

/-- `rootAll_of_rootAllB` at the quarter -/
theorem q_rootAll_of_rootAllB {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {sℓ : Fin ED.n} (h : QRootAllB QM S3 ED sℓ) : RootAllT S3 ED sℓ := by
  intro G hG hsep t v w hpt hw hν h₀ h₀H β Y hY hg Q D N hQ hN
  have e := h G hG hsep t v w hpt hw hν 0 Y hY Q D N hQ hN
  rwa [show (fun a => MvPolynomial.eval (GPt.ptOf QM.T t (G.y t v + w)) (Y a)) = Zt QM.T t (h₀ + β • w) from
    funext hg, betaF_eq QM.T G (hν 0) h₀H β] at e

set_option maxHeartbeats 4000000 in
/-- `activeChartInputW_of` over a trio with the unitary bound and three nonempty lists (the proof uses
the matched minimum only through these) -/
theorem activeChartInputW_trio (hHol : HolFDeriv) (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (hn3 : Nonempty3 m₁ m₂ m₃) (S3 : S3Data T) (hb4 : bDs T = bEs T) : ActiveChartInputW S3 := by
  classical
  have hn := hn3
  set G := S3.G
  have hG := S3.hG
  have hprod : FocalProduct G := focalProduct_proof_trio T hUT hn3 S3.Rsp hb4.le G hG
  obtain ⟨c, hc, hpkT⟩ := generic_package_T_trio hHol T hUT hn3 hb4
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
  have hlocR : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - v₁‖ < δL / 2 → (T.Lt t y').rank ≤ twoK T →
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
  have hH : IsFocalChart T S3.Rsp H := isFocalChart_star hn S3.hG hprod hv₁ hlocR hok hδR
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
  have hpt₁ : GPt.ptOf T t₁ (H.y t₁ v₁' + w10) = polarPt q₁ := by
    funext o; rcases o with _ | a
    · show Complex.exp t₁ = polarPt q₁ none
      rw [hexp]; simp [polarPt, polarSubE, s₁]
    · exact (hpol a).symm
  have hbad₁ : MvPolynomial.eval (GPt.ptOf T t₁ (H.y t₁ v₁' + w10)) bad ≠ 0 := by rw [hpt₁]; exact hq₁bad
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
  set P : Polynomial ℂ := lineC bad (Complex.exp t₁) (Zt T t₁ (H.y t₁ v₁' + w10)) (Zt T t₁ k)
  have hPe : ∀ ε : ℂ, P.eval ε = MvPolynomial.eval (GPt.ptOf T t₁ (H.y t₁ v₁' + (w10 + ε • k))) bad := by
    intro ε
    rw [eval_lineC]
    refine congrArg (fun q => MvPolynomial.eval q bad) ?_
    funext o; rcases o with _ | a
    · rfl
    · simp only [ptZX, GPt.ptOf, Option.elim, Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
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
  have hw₁ : w₁ ∈ H.Kker T t₁ v₁' := GoodPt.Kker_add hw₁K (GoodPt.Kker_smul ε hkK)
  have hν₁ : ∀ i, H.nu t₁ v₁' w₁ i ≠ 0 := by
    intro i
    rw [← nuL_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, nuL_apply, nuL_apply, hkν, smul_eq_mul,
      mul_one]
    exact hε.2 i
  have hbadw : MvPolynomial.eval (GPt.ptOf T t₁ (H.y t₁ v₁' + w₁)) bad ≠ 0 := by
    rw [← hPe]; exact hε.1
  -- (S3) the kernel frame through `w₁`
  set b : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (t₁, v₁')
  obtain ⟨hbOm, hprojb⟩ := Om_of_pt hPt₁
  obtain ⟨J, rJ, hrJ, hballOm, hframe⟩ := local_frame hn hH hbOm
  obtain ⟨e₁, he₁⟩ := (hframe b (Metric.mem_ball_self hrJ)).2 w₁ (by rw [hprojb]; exact hw₁)
  set W : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun b' => kapF T hn J H (b', e₁)
  have hbbox : b ∈ _root_.S3.box H := pt_mem_box H hPt₁
  have hpiEb : _root_.S3.GPt.piE b = b := Prod.ext rfl hprojb
  have hWd : DifferentiableAt ℂ W b := by
    have := differentiableAt_kapF hn J hH (x := (b, e₁)) (by rw [show (b, e₁).1 = b from rfl, hpiEb]; exact hbbox)
    exact DifferentiableAt.comp (g := kapF T hn J H) (f := fun b' => (b', e₁)) b this
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hWb : W b = w₁ := he₁.symm
  have hνc : ∀ i, ContinuousAt (fun b' : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.nu b'.1 b'.2 (W b') i) b := fun i =>
    (differentiableAt_nu hHol hH hbbox hWd i).continuousAt
  have hbadc : ContinuousAt (fun b' : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      MvPolynomial.eval (chartPt T H b' (W b')) bad) b := by
    have hcp : ContinuousAt (fun b' : ℂ × (Idx m₁ m₂ m₃ → ℂ) => chartPt T H b' (W b')) b :=
      continuousAt_pi.2 fun o =>
        (differentiableAt_chartPt (zf := id) hH hbbox differentiableAt_id hWd o).continuousAt
    exact (MvPolynomial.continuous_eval bad).continuousAt.comp hcp
  have hevb : ∀ᶠ b' in 𝓝 b, b' ∈ Metric.ball b rJ ∧ (∀ i, H.nu b'.1 b'.2 (W b') i ≠ 0) ∧
      MvPolynomial.eval (chartPt T H b' (W b')) bad ≠ 0 := by
    refine Filter.Eventually.and (Metric.ball_mem_nhds b hrJ) ((eventually_all.2 fun i => (hνc i).eventually_ne ?_).and
      (hbadc.eventually_ne ?_))
    · show H.nu t₁ v₁' (W b) i ≠ 0; rw [hWb]; exact hν₁ i
    · show MvPolynomial.eval (GPt.ptOf T t₁ (H.y t₁ v₁' + W b)) bad ≠ 0; rw [hWb]; exact hbadw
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

set_option maxHeartbeats 2000000 in
/-- `activeGraphVanish_of_rootAllW` over a trio -/
theorem activeGraphVanishT_of_rootAllW {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAllT S3 ED sℓ) (hC : ActiveChartInputW S3) :
    ActiveGraphVanishT S3 ED (orbitFinset ED sℓ) := by
  classical
  obtain ⟨G', hG', hsep', hbad⟩ := hC
  -- basis kernel fields and the uniform presentation
  obtain ⟨⟨dd, hddm⟩, hddint⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    Finset.univ (fun ia : Fin (Module.finrank K (Hgen T)) × Idx m₁ m₂ m₃ => bvec T ia.1 ia.2)
  have hdd0 : dd ≠ 0 := nonZeroDivisors.ne_zero hddm
  choose n hn using fun ia => hddint ia (Finset.mem_univ ia)
  have hnK : ∀ i a, algebraMap _ K (n (i, a)) = algebraMap _ K dd * bvec T i a := fun i a => by
    rw [hn (i, a), Algebra.smul_def]
  set Yb : Fin (Module.finrank K (Hgen T)) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun i a => n (i, a)
  have hYb : ∀ i, PolyKernelField T (Yb i) := fun i => by
    show (fun a => algebraMap _ K (n (i, a))) ∈ Hgen T
    have : (fun a => algebraMap _ K (n (i, a))) = algebraMap _ K dd • bvec T i := by
      funext a; rw [hnK]; rfl
    rw [this]; exact (Hgen T).smul_mem _ (bvec_mem T i)
  obtain ⟨D, hD0, hpres⟩ := exists_param_orbit ED hd sℓ Yb hYb
  obtain ⟨Dbv, hDbv, hbv⟩ := branchValExists ED
  obtain ⟨Dg, hDg, hgood⟩ := generic_goodPt T
  obtain ⟨J, hJ, hdet⟩ := exists_J T
  obtain ⟨t₀, v₀, r, hr, hv₀, hball⟩ := hbad (D * Dbv * Dg * dd) (by simp [hD0, hDbv, hDg, hdd0])
  refine ⟨t₀, v₀, r, hr, hv₀, fun t v ht hv hvr => ?_⟩
  obtain ⟨hbnd, hPt, hyeq, hyH, wc, hwc, hnu, hbadp⟩ := hball t v ht hv hvr
  refine ⟨hbnd.1, hbnd.2.1, hbnd.2.2, fun s hs => ?_⟩
  set p := GPt.ptOf T t (G'.y t v + wc)
  simp only [map_mul] at hbadp
  have hddp : MvPolynomial.eval p dd ≠ 0 := right_ne_zero_of_mul hbadp
  have hDgp : MvPolynomial.eval p Dg ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbadp)
  have hDbvp : MvPolynomial.eval p Dbv ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbadp))
  have hDp : MvPolynomial.eval p D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbadp))
  obtain ⟨-, hbreg, hspan⟩ := hgood p hDgp
  -- `Z_t y` is in the kernel at `p`
  set Zy : Idx m₁ m₂ m₃ → ℂ := Zt T t (G'.y t v)
  have hyK : (T.Lt t (G'.y t v)).mulVec (G'.y t v) = 0 := hyH.1
  have hwK : (T.Lt t (G'.y t v)).mulVec wc = 0 := hwc
  have hyLt : (T.Lt t (G'.y t v + wc)).mulVec (G'.y t v) = 0 := mem_ker_Lt_add T t hyK hwK
  have hZyker : Zy ∈ LinearMap.ker (omegaAt T p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact full_ker_of_Lt T t _ _ hyLt
  obtain ⟨c, hcg⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan hZyker)
  set c₀ := fun i => c i / MvPolynomial.eval p dd
  set Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun a => ∑ i, MvPolynomial.C (c₀ i) * Yb i a
  have hYH : PolyKernelField T Y := by
    show (fun a => algebraMap _ K (Y a)) ∈ Hgen T
    have : (fun a => algebraMap _ K (Y a)) = ∑ i, algebraMap ℂ K (c₀ i) • fun a => algebraMap _ K (Yb i a) := by
      funext a
      simp only [Y, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K, MvPolynomial.algebraMap_eq]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYb i)
  have hnval : ∀ i a, MvPolynomial.eval p (n (i, a)) = MvPolynomial.eval p dd * val p (bvec T i a) := by
    intro i a
    have h1 := regAt_of_frac (p := p) (a := bvec T i a) (n := n (i, a)) (d := dd)
      (by rw [hnK, mul_comm]) hddp
    rw [h1.val_eq]; field_simp
  have hYp : ∀ a, MvPolynomial.eval p (Y a) = Zy a := by
    intro a
    rw [← hcg]
    simp only [Y, Yb, c₀, map_sum, map_mul, MvPolynomial.eval_C, hnval, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, vval]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  -- (R) at `p` and the zero index
  obtain ⟨Q, N, hQ, hN⟩ := hpres c₀
  have hroot := hR G' hG' hsep' t v wc hPt hwc hnu (G'.y t v) hyH 0
  have hYp' : ∀ a, MvPolynomial.eval p (Y a) = Zt T t (G'.y t v + (0 : ℂ) • wc) a := by
    intro a; rw [hYp, zero_smul, add_zero]
  obtain ⟨Lam, hLam⟩ := hbv p hDbvp
  have hprod := rootR_prod hroot Y hYH hYp' Q D N hQ hN Lam hLam
  have h0 := (mul_eq_zero.1 hprod).resolve_left hDp
  obtain ⟨s₀, hs₀Δ, hs₀0⟩ := Finset.prod_eq_zero_iff.1 h0
  have hL0 : ∑ a, Lam s₀ a * MvPolynomial.eval p (Y a) = 0 := by
    simp only [hYp']; rw [← neg_eq_zero, ← zero_sub]; exact hs₀0
  set L : Fin ED.n → ℂ := fun u => ∑ a, Lam u a * MvPolynomial.eval p (Y a)
  have hLY : BranchValYQ ED Y p L := branchValY_of_branchVal ED Y hLam
  -- the twist
  have hs' : s ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hs
  have hs₀ : s₀ ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hs₀Δ
  obtain ⟨σ, hσ⟩ : s₀ ∈ orbitSet ED s := orbit_trans (orbit_symm hs') hs₀
  choose π _ hπ using fun u => perm_global ED hd J hJ hdet σ u
  have hπs : π s = s₀ := eq_of_lam_eq ED fun h hh => by rw [hπ s h hh, hσ h hh]
  refine ⟨Y, hYH, p, L ∘ π, rfl, fun a => ?_, branchValY_twist ED Y σ π (fun u => hπ u _ hYH) hLY, ?_⟩
  · rw [hYp, ← hyeq]; rfl
  · show L (π s) = 0
    rw [hπs]; exact hL0

end S3.M17

namespace Circle.QD

/-- **named input, corrected form**: `QActiveGraphVanish` at every active quarter orbit with a polar pair at
`quarterU` and all `d ≥ 1` -/
def QuarterActiveGraphVanishPD : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsQuarterActive QM S3 ED Δ →
    _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ) → _root_.S3.QActiveGraphVanish QM S3 ED Δ

/-- the active set is the orbit of the graph eigenform -/
theorem q_active_eq_orbit {m₁ m₂ m₃ : ℕ} {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    {sℓ : Fin ED.n} (hG : _root_.S3.O15.GraphPolar QM.T S3.Rsp ED sℓ) : Δ = _root_.S3.O15.orbitFinset ED sℓ := by
  have hsub : _root_.S3.O15.orbitSet ED sℓ ⊆ ↑Δ := by
    rw [← hΔ.2.2.2.1]; exact S45.TG.orbit_subset_active ED hG (quarterU_le_Hgen ED Δ) hpol
  have hℓ : sℓ ∈ Δ := hsub (_root_.S3.O15.mem_orbitSet_self ED sℓ)
  ext s
  rw [← Finset.mem_coe, ← Finset.mem_coe, _root_.S3.O15.coe_orbitFinset]
  exact ⟨fun hs => hΔ.1.2 sℓ hℓ s hs, fun hs => hsub hs⟩

/-- **`QuarterActiveGraphVanishPD`**, proved -/
theorem quarterActiveGraphVanishPD : QuarterActiveGraphVanishPD := by
  intro m₁ m₂ m₃ QM S3 ED Δ hd hΔ hpol
  have hn := quarter_nonempty3 QM
  obtain ⟨sℓ, hG⟩ := _root_.S3.G16.graphPolar_exists QM.T hn (QA.quarterUnitaryRankBound QM) S3.Rsp S3.hR ED
  have hRS := _root_.S3.GPt.q_rootSeedB_proved S45.AlgBranch.holFDeriv gpt_branchValExists QM S3 ED hd
    (quarter_twoK_lt_rank QM) sℓ hG fun _ hG' _ => _root_.S3.CZ.chartNearZero_of hn hG'
  have hR := _root_.S3.M17.q_rootAll_of_rootAllB
    (_root_.S3.GPt.q_rootAllB_of_rootSeedB S45.AlgBranch.holFDeriv QM S3 ED sℓ hRS)
  have hC := _root_.S3.M17.activeChartInputW_trio S45.AlgBranch.holFDeriv QM.T (QA.quarterUnitaryRankBound QM) hn S3
    (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)
  rw [q_active_eq_orbit hΔ hpol hG]
  exact _root_.S3.M17.activeGraphVanishT_of_rootAllW hd hR hC

/-- **`QuarterTangentEInputPD`, proved** (compiles, standard axioms) -/
theorem quarterTangentEPD_proved : QuarterTangentEInputPD := by
  intro m₁ m₂ m₃ QM S3 ED Δ hd hΔ hpol
  have hT := q_tangentGraph_polar hΔ hpol fun S3' _ _ =>
    quarterSeed_proved gpt_branchValExists QM (quarter_twoK_lt_rank QM) S3' ED hd
  exact quarter_tangentE_at QM S3 ED Δ hΔ hT
    (_root_.S3.q_activeGraphInput_proof QM S3 ED Δ (quarterActiveGraphVanishPD QM S3 ED Δ hd hΔ hpol))
    (quarterPolarE_at hpol)

end Circle.QD
