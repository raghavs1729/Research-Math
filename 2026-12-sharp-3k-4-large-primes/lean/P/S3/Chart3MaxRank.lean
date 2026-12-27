import P.S3.Chart2Sep
import P.S3.ChartSecond
import P.S3.Graph16Gen
import P.S3.RankBound

/-!
# S3/Chart3MaxRank — `MaxRankGen` (w2-a7.tex l.198–206): the kernel at `Z_t (y + w)` is `H₀ ⊕ ℂ w`

`Circle.S45.TG.MaxRankGen MM S3` (72426475, P/S45/TanGraphPtAdapt.lean) asks for one
nonzero polynomial `cR` such that at EVERY chart point of `S3.G` (and `w ∈ K`, all `ν_i w ≠ 0`, `cR ≠ 0` at
`(e^t, Z_t (y + w))`) the kernel of `L_t(y + w)` is `H₀ ⊕ ℂ w`.

**Statement finding.** The proof of the source (B3.5 at the point: `ν(K) = ℂ³` and `τ(p, h, l) = ρ det(νp, νh, νl)`
on `K`) needs the product structure of the chart (`ChartSep`, a hypothesis of the own adapter
`graphEigenAll_of`) and a nondegenerate chart point (`NondegPt`: `τ(t)` is nonzero on some triple of `K`). Neither is
given at every chart point of `S3.G` by `S3Data`: `IsFocalChart` does not give `NondegPt` everywhere (B3.5 is generic,
`normalMaps_generic`). Proved here:

* `kernel_eq` (pointwise): at a `NondegPt` chart point of a separated chart, if `rank L_t(y + w) ≥ 2r` and
  `2r = 2k + 2` then `ker L_t(y + w) = H₀ ⊕ ℂ w` (the same proof as `kernel_of_max`; here `ν_i w ≠ 0`);
* `exists_maxRank_poly`: a nonzero polynomial `cR` with `cR(e^t, Z_t x) ≠ 0 ⇒ rank L_t(x) ≥ 2r`
  (a maximal minor of the generic `ω`);
* `maxRankGen_nondeg`: the conclusion verbatim, for every separated focal chart, at its `NondegPt` points;
* **`maxRankGenO_of`**: `MaxRankGenO MM S3` (= `MaxRankGen` with the chart points restricted to an open set `O`
  that contains a chart point; this is the form `GraphEigenAll` consumes) from `Sep S3.G` (= `ChartSepC S3.G`,
  the same body) alone: `O` is a ball around `(0, v₁)`, `v₁` generic (`local_nondeg`).
-/

open Matrix MvPolynomial Module Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.MR

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-! ## the kernel at `y + w` -/

set_option maxHeartbeats 800000 in
/-- at a nondegenerate chart point of a separated chart: `ker L_t(y + w) = H₀ ⊕ ℂ w` once the rank is `≥ 2r` -/
theorem kernel_eq (hG : IsFocalChart T Rsp G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v)
    (Q : GoodPt G T t v) (hc1 : twoR T = twoK T + 2) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ G.Kker T t v) (hν : ∀ i, G.nu t v w i ≠ 0)
    (hrk : twoR T ≤ (T.Lt t (G.y t v + w)).rank) (h : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w := by
  classical
  have hA := alt3_tauExp T t
  set y := G.y t v
  set Ks := LinearMap.ker (T.Lt t y).mulVecLin
  set Kx := LinearMap.ker (T.Lt t (y + w)).mulVecLin
  set νL := nuL G t v
  set H0 := Ks ⊓ LinearMap.ker νL
  have memKs : ∀ h, h ∈ Ks ↔ h ∈ G.Kker T t v := fun h => by
    simp only [Ks, LinearMap.mem_ker, Matrix.mulVecLin_apply, FocalChart.Kker, Set.mem_setOf_eq]
    exact Iff.rfl
  have memKx : ∀ h, tri (T.tauExp t) (y + w) h = 0 → h ∈ Kx := fun h hh => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (tri_eq_zero_iff T t (y + w) h).1 hh
  have memH0 : ∀ h, h ∈ H0 ↔ h ∈ G.H0 T t v := fun h => by
    rw [Submodule.mem_inf, memKs, LinearMap.mem_ker]; exact Iff.rfl
  have hwh : ∀ h ∈ G.Kker T t v, G.nu t v h = 0 → tri (T.tauExp t) w h = 0 := by
    intro h hh h0
    refine LinearMap.ext fun c => ?_
    have e : tri (T.tauExp t) c w h = tri (T.tauExp t) w h c := by rw [hA.h12 w c h, hA.h23 w h c, neg_neg]
    rw [LinearMap.zero_apply, ← e, ← tau3_eq_tri, Q.rel c w hw h hh, det3_eq, h0]
    simp [det3]
  have hfK : finrank ℂ Ks = Fintype.card (Idx m₁ m₂ m₃) - twoK T := finrank_Kker hG hpt
  have hcard := finrank_ker_Lt (T := T) t (y + w)
  have hfx : finrank ℂ Kx + twoR T ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    show finrank ℂ (LinearMap.ker (T.Lt t (y + w)).mulVecLin) + _ ≤ _; omega
  have hcardK := finrank_ker_Lt (T := T) t y
  have hf0 : finrank ℂ H0 + 3 = finrank ℂ Ks := by
    set f := νL.domRestrict Ks
    have hsurj : Function.Surjective f := fun c => by
      obtain ⟨h, hh, hc⟩ := Q.hi c
      exact ⟨⟨h, (memKs h).2 hh⟩, hc⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
    have hmap : (LinearMap.ker f).map Ks.subtype = H0 := by
      ext h
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, H0, Submodule.mem_inf, f,
        LinearMap.domRestrict_apply]
      constructor
      · rintro ⟨⟨h', hh'⟩, h2, rfl⟩; exact ⟨hh', h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h, h1⟩, h2, rfl⟩
    have h2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ks.subtype Ks.injective_subtype (LinearMap.ker f))
    rw [hmap] at h2
    omega
  have hH0x : H0 ≤ Kx := fun h hh => memKx h (by
    rw [map_add, LinearMap.add_apply, (mem_Kker_iff G T t v h).1 ((memKs h).1 hh.1),
      hwh h ((memKs h).1 hh.1) hh.2, add_zero])
  have hwx : w ∈ Kx := memKx w (by
    rw [map_add, LinearMap.add_apply, (mem_Kker_iff G T t v w).1 hw, zero_add]
    exact LinearMap.ext fun c => hA.self12 w c)
  have hwH0 : w ∉ H0 := fun hw0 => hν 0 (by
    have : νL w = 0 := hw0.2
    exact congrFun this 0)
  have hw0 : w ≠ 0 := fun h => hwH0 (h ▸ H0.zero_mem)
  set N := H0 ⊔ Submodule.span ℂ {w}
  have hfN : finrank ℂ N = finrank ℂ H0 + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H0 (Submodule.span ℂ {w})
    have h2 : H0 ⊓ Submodule.span ℂ {w} = ⊥ := by
      rw [eq_bot_iff]
      intro h ⟨hh0, hhw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hhw
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [hc] using H0.smul_mem c⁻¹ hh0) hwH0
    rw [h2, finrank_bot, finrank_span_singleton hw0] at h1
    omega
  have hNx : N ≤ Kx := sup_le hH0x (Submodule.span_le.2 (Set.singleton_subset_iff.2 hwx))
  have hNeq : N = Kx := Submodule.eq_of_le_of_finrank_le hNx (by
    have := Submodule.finrank_mono hNx
    omega)
  have hmem : T.Lt t (y + w) *ᵥ h = 0 ↔ h ∈ N := by
    rw [hNeq, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [hmem, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨a, (memH0 a).1 ha, c, rfl⟩
  · rintro ⟨a, ha, c, rfl⟩
    exact ⟨a, (memH0 a).2 ha, c • w, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w), rfl⟩

/-! ## the rank polynomial -/

/-- a nonzero polynomial whose nonvanishing at `(z, x)`, `z ≠ 0`, forces `rank ω(z, x) ≥ 2r` -/
theorem exists_maxRank_poly (T : Trio m₁ m₂ m₃) :
    ∃ cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cR ≠ 0 ∧ ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 →
      eval (fun o => Option.elim o z x) cR ≠ 0 → twoR T ≤ (contract (T.tauZ z) x).rank := by
  classical
  obtain ⟨r, c, hrc⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (omegaGen T)
  have hR : (omegaGen T).rank = twoR T := rfl
  revert r c hrc
  rw [hR]
  intro r c hrc
  set Δ := ((omegaP T).submatrix r c).det
  refine ⟨Δ, ?_, fun z x hz hev => ?_⟩
  · intro h0
    have h1 : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) Δ =
        ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T) ^ twoR T * ((omegaGen T).submatrix r c).det := by
      rw [show Δ = ((omegaP T).submatrix r c).det from rfl, RingHom.map_det, RingHom.mapMatrix_apply,
        show ((omegaP T).submatrix r c).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) =
          ((omegaP T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))).submatrix r c from rfl,
        map_omegaP, show ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T • omegaGen T).submatrix r c =
          (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T • (omegaGen T).submatrix r c from rfl,
        det_smul, Fintype.card_fin]
    rw [h0, map_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ genPt_none_ne_zero)) hrc h1.symm
  · have hevΔ : eval (fun o => Option.elim o z x) Δ =
        (z ^ Dexp T) ^ twoR T * ((contract (T.tauZ z) x).submatrix r c).det := by
      rw [show Δ = ((omegaP T).submatrix r c).det from rfl, RingHom.map_det, RingHom.mapMatrix_apply,
        show ((omegaP T).submatrix r c).map (eval (fun o => Option.elim o z x)) =
          ((omegaP T).map (eval (fun o => Option.elim o z x))).submatrix r c from rfl,
        map_eval_omegaP T hz x, show (z ^ Dexp T • contract (T.tauZ z) x).submatrix r c =
          z ^ Dexp T • (contract (T.tauZ z) x).submatrix r c from rfl, det_smul, Fintype.card_fin]
    rw [hevΔ] at hev
    exact Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c (right_ne_zero_of_mul hev)

/-- the same at the graph points `(e^t, Z_t x)`, for `L_t(x)` -/
theorem rank_Lt_ge (T : Trio m₁ m₂ m₃) {cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hcR : ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 →
      eval (fun o => Option.elim o z x) cR ≠ 0 → twoR T ≤ (contract (T.tauZ z) x).rank)
    (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (hev : eval (S45.TG.ptZX (Complex.exp t, S45.TG.zt T t x)) cR ≠ 0) :
    twoR T ≤ (T.Lt t x).rank := by
  rw [Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_shift T t),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_shift T t)]
  exact hcR _ _ (Complex.exp_ne_zero t) hev

/-! ## the side fact -/

/-- **`MaxRankGen` at the nondegenerate points of every separated focal chart** -/
theorem maxRankGen_nondeg (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) :
    ∃ cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cR ≠ 0 ∧
      ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T Rsp G → Sep G →
      ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → NondegPt MM.T G t v → w ∈ G.Kker MM.T t v →
        (∀ i, G.nu t v w i ≠ 0) →
        MvPolynomial.eval (S45.TG.ptZX (Complex.exp t, S45.TG.zt MM.T t (G.y t v + w))) cR ≠ 0 →
        ∀ h, MM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w := by
  have hn := nonempty3_of_MM MM
  have hc1 := (G16.pencil_poly_MM Fuchs.unitaryRankBound MM Rsp hR).1
  obtain ⟨cR, hcR0, hcR⟩ := exists_maxRank_poly MM.T
  refine ⟨cR, hcR0, fun G hG hsep t v w hpt hnd hw hν hev h => ?_⟩
  obtain ⟨Q⟩ := exists_goodPt hn hG hsep hpt hnd
  exact kernel_eq hG hpt Q hc1 hw hν (rank_Lt_ge MM.T hcR t _ hev) h

/-- `MaxRankGen` with the chart points restricted to an open set containing a chart point -/
def MaxRankGenO (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧ (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) ∧
  ∃ cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cR ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), (t, v) ∈ O → S3.G.Pt t v → w ∈ S3.G.Kker MM.T t v →
      (∀ i, S3.G.nu t v w i ≠ 0) →
      MvPolynomial.eval (S45.TG.ptZX (Complex.exp t, S45.TG.zt MM.T t (S3.G.y t v + w))) cR ≠ 0 →
      ∀ h, MM.T.Lt t (S3.G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ S3.G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w

/-- an open set of nondegenerate chart points -/
theorem exists_open_nondeg (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧ (∃ tv ∈ O, G.Pt tv.1 tv.2) ∧
      ∀ t v, (t, v) ∈ O → G.Pt t v → NondegPt T G t v := by
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block T hn
  obtain ⟨v₁, hv₁E, hv₁ρ, hA₁⟩ := CZ.exists_generic_v hn hG hc hcA
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (local_nondeg hn hG hJ hcard hv₁ρ hA₁)
  refine ⟨Metric.ball ((0 : ℂ), v₁) δ, Metric.isOpen_ball, ⟨(((δ / 2 : ℝ) : ℂ), v₁), ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact ⟨by linarith, hδ⟩
  · have hmem : (((δ / 2 : ℝ) : ℂ), v₁) ∈ Metric.ball ((0 : ℂ), v₁) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact ⟨by linarith, hδ⟩
    refine (hball _ hmem ?_ hv₁E).1
    show ((δ / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (by linarith : (δ / 2 : ℝ) ≠ 0)
  · intro t v htv hpt
    obtain ⟨-, -, h3, h4, -⟩ := hball _ htv (norm_pos_iff.1 hpt.1) hpt.2.2.1
    exact ⟨_, fun l => (mem_Kker_iff _ _ _ _ _).2 (h3 l), by rw [tau3_eq_tri]; exact h4⟩

/-- **`MaxRankGen`, corrected (on an open set of chart points)**, from the product structure of `S3.G` -/
theorem maxRankGenO_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsep : Sep S3.G) :
    MaxRankGenO MM S3 := by
  obtain ⟨O, hO, hOpt, hnd⟩ := exists_open_nondeg (nonempty3_of_MM MM) S3.hG
  obtain ⟨cR, hcR0, H⟩ := maxRankGen_nondeg MM S3.Rsp S3.hR
  exact ⟨O, hO, hOpt, cR, hcR0, fun t v w htv hpt hw hν hev =>
    H S3.G S3.hG hsep t v w hpt (hnd t v htv hpt) hw hν hev⟩

end S3.MR
