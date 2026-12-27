import P.S45.CIActGlue
import P.S45.CIActTwo
import P.S45.CIActCover
import P.S45.ChartTrio

/-!
# S45/CIActPt — gap_Act with (A4) restated POINTWISE on the `Ω` of the cover points

(A4) at the points `chartPt a` of the specialization only, where the graph form is
proved (`actCover_proof2`), so that neither `GraphPt` nor `PtMultGen` is needed.

* `PlanePtAt ED sℓ F a`: the two pointwise hypotheses of `Iso3.plane_at` at `a` (`d = 1` scalar on the joint
  space of an orbit member, `w2-a7.tex` l.253–258; one line per list, l.260–264), for every system of values.
* `ActPlanePtPiece MM S3d ED` (**the new gap_Act**): `PlanePtAt` at every `a` with `GoodPt` and `chartPt a ∈ Sp.V`,
  at every point of every `CoverSpec`.
* `chartActive_of_omegaPt`: `ChartActive` from `PlanePtAt` and the graph form on `Ω` (A5 + the two/loop).
* `chartInputs_circle_pt`: the chart inputs at `sℓ` from `IsPositiveActive` and `ActPlanePtPiece` alone.
* **`PlanePtTrio`** (argument, : ONE statement over the chart trio, for the circle and the quarter): the plane
  hypotheses at a point `chartPt a` of a specialization (with its `ActPtData`), with `GoodPt`, `d = 1` on the orbit,
  and the graph form of a member of the orbit at the point. `chartInputs_circle_trio`: the chart inputs from
  `IsPositiveActive` and `PlanePtTrio` (the circle instance, at `MM.T` with `ChartTrio.ofMM`).
-/

open Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the pointwise hypotheses of `Iso3.plane_at` at `a` -/
def PlanePtAt {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
    {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (ED : EigenData T)
    (sℓ : Fin ED.n) (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) : Prop :=
  (∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam →
      ∀ s ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s) →
        ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u) ∧
    ∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam →
      ∀ s ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s) →
        ∀ i, ∃ e : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v, ∀ p ∈ F.chartTri.L i,
          ∀ x ∈ F.chartTri.JointSp a μ ψ,
            (∀ w ∈ F.chartTri.JointSp a μ ψ, F.chartTri.ω (p - x) w = 0) → ∃ c : ℂ, x = c • e

variable (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (ED : EigenData MM.T)

/-- **(A4), pointwise on the cover** (the new gap_Act): at every point `p` of every `CoverSpec`, for every
`ChartTriFacts` at `(tt p, vv p)` and every `a` with `GoodPt` and `chartPt a ∈ Sp.V`, the plane hypotheses hold for
the members of the orbit of the chart's graph eigenform -/
def ActPlanePtPiece : Prop :=
  ∀ (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ), (∀ G sℓ, cZ G sℓ ≠ 0) →
  ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (C : CoverSpec MM S3d ED cZ Dx),
  ∀ p ∈ C.Sp.V, ∀ (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
    PtFacts C.G MM.T (C.C.tt p) (C.C.vv p) ρ →
    ∀ (F : ChartTriFacts C.G MM.T (C.C.tt p) (C.C.vv p) ρ vs A) (a : Fin 3 → ℂ),
      Iso3.GoodPt C.G MM.T (C.C.tt p) (C.C.vv p) (Iso3.wOf vs a) →
      Iso3.chartPt C.G MM.T (C.C.tt p) (C.C.vv p) vs a ∈ C.Sp.V → PlanePtAt ED C.sℓ' F a

variable {MM S3d ED}

set_option maxHeartbeats 1600000 in
/-- **`ChartActive` at chart points carrying an `Ω`**, from the pointwise plane hypotheses on `Ω` and (A5) -/
theorem chartActive_of_omegaPt {Δ : Finset (Fin ED.n)} (hA5 : ActTwoPiece MM ED Δ) (sℓ : Fin ED.n)
    (hsΔ : sℓ ∈ Δ) (G : FocalChart m₁ m₂ m₃) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F cZ (Iso3.rot θ a)) →
        (∀ a ∈ Ω, PlanePtAt ED sℓ F a) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F := by
  obtain ⟨cO, hcO, N, Y, hY, hO⟩ := hA5 sℓ hsΔ
  obtain ⟨cC, hcC, hC⟩ := Iso3.ptComplete ED G
  obtain ⟨cL, hcL, hloop⟩ := Iso3.loop_of sℓ (pathBranch m₁ m₂ m₃) (Iso3.ptDistinct ED) (Iso3.ptComplete ED G)
  refine ⟨cL * (cO * cC), mul_ne_zero hcL (mul_ne_zero hcO hcC),
    fun t v ρ vs A F PF hPt Ω hΩ hne hgood hpl hgr => ⟨Ω, hΩ, hne, fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h := (hgood a ha 0 (by simp)).1
    rwa [Iso3.rot_zero] at h
  have hA : Iso3.GoodA F (cL * (cO * cC)) a := by
    have h := hgood a ha 0 (by simp)
    rwa [Iso3.rot_zero] at h
  have hGP := Iso3.goodPt_of_goodA F PF hPt hA
  obtain ⟨Lam, hLam, hGr⟩ := hgr a ha
  have hAO := hA.mul_right.mul_left
  have hAC := hA.mul_right.mul_right
  refine ⟨Iso3.Act ED sℓ F a, fun μ ψ hAct => Iso3.plane_at F a (hpl a ha).1 (hpl a ha).2 μ ψ hAct, ?_,
    hloop t v ρ vs A F PF hPt (cO * cC) a (hgood a ha)⟩
  exact Iso3.two_at F a hGP hY Lam hLam (hC t v ρ vs A F PF a hGP hAC.2.1 Lam hLam)
    (hO _ hAO.2.1 Lam hLam).1 (hO _ hAO.2.1 Lam hLam).2 hGr

set_option maxHeartbeats 1600000 in
/-- **the chart inputs (N), (C), (L), (Sub) at the distinguished eigenform**, from `IsPositiveActive` and the
pointwise (A4) on the cover (`ActPlanePtPiece`) alone -/
theorem chartInputs_circle_pt (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3d ED Δ) (h4 : ActPlanePtPiece MM S3d ED)
    (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  classical
  have hA5 := actTwo_of_posActive hd hΔ
  have key : ∀ (G : FocalChart m₁ m₂ m₃) (s : Fin ED.n), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      (s ∈ Δ → ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F c (Iso3.rot θ a)) →
        (∀ a ∈ Ω, PlanePtAt ED s F a) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED s, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F) := by
    intro G s
    by_cases h : s ∈ Δ
    · obtain ⟨c, hc, H⟩ := chartActive_of_omegaPt hA5 s h G
      exact ⟨c, hc, fun _ => H⟩
    · exact ⟨1, one_ne_zero, fun h' => absurd h' h⟩
  choose cZ hcZ hact using key
  obtain ⟨C⟩ := exists_coverSpec hHol hU hstrip MM S3d hb4 ED hd Dx hDx cZ hcZ
  set CC := C.C.toCover (fun t v h => h.1.1) C.hV C.hKW with hCC
  have hAct : ∀ p ∈ C.Sp.V, ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (CF : ChartTriFacts C.G MM.T (CC.tt p) (CC.vv p) ρ' vs A),
      ChartActive CF := by
    intro p hp
    obtain ⟨ρ, vs, A, PF, F, Ω, hΩ, hne, hgood, hin, hgr⟩ := actCover_proof2 MM S3d ED cZ hcZ Dx C p hp
    have hPt := C.C.hPt p (C.hV hp)
    refine ⟨ρ, vs, A, F, hact C.G C.sℓ' (hsubΔ _ C.hP (_root_.S3.O15.mem_orbitSet_self ED C.sℓ'))
      _ _ ρ vs A F PF hPt Ω hΩ hne hgood (fun a ha => ?_) hgr⟩
    have hA : Iso3.GoodA F (cZ C.G C.sℓ') a := by
      have h := hgood a ha 0 (by simp)
      rwa [Iso3.rot_zero] at h
    exact h4 cZ hcZ Dx C p hp ρ vs A PF F a (Iso3.goodPt_of_goodA F PF hPt hA) (hin a ha)
  have HC := HC_of_cover_active C.Sp C.D.rt C.D.b C.D.hb C.s₀ C.J CC (fun p hp => C.C.hwK p (C.hV hp))
    (fun p hp => C.C.hker p (C.hV hp)) hAct
  have h₀ := chartInputs_of_spec C.Sp C.hcl C.hSD C.e C.he C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hzi C.s₀ C.hci
    (HN_of_cover C.Sp (C.D.b C.s₀) (C.D.hb C.s₀) CC) C.HSub C.HLog HC
  exact chartInputs_conj hDx horb (hsubΔ _ C.hP C.hs₀) hℓ h₀

/-- **(A4) over the chart trio, pointwise** (the new gap_Act, for the circle and the quarter): at a point
`chartPt a` of a specialization `Sp` carrying the eigenform data `D`, with `GoodPt`, `d = 1` on the orbit of `sℓ`
and the graph form of a member of the orbit at the point, the plane hypotheses of `Iso3.plane_at` hold
(`w2-a7.tex` l.253–264) -/
def PlanePtTrio : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), ChartTrio T → ∀ (ED : EigenData T) (sℓ : Fin ED.n),
    (∀ s ∈ _root_.S3.O15.orbitSet ED sℓ, ED.d s = 1) →
    ∀ {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f), ActPtData ED f →
    ∀ (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)), PtFacts G T t v ρ →
    ∀ (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ), Iso3.GoodPt G T t v (Iso3.wOf vs a) →
      Iso3.chartPt G T t v vs a ∈ Sp.V →
      (∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam ∧
        ∃ s₀ ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
          ∑ i, Lam s₀ i * S3.G16.Zt T t (h₀ + β • Iso3.wOf vs a) i = β) →
      PlanePtAt ED sℓ F a

set_option maxHeartbeats 1600000 in
/-- **the chart inputs at the distinguished eigenform from `IsPositiveActive` and the trio form of (A4)** -/
theorem chartInputs_circle_trio (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3d ED Δ) (h4 : PlanePtTrio)
    (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  classical
  have hA5 := actTwo_of_posActive hd hΔ
  have hd1 : ∀ s ∈ Δ, ED.d s = 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hΔ; exact h
  have key : ∀ (G : FocalChart m₁ m₂ m₃) (s : Fin ED.n), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      (s ∈ Δ → ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F c (Iso3.rot θ a)) →
        (∀ a ∈ Ω, PlanePtAt ED s F a) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED s, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F) := by
    intro G s
    by_cases h : s ∈ Δ
    · obtain ⟨c, hc, H⟩ := chartActive_of_omegaPt hA5 s h G
      exact ⟨c, hc, fun _ => H⟩
    · exact ⟨1, one_ne_zero, fun h' => absurd h' h⟩
  choose cZ hcZ hact using key
  obtain ⟨C⟩ := exists_coverSpec hHol hU hstrip MM S3d hb4 ED hd Dx hDx cZ hcZ
  set CC := C.C.toCover (fun t v h => h.1.1) C.hV C.hKW with hCC
  have hsℓ : C.sℓ' ∈ Δ := hsubΔ _ C.hP (_root_.S3.O15.mem_orbitSet_self ED C.sℓ')
  have hAct : ∀ p ∈ C.Sp.V, ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (CF : ChartTriFacts C.G MM.T (CC.tt p) (CC.vv p) ρ' vs A),
      ChartActive CF := by
    intro p hp
    obtain ⟨ρ, vs, A, PF, F, Ω, hΩ, hne, hgood, hin, hgr⟩ := actCover_proof2 MM S3d ED cZ hcZ Dx C p hp
    have hPt := C.C.hPt p (C.hV hp)
    refine ⟨ρ, vs, A, F, hact C.G C.sℓ' hsℓ _ _ ρ vs A F PF hPt Ω hΩ hne hgood (fun a ha => ?_) hgr⟩
    have hA : Iso3.GoodA F (cZ C.G C.sℓ') a := by
      have h := hgood a ha 0 (by simp)
      rwa [Iso3.rot_zero] at h
    exact h4 MM.T (ChartTrio.ofMM hU MM) ED C.sℓ' (fun s hs => hd1 s (hsubΔ _ C.hP hs)) C.Sp C.D C.G _ _ ρ vs A
      PF F a (Iso3.goodPt_of_goodA F PF hPt hA) (hin a ha) (hgr a ha)
  have HC := HC_of_cover_active C.Sp C.D.rt C.D.b C.D.hb C.s₀ C.J CC (fun p hp => C.C.hwK p (C.hV hp))
    (fun p hp => C.C.hker p (C.hV hp)) hAct
  have h₀ := chartInputs_of_spec C.Sp C.hcl C.hSD C.e C.he C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hzi C.s₀ C.hci
    (HN_of_cover C.Sp (C.D.b C.s₀) (C.D.hb C.s₀) CC) C.HSub C.HLog HC
  exact chartInputs_conj hDx horb (hsubΔ _ C.hP C.hs₀) hℓ h₀

end S45

end Circle
