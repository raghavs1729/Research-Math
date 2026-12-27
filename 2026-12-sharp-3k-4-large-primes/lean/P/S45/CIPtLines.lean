import P.S45.CIPtScalar
import P.S45.OrbTrans
import P.S45.GraphLine
import P.S45.OrbLinesTransport
import P.S45.ChartDenseOpen
import P.S45.Iso3PtBranch

/-!
# S45/CIPtLines — the re-cut of (A4): the scalar clause pointwise, the lines generically

`PlanePtTrio` is re-cut as
* `PlanePtTrioS`: the scalar clause of `Iso3.plane_at` at the points of a specialization (same hypotheses as
  `PlanePtTrio`); **proved** (`planePtTrioS`, from `PtSc.scalar_clause`);
* the lines generically: `orbitLinesGen_of_chartOpen` (over the trio): `Iso3.OrbitLinesGen ED sℓ` from any
  `ChartOpen T G e ED (orbitSet ED sℓ) Φ` with `Φ ⇒ PtFacts` (its open set `U` carries `GoodPt`, `PtFacts` and the
  graph form `hval` at every point, hence on a Zariski dense set), all `d ≥ 1` and `d = 1` on the orbit. Proof:
  `orbitLinesTransferAt` with the density, graph-point and graph-line inputs replaced by `U`, `hval`
  and the pointwise `graphLine_at`.
* `chartActive_of_omegaPtS` (over the trio): `ChartActive` at chart points carrying an `Ω`, from the scalar clause
  on `Ω`, `OrbitFieldsPt`, `OrbitLinesGen` (its polynomial folded into the `GoodA` polynomial).
-/

open Module Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PtLn

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

open S3.G16 S3.GPt S3.O15 OrbTrans

theorem ptOf_chartOpen {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃}
    {ED : EigenData T} {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ C.U) : ptOf T (C.tt p) (G.y (C.tt p) (C.vv p) + C.ww p) = p := by
  funext o
  rcases o with _ | a
  · exact (C.hz p hp).symm
  · exact (congrFun (C.hx p hp) a).symm

set_option maxHeartbeats 3200000 in
/-- **the lines generically, from a chart on an open set** (the Galois transfer, with the open set of a
`ChartOpen` as the dense set of graph points; `w2-a6.tex` l.1008–1016) -/
theorem orbitLinesGen_of_chartOpen {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (sℓ : Fin ED.n) (hD1 : Iso3.OrbitDOne ED sℓ) {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃}
    {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED (orbitSet ED sℓ) Φ)
    (hΦ : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ) : Iso3.OrbitLinesGen ED sℓ := by
  classical
  obtain ⟨J, hJ, hdet⟩ := Iso3.exists_J T
  obtain ⟨W, hW, hWsep⟩ := exists_W ED
  have hδP := deltaP_ne T J hdet
  have hsepG' : evG ED (∏ pr ∈ (Finset.univ : Finset (Fin ED.n × Fin ED.n)).filter (fun pr => pr.1 ≠ pr.2),
      (lamP ED pr.1 W - lamP ED pr.2 W)) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun pr hpr => ?_
    rw [map_sub, evG_lamP, evG_lamP, sub_ne_zero]
    exact hWsep _ _ (Finset.mem_filter.1 hpr).2
  obtain ⟨c₁, hc₁, hc₁P⟩ := spec_ne_zero ED _ hsepG'
  have hsepP : ∀ p Lam, BranchVal ED p Lam → eval p c₁ ≠ 0 → ∀ t t', t ≠ t' →
      (∑ a, Lam t a * eval p (W a)) ≠ ∑ a, Lam t' a * eval p (W a) := by
    intro p Lam hLam hc t t' htt' he
    apply hc₁P p Lam hLam hc
    rw [map_prod]
    refine Finset.prod_eq_zero (i := (t, t')) (Finset.mem_filter.2 ⟨Finset.mem_univ _, htt'⟩) ?_
    rw [map_sub, evP_lamP, evP_lamP, he, sub_self]
  -- the generic identity for one member of the orbit
  have hgen : ∃ s₀ ∈ orbitSet ED sℓ, ∀ i : Fin 3, ∀ α β : Idx m₁ m₂ m₃, listOf α = i → listOf β = i →
      evG ED (PhiB ED J W s₀ α β) = 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_forall, exists_prop] at hcon
    have hmemO : ∀ s₀ : (orbitFinset ED sℓ), s₀.1 ∈ orbitSet ED sℓ := fun s₀ => by
      rw [← coe_orbitFinset]; exact s₀.2
    choose i α β hα hβ hne using fun s₀ : (orbitFinset ED sℓ) => hcon s₀.1 (hmemO s₀)
    have hprod : evG ED (∏ s₀ : (orbitFinset ED sℓ), PhiB ED J W s₀.1 (α s₀) (β s₀)) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun s₀ _ => hne s₀
    obtain ⟨c₂, hc₂, hc₂P⟩ := spec_ne_zero ED _ hprod
    obtain ⟨cB, hcB, hBVt⟩ := Iso3.branchValExists ED
    set c : Rp := c₂ * c₁ * X none * (blk (tauP T) (fun a => X (some a)) J).det * cB with hc
    have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₂ hc₁) (X_ne_zero _)) hδP) hcB
    have : ∃ p ∈ C.U, eval p c ≠ 0 := by
      by_contra hcon'
      simp only [not_exists, not_and, not_not] at hcon'
      exact hc0 (AlgBranch.eq_zero_of_open C.isOpen C.nonempty hcon')
    obtain ⟨p, hpU, hev⟩ := this
    simp only [hc, eval_mul, mul_ne_zero_iff] at hev
    obtain ⟨⟨⟨⟨e2, e1⟩, ez⟩, eδ⟩, eB⟩ := hev
    obtain ⟨Lam, hLam⟩ := hBVt p eB
    obtain ⟨s₀, hs₀, hgraph⟩ := C.hval p hpU Lam hLam
    have hz : p none ≠ 0 := by simpa using ez
    have hgood : Iso3.GoodPt G T (C.tt p) (C.vv p) (C.ww p) :=
      ⟨C.hPt p hpU, C.hwK p hpU, C.hν p hpU, C.hker p hpU⟩
    obtain ⟨ρ, PF⟩ := hΦ _ _ (C.hΦ p hpU)
    apply hc₂P p Lam hLam e2
    rw [map_prod]
    have hs₀F : s₀ ∈ orbitFinset ED sℓ := by rw [← Finset.mem_coe, coe_orbitFinset]; exact hs₀
    refine Finset.prod_eq_zero (i := ⟨s₀, hs₀F⟩) (Finset.mem_univ _) ?_
    have hline := Iso3.graphLine_at PF hgood (lam := Lam s₀) hgraph (i ⟨s₀, hs₀F⟩)
    have hpt := ptOf_chartOpen C hpU
    have hpz : p none = Complex.exp (C.tt p) := C.hz p hpU
    have hpx : (fun i => p (some i)) = S3.G16.Zt T (C.tt p) (G.y (C.tt p) (C.vv p) + C.ww p) := C.hx p hpU
    rw [← hpz, ← hpx] at hline
    exact (pt_frame ED J hJ hdet W hW p hz eδ Lam hLam (hsepP p Lam hLam e1) s₀ (hD1 s₀ hs₀)
      (i ⟨s₀, hs₀F⟩)).1 hline (α ⟨s₀, hs₀F⟩) (β ⟨s₀, hs₀F⟩) (hα ⟨s₀, hs₀F⟩) (hβ ⟨s₀, hs₀F⟩)
  obtain ⟨s₀, hs₀, hs₀gen⟩ := hgen
  refine ⟨c₁ * X none * (blk (tauP T) (fun a => X (some a)) J).det,
    mul_ne_zero (mul_ne_zero hc₁ (X_ne_zero _)) hδP, fun p hp Lam hLam s hs i => ?_⟩
  simp only [eval_mul, mul_ne_zero_iff] at hp
  obtain ⟨⟨e1, ez⟩, eδ⟩ := hp
  have hz : p none ≠ 0 := by simpa using ez
  refine (pt_frame ED J hJ hdet W hW p hz eδ Lam hLam (hsepP p Lam hLam e1) s (hD1 s hs) i).2
    fun α β hα hβ => ?_
  exact branchVal_evP hLam
    (galois_PhiB ED hd J hJ hdet W hW (orbit_trans (orbit_symm hs₀) hs) α β (hs₀gen i α β hα hβ))

end PtLn

end S45

end Circle

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **(A4) re-cut, pointwise part** (argument): the scalar clause of `Iso3.plane_at` at a point
`chartPt a` of a specialization, with exactly the hypotheses of `PlanePtTrio` -/
def PlanePtTrioS : Prop :=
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
      ∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam →
        ∀ s ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s) →
          ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u

/-- **`PlanePtTrioS` is proved** -/
theorem planePtTrioS : PlanePtTrioS :=
  fun _ _ ED sℓ hd1 _ _ Sp D _ _ _ _ _ _ PF F a hGP hq _ => PtSc.scalar_clause ED sℓ hd1 Sp D PF F a hGP hq

set_option maxHeartbeats 1600000 in
/-- **`ChartActive` at chart points carrying an `Ω`** (over the trio), from the scalar clause on `Ω`, the orbit
fields (A5) and the lines generically (`OrbitLinesGen`, its polynomial folded into the `GoodA` polynomial) -/
theorem chartActive_of_omegaPtS {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n)
    (hO : Iso3.OrbitFieldsPt ED sℓ) (hL : Iso3.OrbitLinesGen ED sℓ) (G : FocalChart m₁ m₂ m₃) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
        PtFacts G T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F cZ (Iso3.rot θ a)) →
        (∀ a ∈ Ω, ∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam →
          ∀ s ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s) →
            ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F := by
  obtain ⟨cO, hcO, N, Y, hY, hOf⟩ := hO
  obtain ⟨cC, hcC, hC⟩ := Iso3.ptComplete ED G
  obtain ⟨cL, hcL, hloop⟩ := Iso3.loop_of sℓ (pathBranch m₁ m₂ m₃) (Iso3.ptDistinct ED) (Iso3.ptComplete ED G)
  obtain ⟨cN, hcN, hLines⟩ := Iso3.orbitLines_of_gen ED sℓ G hL
  refine ⟨cN * (cL * (cO * cC)), mul_ne_zero hcN (mul_ne_zero hcL (mul_ne_zero hcO hcC)),
    fun t v ρ vs A F PF hPt Ω hΩ hne hgood hsc hgr => ⟨Ω, hΩ, hne, fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h := (hgood a ha 0 (by simp)).1
    rwa [Iso3.rot_zero] at h
  have hA0 : Iso3.GoodA F (cN * (cL * (cO * cC))) a := by
    have h := hgood a ha 0 (by simp)
    rwa [Iso3.rot_zero] at h
  have hA := hA0.mul_right
  have hAN := hA0.mul_left
  have hGP := Iso3.goodPt_of_goodA F PF hPt hA
  obtain ⟨Lam, hLam, hGr⟩ := hgr a ha
  have hAO := hA.mul_right.mul_left
  have hAC := hA.mul_right.mul_right
  have hpl : PlanePtAt ED sℓ F a :=
    ⟨hsc a ha, fun Lam hLam s hs μ ψ hPF i => hLines t v ρ vs A F PF a hGP hAN.2.1 Lam hLam s hs μ ψ hPF i⟩
  refine ⟨Iso3.Act ED sℓ F a, fun μ ψ hAct => Iso3.plane_at F a hpl.1 hpl.2 μ ψ hAct, ?_,
    hloop t v ρ vs A F PF hPt (cO * cC) a fun θ hθ => (hgood a ha θ hθ).mul_right⟩
  exact Iso3.two_at F a hGP hY Lam hLam (hC t v ρ vs A F PF a hGP hAC.2.1 Lam hLam)
    (hOf _ hAO.2.1 Lam hLam).1 (hOf _ hAO.2.1 Lam hLam).2 hGr

/-- two members of one orbit have the same orbit -/
theorem orbitSet_eq_of_mem {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s s' : Fin ED.n}
    (h : s ∈ _root_.S3.O15.orbitSet ED s') : _root_.S3.O15.orbitSet ED s = _root_.S3.O15.orbitSet ED s' := by
  ext u
  exact ⟨fun hu => _root_.S3.O15.orbit_trans h hu,
    fun hu => _root_.S3.O15.orbit_trans (_root_.S3.O15.orbit_symm h) hu⟩

set_option maxHeartbeats 1600000 in
/-- **the chart inputs (N), (C), (L), (Sub) at the distinguished eigenform, with no open (A4) input**: the scalar
clause pointwise (`planePtTrioS`), the lines from a first cover's chart (`PtLn.orbitLinesGen_of_chartOpen`) -/
theorem chartInputs_circle_S (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3d ED Δ)
    (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  classical
  have hA5 := actTwo_of_posActive hd hΔ
  have hd1 : ∀ s ∈ Δ, ED.d s = 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hΔ; exact h
  -- the lines on `Δ`, from the chart of a first cover
  obtain ⟨C₀⟩ := exists_coverSpec hHol hU hstrip MM S3d hb4 ED hd Dx hDx (fun _ _ => 1) (fun _ _ => one_ne_zero)
  have hL₀ : Iso3.OrbitLinesGen ED C₀.sℓ' :=
    PtLn.orbitLinesGen_of_chartOpen ED hd C₀.sℓ' (fun s hs => hd1 s (hsubΔ _ C₀.hP hs)) C₀.C
      (fun t v h => h.1.1)
  have hℓ₀ : C₀.sℓ' ∈ Δ := hsubΔ _ C₀.hP (_root_.S3.O15.mem_orbitSet_self ED C₀.sℓ')
  have hLΔ : ∀ s ∈ Δ, Iso3.OrbitLinesGen ED s := by
    intro s hs
    have e := orbitSet_eq_of_mem (horb.2 C₀.sℓ' hℓ₀ s hs)
    unfold Iso3.OrbitLinesGen
    rw [e]
    exact hL₀
  have key : ∀ (G : FocalChart m₁ m₂ m₃) (s : Fin ED.n), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      (s ∈ Δ → ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F c (Iso3.rot θ a)) →
        (∀ a ∈ Ω, ∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam →
          ∀ s' ∈ _root_.S3.O15.orbitSet ED s, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s') →
            ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED s, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F) := by
    intro G s
    by_cases h : s ∈ Δ
    · obtain ⟨c, hc, H⟩ := chartActive_of_omegaPtS ED s (hA5 s h) (hLΔ s h) G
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
    exact planePtTrioS MM.T (ChartTrio.ofMM hU MM) ED C.sℓ' (fun s hs => hd1 s (hsubΔ _ C.hP hs)) C.Sp C.D C.G
      _ _ ρ vs A PF F a (Iso3.goodPt_of_goodA F PF hPt hA) (hin a ha) (hgr a ha)
  have HC := HC_of_cover_active C.Sp C.D.rt C.D.b C.D.hb C.s₀ C.J CC (fun p hp => C.C.hwK p (C.hV hp))
    (fun p hp => C.C.hker p (C.hV hp)) hAct
  have h₀ := chartInputs_of_spec C.Sp C.hcl C.hSD C.e C.he C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hzi C.s₀ C.hci
    (HN_of_cover C.Sp (C.D.b C.s₀) (C.D.hb C.s₀) CC) C.HSub C.HLog HC
  exact chartInputs_conj hDx horb (hsubΔ _ C.hP C.hs₀) hℓ h₀

end S45

end Circle
