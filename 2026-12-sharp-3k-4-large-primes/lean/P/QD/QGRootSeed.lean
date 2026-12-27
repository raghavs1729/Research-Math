import P.S3.GraphPtSeedProved
import P.QD.QGGraphPtSeed
import P.QD.QGChart

/-!
# QD/QGRootSeed — `QRootSeedB` proved at the quarter (port of `rootSeedB_proved`)

the pointwise graph (`P/S3/GraphPtSeedProved.lean` and its closure copied unchanged) proves
`RootSeedB MM S3 ED sℓ` from `HolFDeriv`, `UnitaryRankBound`, `StripTheorem`, `BranchValExists`, all `d ≥ 1`,
`twoK < rank ω`, `GraphPolar` for `sℓ` and `ChartNearZero` for every separated focal chart. The matched minimum enters
only through `MM.T`, nonempty lists, `hU MM` and `normalMaps_generic`; `StripTheorem` is unused. Here the same at a
quarter model (script substitution; `QSeedSelAt`, `QPolarIdent`, `QSeedGlue` are the statements at `QM.T`),
with the quarter's unitary bound and `quarter_normalMaps_generic`.
-/

open Matrix Module MvPolynomial Circle Filter Topology S3 S3.PV S3.PI

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16 Circle.S45 S3.GPt.PolarId

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- **piece (i)**: selection of an orbit on a bundle ball around one bundle point -/
def QSeedSelAt (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
    ∀ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ), G.Pt t₀ v₀ → w₀ ∈ G.Kker QM.T t₀ v₀ → (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) →
      (∀ r : ℝ, 0 < r → ∃ (t₁ : ℂ) (v₁ w₁ : Idx m₁ m₂ m₃ → ℂ) (r₁ : ℝ), 0 < r₁ ∧
        BNear QM.T G t₀ v₀ w₀ r t₁ v₁ w₁ ∧
        ∀ t v w, BNear QM.T G t₁ v₁ w₁ r₁ t v w → BFacts QM.T G t v w) →
      (∀ P : R, P ≠ 0 → ∀ r : ℝ, 0 < r → ∃ t v w, BNear QM.T G t₀ v₀ w₀ r t v w ∧
        MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) P ≠ 0) →
      ∃ r : ℝ, 0 < r ∧ ∀ Y : Idx m₁ m₂ m₃ → R, PolyKernelField QM.T Y →
        ∃ u : Fin ED.n, BallRoot QM.T ED (orbitFinset ED u) G t₀ v₀ w₀ r Y

/-- **piece (ii)**: the polar field `Y*`; only the orbit of `sℓ` carries its root near `s = 0` on the chart -/
def QPolarIdent (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
    ∃ Ys : Idx m₁ m₂ m₃ → R, PolyKernelField QM.T Ys ∧
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
      ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
        ∀ (N : Set (SV m₁ m₂ m₃ → ℂ)) (vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ)
          (βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ), ChartData QM.T S3.Rsp G vt N vc wc βc →
          ∀ (u : Fin ED.n) (Q : Polynomial K) (D : R) (N₁ : Polynomial R), D ≠ 0 →
            Q.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u,
              (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Ys a)))) →
            N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
            (∀ q ∈ N, q none ≠ 0 → ∀ i,
              (N₁.map (MvPolynomial.eval (polarPt q))).eval
                (betaF QM.T G (Complex.log (1 + q none)) (vc q) (wc q) i
                  fun a => MvPolynomial.eval (polarPt q) (Ys a)) = 0) →
            u ∈ orbitFinset ED sℓ

/-- **the glue of the seed** (statement) -/
def QSeedGlue (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) : Prop :=
  QSeedSelAt QM S3 ED → QPolarIdent QM S3 ED sℓ → QRootSeedB QM S3 ED sℓ

/-- **piece (i) of the seed** -/
theorem q_seedSelAt_proof (hHol : HolFDeriv) (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) (hlt : twoK QM.T < (omegaGen QM.T).rank) :
    QSeedSelAt QM S3 ED := by
  intro G hG hsep t₀ v₀ w₀ hPt hw hν hfacts hdom
  have hn := Circle.QD.quarter_nonempty3 QM
  obtain ⟨hb₀, hpv₀⟩ := Om_of_pt hPt
  obtain ⟨Jf, r, hr, hsub, hfr⟩ := local_frame (T := QM.T) hn hG hb₀
  set S : Set ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) := Metric.ball (t₀, v₀) r ×ˢ Set.univ with hSdef
  have hS : IsOpen S := Metric.isOpen_ball.prod isOpen_univ
  have hc : Convex ℝ S := (convex_ball (t₀, v₀) r).prod convex_univ
  -- differentiability
  have hpd : ∀ x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)), DifferentiableAt ℂ (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) x :=
    fun x => (differentiable_piE _).comp x differentiableAt_fst
  have hkd : ∀ x ∈ S, DifferentiableAt ℂ (kapF QM.T hn Jf G) x :=
    fun x hx => differentiableAt_kapF hn Jf hG (box_of_Om (hsub hx.1))
  have hPhi : ∀ (Y : Idx m₁ m₂ m₃ → R) (N : Polynomial R) (i : Fin 3),
      DifferentiableOn ℂ (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => PhiF QM.T G Y N i (piE x.1) (kapF QM.T hn Jf G x)) S := fun Y N i x hx =>
    (differentiableAt_PhiF hHol hG Y N i (zf := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) (wf := kapF QM.T hn Jf G)
      (box_of_Om (hsub hx.1)) (hpd x) (hkd x hx)).differentiableWithinAt
  have hEv : ∀ P : R, DifferentiableOn ℂ (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) P) S := fun P x hx =>
    (differentiableAt_mvEval P (f := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x))
      (differentiableAt_chartPt (T := QM.T) hG (zf := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) (wf := kapF QM.T hn Jf G)
        (box_of_Om (hsub hx.1)) (hpd x) (hkd x hx))).differentiableWithinAt
  -- every bundle point over the ball has a parameter
  have hpar : ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), ‖t - t₀‖ < r → ‖v - v₀‖ < r → G.Pt t v →
      w ∈ G.Kker QM.T t v → ∃ x ∈ S, piE x.1 = (t, v) ∧ kapF QM.T hn Jf G x = w := by
    intro t v w ht hv hpt hK
    obtain ⟨-, hpv⟩ := Om_of_pt hpt
    have hb : (t, v) ∈ Metric.ball (t₀, v₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      exact ⟨ht, hv⟩
    obtain ⟨e, he⟩ := (hfr _ hb).2 w (by show w ∈ G.Kker QM.T t (projE' v); rw [hpv]; exact hK)
    exact ⟨((t, v), e), ⟨hb, trivial⟩, by show (t, projE' v) = (t, v); rw [hpv], he.symm⟩
  -- the facts near one parameter
  obtain ⟨t₁, v₁, w₁, r₁, hr₁, hN₁, hF₁⟩ := hfacts r hr
  obtain ⟨ht₁, hv₁, -, hPt₁, hK₁, hν₁⟩ := hN₁
  obtain ⟨x₁, hx₁S, hx₁z, hx₁w⟩ := hpar t₁ v₁ w₁ ht₁ hv₁ hPt₁ hK₁
  have hgood : ∀ᶠ x in 𝓝 x₁, x ∈ S ∧ G.Pt (piE x.1).1 (piE x.1).2 ∧ (∀ i, G.nu (piE x.1).1 (piE x.1).2 (kapF QM.T hn Jf G x) i ≠ 0) ∧
      BFacts QM.T G (piE x.1).1 (piE x.1).2 (kapF QM.T hn Jf G x) := by
    have e1 : ∀ᶠ x in 𝓝 x₁, x ∈ S := hS.eventually_mem hx₁S
    have e2 : ∀ᶠ x in 𝓝 x₁, piE x.1 ∈ Metric.ball (t₁, v₁) r₁ := by
      have h5 : ∀ᶠ y in 𝓝 (piE x₁.1), y ∈ Metric.ball (t₁, v₁) r₁ := by
        rw [hx₁z]; exact Metric.ball_mem_nhds _ hr₁
      exact (hpd x₁).continuousAt.eventually h5
    have e3 : ∀ᶠ x in 𝓝 x₁, kapF QM.T hn Jf G x ∈ Metric.ball w₁ r₁ := by
      have h5 : ∀ᶠ y in 𝓝 (kapF QM.T hn Jf G x₁), y ∈ Metric.ball w₁ r₁ := by
        rw [hx₁w]; exact Metric.ball_mem_nhds _ hr₁
      exact (hkd x₁ hx₁S).continuousAt.eventually h5
    have e4 : ∀ j, ∀ᶠ x in 𝓝 x₁, G.nu (piE x.1).1 (piE x.1).2 (kapF QM.T hn Jf G x) j ≠ 0 := fun j => by
      refine (differentiableAt_nu_fam hHol hG (zf := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) (box_of_Om (hsub hx₁S.1))
        (hpd x₁) (hkd x₁ hx₁S) j).continuousAt.eventually_ne ?_
      show G.nu (piE x₁.1).1 (piE x₁.1).2 (kapF QM.T hn Jf G x₁) j ≠ 0
      rw [hx₁z, hx₁w]; exact hν₁ j
    filter_upwards [e1, e2, e3, Filter.eventually_all.2 e4] with x h1 h2 h3 h4
    have hpt : G.Pt (piE x.1).1 (piE x.1).2 := pt_of_Om (hsub h1.1)
    have hK : (kapF QM.T hn Jf G x) ∈ G.Kker QM.T (piE x.1).1 (piE x.1).2 := (hfr x.1 h1.1).1 x.2
    rw [Metric.mem_ball, dist_eq_norm] at h2 h3
    exact ⟨h1, hpt, h4, hF₁ _ _ _ ⟨lt_of_le_of_lt (norm_fst_le (piE x.1 - (t₁, v₁))) h2,
      lt_of_le_of_lt (norm_snd_le (piE x.1 - (t₁, v₁))) h2, h3, hpt, hK, h4⟩⟩
  -- identity theorem on `S`
  have hid : ∀ f : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) → ℂ, DifferentiableOn ℂ f S → (∀ᶠ x in 𝓝 x₁, f x = 0) → ∀ x ∈ S, f x = 0 :=
    fun f hf h0 => eqOn_zero_of_convex hS hc hf hx₁S h0
  -- density
  have hnz : ∀ P : R, P ≠ 0 → ¬ ∀ x ∈ S, MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) P = 0 := by
    intro P hP hall
    obtain ⟨t, v, w, ⟨ht, hv, -, hpt, hK, -⟩, hne⟩ := hdom P hP r hr
    obtain ⟨x, hxS, hxz, hxw⟩ := hpar t v w ht hv hpt hK
    apply hne
    have := hall x hxS
    rw [hxz, hxw] at this
    exact this
  -- the algebra
  obtain ⟨J, hJ, hdet, E, m, hE0, hEq⟩ := exists_minor QM.T
  refine ⟨r, hr, fun Y hY => ?_⟩
  obtain ⟨𝒪, QO, DO, NO, e, hO, hfull⟩ := exists_orbit_data ED hd J hJ hdet Y hY
  have hpw : ∀ᶠ x in 𝓝 x₁, x ∈ S ∧ (∀ i, G.nu (piE x.1).1 (piE x.1).2 (kapF QM.T hn Jf G x) i ≠ 0) ∧ ∃ β : ℂ,
      (∀ i, betaF QM.T G (piE x.1).1 (piE x.1).2 (kapF QM.T hn Jf G x) i (fun a => MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) (Y a)) = β) ∧
      MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) E *
        ((∏ O ∈ 𝒪, NO O ^ e O).map (MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)))).eval β = 0 := by
    filter_upwards [hgood] with x hx
    obtain ⟨h1, hpt, h4, hB⟩ := hx
    obtain ⟨β, hβ, hall⟩ := bfacts_point ED hG hlt hpt h4 hB Y hY
    exact ⟨h1, h4, β, hβ, hall J hJ _ E m _ hfull hEq⟩
  -- the product vanishes on `S`
  have hprodD : DifferentiableOn ℂ
      (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => ∏ O ∈ 𝒪, PhiF QM.T G Y (NO O) 0 (piE x.1) (kapF QM.T hn Jf G x) ^ e O) S :=
    differentiableOn_fprod 𝒪 (f := fun O (x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ))) => PhiF QM.T G Y (NO O) 0 (piE x.1) (kapF QM.T hn Jf G x) ^ e O)
      fun O _ => (hPhi Y (NO O) 0).fun_pow _
  have h1 : ∀ x ∈ S, MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) E *
      ∏ O ∈ 𝒪, PhiF QM.T G Y (NO O) 0 (piE x.1) (kapF QM.T hn Jf G x) ^ e O = 0 := by
    refine hid _ ((hEv E).mul hprodD) ?_
    filter_upwards [hpw] with x hx
    obtain ⟨-, h4, β, hβ, hz⟩ := hx
    rcases mul_eq_zero.1 hz with hz | hz
    · exact mul_eq_zero_of_left hz _
    · rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
      obtain ⟨O, hOm, hz⟩ := hz
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hOm ?_)
      rw [PhiF_eq QM.T G Y (NO O) (h4 0), hβ 0, mul_pow]
      rw [Polynomial.map_pow, Polynomial.eval_pow] at hz
      rw [hz, mul_zero]
  have h2 : ∀ x ∈ S, ∏ O ∈ 𝒪, PhiF QM.T G Y (NO O) 0 (piE x.1) (kapF QM.T hn Jf G x) ^ e O = 0 :=
    (eqOn_zero_or_of_mul hS hc (hEv E) hprodD h1).resolve_left (hnz E hE0)
  obtain ⟨O, hOm, hz⟩ := exists_eqOn_zero_of_prod hS hc ⟨x₁, hx₁S⟩ 𝒪
    (f := fun O (x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ))) => PhiF QM.T G Y (NO O) 0 (piE x.1) (kapF QM.T hn Jf G x) ^ e O)
    (fun O _ => (hPhi Y (NO O) 0).fun_pow _) h2
  have h3 : ∀ x ∈ S, PhiF QM.T G Y (NO O) 0 (piE x.1) (kapF QM.T hn Jf G x) = 0 :=
    fun x hx => eq_zero_of_pow_eq_zero (hz x hx)
  obtain ⟨u, rfl, hDO, hQO, hNO⟩ := hO O hOm
  refine ⟨u, ?_⟩
  intro t v w ht hv hw' hpt hK hν' i Q D N hQ hN
  have hpres : Polynomial.C (DO (orbitFinset ED u)) * N = Polynomial.C D * NO (orbitFinset ED u) :=
    presentation_unique hQO hQ hNO hN
  have h4 : ∀ x ∈ S, MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) (DO (orbitFinset ED u)) *
      PhiF QM.T G Y N i (piE x.1) (kapF QM.T hn Jf G x) = 0 := by
    refine hid _ ((hEv _).mul (hPhi Y N i)) ?_
    filter_upwards [hpw] with x hx
    obtain ⟨hxS, h4, β, hβ, -⟩ := hx
    have hz0 := h3 x hxS
    rw [PhiF_eq QM.T G Y _ (h4 0), hβ 0] at hz0
    have hz1 := (mul_eq_zero.1 hz0).resolve_left (pow_ne_zero _ (h4 0))
    have hz2 := congrArg (fun P : Polynomial R => (P.map (MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)))).eval β) hpres
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, hz1,
      mul_zero] at hz2
    show MvPolynomial.eval (chartPt QM.T G (piE x.1) (kapF QM.T hn Jf G x)) (DO (orbitFinset ED u)) * PhiF QM.T G Y N i (piE x.1) (kapF QM.T hn Jf G x) = 0
    rw [PhiF_eq QM.T G Y N (h4 i), hβ i, mul_left_comm, hz2, mul_zero]
  have h5 : ∀ x ∈ S, PhiF QM.T G Y N i (piE x.1) (kapF QM.T hn Jf G x) = 0 :=
    (eqOn_zero_or_of_mul hS hc (hEv _) (hPhi Y N i) h4).resolve_left (hnz _ hDO)
  obtain ⟨x, hxS, hxz, hxw⟩ := hpar t v w ht hv hpt hK
  have hz' := h5 x hxS
  rw [hxz, hxw, PhiF_eq QM.T G Y N (z := (t, v)) (hν' i)] at hz'
  exact (mul_eq_zero.1 hz').resolve_left (pow_ne_zero _ (hν' i))

/-- **`PolarIdent` from `UnitaryRankBound` and `GraphPolar`** -/
theorem q_polarIdent_of (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n)
    (hGP : O15.GraphPolar QM.T S3.Rsp ED sℓ) : QPolarIdent QM S3 ED sℓ := by
  classical
  intro G hG _
  have hn3 := Circle.QD.quarter_nonempty3 QM
  obtain ⟨Ys, d, Nv, Dv, hPK, hd0, hrD, hYs, hsum, hval⟩ :=
    polar_field QM.T hn3 (QA.quarterUnitaryRankBound QM) S3.Rsp S3.hR ED hd sℓ hGP
  have hDn : ∀ l, denP S3.Rsp l ≠ 0 := denP_ne QM.T hn3 S3.Rsp S3.hR
  have hD0 : D0 S3.Rsp ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hDn l
  have hrn0 : rnumP QM.T S3.Rsp 0 ≠ 0 := by
    intro h
    have h1 := algK_rnumP QM.T S3.Rsp hDn 0
    rw [h, map_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact hD0 (IsFractionRing.to_map_eq_zero_iff.1 h2)
    · exact rRespE_ne_zero QM.T S3.Rsp 0 h2
  choose cu hcu0 hcu using per_u hG ED sℓ Ys d Nv Dv hd0 hYs (hsum 0) hval
  refine ⟨Ys, hPK, D0 S3.Rsp * rnumP QM.T S3.Rsp 0 * red0 Dv * ∏ u, cu u,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 hrn0) hrD) (Finset.prod_ne_zero_iff.2 fun u _ => hcu0 u), ?_⟩
  intro vt hvt hρ N vc wc βc hC u Q D N₁ hD hQ hN hroot
  simp only [map_mul, map_prod] at hvt
  have h1 : eval vt (D0 S3.Rsp) ≠ 0 := fun h0 => hvt (by rw [h0]; ring)
  have h2 : eval vt (rnumP QM.T S3.Rsp 0) ≠ 0 := fun h0 => hvt (by rw [h0]; ring)
  have h3 : eval vt (red0 Dv) ≠ 0 := fun h0 => hvt (by rw [h0]; ring)
  have h4 : eval vt (cu u) ≠ 0 := fun h0 =>
    hvt (by rw [Finset.prod_eq_zero (Finset.mem_univ u) h0, mul_zero])
  exact hcu u vt h4 h1 h2 h3 hρ N vc wc βc hC Q D N₁ hD hQ hN hroot

/-- **the facts of B3.5 on one bundle ball** -/
theorem q_seedFacts_of (hHol : HolFDeriv)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart QM.T S3.Rsp G) (hsep : ChartSep G) : SeedFacts QM.T G := by
  obtain ⟨c, hc, hgen⟩ := Circle.QD.quarter_normalMaps_generic hHol QM S3.Rsp G hG hsep
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  obtain ⟨x, hxU, hx⟩ : ∃ x, ‖projE' x - G.v₀‖ < G.ρ ∧ MvPolynomial.eval x c ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hc
    refine eq_zero_of_eval_zero_open c
      (U := {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ}) ?_ ⟨G.v₀, ?_⟩ fun x hx => hno x hx
    · exact isOpen_lt ((differentiable_projE'.continuous).sub continuous_const).norm continuous_const
    · show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hv₀, sub_self, norm_zero]
      exact hG.2.2.1
  obtain ⟨δ, hδ, hsub, ρ, -, -, hpt⟩ := hgen x hx hxU
  set v₁ : Idx m₁ m₂ m₃ → ℂ := projE' x with hv₁
  have hF : ∀ t v, (G.sub v₁ δ).Pt t v → PtFacts G QM.T t v (ρ t v) ∧
      (∀ h ∈ G.Kker QM.T t v, ∃ A, G.Represents QM.T t v (ρ t v) h A) ∧
      (∀ h ∈ G.Kker QM.T t v, ∀ A, G.Represents QM.T t v (ρ t v) h A →
        ∀ z p, G.ωth QM.T t v (ρ t v) (A z) p = G.ωth QM.T t v (ρ t v) z (A p)) := by
    intro t v h
    obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := hpt t v h
    exact ⟨⟨norm_pos_iff.1 h.1, h1, h2, h3, h5, h6⟩, h7, h8⟩
  set t₁ : ℂ := ((δ / 2 : ℝ) : ℂ) with ht₁
  have hnt₁ : ‖t₁‖ = δ / 2 := by
    rw [ht₁, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt₁ : (G.sub v₁ δ).Pt t₁ v₁ := by
    refine ⟨by rw [hnt₁]; positivity, ?_, projE'_mem x, ?_⟩
    · show ‖t₁‖ < δ
      rw [hnt₁]; linarith
    · show ‖v₁ - v₁‖ < δ
      rw [sub_self, norm_zero]; exact hδ
  obtain ⟨F₁, hrep, hsa⟩ := hF t₁ v₁ hpt₁
  obtain ⟨w₁, hw₁, hν₁, hker₁⟩ := exists_center_w F₁ hrep hsa
  have hGpt₁ := hsub t₁ v₁ hpt₁
  have hrk₁ := rank_of_ker_eq F₁ (fun h0 => hν₁ 0 (by rw [h0]; rfl)) (pt_rank hG hGpt₁) hker₁
  have hev := eventually_le_rank
    (M := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => QM.T.Lt x.1 (G.y x.1 x.2.1 + x.2.2))
    (x₀ := (t₁, v₁, w₁)) (fun a b => continuousAt_Lt hG (pt_mem_box G hGpt₁) w₁ a b) hrk₁
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨t₁, v₁, w₁, min r (δ / 2), lt_min hr (by positivity), hGpt₁, hw₁, hν₁, ?_⟩
  rintro t v w ⟨ht, hv, hw, hP, hwK, hν⟩
  have hsubpt : (G.sub v₁ δ).Pt t v := by
    refine ⟨hP.1, ?_, hP.2.2.1, ?_⟩
    · show ‖t‖ < δ
      have h1 : ‖t‖ ≤ ‖t - t₁‖ + ‖t₁‖ := by
        have := norm_add_le (t - t₁) t₁
        rwa [sub_add_cancel] at this
      have h2 := min_le_right r (δ / 2)
      linarith
    · show ‖v - v₁‖ < δ
      have h2 := min_le_right r (δ / 2)
      linarith
  obtain ⟨F, -, -⟩ := hF t v hsubpt
  have hge : twoK QM.T + 2 ≤ (QM.T.Lt t (G.y t v + w)).rank := by
    refine hball (y := (t, v, w)) ?_
    have h2 := min_le_left r (δ / 2)
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  exact ⟨ker_sub_of_rank F hwK (fun h0 => hν 0 (by rw [h0]; rfl)) (pt_rank hG hP) hge,
    fun h₀ hh₀ β k hk => eigen_mulVec F hh₀ hk β⟩

/-- **the glue of the seed** -/
theorem q_seedGlue_of (hHol : HolFDeriv) (hbr : BranchValExists) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) (hd : ∀ s, 1 ≤ ED.d s)
    (hfacts : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G → SeedFacts QM.T G)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
      ChartNearZero QM.T S3.Rsp G)
    (hrgen : RGeneric QM.T S3.Rsp) : QSeedGlue QM S3 ED sℓ := by
  intro hsel hpol G hG hsep
  have hn := Circle.QD.quarter_nonempty3 QM
  obtain ⟨t₀, v₀, w₀, r₀, hr₀, hPt, hw, hν, hB⟩ := hfacts G hG hsep
  have hch := hchart G hG hsep
  have hdom : ∀ P : R, P ≠ 0 → ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v ∧ w ∈ G.Kker QM.T t v ∧
      MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) P ≠ 0 := fun P hP => chart_dom hG hch hrgen P hP
  obtain ⟨r, hr, hY⟩ := hsel G hG hsep t₀ v₀ w₀ hPt hw hν
    (fun ρ hρ => ⟨t₀, v₀, w₀, r₀, hr₀,
      ⟨by simpa using hρ, by simpa using hρ, by simpa using hρ, hPt, hw, hν⟩, hB⟩)
    (fun P hP ρ hρ => dense_of_dom hHol hn hG P (hdom P hP) hρ hPt hw hν)
  refine ⟨t₀, v₀, w₀, r, hr, hPt, hw, hν, ?_⟩
  intro t v w _ _ _ hPt' hK hν' i Y hYk Q D N hQ hN
  obtain ⟨Ys, hYs, cpol, hcpol, hpolar⟩ := hpol G hG hsep
  have hYck : ∀ c : ℕ, PolyKernelField QM.T (fun a => Y a + MvPolynomial.C (c : ℂ) * Ys a) :=
    fun c => polyKernel_add_mul hYk hYs c
  choose u hu using fun c : ℕ => hY _ (hYck c)
  obtain ⟨u₀, hinf⟩ := Finite.exists_infinite_fiber u
  obtain ⟨S, hSsub, hScard⟩ := (Set.infinite_coe_iff.1 hinf).exists_subset_card_eq (ED.n + 1)
  have hOS : (orbitFinset ED u₀).card < S.card := by
    rw [hScard]
    exact Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))
  choose Qc Dc Nc hDc hQc hNc using fun c : ℕ => presentation_exists ED hd u₀ _ (hYck c)
  obtain ⟨Dbr, hDbr, hbrv⟩ := hbr QM.T ED
  have hPne : Dbr * ∏ c ∈ S, Dc c ≠ 0 := mul_ne_zero hDbr (Finset.prod_ne_zero_iff.2 fun c _ => hDc c)
  -- the orbit of `u₀` carries the roots of `Y` and of `Y*` on the whole bundle
  have key : ∀ Z : Idx m₁ m₂ m₃ → R, (Z = Y ∨ Z = Ys) → ∀ (j : Fin 3) (Q' : Polynomial K) (D' : R)
      (N' : Polynomial R),
      Q'.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u₀,
        (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Z a)))) →
      N'.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D') * Q' →
      ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker QM.T t v → G.nu t v w j ≠ 0 →
        (N'.map (MvPolynomial.eval (ptOf QM.T t (G.y t v + w)))).eval
          (betaF QM.T G t v w j fun a => MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) (Z a)) = 0 := by
    intro Z hZ j Q' D' N' hQ' hN'
    refine gen_all hHol hn hG _ (hdom _ hPne) Z N' j hr hPt hw hν ?_
    intro t v w hBN hPp
    rw [map_mul, map_prod] at hPp
    have hDbrp : MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) Dbr ≠ 0 := fun h => hPp (by rw [h, zero_mul])
    have hDcp : ∀ c ∈ S, MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) (Dc c) ≠ 0 := fun c hc h =>
      hPp (by rw [Finset.prod_eq_zero hc h, mul_zero])
    obtain ⟨Lam, hLam⟩ := hbrv _ hDbrp
    obtain ⟨u', hu'O, ha, hb⟩ := gen_point ED (orbitFinset ED u₀) S hOS Y Ys _ Lam hLam
      (betaF QM.T G t v w j) (betaF_add_mul QM.T G t v w j) Qc Dc Nc (fun c _ => hQc c) (fun c _ => hNc c)
      hDcp (fun c hc => by
        have huc : u c = u₀ := hSsub (Finset.mem_coe.2 hc)
        exact hu c t v w hBN.1 hBN.2.1 hBN.2.2.1 hBN.2.2.2.1 hBN.2.2.2.2.1 hBN.2.2.2.2.2 j (Qc c) (Dc c)
          (Nc c) (by rw [huc]; exact hQc c) (hNc c))
    have e := branchVal_orbit_eval ED (orbitFinset ED u₀) Z Q' hQ' D' N' hN' _ Lam hLam
      (betaF QM.T G t v w j fun a => MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) (Z a))
    rw [← e]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hu'O ?_)
    rcases hZ with rfl | rfl
    · rw [ha, sub_self]
    · rw [hb, sub_self]
  -- the orbit of `u₀` is the orbit of `sℓ`
  obtain ⟨vt, Nn, vc, wc, βc, -, -, hvt, hvρ, hcd, hgood⟩ := chart_good hG hch hrgen cpol hcpol
  obtain ⟨Qs, Ds, Ns, hDs, hQs, hNs⟩ := presentation_exists ED hd u₀ Ys hYs
  have hu₀ : u₀ ∈ orbitFinset ED sℓ := by
    refine hpolar vt hvt hvρ Nn vc wc βc hcd u₀ Qs Ds Ns hDs hQs hNs fun q hq hs j => ?_
    obtain ⟨hνq, hpq⟩ := hgood q hq hs
    obtain ⟨hPtq, hKq, -, -⟩ := hcd.2.2.2.2.2.2.2 q hq hs
    have h := key Ys (Or.inr rfl) j Qs Ds Ns hQs hNs _ _ _ hPtq hKq (hνq j)
    rw [hpq] at h
    exact h
  have hO : orbitFinset ED u₀ = orbitFinset ED sℓ := orbitFinset_eq hu₀
  exact key Y (Or.inl rfl) i Q D N (by rw [hO]; exact hQ) hN t v w hPt' hK (hν' i)

/-- **the glue of the seed** -/
theorem q_seedGlue (hHol : HolFDeriv) (hbr : BranchValExists)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n)
    (hd : ∀ s, 1 ≤ ED.d s)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
      ChartNearZero QM.T S3.Rsp G)
    (hrgen : RGeneric QM.T S3.Rsp) : QSeedGlue QM S3 ED sℓ :=
  q_seedGlue_of hHol hbr QM S3 ED sℓ hd (fun G hG hsep => q_seedFacts_of hHol QM S3 G hG hsep)
    hchart hrgen

/-- **the glue of the seed**, without the input `RGeneric` -/
theorem q_seedGlue' (hHol : HolFDeriv) (hbr : BranchValExists)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n)
    (hd : ∀ s, 1 ≤ ED.d s)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
      ChartNearZero QM.T S3.Rsp G) : QSeedGlue QM S3 ED sℓ :=
  q_seedGlue hHol hbr QM S3 ED sℓ hd hchart
    (rGeneric_of QM.T S3.Rsp fun l => denP_ne QM.T (Circle.QD.quarter_nonempty3 QM) S3.Rsp S3.hR l)

/-- **the seed of B3.16 at points** -/
theorem q_rootSeedB_proved (hHol : HolFDeriv)
    (hbr : BranchValExists) (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (hlt : twoK QM.T < (omegaGen QM.T).rank) (sℓ : Fin ED.n)
    (hGP : O15.GraphPolar QM.T S3.Rsp ED sℓ)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
      ChartNearZero QM.T S3.Rsp G) : QRootSeedB QM S3 ED sℓ :=
  q_seedGlue' hHol hbr QM S3 ED sℓ hd hchart (q_seedSelAt_proof hHol QM S3 ED hd hlt)
    (q_polarIdent_of QM S3 ED hd sℓ hGP)

end S3.GPt
