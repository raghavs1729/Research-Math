import P.S3.GraphPtSeedSel
import P.S3.GraphPtContC
import P.S3.GraphPtSeedSelB

/-!
# S3/GraphPtSeedSelPf — proof of `SeedSelAt` (piece (i) of the seed)

`seedSelAt_proof : HolFDeriv → … → SeedSelAt MM S3 ED`.

Proof. Around `(t₀, v₀)` the kernel has a frame `kapF` on a ball (`local_frame`); the parameter domain is
`S = ball × ℂ^D` (open, convex) and every bundle point over the ball has a parameter. For a polynomial kernel field
`Y`: at the bundle points where `BFacts` hold, `seedB1` gives `E(p) · ∏_O N_O(p)(β)^{2 d_O} = 0` (`bfacts_point`),
with `β = betaF_i` for every `i`. With the denominators cleared (`PhiF`) this is an identity of holomorphic
functions near one point of `S`, hence on `S`; `E ∘ p` is not identically zero on `S` (density), so one factor
vanishes identically (`exists_eqOn_zero_of_prod`): an orbit `O`. For any presentation `(Q, D, N)` of `O` and any
`i`: `D_O N = D N_O` (`presentation_unique`), so `(D_O ∘ p) · PhiF_{N,i}` vanishes near that point, hence on `S`,
and `D_O ∘ p` is not identically zero.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- at a bundle point where `BFacts` hold: all `betaF_i` agree, and `seedB1` applies -/
theorem bfacts_point {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) (hlt : twoK T < (omegaGen T).rank) {t : ℂ}
    {v w : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) (hν : ∀ i, G.nu t v w i ≠ 0) (hB : BFacts T G t v w)
    (Y : Idx m₁ m₂ m₃ → R) (hY : PolyKernelField T Y) :
    ∃ β : ℂ, (∀ i, betaF T G t v w i (fun a => MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a)) = β) ∧
      ∀ (J : Finset (Idx m₁ m₂ m₃)), J.card = (omegaGen T).rank → ∀ (D E : R) (m : ℕ) (N : Polynomial R),
        (N.map (algebraMap R K)).map (algebraMap K Kb) =
          Polynomial.C (algebraMap K Kb (algebraMap R K D)) *
            ∏ s, (Polynomial.X - Polynomial.C (ED.lam s (toBar fun a => algebraMap _ K (Y a)))) ^ (2 * ED.d s) →
        algebraMap R K E =
          (genPt (none : ZX m₁ m₂ m₃) : K) ^ m * (Matrix.of fun a b : J => omegaGen T a.1 b.1).det →
        MvPolynomial.eval (ptOf T t (G.y t v + w)) E *
          (N.map (MvPolynomial.eval (ptOf T t (G.y t v + w)))).eval β = 0 := by
  obtain ⟨h₀, h₀H, c, hc⟩ := hB.1 _ (polyKernel_Lt Y hY t (G.y t v + w))
  have hg : (fun a => MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a)) = Zt T t (h₀ + c • w) := by
    rw [← hc]
    have := Zt_neg T (-t) (fun a => MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a))
    rw [neg_neg] at this
    exact this.symm
  refine ⟨c, fun i => by rw [hg]; exact betaF_eq T G (hν i) h₀H c, ?_⟩
  intro J hJ D E m N hN hEq
  exact seedB1 ED G t v w h₀ c (pt_rank hG hpt) hlt (hB.2 h₀ h₀H c) Y hY (fun a => congrFun hg a) J hJ D E m N
    hN hEq

/-- **piece (i) of the seed** -/
theorem seedSelAt_proof (hHol : HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s) (hlt : twoK MM.T < (omegaGen MM.T).rank) :
    SeedSelAt MM S3 ED := by
  intro G hG hsep t₀ v₀ w₀ hPt hw hν hfacts hdom
  have hn := nonempty3_of_MM MM
  obtain ⟨hb₀, hpv₀⟩ := Om_of_pt hPt
  obtain ⟨Jf, r, hr, hsub, hfr⟩ := local_frame (T := MM.T) hn hG hb₀
  set S : Set ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) := Metric.ball (t₀, v₀) r ×ˢ Set.univ with hSdef
  have hS : IsOpen S := Metric.isOpen_ball.prod isOpen_univ
  have hc : Convex ℝ S := (convex_ball (t₀, v₀) r).prod convex_univ
  -- differentiability
  have hpd : ∀ x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)), DifferentiableAt ℂ (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) x :=
    fun x => (differentiable_piE _).comp x differentiableAt_fst
  have hkd : ∀ x ∈ S, DifferentiableAt ℂ (kapF MM.T hn Jf G) x :=
    fun x hx => differentiableAt_kapF hn Jf hG (box_of_Om (hsub hx.1))
  have hPhi : ∀ (Y : Idx m₁ m₂ m₃ → R) (N : Polynomial R) (i : Fin 3),
      DifferentiableOn ℂ (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => PhiF MM.T G Y N i (piE x.1) (kapF MM.T hn Jf G x)) S := fun Y N i x hx =>
    (differentiableAt_PhiF hHol hG Y N i (zf := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) (wf := kapF MM.T hn Jf G)
      (box_of_Om (hsub hx.1)) (hpd x) (hkd x hx)).differentiableWithinAt
  have hEv : ∀ P : R, DifferentiableOn ℂ (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) P) S := fun P x hx =>
    (differentiableAt_mvEval P (f := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x))
      (differentiableAt_chartPt (T := MM.T) hG (zf := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) (wf := kapF MM.T hn Jf G)
        (box_of_Om (hsub hx.1)) (hpd x) (hkd x hx))).differentiableWithinAt
  -- every bundle point over the ball has a parameter
  have hpar : ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), ‖t - t₀‖ < r → ‖v - v₀‖ < r → G.Pt t v →
      w ∈ G.Kker MM.T t v → ∃ x ∈ S, piE x.1 = (t, v) ∧ kapF MM.T hn Jf G x = w := by
    intro t v w ht hv hpt hK
    obtain ⟨-, hpv⟩ := Om_of_pt hpt
    have hb : (t, v) ∈ Metric.ball (t₀, v₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      exact ⟨ht, hv⟩
    obtain ⟨e, he⟩ := (hfr _ hb).2 w (by show w ∈ G.Kker MM.T t (projE' v); rw [hpv]; exact hK)
    exact ⟨((t, v), e), ⟨hb, trivial⟩, by show (t, projE' v) = (t, v); rw [hpv], he.symm⟩
  -- the facts near one parameter
  obtain ⟨t₁, v₁, w₁, r₁, hr₁, hN₁, hF₁⟩ := hfacts r hr
  obtain ⟨ht₁, hv₁, -, hPt₁, hK₁, hν₁⟩ := hN₁
  obtain ⟨x₁, hx₁S, hx₁z, hx₁w⟩ := hpar t₁ v₁ w₁ ht₁ hv₁ hPt₁ hK₁
  have hgood : ∀ᶠ x in 𝓝 x₁, x ∈ S ∧ G.Pt (piE x.1).1 (piE x.1).2 ∧ (∀ i, G.nu (piE x.1).1 (piE x.1).2 (kapF MM.T hn Jf G x) i ≠ 0) ∧
      BFacts MM.T G (piE x.1).1 (piE x.1).2 (kapF MM.T hn Jf G x) := by
    have e1 : ∀ᶠ x in 𝓝 x₁, x ∈ S := hS.eventually_mem hx₁S
    have e2 : ∀ᶠ x in 𝓝 x₁, piE x.1 ∈ Metric.ball (t₁, v₁) r₁ := by
      have h5 : ∀ᶠ y in 𝓝 (piE x₁.1), y ∈ Metric.ball (t₁, v₁) r₁ := by
        rw [hx₁z]; exact Metric.ball_mem_nhds _ hr₁
      exact (hpd x₁).continuousAt.eventually h5
    have e3 : ∀ᶠ x in 𝓝 x₁, kapF MM.T hn Jf G x ∈ Metric.ball w₁ r₁ := by
      have h5 : ∀ᶠ y in 𝓝 (kapF MM.T hn Jf G x₁), y ∈ Metric.ball w₁ r₁ := by
        rw [hx₁w]; exact Metric.ball_mem_nhds _ hr₁
      exact (hkd x₁ hx₁S).continuousAt.eventually h5
    have e4 : ∀ j, ∀ᶠ x in 𝓝 x₁, G.nu (piE x.1).1 (piE x.1).2 (kapF MM.T hn Jf G x) j ≠ 0 := fun j => by
      refine (differentiableAt_nu_fam hHol hG (zf := fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => piE x.1) (box_of_Om (hsub hx₁S.1))
        (hpd x₁) (hkd x₁ hx₁S) j).continuousAt.eventually_ne ?_
      show G.nu (piE x₁.1).1 (piE x₁.1).2 (kapF MM.T hn Jf G x₁) j ≠ 0
      rw [hx₁z, hx₁w]; exact hν₁ j
    filter_upwards [e1, e2, e3, Filter.eventually_all.2 e4] with x h1 h2 h3 h4
    have hpt : G.Pt (piE x.1).1 (piE x.1).2 := pt_of_Om (hsub h1.1)
    have hK : (kapF MM.T hn Jf G x) ∈ G.Kker MM.T (piE x.1).1 (piE x.1).2 := (hfr x.1 h1.1).1 x.2
    rw [Metric.mem_ball, dist_eq_norm] at h2 h3
    exact ⟨h1, hpt, h4, hF₁ _ _ _ ⟨lt_of_le_of_lt (norm_fst_le (piE x.1 - (t₁, v₁))) h2,
      lt_of_le_of_lt (norm_snd_le (piE x.1 - (t₁, v₁))) h2, h3, hpt, hK, h4⟩⟩
  -- identity theorem on `S`
  have hid : ∀ f : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) → ℂ, DifferentiableOn ℂ f S → (∀ᶠ x in 𝓝 x₁, f x = 0) → ∀ x ∈ S, f x = 0 :=
    fun f hf h0 => eqOn_zero_of_convex hS hc hf hx₁S h0
  -- density
  have hnz : ∀ P : R, P ≠ 0 → ¬ ∀ x ∈ S, MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) P = 0 := by
    intro P hP hall
    obtain ⟨t, v, w, ⟨ht, hv, -, hpt, hK, -⟩, hne⟩ := hdom P hP r hr
    obtain ⟨x, hxS, hxz, hxw⟩ := hpar t v w ht hv hpt hK
    apply hne
    have := hall x hxS
    rw [hxz, hxw] at this
    exact this
  -- the algebra
  obtain ⟨J, hJ, hdet, E, m, hE0, hEq⟩ := exists_minor MM.T
  refine ⟨r, hr, fun Y hY => ?_⟩
  obtain ⟨𝒪, QO, DO, NO, e, hO, hfull⟩ := exists_orbit_data ED hd J hJ hdet Y hY
  have hpw : ∀ᶠ x in 𝓝 x₁, x ∈ S ∧ (∀ i, G.nu (piE x.1).1 (piE x.1).2 (kapF MM.T hn Jf G x) i ≠ 0) ∧ ∃ β : ℂ,
      (∀ i, betaF MM.T G (piE x.1).1 (piE x.1).2 (kapF MM.T hn Jf G x) i (fun a => MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) (Y a)) = β) ∧
      MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) E *
        ((∏ O ∈ 𝒪, NO O ^ e O).map (MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)))).eval β = 0 := by
    filter_upwards [hgood] with x hx
    obtain ⟨h1, hpt, h4, hB⟩ := hx
    obtain ⟨β, hβ, hall⟩ := bfacts_point ED hG hlt hpt h4 hB Y hY
    exact ⟨h1, h4, β, hβ, hall J hJ _ E m _ hfull hEq⟩
  -- the product vanishes on `S`
  have hprodD : DifferentiableOn ℂ
      (fun x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) => ∏ O ∈ 𝒪, PhiF MM.T G Y (NO O) 0 (piE x.1) (kapF MM.T hn Jf G x) ^ e O) S :=
    differentiableOn_fprod 𝒪 (f := fun O (x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ))) => PhiF MM.T G Y (NO O) 0 (piE x.1) (kapF MM.T hn Jf G x) ^ e O)
      fun O _ => (hPhi Y (NO O) 0).fun_pow _
  have h1 : ∀ x ∈ S, MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) E *
      ∏ O ∈ 𝒪, PhiF MM.T G Y (NO O) 0 (piE x.1) (kapF MM.T hn Jf G x) ^ e O = 0 := by
    refine hid _ ((hEv E).mul hprodD) ?_
    filter_upwards [hpw] with x hx
    obtain ⟨-, h4, β, hβ, hz⟩ := hx
    rcases mul_eq_zero.1 hz with hz | hz
    · exact mul_eq_zero_of_left hz _
    · rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
      obtain ⟨O, hOm, hz⟩ := hz
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hOm ?_)
      rw [PhiF_eq MM.T G Y (NO O) (h4 0), hβ 0, mul_pow]
      rw [Polynomial.map_pow, Polynomial.eval_pow] at hz
      rw [hz, mul_zero]
  have h2 : ∀ x ∈ S, ∏ O ∈ 𝒪, PhiF MM.T G Y (NO O) 0 (piE x.1) (kapF MM.T hn Jf G x) ^ e O = 0 :=
    (eqOn_zero_or_of_mul hS hc (hEv E) hprodD h1).resolve_left (hnz E hE0)
  obtain ⟨O, hOm, hz⟩ := exists_eqOn_zero_of_prod hS hc ⟨x₁, hx₁S⟩ 𝒪
    (f := fun O (x : ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ))) => PhiF MM.T G Y (NO O) 0 (piE x.1) (kapF MM.T hn Jf G x) ^ e O)
    (fun O _ => (hPhi Y (NO O) 0).fun_pow _) h2
  have h3 : ∀ x ∈ S, PhiF MM.T G Y (NO O) 0 (piE x.1) (kapF MM.T hn Jf G x) = 0 :=
    fun x hx => eq_zero_of_pow_eq_zero (hz x hx)
  obtain ⟨u, rfl, hDO, hQO, hNO⟩ := hO O hOm
  refine ⟨u, ?_⟩
  intro t v w ht hv hw' hpt hK hν' i Q D N hQ hN
  have hpres : Polynomial.C (DO (orbitFinset ED u)) * N = Polynomial.C D * NO (orbitFinset ED u) :=
    presentation_unique hQO hQ hNO hN
  have h4 : ∀ x ∈ S, MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) (DO (orbitFinset ED u)) *
      PhiF MM.T G Y N i (piE x.1) (kapF MM.T hn Jf G x) = 0 := by
    refine hid _ ((hEv _).mul (hPhi Y N i)) ?_
    filter_upwards [hpw] with x hx
    obtain ⟨hxS, h4, β, hβ, -⟩ := hx
    have hz0 := h3 x hxS
    rw [PhiF_eq MM.T G Y _ (h4 0), hβ 0] at hz0
    have hz1 := (mul_eq_zero.1 hz0).resolve_left (pow_ne_zero _ (h4 0))
    have hz2 := congrArg (fun P : Polynomial R => (P.map (MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)))).eval β) hpres
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, hz1,
      mul_zero] at hz2
    show MvPolynomial.eval (chartPt MM.T G (piE x.1) (kapF MM.T hn Jf G x)) (DO (orbitFinset ED u)) * PhiF MM.T G Y N i (piE x.1) (kapF MM.T hn Jf G x) = 0
    rw [PhiF_eq MM.T G Y N (h4 i), hβ i, mul_left_comm, hz2, mul_zero]
  have h5 : ∀ x ∈ S, PhiF MM.T G Y N i (piE x.1) (kapF MM.T hn Jf G x) = 0 :=
    (eqOn_zero_or_of_mul hS hc (hEv _) (hPhi Y N i) h4).resolve_left (hnz _ hDO)
  obtain ⟨x, hxS, hxz, hxw⟩ := hpar t v w ht hv hpt hK
  have hz' := h5 x hxS
  rw [hxz, hxw, PhiF_eq MM.T G Y N (z := (t, v)) (hν' i)] at hz'
  exact (mul_eq_zero.1 hz').resolve_left (pow_ne_zero _ (hν' i))

end S3.GPt

#print axioms S3.GPt.seedSelAt_proof
