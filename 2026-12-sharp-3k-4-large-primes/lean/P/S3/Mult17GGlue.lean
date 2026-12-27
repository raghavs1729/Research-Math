import P.S3.Mult17GDim

/-!
# S3/Mult17GGlue — the glue (ii)(d): `PtSplit` (+ continuity), `PtVanish`, `PtTransversal` ⇒ clause (ii) of
# `GraphPointwise`

w2-a6.tex l.1017–1022 ("Restrict `f_i` to `H` near `y ∈ H₀ ⊂ H` … So `ℓ` occurs in `f_i|_H` with multiplicity exactly
one"), at complex points. For a separating `h₀ ∈ H` chosen at one good point `p₀` (`choose_h0`) and the points `p`
near `p₀`: `h₀(p) ∈ ker ω_p = H₀(p) ⊕ ℂ w(p)` (`mem_ker_spec`, (a)), so `h₀(p) = q + c w` with `c = ℓ_p(h₀(p))`
(`ellv`); then `ε ↦ f(z, h₀(p) + εx)` (the specialization of `linePoly f h₀`) has the simple root `−c`
(`simple_root_at_point`, with (b)), the nondegeneracy being open in `p` (continuity of `w`, `ℓ`: `PtEigenCont`).

* `PtEigenCont` (**addition to (a)**, owner the local chart): `w` and a functional `ℓ_p = ⟨Lv p, ·⟩` continuous on `U`,
  `ℓ_p(w(p)) ≠ 0`, `ℓ_p = 0` on `H₀(p)` (for the chart: `ℓ = ν_i / ν_i(w)`);
* `glue_ii` (**the glue**): clause (ii) of `GraphPointwise` for `ℓv = ellv w Lv h₀`;
* `PtEigenRoot`: clause (i) of `GraphPointwise` in the matching form (owner the spectral graph);
* `graphPointwise_of_chart`: `GraphPointwise` from (a) + continuity, (b), (c) and `PtEigenRoot`.
-/

open Polynomial Circle Module S3.O15

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃

/-- the point `(z, x)` of a function on `ZX` -/
def toPt (p : ZX m₁ m₂ m₃ → ℂ) : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (p none, fun a => p (some a))

theorem continuous_toPt : Continuous (toPt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
  (continuous_apply none).prodMk (continuous_pi fun a => continuous_apply (some a))

theorem toPt_ptZX (z : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : toPt (ptZX z v) = (z, v) := rfl

/-- **continuity addition to (ii)(a)** (owner the local chart): `w` and the eigenform `ℓ_p = ⟨Lv p, ·⟩` are continuous on
`U`, `ℓ_p(w(p)) ≠ 0` and `ℓ_p` vanishes on `H₀(p)` -/
def PtEigenCont (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ContinuousOn w U ∧ ContinuousOn Lv U ∧
    ∀ p ∈ U, (∑ a, Lv p a * w p a ≠ 0) ∧ ∀ q ∈ H₀ p, ∑ a, Lv p a * q a = 0

/-- the value `ℓ_p(h₀(p))` of the eigenform at the specialization of `h₀` -/
def ellv (w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (h₀ : Idx m₁ m₂ m₃ → K)
    (p : ZX m₁ m₂ m₃ → ℂ) : ℂ :=
  (∑ a, Lv (toPt p) a * val p (h₀ a)) / (∑ a, Lv (toPt p) a * w (toPt p) a)

/-- regularity at `p₀` propagates to a neighbourhood, with continuous values -/
theorem regAt_nhds {σ : Type*} [Fintype σ] {p₀ : σ → ℂ} {a : FractionRing (MvPolynomial σ ℂ)} {v : ℂ}
    (h : RegAt p₀ a v) : ∃ d : MvPolynomial σ ℂ, MvPolynomial.eval p₀ d ≠ 0 ∧
      (∀ p, MvPolynomial.eval p d ≠ 0 → RegAt p a (val p a)) ∧
      ContinuousOn (fun p => val p a) {p | MvPolynomial.eval p d ≠ 0} := by
  obtain ⟨n, d, hd, e, -⟩ := h
  refine ⟨d, hd, fun p hp => by have h := regAt_of_frac e hp; rwa [← h.val_eq] at h, ?_⟩
  have : Set.EqOn (fun p => val p a) (fun p => MvPolynomial.eval p n / MvPolynomial.eval p d)
      {p | MvPolynomial.eval p d ≠ 0} := fun p hp => (regAt_of_frac e hp).val_eq
  refine ContinuousOn.congr ?_ this
  exact (MvPolynomial.continuous_eval n).continuousOn.div (MvPolynomial.continuous_eval d).continuousOn
    fun p hp => hp

theorem continuousOn_ptZX {X : Type*} [TopologicalSpace X] {s : Set X} {zf : X → ℂ}
    {vf : X → Idx m₁ m₂ m₃ → ℂ} (hz : ContinuousOn zf s) (hv : ContinuousOn vf s) :
    ContinuousOn (fun x => ptZX (zf x) (vf x)) s := by
  refine continuousOn_pi.2 fun o => ?_
  rcases o with _ | a
  · exact hz
  · exact (continuousOn_pi.1 hv) a

set_option maxHeartbeats 1000000 in
/-- **the glue (ii)(d)**: from (a) `PtSplit` with the continuity clause `PtEigenCont`, (b) `PtVanish`, (c)
`PtTransversal` on a nonempty open set `U` of points: a separating `h₀ ∈ H` and a nonempty open set `U'` of points
(inside `U`) at which `−ℓ_p(h₀(p))` is a simple root of the specialization of `ε ↦ f(z, h₀ + εx)` -/
theorem glue_ii (T : Trio m₁ m₂ m₃) (ED : EigenData T) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    {y w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (ha : PtSplit T U H₀ y w) (hcont : PtEigenCont U H₀ w Lv) (hb : PtVanish f U H₀)
    (hc : PtTransversal f U y w) :
    ∃ h₀ ∈ Hgen T, (∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) ∧
      ∃ U' : Set (ZX m₁ m₂ m₃ → ℂ), IsOpen U' ∧ U'.Nonempty ∧ (∀ p ∈ U', toPt p ∈ U) ∧
        ∀ p ∈ U', ∀ Pp, PolyAt p (linePoly f h₀) Pp → Pp.rootMultiplicity (-ellv w Lv h₀ p) = 1 := by
  classical
  obtain ⟨hw, hLv, hL⟩ := hcont
  obtain ⟨hs, hsH, hsep⟩ := exists_sep ED
  -- a good point `p₀`
  obtain ⟨D, hD, hDg⟩ := (generic_goodPt T).and (Generic.forall fun a => generic_regAt (σ := ZX m₁ m₂ m₃) (hs a))
  have hUo : IsOpen (toPt ⁻¹' U : Set (ZX m₁ m₂ m₃ → ℂ)) := hU.preimage continuous_toPt
  have hUn : (toPt ⁻¹' U : Set (ZX m₁ m₂ m₃ → ℂ)).Nonempty := by
    obtain ⟨P, hP⟩ := hne
    exact ⟨ptZX P.1 P.2, by simpa [toPt_ptZX] using hP⟩
  obtain ⟨p₀, hp₀U, hp₀D⟩ := exists_eval_ne_zero_of_open D hD _ hUo hUn
  obtain ⟨hgood, hsreg⟩ := hDg p₀ hp₀D
  set P₀ := toPt p₀
  have hp₀U' : P₀ ∈ U := hp₀U
  obtain ⟨hx₀, hy₀H, -, hker₀⟩ := ha P₀ hp₀U'
  have hy₀ker : y P₀ ∈ LinearMap.ker (omegaAt T p₀).mulVecLin := by
    have : y P₀ ∈ H₀ P₀ ⊔ Submodule.span ℂ {w P₀} := Submodule.mem_sup_left hy₀H
    rw [hker₀] at this; exact this
  obtain ⟨h₀, hh₀H, hh₀sep, hh₀reg, hh₀φ⟩ := choose_h0 T ED f hgood hsH hsep hsreg hy₀ker
    ((hL P₀ hp₀U').2 _ hy₀H) (hc P₀ hp₀U')
  refine ⟨h₀, hh₀H, hh₀sep, ?_⟩
  -- the neighbourhood
  choose d hd0 hdreg hdcont using fun a => regAt_nhds (hh₀reg a)
  set V : Set (ZX m₁ m₂ m₃ → ℂ) := toPt ⁻¹' U ∩ ({p | p none ≠ 0} ∩ ⋂ a, {p | MvPolynomial.eval p (d a) ≠ 0})
  have hVo : IsOpen V := by
    refine hUo.inter ((isOpen_ne_fun (continuous_apply none) continuous_const).inter ?_)
    exact isOpen_iInter_of_finite fun a => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hVU : ∀ p ∈ V, toPt p ∈ U := fun p hp => hp.1
  have hVreg : ∀ p ∈ V, ∀ a, RegAt p (h₀ a) (val p (h₀ a)) := fun p hp a =>
    hdreg a p (Set.mem_iInter.1 hp.2.2 a)
  set F : (ZX m₁ m₂ m₃ → ℂ) → ℂ := fun p => ∑ a, MvPolynomial.eval
    (ptZX (p none) (projAt (Lv (toPt p)) (w (toPt p)) (toPt p).2 (vval p h₀)))
      (MvPolynomial.pderiv (some a) f) * w (toPt p) a
  have hwc : ContinuousOn (fun p => w (toPt p)) V :=
    hw.comp continuous_toPt.continuousOn fun p hp => hVU p hp
  have hLc : ContinuousOn (fun p => Lv (toPt p)) V :=
    hLv.comp continuous_toPt.continuousOn fun p hp => hVU p hp
  have hvc : ContinuousOn (fun p => vval p h₀) V :=
    continuousOn_pi.2 fun a => (hdcont a).mono fun p hp => Set.mem_iInter.1 hp.2.2 a
  have hxc : ContinuousOn (fun p : ZX m₁ m₂ m₃ → ℂ => (toPt p).2) V :=
    (continuous_snd.comp continuous_toPt).continuousOn
  have hsumc : ∀ {g : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}, ContinuousOn g V →
      ContinuousOn (fun p => ∑ a, Lv (toPt p) a * g p a) V := fun {g} hg =>
    continuousOn_finsetSum _ fun a _ => ((continuousOn_pi.1 hLc) a).mul ((continuousOn_pi.1 hg) a)
  have hdivc : ContinuousOn (fun p => (∑ a, Lv (toPt p) a * vval p h₀ a) /
      (∑ a, Lv (toPt p) a * w (toPt p) a)) V :=
    (hsumc hvc).div (hsumc hwc) fun p hp => (hL _ (hVU p hp)).1
  have hsmulc : ContinuousOn (fun p => ((∑ a, Lv (toPt p) a * vval p h₀ a) /
      (∑ a, Lv (toPt p) a * w (toPt p) a)) • (toPt p).2) V := hdivc.smul hxc
  have hprojc : ContinuousOn (fun p => projAt (Lv (toPt p)) (w (toPt p)) (toPt p).2 (vval p h₀)) V :=
    hvc.sub hsmulc
  have hFc : ContinuousOn F V := by
    refine continuousOn_finsetSum _ fun a _ => ContinuousOn.mul ?_ ((continuousOn_pi.1 hwc) a)
    exact (MvPolynomial.continuous_eval _).comp_continuousOn
      (continuousOn_ptZX (continuous_apply none).continuousOn hprojc)
  refine ⟨V ∩ F ⁻¹' {0}ᶜ, hFc.isOpen_inter_preimage hVo isOpen_compl_singleton, ⟨p₀, ?_, ?_⟩,
    fun p hp => hVU p hp.1, ?_⟩
  · refine ⟨hp₀U, hgood.1, Set.mem_iInter.2 fun a => hd0 a⟩
  · exact hh₀φ
  -- at a point of `U'`
  rintro p ⟨hpV, hpF⟩ Pp hPp
  have hpU := hVU p hpV
  have hz : p none ≠ 0 := hpV.2.1
  rw [hPp.unique (polyAt_linePoly f h₀ p (hVreg p hpV))]
  obtain ⟨hx, hyH, -, hker⟩ := ha (toPt p) hpU
  have hhker : vval p h₀ ∈ H₀ (toPt p) ⊔ Submodule.span ℂ {w (toPt p)} := by
    rw [hker]; exact mem_ker_spec T hz hh₀H (hVreg p hpV)
  obtain ⟨q, hq, r, hr, hqr⟩ := Submodule.mem_sup.1 hhker
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hr
  have hβ : ellv w Lv h₀ p = β := by
    have hs : ∑ a, Lv (toPt p) a * val p (h₀ a) = β * ∑ a, Lv (toPt p) a * w (toPt p) a := by
      have e : ∀ a, val p (h₀ a) = q a + β * w (toPt p) a := fun a => by
        have := congrFun hqr a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        exact this.symm
      simp only [e, mul_add, Finset.sum_add_distrib, (hL _ hpU).2 q hq, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [ellv, hs, mul_div_cancel_right₀ _ (hL _ hpU).1]
  refine simple_root_at_point f (p none) (H₀ (toPt p)) hx hyH hq (by rw [hβ]; exact hqr.symm)
    (fun g hg => hb _ hpU g hg) ?_
  exact hpF

/-- **clause (i) of `GraphPointwise` in the form matching `glue_ii`** (owner the spectral graph; B3.16 at points): for every
separating `h₀ ∈ H`, off a nonzero polynomial, at points of `U` the value `−ℓ_p(h₀(p))` is a root of the
specialization of `minpoly_𝕂(−λ_{sℓ}(h₀))` -/
def PtEigenRoot (T : Trio m₁ m₂ m₃) (ED : EigenData T) (sℓ : Fin ED.n) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ h₀ ∈ Hgen T, (∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) →
    ∃ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, D ≠ 0 ∧ ∀ p, toPt p ∈ U → MvPolynomial.eval p D ≠ 0 →
      ∀ Qp, PolyAt p (minpoly K (-(ED.lam sℓ (toBar h₀)))) Qp → Qp.IsRoot (-ellv w Lv h₀ p)

/-- the chart inputs of `GraphPointwise`: (a) + continuity, (b), (c) (Gauss fibre step) and (i),
for one open set of points -/
def GraphChartPt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → ∀ l : Fin 3,
      ∃ (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
        (y w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ), IsOpen U ∧ U.Nonempty ∧
        PtSplit MM.T U H₀ y w ∧ PtEigenCont U H₀ w Lv ∧ PtVanish (S3.f l) U H₀ ∧ PtTransversal (S3.f l) U y w ∧
        PtEigenRoot MM.T ED sℓ U w Lv

/-- **`GraphPointwise` from the chart inputs** -/
theorem graphPointwise_of_chart (h : GraphChartPt) : GraphPointwise := by
  intro m₁ m₂ m₃ MM S3 ED hd sℓ hsℓ l
  obtain ⟨U, H₀, y, w, Lv, hU, hne, ha, hcont, hb, hc, hi⟩ := h MM S3 ED hd sℓ hsℓ l
  obtain ⟨h₀, hh₀, hsep, U', hU', hne', hU'U, hii⟩ := glue_ii MM.T ED (S3.f l) hU hne ha hcont hb hc
  obtain ⟨D, hD, hDi⟩ := hi h₀ hh₀ hsep
  obtain ⟨p₁, hp₁, hp₁D⟩ := exists_eval_ne_zero_of_open D hD U' hU' hne'
  refine ⟨h₀, hh₀, hsep, U' ∩ {p | MvPolynomial.eval p D ≠ 0}, ellv w Lv h₀,
    hU'.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const), ⟨p₁, hp₁, hp₁D⟩,
    fun p hp Qp hQp => hDi p (hU'U p hp.1) hp.2 Qp hQp, fun p hp Pp hPp => hii p hp.1 Pp hPp⟩

end S3.M17

namespace S3.M17

/-- **B3.17(b)** (consumer form) from the chart inputs -/
theorem multOneDelta_of_chart (h : GraphChartPt) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  multOneDelta_of_pointwise (graphPointwise_of_chart h)

end S3.M17
