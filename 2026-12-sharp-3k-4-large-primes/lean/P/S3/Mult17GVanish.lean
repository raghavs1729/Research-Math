import P.S3.TanMain
import P.Circle.S45Statements

/-!
# S3/Mult17GVanish — `PtVanish` ((ii)(b)) from the Gauss-linear-fibre step of the tangency proof

w2-a6.tex l.1019–1021: "for `g ∈ H₀` small, `y_i + g_i` lies in the linear fibre of the Gauss map through `y_i`
(proof of Lemma w2-tangency(a)), hence in the hypersurface, and the restriction is a polynomial".

Extracted from `S3.tangencyAt_local` (TanLocal2): at the base point `(t₀, v₀)` of constant Hessian rank
(`gauss_base`, `GaussLinearFibre`), for chart points `(t, v)` near it, `w ∈ K(t,v)` with `ν_i(w) = 0` and `π_i w`
small, list `i` of `y(t,v) + w` equals list `i` of the graph point `y(t, v + π_i w)` (`fibre_move`, `y_list_eq`),
so `f_i` vanishes there; as `y ∈ H₀ ⊆ K ∩ ker ν_i`, the polynomial `q ↦ f_i(e^t, Z_t q)` vanishes on a neighbourhood
of `y` in the subspace `K ∩ ker ν_i`, hence on all of it, in particular on `H₀ = K ∩ ker ν`.

* `gauss_vanish_local` (hypotheses of `tangencyAt_local`, without irreducibility and claim (1));
* `ptVanish_of_chart`: `PtVanish` for any open set of points `p = (e^t, Z_t x')` whose `H₀(p)` is `Z_t H₀(t, v)` with
  `(t, v)` near the base point (the form in which the points enter);
* `gauss_vanish_top`: the same from the §3 data (the chart `G.star v₁ δs` of `tangencyB39_proof`).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

/-- the diagonal change `Z_t` -/
def Zt (T : Trio m₁ m₂ m₃) (t : ℂ) (q : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Complex.exp (t * (T.startOf a : ℂ)) * q a

/-- the complex line polynomial `c ↦ f(z, A + cB)` (same as `S3.M17.lineC`; this file cannot import the
`Mult17*` chain, see STATE: `S3.pderiv_eq_zero_of_onlyList` is declared both in TanCalc and in ProjKernel) -/
def lineZ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (A B : Idx m₁ m₂ m₃ → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun o => Option.elim o (Polynomial.C z)
    (fun a => Polynomial.C (A a) + Polynomial.X * Polynomial.C (B a))) f

theorem eval_lineZ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (A B : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) :
    (lineZ f z A B).eval c = evalZX (z, A + c • B) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [lineZ, MvPolynomial.aeval_C, evalZX, MvPolynomial.eval_C, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_C]
  | add f g hf hg => rw [lineZ] at hf hg ⊢; rw [map_add, Polynomial.eval_add, hf, hg, evalZX, evalZX, evalZX, map_add]
  | mul_X f o hf =>
    rw [lineZ] at hf ⊢
    rw [map_mul, Polynomial.eval_mul, hf, evalZX, evalZX, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    rcases o with _ | a
    · simp
    · simp only [Option.elim, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      try ring

theorem Fev_eq_lineC (T : Trio m₁ m₂ m₃) (t : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y d : Idx m₁ m₂ m₃ → ℂ)
    (c : ℂ) : Fev T t f (y + c • d) = (lineZ f (Complex.exp t) (Zt T t y) (Zt T t d)).eval c := by
  rw [eval_lineZ, Fev]
  congr 2
  funext a
  simp only [Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- a polynomial vanishing on a neighbourhood of `y` in an affine line through `y` vanishes on the line -/
theorem Fev_line_zero (T : Trio m₁ m₂ m₃) (t : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y d : Idx m₁ m₂ m₃ → ℂ)
    {r : ℝ} (hr : 0 < r) (h : ∀ c : ℂ, ‖c‖ < r → Fev T t f (y + c • d) = 0) : Fev T t f (y + d) = 0 := by
  set P := lineZ f (Complex.exp t) (Zt T t y) (Zt T t d)
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    refine (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds (0 : ℂ) hr)).mono fun c hc => ?_
    rw [Metric.mem_ball, dist_zero_right] at hc
    show P.IsRoot c
    rw [Polynomial.IsRoot, ← Fev_eq_lineC]
    exact h c hc
  have := Fev_eq_lineC T t f y d 1
  rw [one_smul] at this
  rw [this]
  show P.eval 1 = 0
  rw [hP, Polynomial.eval_zero]

set_option maxHeartbeats 4000000 in
/-- **`PtVanish` in chart coordinates**: near the Gauss base point, `f_i(e^t, Z_t q) = 0` for every
`q ∈ K(t, v)` with `ν_i(q) = 0` -/
theorem gauss_vanish_local (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hn : Nonempty3 m₁ m₂ m₃)
    (hH : IsFocalChart T Rsp H) (hsep : Sep H) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpk : ∀ t v, (H.sub v₁ δ₀).Pt t v → H.Pt t v ∧ ∃ Q : GoodPt H T t v, Hess2 H T t v Q.ρ₀ ∧
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ H.Kker T t v) ∧
        (∀ j, H.nu t v (vs j) = Pi.single j 1) ∧ Ident1 H T t v Q.ρ₀ vs)
    (i : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList i f)
    (hvanG : ∀ t v, (H.sub v₁ δ₀).Pt t v → Fev T t f (H.y t v) = 0) :
    ∃ t₀ v₀, (H.sub v₁ δ₀).Pt t₀ v₀ ∧ ∃ δ > 0, ∀ t v, (H.sub v₁ δ₀).Pt t v → ‖t - t₀‖ < δ → ‖v - v₀‖ < δ →
      ∀ q ∈ H.Kker T t v, H.nu t v q i = 0 → Fev T t f q = 0 := by
  classical
  obtain ⟨t₀, v₀, hpt0, δG, hδG, hGF⟩ := gauss_base hHol hGauss hn hH i hv₁ hδ₀ (fun t v h => (hpk t v h).1)
  obtain ⟨hPt0, -⟩ := hpk t₀ v₀ hpt0
  have hbox0 := pt_mem_box H hPt0
  rw [mem_box_iff] at hbox0
  set μ := min (H.ε - ‖t₀‖) (H.ρ - ‖v₀ - H.v₀‖)
  have hb1 : ‖t₀‖ < H.ε := hbox0.1
  have hb2 : ‖v₀ - H.v₀‖ < H.ρ := hbox0.2
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have hv01 : ‖v₀ - v₁‖ < δ₀ := hpt0.2.2.2
  have hν₁ : 0 < δ₀ - ‖v₀ - v₁‖ := by linarith
  set δ' := min δG (min (μ / 3) ((δ₀ - ‖v₀ - v₁‖) / 4))
  have hδ' : 0 < δ' := lt_min hδG (lt_min (by linarith) (by linarith))
  have hδ'G : δ' ≤ δG := min_le_left _ _
  have hδ'μ : δ' ≤ μ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'ν : δ' ≤ (δ₀ - ‖v₀ - v₁‖) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hμε : μ ≤ H.ε - ‖t₀‖ := min_le_left _ _
  have hμρ : μ ≤ H.ρ - ‖v₀ - H.v₀‖ := min_le_right _ _
  refine ⟨t₀, v₀, hpt0, δ', hδ', fun t v hsp h4 h5 q hq hqi => ?_⟩
  obtain ⟨h1, h2, hvE, h3⟩ := hsp
  obtain ⟨hPt, Q, H2, vs, hvs, hνvs, h1v⟩ := hpk t v ⟨h1, h2, hvE, h3⟩
  -- step A: `f` vanishes at `y + w` for `w ∈ K ∩ ker ν_i` with `π_i w` small
  have stepA : ∀ w ∈ H.Kker T t v, H.nu t v w i = 0 → ‖FocalChart.projL i w‖ < δ' →
      Fev T t f (H.y t v + w) = 0 := by
    intro w hw hwi h7
    have hker := gfn_kernel hn hH hsep hHol hPt Q H2 hvs hνvs h1v i hw hwi
    have hGF' : ∀ lam : Idx m₁ m₂ m₃ → ℂ, (∀ β, fderiv ℂ (fun q => fderiv ℂ (gfn H hn i t) q β) v lam = 0) →
        ‖lam‖ < δ' → ∀ β, fderiv ℂ (gfn H hn i t) (v + lam) β = fderiv ℂ (gfn H hn i t) v β :=
      fun lam hl hn' => hGF t v (lt_of_lt_of_le h4 hδ'G) (lt_of_lt_of_le h5 hδ'G) lam hl (lt_of_lt_of_le hn' hδ'G)
    have hslice : ∀ lam : Idx m₁ m₂ m₃ → ℂ, ‖lam‖ < δ' → v + lam ∈ slice H t := fun lam hl => by
      show (t, v + lam) ∈ box H
      rw [mem_box_iff]
      constructor
      · calc ‖t‖ = ‖t₀ + (t - t₀)‖ := by congr 1; abel
          _ ≤ ‖t₀‖ + ‖t - t₀‖ := norm_add_le _ _
          _ < H.ε := by linarith
      · calc ‖v + lam - H.v₀‖ = ‖(v₀ - H.v₀) + (v - v₀) + lam‖ := by congr 1; abel
          _ ≤ ‖v₀ - H.v₀‖ + ‖v - v₀‖ + ‖lam‖ := norm_add₃_le
          _ < H.ρ := by linarith
    obtain ⟨hp, -⟩ := fibre_move hn hH hHol hPt i hGF' hslice (projL_mem_E hn i _) hker h7
    have hv'' : (H.sub v₁ δ₀).Pt t (v + FocalChart.projL i w) := by
      refine ⟨h1, h2, Submodule.add_mem _ hvE (projL_mem_E hn i _), ?_⟩
      calc ‖v + FocalChart.projL i w - v₁‖ = ‖FocalChart.projL i w + (v - v₀) + (v₀ - v₁)‖ := by
            congr 1; abel
        _ ≤ ‖FocalChart.projL i w‖ + ‖v - v₀‖ + ‖v₀ - v₁‖ := norm_add₃_le
        _ < δ₀ := by linarith
    rw [← hvanG t _ hv'']
    refine evalZX_congr_list hf _ fun a ha => ?_
    show Complex.exp (t * (T.startOf a : ℂ)) * _ = Complex.exp (t * (T.startOf a : ℂ)) * _
    rw [← y_list_eq hwi hp a ha]
  -- step B: polynomial extension along the line from `y` to `q`
  have hyK : H.y t v ∈ H.Kker T t v := Q.y_mem_K
  have hyν : H.nu t v (H.y t v) i = 0 := by rw [Q.νy]; rfl
  set d := q - H.y t v
  have hdK : d ∈ H.Kker T t v := GoodPt.Kker_sub hq hyK
  have hdν : H.nu t v d i = 0 := by
    show H.nu t v (q - H.y t v) i = 0
    rw [← nuL_apply, map_sub, Pi.sub_apply, nuL_apply, nuL_apply, hqi, hyν, sub_zero]
  set Nd := ‖FocalChart.projL i d‖
  have hr : 0 < δ' / (Nd + 1) := div_pos hδ' (by positivity)
  have hline := Fev_line_zero T t f (H.y t v) d hr fun c hc => by
    refine stepA _ (GoodPt.Kker_smul c hdK) ?_ ?_
    · rw [← nuL_apply, map_smul, Pi.smul_apply, nuL_apply, hdν, smul_zero]
    · rw [← projLL_apply, map_smul, norm_smul, projLL_apply]
      calc ‖c‖ * Nd ≤ ‖c‖ * (Nd + 1) := by gcongr; linarith
        _ < δ' / (Nd + 1) * (Nd + 1) := by gcongr
        _ = δ' := div_mul_cancel₀ _ (by positivity)
  rwa [show H.y t v + d = q by simp [d]] at hline

/-- **`PtVanish` for points given in chart coordinates near the base point** (conclusion: the body of
`S3.M17.PtVanish f U H₀`, verbatim) -/
theorem ptVanish_of_chart {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {i : Fin 3} {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ₀ : ℝ}
    {t₀ : ℂ} {v₀ : Idx m₁ m₂ m₃ → ℂ} {δ : ℝ}
    (hvan : ∀ t v, (H.sub v₁ δ₀).Pt t v → ‖t - t₀‖ < δ → ‖v - v₀‖ < δ →
      ∀ q ∈ H.Kker T t v, H.nu t v q i = 0 → Fev T t f q = 0)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hU : ∀ p ∈ U, ∃ t v, (H.sub v₁ δ₀).Pt t v ∧ ‖t - t₀‖ < δ ∧ ‖v - v₀‖ < δ ∧ p.1 = Complex.exp t ∧
      ∀ q ∈ H₀ p, ∃ q' ∈ H.H0 T t v, q = Zt T t q') :
    ∀ p ∈ U, ∀ q ∈ H₀ p, evalZX (p.1, q) f = 0 := by
  intro p hp q hq
  obtain ⟨t, v, hsp, ht, hv, hp1, hH₀⟩ := hU p hp
  obtain ⟨q', ⟨hq'K, hq'ν⟩, rfl⟩ := hH₀ q hq
  have := hvan t v hsp ht hv q' hq'K (by rw [show H.nu t v q' = 0 from hq'ν]; rfl)
  rw [hp1]
  exact this


set_option maxHeartbeats 1600000 in
/-- **`PtVanish` in chart coordinates from the §3 data** (the chart `H = G.star v₁ δs` and the sub-chart of
`tangencyB39_proof`, same hypotheses): for each list `l` a focal chart `H` with a sub-chart of good points, a Gauss base
point `(t₀, v₀)` and a radius `δ` such that `f_l(e^t, Z_t q) = 0` for `(t, v)` near `(t₀, v₀)` and every
`q ∈ K(t, v)` with `ν_l(q) = 0` (in particular every `q ∈ H₀(t, v)`) -/
theorem gauss_vanish_top (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (l : Fin 3) :
    ∃ (H : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ₀ : ℝ), IsFocalChart MM.T S3.Rsp H ∧ Sep H ∧ 0 < δ₀ ∧
      (∀ t v, (H.sub v₁ δ₀).Pt t v → H.Pt t v ∧ ∃ Q : GoodPt H MM.T t v, Hess2 H MM.T t v Q.ρ₀ ∧
        ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ H.Kker MM.T t v) ∧
          (∀ j, H.nu t v (vs j) = Pi.single j 1) ∧ Ident1 H MM.T t v Q.ρ₀ vs) ∧
      ∃ t₀ v₀, (H.sub v₁ δ₀).Pt t₀ v₀ ∧ ∃ δ > 0, ∀ t v, (H.sub v₁ δ₀).Pt t v → ‖t - t₀‖ < δ → ‖v - v₀‖ < δ →
        ∀ q ∈ H.Kker MM.T t v, H.nu t v q l = 0 → Fev MM.T t (S3.f l) q = 0 := by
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
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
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
  have hvanG : ∀ t v, (H.sub v₁ δ₀).Pt t v → Fev MM.T t (S3.f l) (H.y t v) = 0 := by
    intro t v hsp
    have hPt := (hpk t v hsp).1
    have hptH : (Complex.exp t, fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * H.y t v a) ∈
        H.graphPoints MM.T := ⟨t, v, hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2, rfl⟩
    exact ((S3.hf l).1.2 (S3.f l) (S3.hf l).1.1).2 dvd_rfl _ (hok.graphPoints_sub hprod hptH)
  exact ⟨H, v₁, δ₀, hH, hsepH, hδ₀, hpk,
    gauss_vanish_local hHol hGauss hn hH hsepH hv₁ hδ₀ hpk l (S3.hf l).1.1 hvanG⟩

end S3
