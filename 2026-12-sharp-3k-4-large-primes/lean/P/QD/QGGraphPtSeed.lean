import P.S3.GraphPtJoin
import P.QD.QGGraphPt
import P.QD.Chart19

/-!
# QD/QGGraphPtSeed — `GraphPt ⇐ RootSeedB` at the quarter

the graph at a point (the `P/S3/GraphPt*` files as copied in this tree) proves `GraphPt` from
`RootSeedB` (root seed with the extended chart, `P/S3/GraphPtContB.lean`), with `HolFDeriv`; the matched minimum is
used only through `MM.T` and nonempty lists. Here the same (script substitution, `MM.T ↦ QM.T`): `QOrbitRoot`,
`QRootSeedB`, `QRootAllB` (the statements at `QM.T`), `q_graphPt_of_rootSeedB : QRootSeedB → QGraphPt`
(`HolFDeriv` plugged by `holFDeriv` in `quarterSeed_of`).
-/

open MvPolynomial Matrix Circle Filter Topology S3 S3.PV

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

def QOrbitRoot (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker QM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, QM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 QM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptOf QM.T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, G16.BranchVal ED (ptOf QM.T t (G.y t v + w)) Lam →
        ∀ h₀ ∈ G.H0 QM.T t v, ∀ β : ℂ,
          ∏ u ∈ O15.orbitFinset ED sℓ, (∑ a, Lam u a * G16.Zt QM.T t (h₀ + β • w) a - β) = 0

theorem q_graphPt_of_orbitRoot {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {sℓ : Fin ED.n} (h : QOrbitRoot QM S3 ED sℓ) : Circle.QD.QGraphPt QM S3 ED sℓ := by
  classical
  intro G hG hsep
  obtain ⟨cZ, hcZ, hpt⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun t v w hP hw hnu hker hc Lam hLam => ?_⟩
  have hprod := hpt t v w hP hw hnu hker hc Lam hLam
  by_contra hne
  push Not at hne
  -- every index of the orbit fails somewhere on `H₀ × ℂ`
  have hφ : ∀ u ∈ O15.orbitFinset ED sℓ,
      ∃ x ∈ (H0sub QM.T G t v).prod (⊤ : Submodule ℂ ℂ), formOf QM.T t w (Lam u) x ≠ 0 := by
    intro u hu
    have hu' : u ∈ O15.orbitSet ED sℓ := by
      rw [← O15.coe_orbitFinset]; exact hu
    obtain ⟨h₀, hh₀, β, hβ⟩ := hne u hu'
    exact ⟨(h₀, β), ⟨mem_H0sub.2 hh₀, Submodule.mem_top⟩, by
      rw [formOf_apply]; exact fun h0 => hβ (sub_eq_zero.1 h0)⟩
  obtain ⟨x, hx, hall⟩ := O15.exists_forall_ne_zero ((H0sub QM.T G t v).prod (⊤ : Submodule ℂ ℂ))
    (fun u => formOf QM.T t w (Lam u)) (O15.orbitFinset ED sℓ) hφ
  have h0 := hprod x.1 (mem_H0sub.1 hx.1) x.2
  rw [Finset.prod_eq_zero_iff] at h0
  obtain ⟨u, hu, hz⟩ := h0
  exact hall u hu hz

def QRootSeedB (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
    ∃ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧ G.Pt t₀ v₀ ∧ w₀ ∈ G.Kker QM.T t₀ v₀ ∧
      (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) ∧
      ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), ‖t - t₀‖ < r → ‖v - v₀‖ < r → ‖w - w₀‖ < r → G.Pt t v →
        w ∈ G.Kker QM.T t v → (∀ i, G.nu t v w i ≠ 0) → ∀ i,
          RootRB ED sℓ (ptOf QM.T t (G.y t v + w)) (betaF QM.T G t v w i)

def QRootAllB (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → ChartSep G →
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker QM.T t v → (∀ i, G.nu t v w i ≠ 0) → ∀ i,
      RootRB ED sℓ (ptOf QM.T t (G.y t v + w)) (betaF QM.T G t v w i)

theorem q_rootAllB_of_rootSeedB (hHol : HolFDeriv) (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) (h : QRootSeedB QM S3 ED sℓ) : QRootAllB QM S3 ED sℓ := by
  intro G hG hsep t v w hpt hw hν i Y hY Q D N hQ hN
  have hn := Circle.QD.quarter_nonempty3 QM
  have hmain : Om G ⊆ {b : ℂ × (Idx m₁ m₂ m₃ → ℂ) | ∀ w ∈ G.Kker QM.T b.1 (projE' b.2),
      PhiF QM.T G Y N i (piE b) w = 0} := by
    refine subset_of_spread (isPreconnected_Om G) ?_ ?_
    · intro b hb
      obtain ⟨J, r, hr, hsub, hfr⟩ := local_frame hn hG hb
      refine ⟨Metric.ball b r, Metric.ball_mem_nhds b hr, ?_⟩
      rintro ⟨y, hy, hyA⟩
      have hev : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 (y, 0),
          PhiF QM.T G Y N i (piE x.1) (kapF QM.T hn J G x) = 0 := by
        have h1 := (isOpen_interior.eventually_mem hyA).and (Metric.isOpen_ball.eventually_mem hy)
        have h2 := (continuous_fst.continuousAt
          (x := ((y, 0) : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)))).eventually h1
        filter_upwards [h2] with x hx
        exact interior_subset hx.1 _ ((hfr x.1 hx.2).1 x.2)
      exact fun b' hb' => frame_spread hHol hn hG Y N i hsub hfr (x₀ := (y, 0)) hy hev b' hb'
    · obtain ⟨t₀, v₀, w₀, r, hr, hpt₀, hw₀, hν₀, hseed⟩ := h G hG hsep
      obtain ⟨hb₀, hpv₀⟩ := Om_of_pt hpt₀
      obtain ⟨J, r', hr', hsub, hfr⟩ := local_frame hn hG hb₀
      have hb₀' : (t₀, v₀) ∈ Metric.ball (t₀, v₀) r' := Metric.mem_ball_self hr'
      have hw₀' : w₀ ∈ G.Kker QM.T t₀ (projE' v₀) := by rw [hpv₀]; exact hw₀
      obtain ⟨e₀, he₀⟩ := (hfr _ hb₀').2 w₀ hw₀'
      have hpi₀ : piE (t₀, v₀) = (t₀, v₀) := by show (t₀, projE' v₀) = (t₀, v₀); rw [hpv₀]
      refine ⟨(t₀, v₀), hb₀, mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds _ hr') ?_)⟩
      refine fun b' hb' => frame_spread hHol hn hG Y N i hsub hfr (x₀ := ((t₀, v₀), e₀)) hb₀' ?_ b' hb'
      have hbox₀ : piE (((t₀, v₀), e₀) : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)).1 ∈ box G :=
        box_of_Om hb₀
      have hkd := differentiableAt_kapF (T := QM.T) hn J hG hbox₀
      have hpd : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1)
          ((t₀, v₀), e₀) := (differentiable_piE _).comp _ differentiableAt_fst
      have e1 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          x.1 ∈ Metric.ball (t₀, v₀) r' :=
        (continuous_fst.continuousAt (x := (((t₀, v₀), e₀) :
          (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)))).eventually (Metric.ball_mem_nhds _ hr')
      have e2 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          piE x.1 ∈ Metric.ball (t₀, v₀) r := by
        have h5 : ∀ᶠ y in 𝓝 (piE (t₀, v₀)), y ∈ Metric.ball (t₀, v₀) r := by
          rw [hpi₀]; exact Metric.ball_mem_nhds _ hr
        exact hpd.continuousAt.eventually h5
      have e3 : ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          kapF QM.T hn J G x ∈ Metric.ball w₀ r := by
        have h5 : ∀ᶠ y in 𝓝 (kapF QM.T hn J G ((t₀, v₀), e₀)), y ∈ Metric.ball w₀ r := by
          rw [← he₀]; exact Metric.ball_mem_nhds _ hr
        exact hkd.continuousAt.eventually h5
      have e4 : ∀ j, ∀ᶠ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 ((t₀, v₀), e₀),
          G.nu (piE x.1).1 (piE x.1).2 (kapF QM.T hn J G x) j ≠ 0 := fun j => by
        refine (differentiableAt_nu_fam hHol hG
          (zf := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1) hbox₀ hpd hkd
          j).continuousAt.eventually_ne ?_
        show G.nu t₀ (projE' v₀) (kapF QM.T hn J G ((t₀, v₀), e₀)) j ≠ 0
        rw [← he₀, hpv₀]; exact hν₀ j
      filter_upwards [e1, e2, e3, Filter.eventually_all.2 e4] with x h1 h2 h3 h4
      have hK := (hfr x.1 h1).1 x.2
      rw [PhiF_eq QM.T G Y N (h4 i)]
      rw [Metric.mem_ball, dist_eq_norm] at h2 h3
      have hs := hseed (piE x.1).1 (piE x.1).2 (kapF QM.T hn J G x)
        (lt_of_le_of_lt (norm_fst_le (piE x.1 - (t₀, v₀))) h2)
        (lt_of_le_of_lt (norm_snd_le (piE x.1 - (t₀, v₀))) h2) h3 (pt_of_Om (hsub h1)) hK h4 i Y hY Q D N hQ hN
      exact mul_eq_zero_of_right _ hs
  obtain ⟨hb, hpv⟩ := Om_of_pt hpt
  have hz := hmain hb w (by show w ∈ G.Kker QM.T t (projE' v); rw [hpv]; exact hw)
  have hpi : piE (t, v) = (t, v) := by show (t, projE' v) = (t, v); rw [hpv]
  rw [hpi, PhiF_eq QM.T G Y N (z := (t, v)) (hν i)] at hz
  exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ (hν i))

theorem q_orbitRoot_of_rootAllB {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (h : QRootAllB QM S3 ED sℓ) : QOrbitRoot QM S3 ED sℓ := by
  classical
  intro G hG hsep
  -- the generic block
  set PK : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) K :=
    (omegaP QM.T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K) with hPK
  have hPKeq : PK = (genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp QM.T • omegaGen QM.T := map_omegaP QM.T
  have hs0 : ((genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp QM.T) ≠ 0 := zpow_ne_zero _ genPt_none_ne_zero
  have hkerK : ∀ x : Idx m₁ m₂ m₃ → K, PK *ᵥ x = 0 → omegaGen QM.T *ᵥ x = 0 := by
    intro x hx
    rw [hPKeq, Matrix.smul_mulVec] at hx
    exact (smul_eq_zero.mp hx).resolve_left hs0
  obtain ⟨e, f, hef⟩ := exists_block_det_ne_zero PK
  set δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ := ((omegaP QM.T).submatrix e f).det with hδ
  have hδK : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K δ = (PK.submatrix e f).det := by
    rw [hδ, RingHom.map_det]; rfl
  have hδ0 : δ ≠ 0 := fun h0 => hef (by rw [← hδK, h0, map_zero])
  -- the Cramer kernel fields
  set Yc : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun c => kapR (omegaP QM.T) e f (fun a => MvPolynomial.C (c a)) with hYc
  have hYK : ∀ c, PolyKernelField QM.T (Yc c) := by
    intro c
    have e1 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (Yc c a)) =
        kap PK e f (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (MvPolynomial.C (c b))) :=
      funext fun a => kapR_map _ _ e f _ a
    have e2 := mulVec_kap PK e f (by rw [Fintype.card_fin]) hef
      (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (MvPolynomial.C (c b)))
    show _ ∈ Hgen QM.T
    rw [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply, e1]
    exact hkerK _ e2
  have hYp : ∀ (p : ZX m₁ m₂ m₃ → ℂ) c, (fun a => MvPolynomial.eval p (Yc c a)) =
      kap ((omegaP QM.T).map (MvPolynomial.eval p)) e f c := by
    intro p c
    funext a
    have := kapR_map (MvPolynomial.eval p) (omegaP QM.T) e f (fun a => MvPolynomial.C (c a)) a
    simpa only [MvPolynomial.eval_C] using this
  -- presentations of the orbit polynomials
  have hskew : ∀ a b, omegaGen QM.T b a = -omegaGen QM.T a b := by
    intro a b
    have := congrFun (congrFun (contract_transpose
      (fun i j k => (genPt (none : ZX m₁ m₂ m₃) : K) ^ (-(QM.T.K i j k))) (fun v => genPt (some v))) a) b
    rw [Matrix.transpose_apply, Matrix.neg_apply] at this
    exact this
  obtain ⟨J, hJ, hdetJ⟩ := exists_principal_det_ne_zero (omegaGen QM.T) hskew
  have pres : ∀ c : Idx m₁ m₂ m₃ → ℂ, ∃ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, D ≠ 0 ∧
      ∃ (Q : Polynomial K) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)),
        Q.map (algebraMap K Kb) = ∏ u ∈ orbitFinset ED sℓ,
          (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Yc c a)))) ∧
        N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q := by
    intro c
    obtain ⟨Q, hQ⟩ := orbitPoly_exists ED hd J hJ hdetJ sℓ (hYK c)
    obtain ⟨D, hD, N, hN⟩ := exists_presentation (R := MvPolynomial (ZX m₁ m₂ m₃) ℂ) Q
    exact ⟨D, hD, Q, N, hQ, hN⟩
  choose Dp hD Qp Np hQ hN using pres
  -- the moment curve
  set idx : Idx m₁ m₂ m₃ → ℕ := fun j => (Fintype.equivFin (Idx m₁ m₂ m₃) j).val with hidx
  have hinj : Function.Injective idx := fun a b hab =>
    (Fintype.equivFin (Idx m₁ m₂ m₃)).injective (Fin.ext hab)
  have hb : ∀ j, idx j < Fintype.card (Idx m₁ m₂ m₃) := fun j => (Fintype.equivFin (Idx m₁ m₂ m₃) j).isLt
  set cs : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s j => s ^ idx j with hcs
  set S : Finset ℂ := (Finset.range ((orbitFinset ED sℓ).card * Fintype.card (Idx m₁ m₂ m₃) + 1)).image
    (fun k : ℕ => (k : ℂ)) with hS
  have hScard : (orbitFinset ED sℓ).card * Fintype.card (Idx m₁ m₂ m₃) < S.card := by
    rw [hS, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  refine ⟨δ * ∏ s ∈ S, Dp (cs s), mul_ne_zero hδ0 (Finset.prod_ne_zero_iff.2 fun s _ => hD _), ?_⟩
  intro t v w hP hw hnu hker hc Lam hLam h₀ hh₀ β
  set p := ptOf QM.T t (G.y t v + w) with hp
  rw [map_mul, map_prod] at hc
  have hδp : MvPolynomial.eval p δ ≠ 0 := left_ne_zero_of_mul hc
  have hDp : ∀ s ∈ S, MvPolynomial.eval p (Dp (cs s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc)
  set Pp : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := (omegaP QM.T).map (MvPolynomial.eval p) with hPp
  have hδp' : (Pp.submatrix e f).det = MvPolynomial.eval p δ := by
    rw [hδ, RingHom.map_det]; rfl
  -- the linear forms
  set m : Fin ED.n → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ := fun u =>
    ∑ j, (ratL G QM.T t v w (Lam u) (kap Pp e f (fun b => if j = b then 1 else 0))) • LinearMap.proj j with hm
  have hmc : ∀ u c, m u c = ratL G QM.T t v w (Lam u) (kap Pp e f c) := by
    intro u c
    rw [kap_sum Pp e f c, map_sum]
    simp only [hm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hforms : ∀ s ∈ S, ∃ u ∈ orbitFinset ED sℓ, m u (fun j => s ^ idx j) = 0 := by
    intro s hs
    have hRB := h G hG hsep t v w hP hw hnu 0
    have hR : RootR ED sℓ p (fun a => MvPolynomial.eval p (Yc (cs s) a))
        (G.nu t v (Zt QM.T (-t) fun a => MvPolynomial.eval p (Yc (cs s) a)) 0 / G.nu t v w 0) :=
      fun Y hY hg Q D N hQ' hN' => by
        have h5 := hRB Y hY Q D N hQ' hN'
        rw [funext hg] at h5
        exact h5
    have hprod := rootR_prod hR (Yc (cs s)) (hYK _) (fun a => rfl) (Qp _) (Dp _) (Np _) (hQ _) (hN _) Lam hLam
    have h0 := (mul_eq_zero.mp hprod).resolve_left (hDp s hs)
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨u, hu, hz⟩ := h0
    refine ⟨u, hu, ?_⟩
    rw [show (fun j => s ^ idx j) = cs s from rfl, hmc, ← hYp p (cs s), ratL_apply]
    rw [sub_eq_zero] at hz ⊢
    exact hz.symm
  obtain ⟨u, hu, hmu⟩ := exists_form_eq_zero (orbitFinset ED sℓ) m idx hinj hb S hScard hforms
  -- the target vector
  set g := Zt QM.T t (h₀ + β • w) with hg
  have hkg : Pp *ᵥ g = 0 := omegaP_eval_mulVec ((hker (h₀ + β • w)).2 ⟨h₀, hh₀, β, rfl⟩)
  have hkc : Pp *ᵥ ((MvPolynomial.eval p δ)⁻¹ • g) = 0 := by rw [Matrix.mulVec_smul, hkg, smul_zero]
  have h1 := hmc u ((MvPolynomial.eval p δ)⁻¹ • g)
  rw [hmu, LinearMap.zero_apply, kap_of_ker Pp e f hkc, hδp', smul_smul, mul_inv_cancel₀ hδp, one_smul,
    ratL_apply, hg, ratio_eq hh₀ (hnu 0) β] at h1
  exact Finset.prod_eq_zero hu h1.symm

theorem q_graphPt_of_rootSeedB (hHol : HolFDeriv) {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (h : QRootSeedB QM S3 ED sℓ) :
    Circle.QD.QGraphPt QM S3 ED sℓ :=
  q_graphPt_of_orbitRoot (q_orbitRoot_of_rootAllB hd (q_rootAllB_of_rootSeedB hHol QM S3 ED sℓ h))

end S3.GPt

namespace Circle.QD

/-- **the seed of `quarterTangentGraph_of_seed`** from the graph eigenform and the quarter root seed -/
theorem quarterSeed_of {m₁ m₂ m₃ : ℕ} {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hG : _root_.S3.O15.GraphPolar QM.T S3.Rsp ED sℓ)
    (hR : _root_.S3.GPt.QRootSeedB QM S3 ED sℓ) :
    _root_.S3.O15.GraphPolar QM.T S3.Rsp ED sℓ ∧ QGraphPt QM S3 ED sℓ :=
  ⟨hG, _root_.S3.GPt.q_graphPt_of_rootSeedB S45.AlgBranch.holFDeriv hd hR⟩

end Circle.QD
