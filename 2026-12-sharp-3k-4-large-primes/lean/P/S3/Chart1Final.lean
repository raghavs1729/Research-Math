import P.S3.Chart1Main
import P.Circle.QStatements

/-!
# S3/Chart1Final — injectivity of the chart derivative and `chartBaseT_of`
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {hn : Nonempty3 m₁ m₂ m₃} {J : Finset (Idx m₁ m₂ m₃)} {O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))}

local notation "PP" => Fin (dE m₁ m₂ m₃ + 1) → ℂ

theorem tri_comb {τ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ}
    (hA : Alt3 τ) (e : Fin 3 → ℂ) (U : Fin 3 → Idx m₁ m₂ m₃ → ℂ) :
    τ (∑ l, e l • U l) (U 1) (U 2) = e 0 * τ (U 0) (U 1) (U 2) ∧
    τ (∑ l, e l • U l) (U 2) (U 0) = e 1 * τ (U 0) (U 1) (U 2) ∧
    τ (∑ l, e l • U l) (U 0) (U 1) = e 2 * τ (U 0) (U 1) (U 2) := by
  have c1 : τ (U 1) (U 2) (U 0) = τ (U 0) (U 1) (U 2) := by rw [hA.h23, hA.h12, neg_neg]
  have c2 : τ (U 2) (U 0) (U 1) = τ (U 0) (U 1) (U 2) := by rw [hA.h12, hA.h23, neg_neg]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hA.self12, hA.self13, hA.self23, mul_zero, add_zero, zero_add, c1, c2]

theorem tg_eq_zero (hn : Nonempty3 m₁ m₂ m₃) {t : ℂ} (ht : t ≠ 0) (v : Idx m₁ m₂ m₃ → ℂ) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (h : tg G t v w = 0) : w = 0 := by
  simp only [tg] at h
  have h1 := congrArg us h
  rw [us_add, us_smul, us_eOf hn, show us w = 0 from funext fun l => (Submodule.mem_iInf _).1 hw l,
    zero_add] at h1
  have h1' : t • fderiv ℂ (fun w' => G.p t w') v w = 0 := by
    rw [h1]; funext l; simp [us]
  have h2 : fderiv ℂ (fun w' => G.p t w') v w = 0 := (smul_eq_zero.1 h1').resolve_left ht
  rw [h2, eOf_zero, smul_zero, add_zero] at h
  exact h

theorem injective_dPsiC (hG : IsFocalChart T Rsp G) (hcard : J.card = twoK T) {b₁ : PP}
    (hb₁ : b₁ ∈ Cset T hn J G O) (x : PP × (Fin 3 → ℂ)) (hx : fderiv ℂ (PsiC T hn J G) (b₁, 0) x = 0) :
    x = 0 := by
  obtain ⟨db, dc⟩ := x
  have hd := (differentiableAt_PsiC (u := (b₁, 0)) hG hb₁).hasFDerivAt
  set γ : ℂ → PP × (Fin 3 → ℂ) := fun c => (b₁ + c • db, c • dc) with hγdef
  have hγ : HasDerivAt γ (db, dc) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const db).const_add b₁
    · simpa using (hasDerivAt_id (0 : ℂ)).smul_const dc
  have hcomp : HasDerivAt (fun c => PsiC T hn J G (γ c)) (fderiv ℂ (PsiC T hn J G) (b₁, 0) (db, dc)) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hγ (by simp [hγdef])
  rw [hx] at hcomp
  -- the `z`-component: `dt = 0`
  have hz : HasDerivAt (fun c => PsiC T hn J G (γ c) none) 0 0 := hasDerivAt_pi.1 hcomp none
  have ez : (fun c => PsiC T hn J G (γ c) none) = fun c => Complex.exp (b₁ 0 + c * db 0) := by
    funext c
    show Complex.exp (tf (b₁ + c • db)) + ∑ j, (c • dc) j * (0 : ℂ) = _
    simp [tf]
  rw [ez] at hz
  have hz' : HasDerivAt (fun c : ℂ => Complex.exp (b₁ 0 + c * db 0)) (Complex.exp (b₁ 0) * db 0) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).mul_const (db 0)).const_add (b₁ 0)).cexp
    simpa using this
  have hdb0 : db 0 = 0 := by
    have := hz.unique hz'
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
  -- the `x`-components
  set t₁ := tf b₁ with ht₁
  set v₁ := vf b₁ with hv₁
  set dv := vf db with hdv
  have hpt := pt_of_C hb₁
  have ht0 : t₁ ≠ 0 := hb₁.2.2.1
  have htf : ∀ c : ℂ, tf (b₁ + c • db) = t₁ := fun c => by simp [tf, ht₁, hdb0]
  have hvf : ∀ c : ℂ, vf (b₁ + c • db) = v₁ + c • dv := fun c => by
    simp [vf, map_add, map_smul, hv₁, hdv]
  have hp : DifferentiableAt ℂ (fun w => G.p t₁ w) v₁ := by
    have := differentiableAt_pu hG (z := (t₁, v₁)) hb₁.1
    exact DifferentiableAt.comp (g := pu G) (f := fun w => (t₁, w)) v₁ this
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hyline : HasDerivAt (fun c : ℂ => G.y t₁ (v₁ + c • dv)) (tg G t₁ v₁ dv) 0 := by
    have hl : HasDerivAt (fun c : ℂ => v₁ + c • dv) dv 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const dv).const_add v₁
    have hF : HasFDerivAt (fun v' => G.y t₁ v') (fderiv ℂ (fun v' => G.y t₁ v') v₁) v₁ :=
      (hasFDerivAt_y hp).differentiableAt.hasFDerivAt
    have h := hF.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
    rw [fderiv_y_apply hp] at h
    exact h
  have hxa : ∀ a, tg G t₁ v₁ dv a + ∑ j, dc j * hfB T hn J G j b₁ a = 0 := by
    intro a
    have hcomp_a : HasDerivAt (fun c => PsiC T hn J G (γ c) (some a)) 0 0 := hasDerivAt_pi.1 hcomp (some a)
    have ea : (fun c => PsiC T hn J G (γ c) (some a)) = fun c =>
        Complex.exp (t₁ * (T.startOf a : ℂ)) * G.y t₁ (v₁ + c • dv) a + c * ∑ j, dc j * (Complex.exp (t₁ * (T.startOf a : ℂ)) * hfB T hn J G j (b₁ + c • db) a) := by
      funext c
      show Complex.exp (tf (b₁ + c • db) * (T.startOf a : ℂ)) * G.y (tf (b₁ + c • db)) (vf (b₁ + c • db)) a +
        ∑ j, (c • dc) j * (Complex.exp (tf (b₁ + c • db) * (T.startOf a : ℂ)) * hfB T hn J G j (b₁ + c • db) a) = _
      rw [htf, hvf, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [ea] at hcomp_a
    have hg : HasDerivAt (fun c : ℂ => ∑ j, dc j * (Complex.exp (t₁ * (T.startOf a : ℂ)) * hfB T hn J G j (b₁ + c • db) a))
        (deriv (fun c : ℂ => ∑ j, dc j * (Complex.exp (t₁ * (T.startOf a : ℂ)) * hfB T hn J G j (b₁ + c • db) a)) 0) 0 := by
      refine DifferentiableAt.hasDerivAt ?_
      refine DifferentiableAt.fun_sum fun j _ => (differentiableAt_const _).mul ((differentiableAt_const _).mul ?_)
      have hb := differentiableAt_pi.1 (differentiableAt_hfB hG hb₁ j) a
      have hl : DifferentiableAt ℂ (fun c : ℂ => b₁ + c • db) 0 :=
        (differentiableAt_const _).add (differentiableAt_id.smul_const db)
      exact DifferentiableAt.comp (g := fun b => hfB T hn J G j b a) (f := fun c : ℂ => b₁ + c • db) 0
        (by simpa using hb) hl
    have h0 := (hasDerivAt_pi.1 hyline a).const_mul (Complex.exp (t₁ * (T.startOf a : ℂ)))
    have h2 := h0.add ((hasDerivAt_id' (0 : ℂ)).mul hg)
    have h3 := hcomp_a.unique h2
    simp only [zero_smul, add_zero, one_mul, zero_mul] at h3
    have hE : Complex.exp (t₁ * (T.startOf a : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have : Complex.exp (t₁ * (T.startOf a : ℂ)) * (tg G t₁ v₁ dv a + ∑ j, dc j * hfB T hn J G j b₁ a) = 0 := by
      rw [mul_add, Finset.mul_sum, h3]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => by ring)
    exact (mul_eq_zero.1 this).resolve_left hE
  -- the tangent vector kills `K × K`
  set Ninv := (Mf T hn J G b₁)⁻¹
  set U := Uf T hn J G b₁
  set e : Fin 3 → ℂ := Matrix.vecMul dc Ninv with he
  have hsum : ∑ j, dc j • hfB T hn J G j b₁ = ∑ l, e l • U l := by
    simp only [hfB, Finset.smul_sum, smul_smul, he, Matrix.vecMul, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
  have htg : tg G t₁ v₁ dv = -(∑ l, e l • U l) := by
    rw [← hsum, eq_neg_iff_add_eq_zero]
    funext a
    simpa [Finset.sum_apply] using hxa a
  have hA := alt3_tauExp T t₁
  have hker : ∀ l, tri (T.tauExp t₁) (G.y t₁ v₁) (U l) = 0 := fun l => Uf_ker hG hcard hb₁ l
  have hkill : ∀ a b, tri (T.tauExp t₁) (∑ l, e l • U l) (U a) (U b) = 0 := by
    intro a b
    have := chart_tangent_kills hn hG hpt (vf_mem db) (hker a) (hker b)
    rw [htg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at this
    exact this
  have hτ : tri (T.tauExp t₁) (U 0) (U 1) (U 2) ≠ 0 := by
    rw [← tau3_eq_tri]; exact (Fn_parts hb₁.2.2.2).2.1
  obtain ⟨k0, k1, k2⟩ := tri_comb hA e U
  have he0 : e = 0 := by
    funext l
    fin_cases l
    · have := (hkill 1 2).symm.trans k0; exact (mul_eq_zero.1 this.symm).resolve_right hτ
    · have := (hkill 2 0).symm.trans k1; exact (mul_eq_zero.1 this.symm).resolve_right hτ
    · have := (hkill 0 1).symm.trans k2; exact (mul_eq_zero.1 this.symm).resolve_right hτ
  have hdc : dc = 0 := by
    have hM : Ninv * Mf T hn J G b₁ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Fn_parts hb₁.2.2.2).2.2)
    have : Matrix.vecMul e (Mf T hn J G b₁) = dc := by
      rw [he, Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]
    rw [← this, he0, Matrix.zero_vecMul]
  have hdv : dv = 0 := by
    refine tg_eq_zero (G := G) hn ht0 v₁ (vf_mem db) ?_
    rw [htg, he0]; simp
  have hdb : db = 0 := by
    have h1 : (eE m₁ m₂ m₃ (Fin.tail db) : Idx m₁ m₂ m₃ → ℂ) = 0 := hdv
    have h2 : eE m₁ m₂ m₃ (Fin.tail db) = 0 := Subtype.ext h1
    have h3 : Fin.tail db = 0 := (eE m₁ m₂ m₃).map_eq_zero_iff.1 h2
    rw [← Fin.cons_self_tail db, hdb0, h3]
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hdb, hdc]; rfl

/-- **`ChartBase` for every trio with nonempty lists** -/
theorem chartBaseT_of (hn : Nonempty3 m₁ m₂ m₃) (S3 : S3Data T) : ChartBaseT T S3 := by
  classical
  intro O hO ⟨tv₀, htv₀O, hpt₀⟩
  have hG := S3.hG
  obtain ⟨J, c₁, hJ, hcard, hc₁, hcA⟩ := generic_block T hn
  obtain ⟨v₁, hv₁E, hv₁ρ, hA⟩ := exists_generic_v hn hG hc₁ hcA
  have hb₀U : bOfPt 0 hv₁E ∈ Upar S3.G := by
    show ptf (bOfPt 0 hv₁E) ∈ box S3.G
    rw [ptf_bOfPt]
    exact (mem_box_iff S3.G _).2 ⟨by show ‖(0 : ℂ)‖ < S3.G.ε; simpa using hG.2.1, hv₁ρ⟩
  set Os : Set PP := {b | ptf b ∈ O ∧ tf b ≠ 0} with hOsdef
  have hOs : IsOpen Os :=
    (hO.preimage differentiable_ptf.continuous).inter (isOpen_ne_fun (continuous_apply 0) continuous_const)
  have hbs : bOfPt tv₀.1 hpt₀.2.2.1 ∈ Os ∩ Upar S3.G := by
    have e := ptf_bOfPt tv₀.1 hpt₀.2.2.1
    have h1 : ptf (bOfPt tv₀.1 hpt₀.2.2.1) ∈ O := by rw [e]; exact htv₀O
    have h2 : ptf (bOfPt tv₀.1 hpt₀.2.2.1) ∈ box S3.G := by rw [e]; exact pt_mem_box S3.G hpt₀
    refine ⟨⟨h1, ?_⟩, h2⟩
    have : tf (bOfPt tv₀.1 hpt₀.2.2.1) = tv₀.1 := by
      rw [show tf (bOfPt tv₀.1 hpt₀.2.2.1) = (ptf (bOfPt tv₀.1 hpt₀.2.2.1)).1 from rfl, e]
    rw [this]; exact norm_pos_iff.1 hpt₀.1
  obtain ⟨b₁, ⟨hb₁Os, hb₁U⟩, hF₁⟩ := exists_ne_zero_of_convex (isOpen_Upar S3.G) (convex_Upar S3.G)
    (differentiableOn_Fn (hn := hn) (J := J) hG) hb₀U (Fn_base_ne_zero hJ hv₁E hA) hOs hbs
  have hb₁C : b₁ ∈ Cset T hn J S3.G O := ⟨hb₁U, hb₁Os.1, hb₁Os.2, hF₁⟩
  set Ω : Set (PP × (Fin 3 → ℂ)) := Cset T hn J S3.G O ×ˢ univ with hΩdef
  have hΩ : IsOpen Ω := (isOpen_Cset hG hO).prod isOpen_univ
  have hΨc : ContDiffOn ℂ 1 (PsiC T hn J S3.G) Ω :=
    holo_contDiffOn hΩ (fun u hu => (differentiableAt_PsiC hG hu.1).differentiableWithinAt)
  -- the derivative at `(b₁, 0)` is invertible
  set D := fderiv ℂ (PsiC T hn J S3.G) (b₁, 0)
  have hinj : Function.Injective (D : (PP × (Fin 3 → ℂ)) →ₗ[ℂ] (ZX m₁ m₂ m₃ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact injective_dPsiC hG hcard hb₁C x hx
  have hdim : Module.finrank ℂ (PP × (Fin 3 → ℂ)) = Module.finrank ℂ (ZX m₁ m₂ m₃ → ℂ) := by
    have h : dE m₁ m₂ m₃ + 3 = Fintype.card (Idx m₁ m₂ m₃) := Circle.finrank_zeroSum (F := ℂ) hn.h₁ hn.h₂ hn.h₃
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_option, Fintype.card_fin]
    omega
  set e₁ : (PP × (Fin 3 → ℂ)) ≃L[ℂ] (ZX m₁ m₂ m₃ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he₁ : (e₁ : (PP × (Fin 3 → ℂ)) →L[ℂ] (ZX m₁ m₂ m₃ → ℂ)) = D := ContinuousLinearMap.ext fun x => rfl
  -- invertibility nearby
  have hfc : ContinuousOn (fderiv ℂ (PsiC T hn J S3.G)) Ω := hΨc.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hS : IsOpen (Ω ∩ fderiv ℂ (PsiC T hn J S3.G) ⁻¹'
      range ((↑) : ((PP × (Fin 3 → ℂ)) ≃L[ℂ] (ZX m₁ m₂ m₃ → ℂ)) → _)) :=
    hfc.isOpen_inter_preimage hΩ ContinuousLinearEquiv.isOpen
  have hmem : ((b₁, 0) : PP × (Fin 3 → ℂ)) ∈ Ω ∩ fderiv ℂ (PsiC T hn J S3.G) ⁻¹'
      range ((↑) : ((PP × (Fin 3 → ℂ)) ≃L[ℂ] (ZX m₁ m₂ m₃ → ℂ)) → _) :=
    ⟨⟨hb₁C, mem_univ _⟩, e₁, he₁⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS _ hmem
  have hprod : Metric.ball b₁ δ ×ˢ Metric.ball (0 : Fin 3 → ℂ) δ ⊆ Ω ∩ fderiv ℂ (PsiC T hn J S3.G) ⁻¹'
      range ((↑) : ((PP × (Fin 3 → ℂ)) ≃L[ℂ] (ZX m₁ m₂ m₃ → ℂ)) → _) := by
    rw [ball_prod_same]; exact hball
  have hBC : ∀ b ∈ Metric.ball b₁ δ, b ∈ Cset T hn J S3.G O := by
    intro b hb
    have h0 : ((b, (0 : Fin 3 → ℂ)) : PP × (Fin 3 → ℂ)) ∈ Metric.ball b₁ δ ×ˢ Metric.ball (0 : Fin 3 → ℂ) δ :=
      Set.mk_mem_prod hb (Metric.mem_ball_self hδ)
    exact (hprod h0).1.1
  refine ⟨dE m₁ m₂ m₃ + 1, Metric.ball b₁ δ, δ, tf, vf, hfB T hn J S3.G, Metric.isOpen_ball,
    ⟨b₁, Metric.mem_ball_self hδ⟩, hδ, (continuous_apply 0).continuousOn, (vfL m₁ m₂ m₃).continuous.continuousOn,
    fun j b hb => (differentiableAt_hfB hG (hBC b hb) j).continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro b hb
    exact ⟨(hBC b hb).2.1, pt_of_C (hBC b hb), fun j => ⟨hfB_ker hG hcard (hBC b hb) j, hfB_nu (hBC b hb) j⟩⟩
  · intro u hu O' hO'
    obtain ⟨⟨hΩu, -⟩, e, he⟩ := hprod hu
    have hca : ContDiffAt ℂ 1 (PsiC T hn J S3.G) u := hΨc.contDiffAt (hΩ.mem_nhds ⟨hΩu, mem_univ _⟩)
    have hfd : HasFDerivAt (PsiC T hn J S3.G) (e : (PP × (Fin 3 → ℂ)) →L[ℂ] (ZX m₁ m₂ m₃ → ℂ)) u := by
      rw [he]; exact (differentiableAt_PsiC hG hΩu).hasFDerivAt
    have hstrict := hca.hasStrictFDerivAt hfd (by decide)
    have hmap := hstrict.map_nhds_eq_of_equiv
    have := Filter.image_mem_map (m := PsiC T hn J S3.G) hO'
    rw [hmap] at this
    exact this

/-- `ChartBase` for every matched minimum -/
theorem chartBase_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : S45.TG.ChartBase MM S3 :=
  (chartBase_iff MM S3).2 (chartBaseT_of (nonempty3_of_MM MM) S3)

/-- the quarter form (`QM.T`; for the quarter consumer) -/
theorem chartBase_quarter (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) : ChartBaseT QM.T S3 :=
  chartBaseT_of ⟨by have := QM.counts.1; omega, by have := QM.counts.2.1; omega, by have := QM.counts.2.2; omega⟩ S3

end S3.CZ
