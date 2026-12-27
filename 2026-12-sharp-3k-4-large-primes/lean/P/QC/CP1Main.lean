import P.QC.CP1Gal
import P.QC.CP1Pf
import P.S5.PsiEven
import P.S5.PsiNonzero

/-!
# QC/CP1Main — step 1 of `lem:w3-cp` (`w3-orbit.tex` l.228–232): `CPStep1` from the scaling statement

`ScaleStmt` is the statement of `CP1.scale_exists` (`CP1Scale.lean`); `cpStep1_of : ScaleStmt → CP.CPStep1`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP1

/-- the scaling `x ↦ c x` divides every eigenform by `c` (statement of `scale_exists`) -/
def ScaleStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T), (∀ s, 1 ≤ ED.d s) →
    ∀ (J : Finset (Idx m₁ m₂ m₃)), J.card = (omegaGen T).rank →
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 → ∀ c : ℂ, c ≠ 0 →
    ∃ (θ : Kzx m₁ m₂ m₃ →+* Kzx m₁ m₂ m₃) (θb : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃),
      CP.ScalesX c θ ∧
      (∀ y, θb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (θ y)) ∧
      (∀ a b, θ (omegaGen T a b) = algebraMap ℂ (Kzx m₁ m₂ m₃) c * omegaGen T a b) ∧
      (∀ h ∈ Hgen T, (fun a => θ (h a)) ∈ Hgen T) ∧
      ∀ s, ∀ h ∈ Hgen T, θb (ED.lam s (toBar h)) =
        algebraMap ℂ (Kbar m₁ m₂ m₃) c⁻¹ * ED.lam s (toBar fun a => θ (h a))

/-! ## auxiliary linear algebra -/

section aux

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- linearly independent vectors have a nonzero Plücker coordinate -/
theorem exists_plk_ne (w : Fin p → ι → F) (hli : LinearIndependent F w) :
    ∃ I : {I : Finset ι // I.card = p}, QC.plk w I ≠ 0 := by
  classical
  obtain ⟨σ, hσ, hdet⟩ := LibBundle.exists_minor_ne_zero (Matrix.of fun (a : ι) (j : Fin p) => w j a)
    (by
      intro l hl
      have h0 : ∑ j, l j • w j = 0 := by
        funext a
        have := congrFun hl a
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      funext j
      exact Fintype.linearIndependent_iff.1 hli l h0 j)
  have hcard : (Finset.univ.image σ).card = p := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨Finset.univ.image σ, hcard⟩, fun h0 => hdet ?_⟩
  have hmem : ∀ k, σ k ∈ Finset.univ.image σ := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  set f : Fin p → Fin p := fun k => ((Finset.univ.image σ).equivFin ⟨σ k, hmem k⟩).cast hcard with hf
  have hfi : Function.Injective f := by
    intro a b hab
    have h1 := Fin.cast_injective _ hab
    have h2 := (Finset.univ.image σ).equivFin.injective h1
    exact hσ (congrArg Subtype.val h2)
  let π : Fin p ≃ Fin p := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have hπ : ∀ k, (((Finset.univ.image σ).equivFin.symm ((π k).cast hcard.symm)) : ι) = σ k := by
    intro k
    show (((Finset.univ.image σ).equivFin.symm ((f k).cast hcard.symm)) : ι) = σ k
    simp [hf]
  have hEq : (Matrix.of fun (a : ι) (j : Fin p) => w j a).submatrix σ id =
      (Matrix.of fun j k : Fin p =>
        w j ((Finset.univ.image σ).equivFin.symm (k.cast hcard.symm))).transpose.submatrix π id := by
    ext k j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.transpose_apply, id]
    rw [hπ]
  rw [hEq, Matrix.det_permute, Matrix.det_transpose]
  have h0' : (Matrix.of fun j k : Fin p =>
        w j ((Finset.univ.image σ).equivFin.symm (k.cast hcard.symm))).det = 0 := h0
  rw [h0', mul_zero]

omit [DecidableEq ι] in
/-- Plücker coordinates of a transformed family -/
theorem plk_mul (g : Matrix (Fin p) (Fin p) F) (w w' : Fin p → ι → F)
    (h : ∀ j, w' j = ∑ k, g j k • w k) (I : {I : Finset ι // I.card = p}) :
    QC.plk w' I = g.det * QC.plk w I := by
  rw [QC.plk, QC.plk, ← Matrix.det_mul]
  congr 1
  ext j k
  simp [Matrix.mul_apply, h j, Finset.sum_apply]

end aux

variable {m₁ m₂ m₃ : ℕ}

/-- the core of step 1, for a given basis `w` of `H` and `2r = rank ω` -/
theorem main_aux (hscale : ScaleStmt) (T : Trio m₁ m₂ m₃) (ED : EigenData T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hU : quarterU ED (galOrbit ED i₀) = ⊥)
    (p r : ℕ) (w : Fin p → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
    (hli : LinearIndependent (Kzx m₁ m₂ m₃) w)
    (hspan : Submodule.span (Kzx m₁ m₂ m₃) (Set.range w) = Hgen T)
    (hr : (omegaGen T).rank = 2 * r) (hpr : p + 2 * r = Fintype.card (Idx m₁ m₂ m₃)) :
    ∃ (b₀ : ℕ) (κ : Kzx m₁ m₂ m₃) (t : Fin b₀ → Fin p → Fin ED.n) (c₀ : Kzx m₁ m₂ m₃),
      CP.NormData ED i₀ p r b₀ κ w t c₀ ∧ p < r ∧ 0 < b₀ ∧
      ∀ c : ℂ, c ≠ 0 → ∃ θ : Kzx m₁ m₂ m₃ →+* Kzx m₁ m₂ m₃, CP.ScalesX c θ ∧
        θ c₀ = algebraMap ℂ (Kzx m₁ m₂ m₃) (c ^ (b₀ * (r - p))) * c₀ := by
  classical
  have halt : (omegaGen T).IsAltMat := S5.omegaGen_alt T
  have hw : ∀ j, w j ∈ Hgen T := fun j => by
    rw [← hspan]; exact Submodule.subset_span ⟨j, rfl⟩
  have hker : ∀ j, (omegaGen T).mulVec (w j) = 0 := fun j => hw j
  obtain ⟨c₁, hc₁, hplk⟩ := QC.pfPluckerHyp (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (omegaGen T) r p halt hr hpr
    w hli hker
  have hz : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1 ≠ 0 := S3.PV.z_sub_one_ne
  obtain ⟨Z, hZdef⟩ : ∃ Z : Kzx m₁ m₂ m₃,
      Z = ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1) ^ (r - 1) := ⟨_, rfl⟩
  have hZ : Z ≠ 0 := hZdef ▸ pow_ne_zero _ hz
  set κ : Kzx m₁ m₂ m₃ := (c₁ * Z)⁻¹ with hκdef
  have hκ : κ ≠ 0 := inv_ne_zero (mul_ne_zero hc₁ hZ)
  have hpsi : CP.IsPsiNorm T r κ w := by
    intro I hI
    rw [← hZdef]
    rcases hplk I hI with h | h
    · left; rw [h, hκdef]; field_simp
    · right; rw [h, hκdef]; field_simp
  obtain ⟨I₀, hI₀⟩ := exists_plk_ne w hli
  have hIc : I₀.1ᶜ.card = 2 * r := by
    rw [Finset.card_compl, I₀.2]; omega
  have hpf : Matrix.pf ((omegaGen T).submatrix (QC.cEmb I₀.1 hIc) (QC.cEmb I₀.1 hIc)) ≠ 0 := by
    intro h0
    rcases hplk I₀ hIc with h | h <;> · rw [h0] at h; exact hI₀ (by simpa using h)
  have hJ : (I₀.1ᶜ).card = (omegaGen T).rank := by rw [hIc, hr]
  have hJ0 : (Matrix.of fun a b : (I₀.1ᶜ : Finset _) => omegaGen T a.1 b.1).det ≠ 0 := by
    have hsub : (omegaGen T).submatrix (QC.cEmb I₀.1 hIc) (QC.cEmb I₀.1 hIc) =
        (Matrix.of fun a b : (I₀.1ᶜ : Finset _) => omegaGen T a.1 b.1).submatrix
          ((finCongr hIc.symm).trans (I₀.1ᶜ).equivFin.symm)
          ((finCongr hIc.symm).trans (I₀.1ᶜ).equivFin.symm) := by
      ext a b; rfl
    have hsq := Matrix.pf_sq (halt.submatrix (QC.cEmb I₀.1 hIc))
    rw [hsub, Matrix.det_submatrix_equiv_self] at hsq
    rw [← hsq]
    exact pow_ne_zero _ hpf
  obtain ⟨t₀, ht₀, hdet⟩ := tuple_exists T ED hd _ hJ hJ0 i₀ w hli hspan hU
  obtain ⟨b₀, t, c₀, hb₀, ht, hc₀, hc₀ne⟩ := norm_exists T ED hd _ hJ hJ0 i₀ w hw κ hκ t₀ ht₀ hdet
  -- `p < r`
  have hinj : Function.Injective t₀ := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (funext fun k => by simp [Matrix.of_apply, hij]))
  have hi₀ : i₀ ∈ galOrbit ED i₀ := (mem_galOrbit ED i₀ i₀).2 ⟨AlgEquiv.refl, fun h _ => rfl⟩
  have hpn : p + 1 ≤ ED.n := by
    have h1 : (Finset.univ.image t₀).card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have h2 : Finset.univ.image t₀ ⊆ Finset.univ.erase i₀ := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_erase.2 ⟨fun h => ht₀ i (h ▸ hi₀), Finset.mem_univ _⟩
    have h3 := Finset.card_le_card h2
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
    have := i₀.pos
    omega
  have hnr : ED.n ≤ r := by
    have h1 : ∑ _s : Fin ED.n, 2 ≤ ∑ s, 2 * ED.d s :=
      Finset.sum_le_sum fun s _ => by have := hd s; omega
    rw [ED.sum_d, hr] at h1
    simp at h1
    omega
  have hlt : p < r := by omega
  refine ⟨b₀, κ, t, c₀, ⟨hr, hpr, hli, hspan, hpsi, ht, hc₀, hc₀ne⟩, hlt, hb₀, ?_⟩
  intro c hc
  obtain ⟨θ, θb, hθ, hθb, hθω, hθH, hθlam⟩ := hscale T ED hd _ hJ hJ0 c hc
  refine ⟨θ, hθ, ?_⟩
  have hw' : ∀ j, ∃ g : Fin p → Kzx m₁ m₂ m₃, ∑ k, g k • w k = fun a => θ (w j a) := fun j => by
    have := hθH (w j) (hw j)
    rw [← hspan] at this
    exact (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose g hg using hw'
  have hθplk : ∀ I, θ (QC.plk w I) = Matrix.det (Matrix.of g) * QC.plk w I := fun I => by
    rw [QC.plk_map]
    exact plk_mul (Matrix.of g) w _ (fun j => (hg j).symm) I
  set cK : Kzx m₁ m₂ m₃ := algebraMap ℂ (Kzx m₁ m₂ m₃) c with hcK
  -- `θ κ * det g = c^r κ`
  have hθpf : θ (Matrix.pf ((omegaGen T).submatrix (QC.cEmb I₀.1 hIc) (QC.cEmb I₀.1 hIc))) =
      cK ^ r * Matrix.pf ((omegaGen T).submatrix (QC.cEmb I₀.1 hIc) (QC.cEmb I₀.1 hIc)) := by
    rw [← Matrix.pf_map]
    have : ((omegaGen T).submatrix (QC.cEmb I₀.1 hIc) (QC.cEmb I₀.1 hIc)).map θ =
        cK • (omegaGen T).submatrix (QC.cEmb I₀.1 hIc) (QC.cEmb I₀.1 hIc) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
      exact hθω _ _
    rw [this, Matrix.pf_smul, Nat.mul_div_cancel_left r (by norm_num : 0 < 2)]
  have hθZ : θ Z = Z := by
    rw [hZdef, map_pow, map_sub, hθ.2.1, map_one]
  have hkey : θ (κ * QC.plk w I₀ * Z) = cK ^ r * (κ * QC.plk w I₀ * Z) := by
    have hh := hpsi I₀ hIc
    rw [← hZdef] at hh
    rcases hh with h | h
    · rw [h, hθpf]
    · rw [h, map_neg, hθpf]; ring
  have hκg : θ κ * Matrix.det (Matrix.of g) = cK ^ r * κ := by
    rw [map_mul, map_mul, hθplk, hθZ] at hkey
    refine mul_right_cancel₀ (mul_ne_zero hI₀ hZ) ?_
    linear_combination hkey
  -- each factor
  have hfac : ∀ τ : Fin p → Fin ED.n, θb (CP.cFactor ED κ w τ) =
      algebraMap ℂ (Kbar m₁ m₂ m₃) (c ^ (r - p)) * CP.cFactor ED κ w τ := by
    intro τ
    have hlam : ∀ s j, θb (ED.lam s (toBar (w j))) = algebraMap ℂ (Kbar m₁ m₂ m₃) c⁻¹ *
        ∑ k, ED.lam s (toBar (w k)) * algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (g j k) := by
      intro s j
      rw [hθlam s (w j) (hw j), ← hg j, toBar_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [QC.toBar_smul, map_smul, smul_eq_mul, mul_comm]
    have hM : (Matrix.of fun i j : Fin p => θb (ED.lam (τ i) (toBar (w j)))) =
        algebraMap ℂ (Kbar m₁ m₂ m₃) c⁻¹ • ((Matrix.of fun i j : Fin p => ED.lam (τ i) (toBar (w j))) *
          ((Matrix.of g).map (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃))).transpose) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, smul_eq_mul]
      exact hlam (τ i) j
    have hdetg : ((Matrix.of g).map (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃))).det =
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (Matrix.det (Matrix.of g)) := by
      rw [RingHom.map_det]; rfl
    have hθdet : θb (Matrix.of fun i j : Fin p => ED.lam (τ i) (toBar (w j))).det =
        (Matrix.of fun i j : Fin p => θb (ED.lam (τ i) (toBar (w j)))).det := by
      rw [RingHom.map_det]; rfl
    have hcc : (c ^ (r - p)) = c ^ r * (c⁻¹) ^ p := by
      rw [pow_sub₀ c hc hlt.le, inv_pow]
    have hκg' := congrArg (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) hκg
    rw [map_mul, map_mul, map_pow, hcK, ← IsScalarTower.algebraMap_apply] at hκg'
    rw [CP.cFactor, map_mul, hθb, hθdet, hM, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose,
      hdetg, Fintype.card_fin, hcc, map_mul, map_pow, map_pow]
    linear_combination (algebraMap ℂ (Kbar m₁ m₂ m₃) c⁻¹ ^ p *
      (Matrix.of fun i j : Fin p => ED.lam (τ i) (toBar (w j))).det) * hκg'
  apply (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective
  rw [← hθb, hc₀, map_prod, map_mul, ← IsScalarTower.algebraMap_apply, hc₀]
  rw [Finset.prod_congr rfl fun j _ => hfac (t j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm (r - p) b₀]

/-- **step 1 of `lem:w3-cp`** from the scaling statement -/
theorem cpStep1_of (hscale : ScaleStmt) : CP.CPStep1 := by
  classical
  intro m₁ m₂ m₃ QM ED hd i₀ _ _ hU
  obtain ⟨r, hr⟩ := S5.even_rank_of_alt (omegaGen QM.T) (S5.omegaGen_alt QM.T).1 (S5.omegaGen_alt QM.T).2
  have hr2 : (omegaGen QM.T).rank = 2 * r := by omega
  have hle : (omegaGen QM.T).rank ≤ Fintype.card (Idx m₁ m₂ m₃) := Matrix.rank_le_card_width _
  have hfr := QC.finrank_ker_eq (omegaGen QM.T)
  let b := Module.finBasis (Kzx m₁ m₂ m₃) (Hgen QM.T)
  have hli : LinearIndependent (Kzx m₁ m₂ m₃) (fun j => (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) :=
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hspan : Submodule.span (Kzx m₁ m₂ m₃)
      (Set.range fun j => (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) = Hgen QM.T := by
    have : (Set.range fun j => (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) =
        (Submodule.subtype (Hgen QM.T)) '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hpr : Module.finrank (Kzx m₁ m₂ m₃) (Hgen QM.T) + 2 * r = Fintype.card (Idx m₁ m₂ m₃) := by
    have : Module.finrank (Kzx m₁ m₂ m₃) (Hgen QM.T) =
        Fintype.card (Idx m₁ m₂ m₃) - (omegaGen QM.T).rank := hfr
    omega
  obtain ⟨b₀, κ, t, c₀, h⟩ := main_aux hscale QM.T ED hd i₀ hU _ r _ hli hspan hr2 hpr
  exact ⟨_, r, b₀, κ, _, t, c₀, h⟩

end Circle.QC2.CP1
