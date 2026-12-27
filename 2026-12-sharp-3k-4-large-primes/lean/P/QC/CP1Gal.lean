import P.QC.QC2CPChain
import P.QC.CP1Desc

/-!
# QC/CP1Gal — the Galois norm of `lem:w3-cp` (`w3-orbit.tex` l.229–230)

* `gal_perm`: `Gal(K̄/K)` permutes the eigenforms on `H`;
* `tuple_exists`: if `𝒰 = 0` there are `p` inactive eigenforms independent on `H` ("choose `p_H` independent
  inactive forms");
* `norm_exists`: the product of the factors `C_t` over ALL tuples `t` of inactive eigenforms with nonzero
  determinant lies in `K` and is nonzero ("`C₀ = ∏ C^σ` … is a nonzero element of `𝕂`").
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP1

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

instance instIsGaloisKbar : IsGalois Kz 𝕂 := IsAlgClosure.isGalois Kz 𝕂

/-- one conjugate of an eigenform is again an eigenform on `H` -/
theorem gal_step (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (σ : 𝕂 ≃ₐ[Kz] 𝕂) (s : Fin ED.n) :
    ∃ s' : Fin ED.n, ∀ h ∈ Hgen T, ED.lam s' (toBar h) = σ (ED.lam s (toBar h)) := by
  classical
  set L : Fin ED.n → MvPolynomial (Fin (pH T)) 𝕂 := fun t => linP T (ED.lam t) with hL
  set M : Fin ED.n → MvPolynomial (Fin (pH T)) 𝕂 := fun t => linP T (conjF σ (ED.lam t)) with hM
  have evL : ∀ t c, MvPolynomial.eval (kpt T c) (L t) = ED.lam t (toBar (vecH T c)) := fun t c =>
    eval_linP T _ c
  have evM : ∀ t c, MvPolynomial.eval (kpt T c) (M t) = σ (ED.lam t (toBar (vecH T c))) := fun t c => by
    rw [hM, eval_linP, conjF_toBar]
  obtain ⟨cx, hcx⟩ := exists_vecH T (QC.genX_mem_Hgen T)
  have hx1 : ∀ t, ED.lam t (toBar (vecH T cx)) = 1 := fun t => by rw [hcx]; exact ED.at_x t
  have L1 : ∀ t, MvPolynomial.eval (kpt T cx) (L t) = 1 := fun t => by rw [evL, hx1]
  have M1 : ∀ t, MvPolynomial.eval (kpt T cx) (M t) = 1 := fun t => by rw [evM, hx1, map_one]
  have Ld : ∀ t, (L t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (L1 t) (eval_linP_zero T _)
  have Md : ∀ t, (M t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (M1 t) (eval_linP_zero T _)
  have ne0 : ∀ P : MvPolynomial (Fin (pH T)) 𝕂, P.totalDegree = 1 → P ≠ 0 := fun P hP h => by
    rw [h] at hP; simp at hP
  have hprod : ∏ t, M t ^ (2 * ED.d t) = ∏ t, L t ^ (2 * ED.d t) := by
    refine poly_eq_of_K T fun c => ?_
    simp only [map_prod, map_pow, evM, evL]
    exact prod_conj ED J hJ hJ0 σ (vecH_mem T c)
  have hqp : Prime (M s) := prime_of_totalDegree_one (Md s)
  have hdvd : M s ∣ ∏ t, L t ^ (2 * ED.d t) := by
    rw [← hprod]
    refine dvd_trans (dvd_pow_self (M s) ?_) (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
    have := hd s; omega
  obtain ⟨t, -, hdt⟩ := (Prime.dvd_finsetProd_iff hqp _).1 hdvd
  have h1 := hqp.dvd_of_dvd_pow hdt
  have e := eq_of_dvd_lin (Md s) (Ld t).le (ne0 _ (Ld t)) (M1 s) (L1 t) h1
  refine ⟨t, fun h hh => ?_⟩
  obtain ⟨c, rfl⟩ := exists_vecH T hh
  have := congrArg (MvPolynomial.eval (kpt T c)) e
  rwa [evL, evM] at this

theorem gal_perm (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃) :
    ∃ π : Equiv.Perm (Fin ED.n), ∀ s, ∀ h ∈ Hgen T, ED.lam (π s) (toBar h) = σ (ED.lam s (toBar h)) := by
  choose π hπ using gal_step T ED hd J hJ hJ0 σ
  have hinj : Function.Injective π := by
    intro s s₁ he
    by_contra hne
    obtain ⟨h, hh, hne'⟩ := ED.distinct s s₁ hne
    apply hne'
    apply σ.injective
    rw [← hπ s h hh, ← hπ s₁ h hh, he]
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun s h hh => hπ s h hh⟩

/-- a permutation induced by `σ` preserves the complement of a Galois orbit -/
theorem perm_not_mem {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i₀ : Fin ED.n)
    (σ : 𝕂 ≃ₐ[Kz] 𝕂) (π : Fin ED.n → Fin ED.n)
    (hπ : ∀ s, ∀ h ∈ Hgen T, ED.lam (π s) (toBar h) = σ (ED.lam s (toBar h)))
    {s : Fin ED.n} (hs : s ∉ galOrbit ED i₀) : π s ∉ galOrbit ED i₀ := by
  intro hm
  obtain ⟨τ, hτ⟩ := (mem_galOrbit ED i₀ (π s)).1 hm
  refine hs ((mem_galOrbit ED i₀ s).2 ⟨τ.trans σ.symm, fun h hh => ?_⟩)
  rw [AlgEquiv.trans_apply, ← hτ h hh, hπ s h hh, AlgEquiv.symm_apply_apply]

theorem tuple_exists (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) (i₀ : Fin ED.n) {p : ℕ}
    (w : Fin p → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (hli : LinearIndependent (Kzx m₁ m₂ m₃) w)
    (hspan : Submodule.span (Kzx m₁ m₂ m₃) (Set.range w) = Hgen T)
    (hU : quarterU ED (galOrbit ED i₀) = ⊥) :
    ∃ t₀ : Fin p → Fin ED.n, (∀ i, t₀ i ∉ galOrbit ED i₀) ∧
      (Matrix.of fun i j : Fin p => ED.lam (t₀ i) (toBar (w j))).det ≠ 0 := by
  classical
  have hw : ∀ j, w j ∈ Hgen T := fun j => by
    rw [← hspan]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨t, htS, htdet⟩ := exists_tuple_det_ne (K := Kz) (L := 𝕂)
    (fun s j => ED.lam s (toBar (w j))) (galOrbit ED i₀)ᶜ
    (by
      intro σ s hs
      obtain ⟨π, hπ⟩ := gal_perm T ED hd J hJ hJ0 σ
      refine ⟨π s, Finset.mem_compl.2 (perm_not_mem ED i₀ σ π hπ (Finset.mem_compl.1 hs)),
        fun j => (hπ s _ (hw j)).symm⟩)
    (by
      intro v hv
      have hmem : (∑ j, v j • w j) ∈ Hgen T :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hw j)
      have hval : ∀ s, ED.lam s (toBar (∑ j, v j • w j)) =
          ∑ j, ED.lam s (toBar (w j)) * algebraMap Kz 𝕂 (v j) := by
        intro s
        rw [toBar_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [QC.toBar_smul, map_smul, smul_eq_mul, mul_comm]
      have hin : (∑ j, v j • w j) ∈ quarterU ED (galOrbit ED i₀) :=
        Submodule.subset_span ⟨hmem, fun s hs => by
          rw [hval]; exact hv s (Finset.mem_compl.2 hs)⟩
      rw [hU, Submodule.mem_bot] at hin
      funext j
      exact Fintype.linearIndependent_iff.1 hli v hin j)
  exact ⟨t, fun i => Finset.mem_compl.1 (htS i), htdet⟩

theorem norm_exists (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) (i₀ : Fin ED.n) {p : ℕ}
    (w : Fin p → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (hw : ∀ j, w j ∈ Hgen T) (κ : Kzx m₁ m₂ m₃) (hκ : κ ≠ 0)
    (t₀ : Fin p → Fin ED.n) (ht₀ : ∀ i, t₀ i ∉ galOrbit ED i₀)
    (hdet : (Matrix.of fun i j : Fin p => ED.lam (t₀ i) (toBar (w j))).det ≠ 0) :
    ∃ (b₀ : ℕ) (t : Fin b₀ → Fin p → Fin ED.n) (c₀ : Kzx m₁ m₂ m₃), 0 < b₀ ∧
      (∀ j i, t j i ∉ galOrbit ED i₀) ∧
      algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) c₀ = ∏ j, CP.cFactor ED κ w (t j) ∧ c₀ ≠ 0 := by
  classical
  set D : (Fin p → Fin ED.n) → 𝕂 := fun t =>
    (Matrix.of fun i j : Fin p => ED.lam (t i) (toBar (w j))).det with hD
  set 𝒯 : Finset (Fin p → Fin ED.n) :=
    Finset.univ.filter fun t => (∀ i, t i ∉ galOrbit ED i₀) ∧ D t ≠ 0 with h𝒯
  have hmem : ∀ t, t ∈ 𝒯 ↔ (∀ i, t i ∉ galOrbit ED i₀) ∧ D t ≠ 0 := fun t => by
    simp [h𝒯]
  have hcF : ∀ t, CP.cFactor ED κ w t = algebraMap Kz 𝕂 κ * D t := fun t => rfl
  -- Galois invariance of the product
  have hfix : ∀ σ : 𝕂 ≃ₐ[Kz] 𝕂, σ (∏ t ∈ 𝒯, CP.cFactor ED κ w t) = ∏ t ∈ 𝒯, CP.cFactor ED κ w t := by
    intro σ
    obtain ⟨π, hπ⟩ := gal_perm T ED hd J hJ hJ0 σ
    have hDσ : ∀ t, D (π ∘ t) = σ (D t) := by
      intro t
      show _ = (σ : 𝕂 →+* 𝕂) (D t)
      rw [hD, RingHom.map_det]
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      exact hπ (t i) _ (hw j)
    have hcσ : ∀ t, σ (CP.cFactor ED κ w t) = CP.cFactor ED κ w (π ∘ t) := fun t => by
      rw [hcF, hcF, map_mul, AlgEquiv.commutes, hDσ]
    have hinj : Function.Injective fun t : Fin p → Fin ED.n => (π ∘ t) := fun t t' h =>
      funext fun i => π.injective (congrFun h i)
    have himg : 𝒯.image (fun t => (π ∘ t)) = 𝒯 := by
      refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _ hinj).ge
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨h1, h2⟩ := (hmem t).1 ht
      refine (hmem _).2 ⟨fun i => perm_not_mem ED i₀ σ π hπ (h1 i), ?_⟩
      rw [hDσ]
      exact (map_ne_zero _).2 h2
    rw [map_prod]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
    exact Finset.prod_congr rfl fun t _ => hcσ t
  obtain ⟨c₀, hc₀⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (∏ t ∈ 𝒯, CP.cFactor ED κ w t)).mpr hfix
  have hpos : 0 < 𝒯.card := Finset.card_pos.2 ⟨t₀, (hmem t₀).2 ⟨ht₀, hdet⟩⟩
  refine ⟨𝒯.card, fun j => (𝒯.equivFin.symm j).1, c₀, hpos,
    fun j i => ((hmem _).1 (𝒯.equivFin.symm j).2).1 i, ?_, ?_⟩
  · rw [hc₀, Equiv.prod_comp 𝒯.equivFin.symm (fun x : 𝒯 => CP.cFactor ED κ w x.1)]
    exact (Finset.prod_coe_sort 𝒯 (fun t => CP.cFactor ED κ w t)).symm
  · rintro rfl
    rw [map_zero] at hc₀
    obtain ⟨t, ht, h0⟩ := Finset.prod_eq_zero_iff.1 hc₀.symm
    rw [hcF] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hκ ((map_eq_zero _).1 h)
    · exact ((hmem t).1 ht).2 h

end Circle.QC2.CP1
