import P.QC.QIntDefs

/-!
# QC/QIntUniq — (I5c) `InactiveRegular`: uniqueness of the polar eigenform (`lem:w3-polar`(c))

Source: `w3-orbit.tex`, `lem:w3-polar`(c). If `λ_s`, `s ≠ i₀`, were polar on a regular section `Y₁`, then a
combination `Y = Y_g + c₀ Y₀ + c₁ Y₁` with complex constants is a regular section whose sums reduce to `r G`, `G ≠ 0`,
on which both `λ_{i₀}` and `λ_s` are polar; by (b) and `roots_polar` only one eigenvalue of `Y` is non-integral.
-/

open MvPolynomial Circle S3 S3.PV S3.PI

noncomputable section

namespace Circle.QInt

open QC2

variable {m₁ m₂ m₃ : ℕ}

/-! ## complex constants -/

theorem regRed_const (c : ℂ) {f : Kst m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃} (h : RegRed f g) :
    RegRed (algebraMap ℂ (Kst m₁ m₂ m₃) c * f) (algebraMap ℂ (Kvt m₁ m₂ m₃) c * g) := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  refine ⟨C c * N, D, hD, ?_, ?_⟩
  · rw [map_mul, ← h1, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃),
      MvPolynomial.algebraMap_eq]
    ring
  · have hc : red0 (C c : MvPolynomial (SV m₁ m₂ m₃) ℂ) = C c := by
      simp [red0]
    rw [map_mul, map_mul, ← h2, hc,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃),
      MvPolynomial.algebraMap_eq]
    ring

theorem val_const {c : ℂ} (hc : c ≠ 0) :
    val (φ (algebraMap ℂ (Kst m₁ m₂ m₃) c)) = 1 := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃),
    MvPolynomial.algebraMap_eq]
  refine val_poly_unit ?_
  have hc' : red0 (C c : MvPolynomial (SV m₁ m₂ m₃) ℂ) = C c := by
    simp [red0]
  rw [hc']
  exact fun h => hc (C_eq_zero.1 h)

theorem val_const_le (c : ℂ) : val (φ (algebraMap ℂ (Kst m₁ m₂ m₃) c)) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero, map_zero]; exact zero_le_one
  · exact (val_const hc).le

/-! ## combinations of regular sections -/

theorem regSec_comb {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)}
    {Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hY : RegSecE 𝒰 Y) (hY' : RegSecE 𝒰 Y') (c : ℂ) :
    RegSecE 𝒰 (fun a => Y a + algebraMap ℂ (Kst m₁ m₂ m₃) c * Y' a) := by
  refine ⟨?_, fun a => ?_⟩
  · have : (fun a => Y a + algebraMap ℂ (Kst m₁ m₂ m₃) c * Y' a) = Y + algebraMap ℂ (Kst m₁ m₂ m₃) c • Y' := rfl
    rw [this]
    exact Submodule.add_mem _ hY.1 (Submodule.smul_mem _ _ hY'.1)
  · obtain ⟨g, hg⟩ := hY.2 a
    obtain ⟨g', hg'⟩ := hY'.2 a
    exact ⟨_, regRed_add hg (regRed_const c hg')⟩

theorem usum_comb (r : Fin 3 → Kvt m₁ m₂ m₃) {Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {g g' : Kvt m₁ m₂ m₃}
    (h : ∀ l, RegRed (usumE Y l) (r l * g)) (h' : ∀ l, RegRed (usumE Y' l) (r l * g')) (c : ℂ) :
    ∀ l, RegRed (usumE (fun a => Y a + algebraMap ℂ (Kst m₁ m₂ m₃) c * Y' a) l)
      (r l * (g + algebraMap ℂ (Kvt m₁ m₂ m₃) c * g')) := by
  intro l
  have e1 : usumE (fun a => Y a + algebraMap ℂ (Kst m₁ m₂ m₃) c * Y' a) l =
      usumE Y l + algebraMap ℂ (Kst m₁ m₂ m₃) c * usumE Y' l := by
    simp only [usumE, Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : r l * (g + algebraMap ℂ (Kvt m₁ m₂ m₃) c * g') =
      r l * g + algebraMap ℂ (Kvt m₁ m₂ m₃) c * (r l * g') := by ring
  rw [e1, e2]
  exact regRed_add (h l) (regRed_const c (h' l))

theorem lam_comb {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (c : ℂ) :
    lamΩ ED s (fun a => φ (Y a + algebraMap ℂ (Kst m₁ m₂ m₃) c * Y' a)) =
      lamΩ ED s (fun a => φ (Y a)) + φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) * lamΩ ED s (fun a => φ (Y' a)) := by
  have h := lamΩ_lin ED s 1 (φ (algebraMap ℂ (Kst m₁ m₂ m₃) c)) (fun a => φ (Y a)) (fun a => φ (Y' a))
  simp only [one_mul] at h
  rw [← h]
  congr 1
  funext a
  rw [map_add, map_mul]

/-! ## the bad constants -/

theorem bad_val (p b : Ω m₁ m₂ m₃) (h : ¬ (val p ≤ 1 ∧ val b ≤ 1)) :
    {c : ℂ | val (p + φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) * b) ≤ 1}.Subsingleton := by
  intro c hc c' hc'
  simp only [Set.mem_ofPred_eq] at hc hc'
  by_contra hne
  apply h
  have hd : val (φ (algebraMap ℂ (Kst m₁ m₂ m₃) (c - c')) * b) ≤ 1 := by
    have e : φ (algebraMap ℂ (Kst m₁ m₂ m₃) (c - c')) * b =
        (p + φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) * b) - (p + φ (algebraMap ℂ (Kst m₁ m₂ m₃) c') * b) := by
      rw [map_sub, map_sub]; ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hc hc')
  rw [map_mul, val_const (sub_ne_zero.2 hne), one_mul] at hd
  refine ⟨?_, hd⟩
  have e : p = (p + φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) * b) - φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) * b := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le hc ?_)
  rw [map_mul]
  exact mul_le_one (val_const_le c) hd

theorem bad_zero (g g' : Kvt m₁ m₂ m₃) (h : ¬ (g = 0 ∧ g' = 0)) :
    {c : ℂ | g + algebraMap ℂ (Kvt m₁ m₂ m₃) c * g' = 0}.Subsingleton := by
  intro c hc c' hc'
  simp only [Set.mem_ofPred_eq] at hc hc'
  by_contra hne
  apply h
  have hd : algebraMap ℂ (Kvt m₁ m₂ m₃) (c - c') * g' = 0 := by
    rw [map_sub, sub_mul, ← add_sub_add_left_eq_sub _ _ g, hc, hc', sub_zero]
  have hg' : g' = 0 := by
    rcases mul_eq_zero.1 hd with h0 | h0
    · exact absurd h0 ((map_ne_zero _).2 (sub_ne_zero.2 hne))
    · exact h0
  refine ⟨?_, hg'⟩
  rwa [hg', mul_zero, add_zero] at hc

/-! ## only one non-integral eigenvalue on a polar section -/

theorem polar_unique (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hspan : Y' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields (Hgen T)))
    (g : Kvt m₁ m₂ m₃) (hg0 : g ≠ 0) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (contract (T.tauZ zsE) xsE).rank) (hdet : (omJ T J).det ≠ 0) (hJ2 : 2 ≤ J.card)
    (hcoef : ∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE T Y' J).coeff i / (omJ T J).det)
        ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff i))
    (hint : ∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃,
      RegRed (svE ^ 2 * (chiE T Y' J).coeff i / (omJ T J).det) g') :
    ∃ i₁ : Fin ED.n, ∀ i, i ≠ i₁ → val (lamΩ ED i (fun a => φ (Y' a))) ≤ 1 := by
  classical
  have hJr : J.card = (omegaGen T).rank := by rw [hJ, rank_chart]
  set N := J.card with hNdef
  have hN : N = ∑ s, 2 * ED.d s := by rw [hJr, ED.sum_d]
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a) with hyh
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a) with hxh
  obtain ⟨hyW, -⟩ := span_facts ED (Hgen T) le_rfl Y' hspan
  have hxW : xh ∈ Wsp T := x_mem_Wsp T
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun s => lamΩ ED s yh with ha
  set δ : Ω m₁ m₂ m₃ := φ (omJ T J).det with hδ
  have hδ' : δ = (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)).det := by
    rw [hδ, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omJ, κz_apply, iota_omega]
  set P : Polynomial (Ω m₁ m₂ m₃) := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hP
  -- step 1: `χ = δ · P`
  have hchi : (chiE T Y' J).map φ = Polynomial.C δ * P := by
    apply Polynomial.funext
    intro μ
    have hw : (fun c => μ * xh c + (-1) * yh c) ∈ Wsp T := by
      have : (fun c => μ * xh c + (-1) * yh c) = μ • xh + (-1 : Ω m₁ m₂ m₃) • yh := rfl
      rw [this]; exact (Wsp T).add_mem ((Wsp T).smul_mem _ hxW) ((Wsp T).smul_mem _ hyW)
    have hf := factorΩ T ED J hJr _ hw
    rw [← hδ'] at hf
    have hlam : ∀ s, lamΩ ED s (fun c => μ * xh c + (-1) * yh c) = μ - a s := by
      intro s; rw [lamΩ_lin, lamΩ_x]; simp [a]; ring
    simp only [hlam] at hf
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hf, chiE, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [contract, map_sum, map_mul, tauZ_map, ← zΩ_eq]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [xh, yh]; ring
  -- step 2: the roots
  have hcoefP : ∀ k, φ ((chiE T Y' J).coeff k) = δ * P.coeff k := fun k => by
    rw [← Polynomial.coeff_map, hchi, Polynomial.coeff_C_mul]
  have hrefmap : ∀ k, ψ ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
      Polynomial (Kvt m₁ m₂ m₃)).coeff k) = (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C (ψ g)) ^ 2 :
      Polynomial (Ω m₁ m₂ m₃)).coeff k := fun k => by
    rw [← Polynomial.coeff_map]; simp [Polynomial.map_mul, Polynomial.map_pow]
  have hsv : φ (svE : Kst m₁ m₂ m₃) = sΩ := rfl
  have hφexpr : ∀ e k, φ (svE ^ e * (chiE T Y' J).coeff k / (omJ T J).det) = sΩ ^ e * P.coeff k := by
    intro e k
    have hδ0 : δ ≠ 0 := (map_ne_zero _).2 hdet
    rw [map_div₀, map_mul, map_pow, hcoefP, hsv, ← hδ]
    field_simp
  have h1 : ∀ k ≤ N, val (sΩ ^ (N - k) * P.coeff k - (Polynomial.X ^ (N - 2) *
      (Polynomial.X - Polynomial.C (ψ g)) ^ 2 : Polynomial (Ω m₁ m₂ m₃)).coeff k) < 1 := by
    intro k hk
    have := (regRed_val (hcoef k hk)).2
    rwa [hφexpr, hrefmap] at this
  have h2 : ∀ k ≤ N, val (sΩ ^ 2 * P.coeff k) ≤ 1 := by
    intro k hk
    obtain ⟨g', hg'⟩ := hint k hk
    have := (regRed_val hg').1
    rwa [hφexpr] at this
  rw [hN] at h1 h2 hJ2
  obtain ⟨i₁, -, -, hrest⟩ := roots_polar V a ED.d hd val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  exact ⟨i₁, hrest⟩

/-! ## (I5c) -/

/-- **(I5c)** `lem:w3-polar`(c), uniqueness of the polar form -/
theorem inactiveRegular : InactiveRegular := by
  intro hE hB m₁ m₂ m₃ QM SD ED hd i₀ hpol s hs Y₁ hY₁
  obtain ⟨Y₀, hY₀, hp₀⟩ := hpol
  by_contra hp₁
  obtain ⟨Yg, hYg, g, hg0, hgs⟩ := hE QM SD
  obtain ⟨g₀, hg₀⟩ := polar_i_QM QM SD (Hgen QM.T) le_rfl Y₀ hY₀
  obtain ⟨g₁, hg₁⟩ := polar_i_QM QM SD (Hgen QM.T) le_rfl Y₁ hY₁
  -- step 1: `Y_a = Y_g + c₀ Y₀`
  obtain ⟨c₀, hc₀⟩ := ((bad_zero g g₀ (fun h => hg0 h.1)).finite.union
    (bad_val (lamΩ ED i₀ (fun a => φ (Yg a))) (lamΩ ED i₀ (fun a => φ (Y₀ a)))
      (fun h => hp₀ h.2)).finite).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc₀
  obtain ⟨hG₀, hv₀⟩ := hc₀
  rw [← lam_comb] at hv₀
  have hYa := regSec_comb hYg hY₀ c₀
  have hsa := usum_comb (rRespE QM.T SD.Rsp) hgs hg₀ c₀
  -- step 2: `Y = Y_a + c₁ Y₁`
  obtain ⟨c₁, hc₁⟩ := (((bad_zero _ g₁ (fun h => hG₀ h.1)).finite.union
    (bad_val (lamΩ ED s (fun a => φ (Yg a + algebraMap ℂ (Kst m₁ m₂ m₃) c₀ * Y₀ a)))
      (lamΩ ED s (fun a => φ (Y₁ a))) (fun h => hp₁ h.2)).finite).union
    (bad_val (lamΩ ED i₀ (fun a => φ (Yg a + algebraMap ℂ (Kst m₁ m₂ m₃) c₀ * Y₀ a)))
      (lamΩ ED i₀ (fun a => φ (Y₁ a))) (fun h => hv₀ h.1)).finite).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc₁
  obtain ⟨⟨hG₁, hvs⟩, hvi⟩ := hc₁
  rw [← lam_comb] at hvs hvi
  have hY := regSec_comb hYa hY₁ c₁
  have hsY := usum_comb (rRespE QM.T SD.Rsp) hsa hg₁ c₁
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := hB QM SD _ hY _ hG₁ hsY
  obtain ⟨i₁, hi₁⟩ := polar_unique QM.T ED hd _ hY.1 _ hG₁ J h1 h2 h3 h4 h5
  have e1 : s = i₁ := by
    by_contra h
    exact hvs (hi₁ s h)
  have e2 : i₀ = i₁ := by
    by_contra h
    exact hvi (hi₁ i₀ h)
  exact hs (e1.trans e2.symm)

end Circle.QInt

#print axioms Circle.QInt.inactiveRegular
