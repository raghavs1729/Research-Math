import P.QC.QC2Dim

/-!
# QC/QC2Fi1 — `eq:fi1` in divisibility form from the quarter orbit (export for `q35`)

Source: `w3-orbit.tex` `prop:w3-orbit`(iv) (l.297–299): "`f_i(1,x_i) = u_i(x_i) B⁰_i(x_i)` with `u_i ∤ B⁰_i`, which is
`eq:fi1`", via `w2-a6.tex` `prop:w2-planes`(c) (l.986–987; proof l.1025–1044: `ord_s f_i(1+s, v + s t e) = 1`).

* `ordOne_core_QM`: `S3.PV.ordOne_core` (`P/S3/OrdOneProof.lean`) for a quarter model, verbatim, with the
  arcs of a quarter model (`exists_arc_QM`) in place of `exists_arc_of_MM`; its inputs are the polar pair at `𝒰`,
  all `d ≥ 1`, `active 𝒰 = Δ`, the product formula and multiplicity one on `Δ`;
* `quarter_orbit_explicit`: the construction of `quarter_orbit_of` with its data exposed;
* **`quarter_fi1Div`**: for every list `l`, `uPoly l ∣ atOne (SD.f l) ∧ ¬ uPoly l ^ 2 ∣ atOne (SD.f l)` (the body of
  `Circle.QF.Fi1Div SD l`), from the orbit inputs; the first conjunct is `S3.uPol_dvd_spec`, the second
  `S3.not_sq_dvd_of_ordOne`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

/-- **`OrdOne` from the polar pair at `𝒰` and multiplicity one** -/
theorem ordOne_core_QM (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen QM.T)
    (hpol : PolarAt QM.T S3.Rsp 𝒰) (Δ : Finset (Fin ED.n)) (hact : ED.active 𝒰 = ↑Δ) (l : Fin 3)
    (mult : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec (S3.f l) h) =
      polyBar (S3.f l) * ∏ s, ED.lam s (toBar h) ^ mult s)
    (hone : ∀ s ∈ Δ, mult s = 1) : OrdOne l (S3.f l) := by
  classical
  set f := S3.f l with hfdef
  have hOL : OnlyList l f := (S3.hf l).1.1
  have hLP : LaurentPrimitive f := (S3.hf l).2.2.1
  obtain ⟨a₀, ha₀⟩ := exists_arc_QM QM l
  obtain ⟨-, Y', ⟨hspan, hreg⟩, g, hg0, hsum, J, hJ, hdet, hJ2, hcoef, hint⟩ := hpol
  choose yb hyb using hreg
  have hJr : J.card = (omegaGen QM.T).rank := by rw [hJ, rank_chart]
  set N := J.card with hNdef
  have hN : N = ∑ s, 2 * ED.d s := by rw [hJr, ED.sum_d]
  -- the polar section in `Ω`
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a) with hyh
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a) with hxh
  obtain ⟨hyW, hylam⟩ := span_facts ED 𝒰 hU Y' hspan
  have hxW : xh ∈ Wsp QM.T := x_mem_Wsp QM.T
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun s => lamΩ ED s yh with ha
  set δ : Ω m₁ m₂ m₃ := φ (omJ QM.T J).det with hδ
  have hδ0 : δ ≠ 0 := (map_ne_zero _).2 hdet
  have hδ' : δ = (Matrix.of fun a b : J => κz (omegaGen QM.T a.1 b.1)).det := by
    rw [hδ, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omJ, κz_apply, iota_omega]
  set P : Polynomial (Ω m₁ m₂ m₃) := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hP
  -- step 1: `χ = δ · P`
  have hchi : (chiE QM.T Y' J).map φ = Polynomial.C δ * P := by
    apply Polynomial.funext
    intro μ
    have hw : (fun c => μ * xh c + (-1) * yh c) ∈ Wsp QM.T := by
      have : (fun c => μ * xh c + (-1) * yh c) = μ • xh + (-1 : Ω m₁ m₂ m₃) • yh := rfl
      rw [this]; exact (Wsp QM.T).add_mem ((Wsp QM.T).smul_mem _ hxW) ((Wsp QM.T).smul_mem _ hyW)
    have hf := factorΩ QM.T ED J hJr _ hw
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
  have hcoefP : ∀ k, φ ((chiE QM.T Y' J).coeff k) = δ * P.coeff k := fun k => by
    rw [← Polynomial.coeff_map, hchi, Polynomial.coeff_C_mul]
  have hrefmap : ∀ k, ψ ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
      Polynomial (Kvt m₁ m₂ m₃)).coeff k) = (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C (ψ g)) ^ 2 :
      Polynomial (Ω m₁ m₂ m₃)).coeff k := fun k => by
    rw [← Polynomial.coeff_map]; simp [Polynomial.map_mul, Polynomial.map_pow]
  have hsv : φ (svE : Kst m₁ m₂ m₃) = sΩ := rfl
  have hφexpr : ∀ e k, φ (svE ^ e * (chiE QM.T Y' J).coeff k / (omJ QM.T J).det) = sΩ ^ e * P.coeff k := by
    intro e k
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
  obtain ⟨i₀, hdi, hsi, hoth⟩ := roots_polar V a ED.d hd val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  -- step 3: `i₀ ∈ Δ`, valuations
  have hgu : val (ψ g) = 1 := val_ψ_unit hg0
  have hsa : val (sΩ * a i₀) = 1 := by
    rw [← hgu]; exact Valuation.map_eq_of_sub_lt _ (by rw [hgu]; exact hsi)
  have ha0 : a i₀ ≠ 0 := by intro h; rw [h, mul_zero, map_zero] at hsa; exact zero_ne_one hsa
  have hiΔ : i₀ ∈ Δ := by
    by_contra hn
    apply ha0
    refine hylam i₀ fun U hU' => ?_
    by_contra hne
    have : i₀ ∈ ED.active 𝒰 := ⟨U, hU', hne⟩
    rw [hact] at this; exact hn (by simpa using this)
  have hm1 : mult i₀ = 1 := hone i₀ hiΔ
  have hva : 1 < val (a i₀) := by
    by_contra h; push_neg at h
    have : val (sΩ * a i₀) < 1 := by
      rw [map_mul]
      calc val (sΩ : Ω m₁ m₂ m₃) * val (a i₀) ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl h
        _ < 1 := by rw [mul_one]; exact val_s_lt
    rw [hsa] at this; exact lt_irrefl _ this
  -- step 4: the sums of the reduction
  set ρ := rRespE QM.T S3.Rsp l with hρ
  have hρ0 : ρ ≠ 0 := rRespE_ne_zero _ _ _
  have hsumred : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b = ρ * g := by
    by_contra hne
    have h1 := (regRed_val (hsum l)).2
    have h2 : val (φ (usumE Y' l) -
        ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b)) < 1 := by
      rw [usumE, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Valuation.map_sum_lt _ one_ne_zero fun b _ => (regRed_val (hyb b)).2
    have h3 : val (ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b - ρ * g)) < 1 := by
      have e : ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b - ρ * g) =
          (φ (usumE Y' l) - ψ (ρ * g)) - (φ (usumE Y' l) -
            ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b)) := by
        rw [map_sub]; ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
    rw [val_ψ_unit (sub_ne_zero.2 hne)] at h3; exact lt_irrefl _ h3
  -- step 5: `f(1, ·) = u^j B`, `u ∤ B`
  have hF0 : atOne f ≠ 0 := atOne_ne_zero hLP
  have hup : Prime (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := prime_uL ha₀
  obtain ⟨j, B, hBnd, hFB⟩ := WfDvdMonoid.max_power_factor' hF0 hup.not_unit
  have hBπ : projL l B ≠ 0 := by
    intro h; apply hBnd; have := dvd_sub_proj l B; rwa [h, sub_zero] at this
  -- step 6: the reduction point and the polynomial in `c`
  set πL : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun b => algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (X (Sum.inl b) -
    (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = l), X (Sum.inl b')) * C (eVec l b))
    with hπL
  have hπsum : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), πL b = 0 := by
    simp only [πL]
    rw [← map_sum (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum MvPolynomial.C, sum_eVec ha₀, C_1,
      mul_one, sub_self, map_zero]
  set Bc : Polynomial (Kvt m₁ m₂ m₃) :=
    aeval (fun b => Polynomial.C (πL b) + Polynomial.X * Polynomial.C (yb b)) B with hBcdef
  have hBeval : ∀ c' : Kvt m₁ m₂ m₃, Bc.eval c' = aeval (fun b => πL b + c' * yb b) B := by
    intro c'
    have := comp_aeval_apply (R := ℂ)
      ((Polynomial.aeval c').restrictScalars ℂ : Polynomial (Kvt m₁ m₂ m₃) →ₐ[ℂ] Kvt m₁ m₂ m₃)
      (f := fun b => Polynomial.C (πL b) + Polynomial.X * Polynomial.C (yb b)) B
    rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at this
    rw [this]; refine congrArg (fun G => aeval G B) ?_; funext b; simp; ring
  have hBc0 : Bc ≠ 0 := by
    intro h0
    have h1 := hBeval 0
    rw [h0, Polynomial.eval_zero] at h1
    simp only [zero_mul, add_zero] at h1
    have h2 : aeval πL B = algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (projL l B)) := by
      have := comp_aeval_apply (R := ℂ) ((IsScalarTower.toAlgHom ℂ (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)).comp
        (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3)))
        (f := fun b => X b - uPoly l * C (eVec l b)) B
      rw [projL]
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this
      rw [this]; refine congrArg (fun G => aeval G B) ?_; funext b
      simp [πL, uPoly, map_sum]
    rw [h2, eq_comm, IsFractionRing.to_map_eq_zero_iff] at h1
    exact hBπ (rename_injective _ Sum.inl_injective (by rw [h1, map_zero]))
  -- step 7: a generic `c ∈ ℂ`
  have hint_a : ∀ s, s ≠ i₀ → val (a s) ≤ 1 := hoth
  obtain ⟨c, hc0, hcBc, hcs⟩ := exists_good_c Bc hBc0 a i₀ hint_a
  -- step 8: `h = x + c Y'`
  set cK : Kst m₁ m₂ m₃ := algebraMap ℂ (Kst m₁ m₂ m₃) c with hcK
  have hφc : φ cK = algebraMap ℂ (Ω m₁ m₂ m₃) c :=
    (IsScalarTower.algebraMap_apply ℂ (Kst m₁ m₂ m₃) (Ω m₁ m₂ m₃) c).symm
  set w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun b => 1 * xh b + φ cK * yh b with hw
  have hwW : w ∈ Wsp QM.T := by
    have : w = (1 : Ω m₁ m₂ m₃) • xh + φ cK • yh := rfl
    rw [this]; exact (Wsp QM.T).add_mem ((Wsp QM.T).smul_mem _ hxW) ((Wsp QM.T).smul_mem _ hyW)
  have hlamw : ∀ s, lamΩ ED s w = 1 + algebraMap ℂ (Ω m₁ m₂ m₃) c * a s := by
    intro s; rw [hw, lamΩ_lin, lamΩ_x, hφc, one_mul]
  have hprodw := prodΩ QM.T ED f mult hprod w hwW
  -- the left side is a unit
  set wb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun b =>
    algebraMap _ _ (red0 (polarSubE (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ))) +
      algebraMap ℂ (Kvt m₁ m₂ m₃) c * yb b with hwb
  have hz' : val (zΩ - ψ (1 : Kvt m₁ m₂ m₃)) < 1 := by
    have := poly_cong (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    have hr : red0 (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) = 1 := by simp [polarSubE, red0]
    rw [hr, map_one] at this
    rw [zΩ_eq]; exact this
  have hw' : ∀ b, val (w b - ψ (wb b)) < 1 := by
    intro b
    have e : w b - ψ (wb b) = (φ (xsE b) - ψ (algebraMap _ _ (red0 (polarSubE
        (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ))))) +
        algebraMap ℂ (Ω m₁ m₂ m₃) c * (φ (Y' b) - ψ (yb b)) := by
      simp only [hw, hwb, map_add, map_mul, ψ_C, hφc, xh, yh]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (poly_cong _) ?_)
    rw [map_mul, val_C _ hc0, one_mul]; exact (regRed_val (hyb b)).2
  have hcong := ev_cong f hz' hw'
  -- the reduction
  set wbL : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun b => πL b + algebraMap ℂ (Kvt m₁ m₂ m₃) c * yb b with hwbL
  have hΦ : aeval (fun o => Option.elim o (1 : Kvt m₁ m₂ m₃) wb) f =
      (algebraMap ℂ (Kvt m₁ m₂ m₃) c * (ρ * g)) ^ j * Bc.eval (algebraMap ℂ (Kvt m₁ m₂ m₃) c) := by
    rw [reduction_value l f hOL yb, hFB, map_mul, map_pow, hBeval, aeval_uPoly_red ha₀ yb, hsumred]
  have hΦ0 : aeval (fun o => Option.elim o (1 : Kvt m₁ m₂ m₃) wb) f ≠ 0 := by
    rw [hΦ]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ (mul_ne_zero hρ0 hg0))) hcBc
    exact (map_ne_zero _).2 hc0
  have hval_lhs : val (evΩ f zΩ w) = 1 := by
    rw [← val_ψ_unit hΦ0]; exact Valuation.map_eq_of_sub_lt _ (by rw [val_ψ_unit hΦ0]; exact hcong)
  -- the right side
  have hκf : κ (polyBar f) = φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE f)) := by
    rw [polyBar, κ_alg', φ_subVecE]
  rw [hκf] at hprodw
  have hfac : ∀ s ∈ Finset.univ, s ≠ i₀ → val (lamΩ ED s w ^ mult s) = 1 := by
    intro s _ hs
    rw [map_pow, hlamw]
    have hle : val (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c * a s) ≤ 1 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (by rw [map_one]) ?_)
      rw [map_mul, val_C _ hc0, one_mul]; exact hint_a s hs
    rw [le_antisymm hle (hcs s hs), one_pow]
  have h0fac : val (lamΩ ED i₀ w ^ mult i₀) = val (a i₀) := by
    rw [hm1, pow_one, hlamw]
    have h1 : val (1 : Ω m₁ m₂ m₃) < val (algebraMap ℂ (Ω m₁ m₂ m₃) c * a i₀) := by
      rw [map_one, map_mul, val_C _ hc0, one_mul]; exact hva
    rw [Valuation.map_add_eq_of_lt_right _ h1, map_mul, val_C _ hc0, one_mul]
  have hprodval : val (∏ s, lamΩ ED s w ^ mult s) = val (a i₀) := by
    rw [map_prod, Finset.prod_eq_single i₀ (fun s hs h => hfac s hs h) (fun h => absurd (Finset.mem_univ _) h),
      h0fac]
  have hmain : val (φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE f))) * val (a i₀) = 1 := by
    rw [← hprodval, ← map_mul, ← hprodw, hval_lhs]
  have hvP : val (φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE f))) = val (sΩ : Ω m₁ m₂ m₃) := by
    have ha0' : val (a i₀) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hva)
    rw [map_mul] at hsa
    exact mul_right_cancel₀ ha0' (hmain.trans hsa.symm)
  -- conclusion
  intro hdvd
  rw [ordSub_eq hOL] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  simp only [hq, map_mul, map_pow] at hvP
  have hq1 := val_poly q
  have hs1 := (val_s_lt : val (sΩ : Ω m₁ m₂ m₃) < 1)
  have hs0 : 0 < val (sΩ : Ω m₁ m₂ m₃) := (Valuation.pos_iff _).2 sΩ_ne
  have : val (sΩ : Ω m₁ m₂ m₃) ≤ val (sΩ : Ω m₁ m₂ m₃) * val (sΩ : Ω m₁ m₂ m₃) := by
    calc val (sΩ : Ω m₁ m₂ m₃) = val (sΩ : Ω m₁ m₂ m₃) ^ 2 * val (φ (algebraMap _ (Kst m₁ m₂ m₃) q)) := hvP.symm
      _ ≤ val (sΩ : Ω m₁ m₂ m₃) ^ 2 * 1 := mul_le_mul' le_rfl hq1
      _ = _ := by rw [mul_one, sq]
  have h2 : val (sΩ : Ω m₁ m₂ m₃) * val (sΩ : Ω m₁ m₂ m₃) < val (sΩ : Ω m₁ m₂ m₃) * 1 :=
    mul_lt_mul_of_pos_left hs1 hs0
  rw [mul_one] at h2
  exact absurd (lt_of_le_of_lt this h2) (lt_irrefl _)


/-- **the construction of `quarter_orbit_of`, with its data exposed**: the polar eigenform `i₀`, `IsQuarterActive`
for its Galois orbit, and a product formula with multiplicity one on it -/
theorem quarter_orbit_explicit (hT : QuarterTangency) (hP : QuarterPolar) (hR : QuarterResponse)
    (hM : QuarterMultOne) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) :
    ∃ i₀ : Fin ED.n, ED.d i₀ = 1 ∧ IsPolarOn ED (Hgen QM.T) i₀ ∧
      IsQuarterActive QM SD ED (galOrbit ED i₀) ∧
      ∃ mult, ProdFormula QM SD ED mult ∧ ∀ l, ∀ s ∈ galOrbit ED i₀, mult l s = 1 := by
  classical
  obtain ⟨i₀, hd1, hpolH, -, J, hJ, hJ0⟩ :=
    polar_index QM.T SD.Rsp ED hd (Hgen QM.T) le_rfl (hP QM SD)
  set Δ := galOrbit ED i₀ with hΔ
  have horb := galOrbit_isOrbit ED i₀
  have hdΔ : ∀ s ∈ Δ, ED.d s = 1 := fun s hs => (galOrbit_d ED J hJ hJ0 i₀ s hs).trans hd1
  obtain ⟨i₁, -, -, ⟨U, hU, hne⟩, -⟩ :=
    polar_index QM.T SD.Rsp ED hd (quarterU ED Δ) (quarterU_le ED Δ) (hR QM SD ED hd i₀ hd1 hpolH)
  have hi₁ : i₁ ∈ Δ := QC.active_quarterU_subset ED Δ ⟨U, hU, hne⟩
  have hnz : ∀ s ∈ Δ, ∃ Y ∈ quarterU ED Δ, ED.lam s (toBar Y) ≠ 0 := by
    intro s hs
    obtain ⟨σ, hσ⟩ := horb.2 i₁ hi₁ s hs
    refine ⟨U, hU, fun h0 => hne ?_⟩
    rw [hσ U (quarterU_le ED Δ hU)] at h0
    exact (map_eq_zero_iff σ σ.injective).1 h0
  obtain ⟨mult, hprod⟩ := quarter_prodFormula hT QM SD ED
  have hone := hM QM SD ED hd i₀ hd1 hpolH mult hprod
  exact ⟨i₀, hd1, hpolH, QC.isQuarterActive_of_prod QM SD ED Δ horb hdΔ hnz mult hprod hone,
    mult, hprod, hone⟩

/-- **`eq:fi1` in divisibility form** (the body of `Circle.QF.Fi1Div SD l`), for every list, from the orbit
inputs -/
theorem quarter_fi1Div (hT : QuarterTangency) (hP : QuarterPolar) (hR : QuarterResponse) (hM : QuarterMultOne)
    (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) (l : Fin 3) :
    uPoly l ∣ atOne (SD.f l) ∧ ¬ uPoly l ^ 2 ∣ atOne (SD.f l) := by
  classical
  obtain ⟨i₀, hd1, hpolH, hact, mult, hprod, hone⟩ := quarter_orbit_explicit hT hP hR hM QM SD ED hd
  set Δ := galOrbit ED i₀
  have hU := quarterU_le ED Δ
  have hpolAt : PolarAt QM.T SD.Rsp (quarterU ED Δ) :=
    ⟨polar_i_QM QM SD _ hU, hR QM SD ED hd i₀ hd1 hpolH⟩
  have hprod' : ∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec (SD.f l) h) =
      polyBar (SD.f l) * ∏ s, ED.lam s (toBar h) ^ mult l s := fun h hh => by
    simpa only [evalAtVec, MvPolynomial.aeval_def, polyBar] using hprod l h hh
  have hord := ordOne_core_QM QM SD ED hd (quarterU ED Δ) hU hpolAt Δ hact.2.2.2.1 l (mult l) hprod'
    (hone l)
  obtain ⟨a₀, ha₀⟩ := exists_arc_QM QM l
  exact ⟨uPol_dvd_spec QM.T SD.hG (SD.hf l).1 ha₀, not_sq_dvd_of_ordOne QM.T SD.hG (SD.hf l).1 ha₀ hord⟩

/-- the same with the response reduced to its paper pieces and `p_H ≥ 2` proved (inputs of
`quarter_orbit_field''`) -/
theorem quarter_fi1Div' (hT : QuarterTangency) (hE : QuarterPolarExists) (hb : QuarterPolarB)
    (hBS : QuarterBundleStep) (hGI : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hcp : QuarterCP) (hM : QuarterMultOne)
    (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) (l : Fin 3) :
    uPoly l ∣ atOne (SD.f l) ∧ ¬ uPoly l ^ 2 ∣ atOne (SD.f l) :=
  quarter_fi1Div hT (quarterPolar_of hE hb) (quarterResponse_of hBS hGI hcp quarterDimH hb) hM QM SD ED hd l

/-- with eigen-data supplied for every trio (the assembler's `exists_eigenData`), pruned to `d ≥ 1` -/
theorem quarter_fi1Div_of_eigen (hT : QuarterTangency) (hP : QuarterPolar) (hR : QuarterResponse)
    (hM : QuarterMultOne) (hED : ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), Nonempty (EigenData T))
    (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (l : Fin 3) :
    uPoly l ∣ atOne (SD.f l) ∧ ¬ uPoly l ^ 2 ∣ atOne (SD.f l) := by
  obtain ⟨ED⟩ := hED QM.T
  exact quarter_fi1Div hT hP hR hM QM SD (pruneED ED) (pruneED_d ED) l

end Circle.QC2
