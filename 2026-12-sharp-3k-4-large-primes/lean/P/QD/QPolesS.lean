import P.QC.QIntS

/-!
# QD/QPolesS — the product of eigenforms at a point of `𝒮` (`w3-norm.tex` l.143–145, `lem:w3-polar` (c))

Setting of `QInt.integral_S` (`FT = Frac ℂ(P)[T,T⁻¹]`, `ψ = psiK`, an embedding `ψb : K̄ → FT̄` over `ψ`, a valuation
`v` of `FT̄` trivial on `ℂ(P)` with `v(T) = 1`, `v(det G) < 1`). For an integral vector `h` of the substituted `H`
and ANY set `D` of eigenforms (all `d ≥ 1`):

  `v((T^Q − 1) · ∏_{s∈D} λ_s(h)) ≤ 1`   (**`simple_S`**).

Proof. `h` is an integral combination of substituted chart-regular vectors `Y_j` of `H` (`pivotBasis`), so the
product is an integral combination of the elements `ψb(e_f)`, `e_f = (z−1) ∏_{s∈D} λ_s(Y_{f s})`. Each `e_f` is a root
of `∏_{π ∈ Perm} (X − (z−1) ∏_{s∈D} λ_{π s}(Y_{f s}))`, which is Galois invariant (`QInt.conj_perm`), hence rational;
its roots are integral for the chart valuation: at most one factor is the polar form (`π` injective), the polar form
has `val(s·λ) ≤ 1` on regular sections (**`polar_scaled`**, from `roots_polar`) and the others are regular
(`QInt.inactiveRegular`). So the coefficients are chart-regular (`RegOfVal`) and `v`-integral after substitution
(`ChartCompare`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QP

open QC2 QInt

theorem val_prod_le_one {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, v (f i) ≤ 1) : v (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, map_mul]
    exact mul_le_one (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {m₁ m₂ m₃ : ℕ}

/-- on a polar section every eigenvalue has `val(s·λ) ≤ 1` (`QInt.polar_unique`, keeping the polar root) -/
theorem polar_unique2 (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hspan : Y' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields (Hgen T)))
    (g : Kvt m₁ m₂ m₃) (hg0 : g ≠ 0) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (contract (T.tauZ zsE) xsE).rank) (hdet : (omJ T J).det ≠ 0) (hJ2 : 2 ≤ J.card)
    (hcoef : ∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE T Y' J).coeff i / (omJ T J).det)
        ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff i))
    (hint : ∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃,
      RegRed (svE ^ 2 * (chiE T Y' J).coeff i / (omJ T J).det) g') :
    ∀ i, val (sΩ * lamΩ ED i (fun a => φ (Y' a))) ≤ 1 := by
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
  obtain ⟨i₁, -, hpolar, hrest⟩ := roots_polar V a ED.d hd val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  intro i
  show val (sΩ * a i) ≤ 1
  by_cases hi : i = i₁
  · rw [hi]
    have e : sΩ * a i₁ = (sΩ * a i₁ - ψ g) + ψ g := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hpolar.le (val_ψ_unit hg0).le)
  · rw [map_mul]
    exact mul_le_one val_s_lt.le (hrest i hi)

/-- **every eigenform has valuation `≥ −1` on the regular sections of `ℋ_𝒪`** -/
theorem polar_scaled (hE : QuarterPolarExists) (hB : QuarterPolarB) (QM : QuarterModel m₁ m₂ m₃)
    (SD : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) (Y₁ : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hY₁ : RegSecE (Hgen QM.T) Y₁) (s : Fin ED.n) :
    val (sΩ * lamΩ ED s (fun a => φ (Y₁ a))) ≤ 1 := by
  obtain ⟨Yg, hYg, g, hg0, hgs⟩ := hE QM SD
  obtain ⟨g₁, hg₁⟩ := polar_i_QM QM SD (Hgen QM.T) le_rfl Y₁ hY₁
  obtain ⟨c, hc⟩ := ((bad_zero g g₁ (fun h => hg0 h.1)).finite.union
    (Set.finite_singleton (0 : ℂ))).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or] at hc
  obtain ⟨hG, hc0⟩ := hc
  have hY := regSec_comb hYg hY₁ c
  have hsY := usum_comb (rRespE QM.T SD.Rsp) hgs hg₁ c
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := hB QM SD _ hY _ hG hsY
  have A := polar_unique2 QM.T ED hd _ hY.1 _ hG J h1 h2 h3 h4 h5 s
  obtain ⟨J', k1, k2, k3, k4, k5⟩ := hB QM SD _ hYg _ hg0 hgs
  have B := polar_unique2 QM.T ED hd _ hYg.1 _ hg0 J' k1 k2 k3 k4 k5 s
  rw [lam_comb] at A
  have hφc : φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hc0)
  have e : sΩ * lamΩ ED s (fun a => φ (Y₁ a)) =
      (φ (algebraMap ℂ (Kst m₁ m₂ m₃) c))⁻¹ *
        (sΩ * (lamΩ ED s (fun a => φ (Yg a)) +
            φ (algebraMap ℂ (Kst m₁ m₂ m₃) c) * lamΩ ED s (fun a => φ (Y₁ a))) -
          sΩ * lamΩ ED s (fun a => φ (Yg a))) := by
    field_simp
    ring
  rw [e, map_mul, map_inv₀, val_const hc0, inv_one, one_mul]
  exact (Valuation.map_sub _ _ _).trans (max_le A B)

/-- `z − 1` in `ℂ(z,x)` -/
def zm1 (m₁ m₂ m₃ : ℕ) : Kzx m₁ m₂ m₃ :=
  algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (X none - 1)

theorem φι_zm1 : φ (ι (zm1 m₁ m₂ m₃)) = sΩ := by
  have h : polarSubE (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = X none := by
    simp [polarSubE]
  rw [zm1, ι_alg, h]

/-- **the product of any set of eigenforms has at most a simple pole at a point of `𝒮`** -/
theorem simple_S (hCC : ChartCompare) (hRV : RegOfVal) (hE : QuarterPolarExists) (hb : QuarterPolarB)
    {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : IsPolarOn ED (Hgen QM.T) i₀)
    (hRS : ∀ Y ∈ Hgen QM.T, (∀ a, val (φ (ι (Y a))) ≤ 1) → RegSecE (Hgen QM.T) (fun a => ι (Y a)))
    (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (ψb : Kbar m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃))
    (hψb : ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap _ (Kbar m₁ m₂ m₃) y) =
      algebraMap (FT m₁ m₂ m₃) _ (psiK QM Q hG y))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
    (hv : ∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF c)) ≤ 1)
    (hT : v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) = 1)
    (hdet : v (algebraMap (FT m₁ m₂ m₃) _ (GF QM Q).det) < 1)
    (h : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) (hh : h ∈ substSpan (psiK QM Q hG) (Hgen QM.T))
    (hint : ∀ a, v (algebraMap (FT m₁ m₂ m₃) _ (h a)) ≤ 1)
    (D : Finset (Fin ED.n)) :
    v (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (psiK QM Q hG (zm1 m₁ m₂ m₃)) *
      ∏ s ∈ D, lamL ED ψb s
        (fun a => algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (h a))) ≤ 1 := by
  classical
  set alg := algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) with halgdef
  let w : Valuation (FT m₁ m₂ m₃) Γ := v.comap alg
  letI : Algebra (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) := (alg.comp (psiK QM Q hG)).toAlgebra
  have halg : ∀ y, algebraMap (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) y = alg (psiK QM Q hG y) :=
    fun y => rfl
  let wz : Valuation (Kzx m₁ m₂ m₃) (V : ValuationSubring (Ω m₁ m₂ m₃)).ValueGroup :=
    (val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comap ((φ : Kst m₁ m₂ m₃ →+* Ω m₁ m₂ m₃).comp ι)
  obtain ⟨r, Y, a, hYU, hYint, hpiv, hexp⟩ := pivotBasis wz (Hgen QM.T)
  have hexp' : ∀ h ∈ substSpan (psiK QM Q hG) (Hgen QM.T),
      h = ∑ j, h (a j) • vmap (psiK QM Q hG) (Y j) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      funext b
      have e := congrArg (psiK QM Q hG) (congrFun (hexp u hu) b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at e
      simpa [vmap] using e
    | zero => simp
    | add x y _ _ hx hy =>
      conv_lhs => rw [hx, hy]
      simp [add_smul, Finset.sum_add_distrib]
    | smul c x _ hx =>
      conv_lhs => rw [hx]
      simp [Finset.smul_sum, smul_smul]
  have hlin : ∀ s, lamL ED ψb s (fun b => alg (h b)) =
      ∑ j, alg (h (a j)) * ψb (ED.lam s (toBar (Y j))) := by
    intro s
    have e := hexp' h hh
    have e2 : (fun b => alg (h b)) =
        fun b => ∑ j, alg (h (a j)) * algebraMap (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (Y j b) := by
      funext b
      conv_lhs => rw [e]
      simp [vmap, halg, map_sum]
    rw [e2, lamL]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lamL_alg ED ψb (fun y => by rw [hψb, halg]) s (Y j), lamL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.prod_congr rfl (fun s _ => hlin s), Finset.prod_sum, Finset.mul_sum]
  refine Valuation.map_sum_le v fun p _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm, map_mul]
  refine mul_le_one (val_prod_le_one v _ _ fun x _ => hint _) ?_
  -- the assignment `s ↦ Y (p s)` extended by `0`
  set F : Fin ED.n → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun s => if hs : s ∈ D then Y (p s hs) else 0 with hFdef
  have hF : ∀ s, F s ∈ Hgen QM.T := by
    intro s
    by_cases hs : s ∈ D
    · simp only [hFdef, dite_eq_left hs]; exact hYU _
    · simp only [hFdef, dite_eq_right hs]; exact Submodule.zero_mem _
  have hFint : ∀ s b, val (φ (ι (F s b))) ≤ 1 := by
    intro s b
    by_cases hs : s ∈ D
    · simp only [hFdef, dite_eq_left hs]; exact hYint _ b
    · simp [hFdef, dite_eq_right hs]
  have hreg : ∀ s, RegSecE (Hgen QM.T) (fun a => ι (F s a)) := fun s => hRS (F s) (hF s) (hFint s)
  set e : Equiv.Perm (Fin ED.n) → Kbar m₁ m₂ m₃ := fun π =>
    algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (zm1 m₁ m₂ m₃) * ∏ s ∈ D, ED.lam (π s) (toBar (F s)) with hedef
  have hterm : alg (psiK QM Q hG (zm1 m₁ m₂ m₃)) *
      ∏ x ∈ D.attach, ψb (ED.lam x.1 (toBar (Y (p x.1 x.2)))) = ψb (e 1) := by
    rw [hedef]
    simp only [map_mul, map_prod, hψb, Equiv.Perm.coe_one, id]
    congr 1
    rw [← Finset.prod_attach D]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [hFdef, dite_eq_left x.2]
  rw [hterm]
  -- Galois acts on the indices
  have distinctH : ∀ t t', (∀ h ∈ Hgen QM.T, ED.lam t (toBar h) = ED.lam t' (toBar h)) → t = t' := by
    intro t t' heq
    by_contra hne
    obtain ⟨h, hh, hne'⟩ := ED.distinct t t' hne
    exact hne' (heq h hh)
  choose π' hπ' using fun σ => conj_perm ED hd σ
  have πinj : ∀ σ, Function.Injective (π' σ) := by
    intro σ s s' he
    refine distinctH s s' fun h hh => σ.injective ?_
    rw [hπ' σ s h hh, hπ' σ s' h hh, he]
  have πbij : ∀ σ, Function.Bijective (π' σ) := fun σ => Finite.injective_iff_bijective.1 (πinj σ)
  set q : Polynomial (Kbar m₁ m₂ m₃) := ∏ π : Equiv.Perm (Fin ED.n), (Polynomial.X - Polynomial.C (e π))
    with hq
  have hqm : q.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
  have hfix : ∀ σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
      q.map (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) = q := by
    intro σ
    set ρ : Equiv.Perm (Fin ED.n) := Equiv.ofBijective (π' σ) (πbij σ) with hρ
    let E : Equiv.Perm (Fin ED.n) ≃ Equiv.Perm (Fin ED.n) :=
      ⟨fun π => π.trans ρ, fun π => π.trans ρ.symm, fun π => by ext x; simp, fun π => by ext x; simp⟩
    rw [hq, Polynomial.map_prod]
    refine Fintype.prod_equiv E _ _ fun π => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
    congr 2
    simp only [hedef, map_mul, map_prod, AlgEquiv.commutes]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hπ' σ (π s) (F s) (hF s)]
    rfl
  have hlift : q ∈ Polynomial.lifts (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have := congrArg (fun p : Polynomial (Kbar m₁ m₂ m₃) => p.coeff k) (hfix σ)
    simpa only [Polynomial.coeff_map, RingHom.coe_coe] using this
  obtain ⟨P, hP, -, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hqm
  -- the roots are integral for the chart valuation
  have key : ∀ t s, κ (ED.lam t (toBar (F s))) = lamΩ ED t (fun a => φ (ι (F s a))) := by
    intro t s
    rw [← lamΩ_bar]
    congr 1
    funext b
    rw [toBar, κ_alg]
  have hne_reg : ∀ t s, t ≠ i₀ → val (κ (ED.lam t (toBar (F s)))) ≤ 1 := by
    intro t s ht
    rw [key]
    exact inactiveRegular hE hb QM SD ED hd i₀ hpol t ht _ (hreg s)
  have hroots : ∀ π : Equiv.Perm (Fin ED.n), val (κ (e π)) ≤ 1 := by
    intro π
    have hκe : κ (e π) = sΩ * ∏ s ∈ D, κ (ED.lam (π s) (toBar (F s))) := by
      simp only [hedef, map_mul, map_prod, κ_alg, φι_zm1]
    rw [hκe]
    by_cases hi : ∃ s ∈ D, π s = i₀
    · obtain ⟨s₀, hs₀, hπs₀⟩ := hi
      rw [← Finset.mul_prod_erase D _ hs₀, ← mul_assoc, map_mul]
      refine mul_le_one ?_ (val_prod_le_one _ _ _ fun s hs => ?_)
      · rw [key, hπs₀]
        exact polar_scaled hE hb QM SD ED hd _ (hreg s₀) i₀
      · refine hne_reg _ _ fun h => ?_
        exact (Finset.mem_erase.1 hs).1 (π.injective (h.trans hπs₀.symm))
    · rw [map_mul]
      refine mul_le_one val_s_lt.le (val_prod_le_one _ _ _ fun s hs => ?_)
      exact hne_reg _ _ fun h => hi ⟨s, hs, h⟩
  have hcoef : ∀ k, v (alg (psiK QM Q hG (P.coeff k))) ≤ 1 := by
    intro k
    have h1 : val (φ (ι (P.coeff k))) ≤ 1 := by
      have e' : φ (ι (P.coeff k)) = (∏ π : Equiv.Perm (Fin ED.n),
          (Polynomial.X - Polynomial.C (κ (e π)))).coeff k := by
        have := congrArg (fun q : Polynomial (Kbar m₁ m₂ m₃) => (q.map κ).coeff k) hP
        simp only [hq, Polynomial.coeff_map, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C] at this
        rw [← this, κ_alg]
      rw [e']
      exact prod_coeff_int val _ _ (fun π _ => hroots π) k
    exact hCC QM Q hG Γ w hv hT hdet (P.coeff k) (hRV _ _ _ _ h1)
  refine val_root_le' v (p := P.map (alg.comp (psiK QM Q hG))) (hPm.map _)
    (fun k => by rw [Polynomial.coeff_map]; exact hcoef k) ?_
  have e' : P.map (alg.comp (psiK QM Q hG)) = ∏ π : Equiv.Perm (Fin ED.n),
      (Polynomial.X - Polynomial.C (ψb (e π))) := by
    have := congrArg (fun q : Polynomial (Kbar m₁ m₂ m₃) => q.map ψb) hP
    simp only [hq, Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at this
    rw [← this]
    congr 1
    ext y
    simp [hψb]
  rw [e', Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm (Fin ED.n))) (by simp)

end Circle.QP
