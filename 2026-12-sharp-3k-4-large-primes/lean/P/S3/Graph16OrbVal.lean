import P.S3.Graph16OrbPt

/-!
# S3/Graph16OrbVal — the scaled orbit product of the polar section

For the polar section `Y'` (`polar_section`, `Good T Rsp Y' 1`) with polar index `sℓ`, the indices `R` outside the
orbit of `sℓ`, the Schur basis `β_b = yK ω J b` of `H` and `Φ` the orbit product over `ℂ(z,x)`:
* `φ Y' = Σ_b A_b κ(β_b)` with `A_b = φ(a_b)`, `a_b = Y'_b / ι(det ω_J)` (`phiY_schur`);
* `∏_{s ∈ R} (X − s λ_s(Y')) = Σ_k φ(ψ_k) X^k` with `ψ_k = Σ_{m, m₀ = k} ι(Φ_m) ∏_b (s a_b)^{m_b} ∈ ℂ(s,v,t)`
  (`orbit_eval`);
* `RegRed ψ_k δ_{k,|R|}` (`psi_regRed`), from `s λ_s(Y') ≡ 0` for `s ∈ R` (`prod_cong`).
-/

open Matrix MvPolynomial Circle
open scoped Polynomial

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-! ## coefficients of a product of `X − u` with `u` small -/

theorem prod_cong {ι : Type*} (R : Finset ι) (u : ι → Ω m₁ m₂ m₃) (hu : ∀ s ∈ R, val (u s) < 1) (k : ℕ) :
    val ((∏ s ∈ R, (Polynomial.X - Polynomial.C (u s))).coeff k) ≤ 1 ∧
      val ((∏ s ∈ R, (Polynomial.X - Polynomial.C (u s))).coeff k -
        (Polynomial.X ^ R.card : (Ω m₁ m₂ m₃)[X]).coeff k) < 1 := by
  classical
  set A := VS m₁ m₂ m₃
  set uV : ι → A := fun s => if h : val (u s) ≤ 1 then ⟨u s, mem_V h⟩ else 0
  set PV : A[X] := ∏ s ∈ R, (Polynomial.X - Polynomial.C (uV s))
  have hmap : PV.map A.subtype = ∏ s ∈ R, (Polynomial.X - Polynomial.C (u s)) := by
    simp only [PV, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun s hs => ?_
    simp only [uV, dif_pos (hu s hs).le]; rfl
  have hres : PV.map (IsLocalRing.residue A) = Polynomial.X ^ R.card := by
    simp only [PV, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun s hs => ?_
    have : IsLocalRing.residue A (uV s) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]
      simp only [uV, dif_pos (hu s hs).le]
      exact (ValuationSubring.valuation_lt_one_iff A _).2 (hu s hs)
    rw [this, map_zero, sub_zero]
  have hc : (∏ s ∈ R, (Polynomial.X - Polynomial.C (u s))).coeff k = A.subtype (PV.coeff k) := by
    rw [← hmap, Polynomial.coeff_map]
  have h1 : val ((∏ s ∈ R, (Polynomial.X - Polynomial.C (u s))).coeff k) ≤ 1 := by
    rw [hc]; exact (A.valuation_le_one_iff _).2 (PV.coeff k).2
  refine ⟨h1, ?_⟩
  set δ : Ω m₁ m₂ m₃ := (Polynomial.X ^ R.card : (Ω m₁ m₂ m₃)[X]).coeff k
  have hδ : val δ ≤ 1 := by
    simp only [δ, Polynomial.coeff_X_pow]; split_ifs <;> simp
  refine (res_eq_iff A h1 hδ).1 ?_
  have e1 : res A h1 = IsLocalRing.residue A (PV.coeff k) := by
    unfold res; congr 1; exact Subtype.ext hc
  rw [e1, ← Polynomial.coeff_map, hres, Polynomial.coeff_X_pow]
  unfold res
  simp only [δ, Polynomial.coeff_X_pow]
  split_ifs
  · rw [← map_one (IsLocalRing.residue A)]; congr 1
  · rw [← map_zero (IsLocalRing.residue A)]; congr 1

/-! ## the kernel of `ω` over `Ω` -/

theorem wsp_ker (T : Trio m₁ m₂ m₃) {w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃} (hw : w ∈ Wsp T) :
    (omegaGen T).map κz *ᵥ w = 0 := by
  have : Wsp T ≤ LinearMap.ker ((omegaGen T).map κz).mulVecLin := by
    rw [Wsp, Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext a
    have h0 : omegaGen T *ᵥ h = 0 := hh
    have := RingHom.map_mulVec (κz (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom (omegaGen T) h a
    rw [h0, Pi.zero_apply, map_zero] at this
    exact this.symm
  exact this hw

theorem lamΩ_sum {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) {ι : Type*} (S : Finset ι)
    (A : ι → Ω m₁ m₂ m₃) (w : ι → Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    lamΩ ED s (∑ b ∈ S, A b • w b) = ∑ b ∈ S, A b * lamΩ ED s (w b) := by
  simp only [lamΩ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-! ## the orbit product of the polar section -/

section sec

variable {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))

/-- the Schur basis of `H` -/
def schurB (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) : {a // a ∉ J} → Idx m₁ m₂ m₃ → K :=
  fun b => yK (omegaGen T) J b

/-- the coordinates `a_b = Y'_b / ι(det ω_J)` -/
def coordA (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) :
    {a // a ∉ J} → Kst m₁ m₂ m₃ :=
  fun b => Y' b.1 / ι ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det

/-- the coefficient of `X^k` in the scaled orbit product, as an element of `ℂ(s,v,t)` -/
def psiK (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (Φ : MvPolynomial (Option {a // a ∉ J}) K) (k : ℕ) : Kst m₁ m₂ m₃ :=
  ∑ m ∈ Φ.support.filter (fun m => m none = k),
    ι (Φ.coeff m) * ∏ b, (svE * coordA T J Y' b) ^ (m (some b))

variable {ED J}

theorem phiY_schur (hJ : J.card = (omegaGen T).rank)
    (hdet : ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hW : (fun a => φ (Y' a)) ∈ Wsp T) :
    (fun a => φ (Y' a)) = ∑ b : {a // a ∉ J}, φ (coordA T J Y' b) • fun a => κz (schurB T J b a) := by
  classical
  set κR := (κz (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom
  set ωΩ := (omegaGen T).map κR
  have hker : ωΩ *ᵥ (fun a => φ (Y' a)) = 0 := wsp_ker T hW
  have hrank : ωΩ.rank = J.card := by rw [S45.rank_map_field, hJ]
  have hdΩ : (ωΩ.submatrix (Subtype.val : J → _) Subtype.val).det =
      κR ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det := by
    rw [RingHom.map_det]; rfl
  have hdΩ0 : (ωΩ.submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := by
    rw [hdΩ]; exact (map_ne_zero _).2 hdet
  have hs := schur_span ωΩ J hdΩ0 hrank _ hker
  funext a
  have h := congrFun hs a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  have hY : φ (Y' a) = (ωΩ.submatrix (Subtype.val : J → _) Subtype.val).det⁻¹ *
      ∑ b : {a // a ∉ J}, φ (Y' b.1) * yK ωΩ J b a := by
    rw [h, inv_mul_cancel_left₀ hdΩ0]
  rw [hY, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 : ∀ x, κR x = φ (ι x) := fun x => rfl
  rw [← yK_map κR, hdΩ, e1, e1]
  simp only [coordA, map_div₀, schurB, κz_apply]
  ring

set_option maxHeartbeats 1000000 in
/-- **the scaled orbit product of the polar section, through `Φ`** -/
theorem orbit_eval (hJ : J.card = (omegaGen T).rank)
    (hdet : ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0)
    {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hW : (fun a => φ (Y' a)) ∈ Wsp T) (R : Finset (Fin ED.n))
    (Φ : MvPolynomial (Option {a // a ∉ J}) K) (hΦ : Φ.map (algebraMap K Kb) = orbitPoly ED R (schurB T J))
    (X0 : Ω m₁ m₂ m₃) :
    ∏ s ∈ R, (X0 - sΩ * lamΩ ED s (fun a => φ (Y' a))) =
      ∑ m ∈ Φ.support, φ (ι (Φ.coeff m) * ∏ b, (svE * coordA T J Y' b) ^ (m (some b))) * X0 ^ (m none) := by
  classical
  set κR := (κz (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom
  set y : Option {a // a ∉ J} → Ω m₁ m₂ m₃ := fun i => Option.elim i X0 fun b => sΩ * φ (coordA T J Y' b)
  -- the left side is `eval y (orbitPoly.map κ)`
  have hlam : ∀ s, lamΩ ED s (fun a => φ (Y' a)) =
      ∑ b : {a // a ∉ J}, φ (coordA T J Y' b) * κ (ED.lam s (toBar (schurB T J b))) := by
    intro s
    rw [phiY_schur hJ hdet hW, lamΩ_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [← lamΩ_bar]
    congr 1
    funext a
    rw [toBar, κ_alg']
  have hL : ∏ s ∈ R, (X0 - sΩ * lamΩ ED s (fun a => φ (Y' a))) = eval y ((orbitPoly ED R (schurB T J)).map κ) := by
    simp only [orbitPoly, map_prod, map_sub, map_sum, map_mul, map_X, map_C, eval_X, eval_C]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hlam, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [y, Option.elim]
    ring
  have hcomp : (κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (algebraMap K Kb) = κR := by
    ext c; exact κ_alg' c
  rw [hL, ← hΦ, MvPolynomial.map_map, hcomp, eval_map, eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : ∏ i ∈ m.support, y i ^ m i = X0 ^ (m none) * ∏ b, (sΩ * φ (coordA T J Y' b)) ^ (m (some b)) := by
    rw [Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]), Fintype.prod_option]
    rfl
  rw [hprod, map_mul, map_prod]
  simp only [map_pow, map_mul]
  rw [← κz_apply, show κR (Φ.coeff m) = κz (Φ.coeff m) from rfl,
    show (φ svE : Ω m₁ m₂ m₃) = sΩ from rfl]
  ring

set_option maxHeartbeats 1000000 in
/-- **the coefficients of the scaled orbit product are regular, with reduction `X^{|R|}`** -/
theorem psi_regRed (hJ : J.card = (omegaGen T).rank)
    (hdet : ((omegaGen T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) (hd : ∀ s, 1 ≤ ED.d s)
    {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (hG : Good T Rsp Y' 1)
    {sℓ : Fin ED.n} (hP : PolarIdx ED Y' 1 sℓ)
    (Φ : MvPolynomial (Option {a // a ∉ J}) K)
    (hΦ : Φ.map (algebraMap K Kb) = orbitPoly ED (orbitCompl ED sℓ) (schurB T J)) (k : ℕ) :
    RegRed (psiK T J Y' Φ k) (if k = (orbitCompl ED sℓ).card then 1 else 0) := by
  classical
  set R := orbitCompl ED sℓ
  set u : Fin ED.n → Ω m₁ m₂ m₃ := fun s => sΩ * lamΩ ED s (fun a => φ (Y' a))
  have hu : ∀ s ∈ R, val (u s) < 1 := by
    intro s hs
    have hne : s ≠ sℓ := by
      rintro rfl
      exact (mem_orbitCompl.1 hs) (O15.mem_orbitSet_self ED s)
    exact hP.2.2 s hne (hd s)
  set c : (Option {a // a ∉ J} →₀ ℕ) → Kst m₁ m₂ m₃ := fun m =>
    ι (Φ.coeff m) * ∏ b, (svE * coordA T J Y' b) ^ (m (some b))
  set P : (Ω m₁ m₂ m₃)[X] := ∑ m ∈ Φ.support, Polynomial.C (φ (c m)) * Polynomial.X ^ (m none)
  have hPQ : P = ∏ s ∈ R, (Polynomial.X - Polynomial.C (u s)) := by
    apply Polynomial.funext
    intro X0
    rw [Polynomial.eval_prod]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub]
    exact (orbit_eval hJ hdet hG.1 R Φ hΦ X0).symm
  have hcoeff : P.coeff k = φ (psiK T J Y' Φ k) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, psiK, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : m none = k
    · simp [h, c]
    · simp [h, Ne.symm h]
  obtain ⟨h1, h2⟩ := prod_cong R u hu k
  rw [← hPQ, hcoeff] at h1 h2
  rw [Polynomial.coeff_X_pow] at h2
  refine regRed_of_cong h1 ?_
  convert h2 using 2
  split_ifs <;> simp

end sec

end S3.G16
