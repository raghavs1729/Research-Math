import P.Mono.SimpleInput
import P.Mono.QGalShape
import P.Mono.QGalCore
import P.Mono.QGalSwap
import P.QE.PhaseTwo3

/-!
# Mono/QGalPoint — the simple tangency of one quarter phase (`PhaseSimplePoint`)

Source: w3-roots.tex l.68–82 : the phases `F_l = F(ζ^l T^{Q/d}, x)` are irreducible and
pairwise non-associate; "a double root of `P_l` at a point of `{F_l = 0}` with `d_x F_l ≠ 0` and no other phase
vanishing"; the dimension count of w2-a89.tex l.104–125 for the other roots.

Construction (Theorem A's, for phase `j`): a point `(t₀, v)` of `F_j = 0`
with `∂_a F_j ≠ 0` and no other phase vanishing (Nullstellensatz); the family `X_W` of Mono/SimpleFamily for `F_j`;
on it, phase `j` becomes `(T − t₀)^2 R_j` and every other phase `R_k` (Mono/QGalShape), all `R_k` irreducible and
separable (Mono/SimpleCore) and pairwise coprime (Mono/QGalCore, from the non-associativity of the phases); off the
zero set of the leading coefficients, the resultants and the values at `t₀`, the specialization is the simple
tangency.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

local notation "Rz" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ### the point, avoiding the other phases -/

/-- `exists_simple_point` (Mono/SimplePt) with finitely many further non-multiples kept nonzero -/
theorem exists_simple_point_avoid (l : Fin 3) (f : Rz) (hon : OnlyList l f) (hLP : LaurentPrimitive f)
    (hirr : Irreducible f) (Q : ℕ) (hQ : 0 < Q) {ι : Type*} (s : Finset ι) (g : ι → Rz)
    (hgon : ∀ i ∈ s, OnlyList l (g i)) (hg : ∀ i ∈ s, ¬ f ∣ g i) :
    ∃ (t₀ : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃), t₀ ≠ 0 ∧ (∀ b, listOf b ≠ l → v b = 0) ∧
      listOf a = l ∧ MvPolynomial.eval (fun o => Option.elim o (t₀ ^ Q) v) f = 0 ∧
      MvPolynomial.eval (fun o => Option.elim o (t₀ ^ Q) v) (MvPolynomial.pderiv (some a) f) ≠ 0 ∧
      ∀ i ∈ s, MvPolynomial.eval (fun o => Option.elim o (t₀ ^ Q) v) (g i) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 0 < MvPolynomial.degreeOf (some a) f := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := exists_linear_factor f (fun a => Nat.le_zero.mp (h a)) hirr.ne_zero hirr.not_isUnit
    by_cases hc0 : c = 0
    · subst hc0; rw [map_zero, sub_zero] at hc; exact hLP.1 hc
    · exact hLP.2 c hc0 hc
  have hla : listOf a = l := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
      (by rw [Finset.nonempty_iff_ne_empty]; intro h; rw [MvPolynomial.support_eq_empty] at h
          rw [h, MvPolynomial.degreeOf_zero] at ha; exact lt_irrefl 0 ha) (fun m => m (some a))
    rw [← MvPolynomial.degreeOf_eq_sup] at hmax
    exact hon m hm a (by omega)
  have hd := pderiv_ne_zero (some a) f ha
  have hndvd1 : ¬ f ∣ MvPolynomial.X none * MvPolynomial.pderiv (some a) f := by
    intro h
    rcases hirr.prime.dvd_or_dvd h with h1 | h1
    · exact hLP.1 (hirr.dvd_symm (MvPolynomial.prime_X (R := ℂ)).irreducible h1)
    · obtain ⟨k, hk⟩ := h1
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hd hk
      have := MvPolynomial.degreeOf_mul_eq (n := some a) hirr.ne_zero hk0
      rw [← hk] at this
      have := degreeOf_pderiv_lt (some a) f ha
      omega
  have hndvd : ¬ f ∣ (MvPolynomial.X none * MvPolynomial.pderiv (some a) f) * ∏ i ∈ s, g i := by
    intro h
    rcases hirr.prime.dvd_or_dvd h with h1 | h1
    · exact hndvd1 h1
    · obtain ⟨i, hi, hfi⟩ := (Prime.dvd_finsetProd_iff hirr.prime _).mp h1
      exact hg i hi hfi
  obtain ⟨x, hx0, hx1⟩ := exists_zero_not_zero f _ hirr hndvd
  rw [map_mul, map_mul, MvPolynomial.eval_X, map_prod] at hx1
  have hxn : x none ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx1)
  have hxa : MvPolynomial.eval x (MvPolynomial.pderiv (some a) f) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hx1)
  have hxg : ∀ i ∈ s, MvPolynomial.eval x (g i) ≠ 0 :=
    fun i hi => (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx1)) i hi
  obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq (x none) hQ
  have ht0 : t₀ ≠ 0 := by rintro rfl; rw [zero_pow hQ.ne'] at ht₀; exact hxn ht₀.symm
  let v : Idx m₁ m₂ m₃ → ℂ := fun b => if listOf b = l then x (some b) else 0
  have hcongr : ∀ g : Rz, (∀ c ∈ g.support, ∀ b : Idx m₁ m₂ m₃, c (some b) ≠ 0 → listOf b = l) →
      MvPolynomial.eval (fun o => Option.elim o (t₀ ^ Q) v) g = MvPolynomial.eval x g := fun g hg =>
    eval_congr_onlyList l g hg _ _ ht₀ fun b hb => by simp [v, hb]
  refine ⟨t₀, v, a, ht0, fun b hb => by simp [v, hb], hla, ?_, ?_, fun i hi => ?_⟩
  · rw [hcongr f hon]; exact hx0
  · rw [hcongr _ (onlyList_pderiv l f hon _)]; exact hxa
  · rw [hcongr _ (hgon i hi)]; exact hxg i hi

/-! ### specialization of resultants -/

/-- a nonzero specialized resultant with both leading coefficients surviving gives coprime specializations -/
theorem spec_coprime (R R' : (Rξ m₁ m₂ m₃)[X]) (e : Rξ m₁ m₂ m₃ →+* ℂ)
    (hres : e (resultant R R') ≠ 0) (hlc : e R.leadingCoeff ≠ 0) (hlc' : e R'.leadingCoeff ≠ 0) :
    IsCoprime (R.map e) (R'.map e) := by
  have hdeg : (R.map e).natDegree = R.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hlc
  have hdeg' : (R'.map e).natDegree = R'.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hlc'
  have hne : R.map e ≠ 0 := by
    intro h; apply hlc; rw [← coeff_natDegree, ← coeff_map, ← hdeg, h, coeff_zero]
  have h1 := resultant_map_map R R' R.natDegree R'.natDegree e
  have h2 : resultant (R.map e) (R'.map e) = e (resultant R R') := by
    rw [show resultant (R.map e) (R'.map e) = resultant (R.map e) (R'.map e) R.natDegree R'.natDegree by
      rw [hdeg, hdeg']]
    exact h1
  by_contra hc
  have := resultant_eq_zero_iff.mpr ⟨Or.inl hne, hc⟩
  rw [this] at h2
  exact hres h2.symm

/-- a nonzero constant has nonzero resultant with any polynomial -/
theorem resultant_ne_zero_of_natDegree_zero (R R' : (Rξ m₁ m₂ m₃)[X]) (h0 : R.natDegree = 0) (hR : R ≠ 0) :
    resultant R R' ≠ 0 := by
  have hc : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero h0
  have hc0 : R.coeff 0 ≠ 0 := fun h => hR (by rw [hc, h, map_zero])
  rw [show resultant R R' = resultant (C (R.coeff 0)) R' 0 R'.natDegree by rw [← hc, h0]]
  rw [resultant_C_zero_left]
  exact pow_ne_zero _ hc0

end Circle.Mono

/-! ### the simple tangency of phase `j` -/

namespace Circle.Mono.QGal

open Circle Circle.S5 Circle.Mono

variable {m₁ m₂ m₃ : ℕ}

theorem laurentPrimitive_rot {ζ : ℂ} (hζ : ζ ≠ 0) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (h : LaurentPrimitive F) : LaurentPrimitive (rot ζ F) := by
  refine ⟨Circle.QE.not_X_dvd_rot hζ h.1, fun c hc hdv => ?_⟩
  obtain ⟨g, hg⟩ := hdv
  have h1 := congrArg (rot ζ⁻¹) hg
  rw [Circle.QE.rot_rot hζ, rot_mul] at h1
  have hX : rot ζ⁻¹ (MvPolynomial.X none - MvPolynomial.C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) =
      MvPolynomial.C ζ⁻¹ * (MvPolynomial.X none - MvPolynomial.C (c * ζ)) := by
    simp only [rot, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Option.elim,
      MvPolynomial.algebraMap_eq]
    rw [mul_sub, ← MvPolynomial.C_mul]
    congr 2
    field_simp
  exact h.2 (c * ζ) (mul_ne_zero hc hζ) ⟨MvPolynomial.C ζ⁻¹ * rot ζ⁻¹ g, by rw [h1, hX]; ring⟩

open scoped Classical in
/-- **the simple tangency of phase `j`** for the quarter phases, from irreducible pairwise non-associate phases
and windows with at least four digits -/
theorem phaseSimplePoint_of (T : Trio m₁ m₂ m₃) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hOL : OnlyList l F) (hLP : LaurentPrimitive F) (hF : Irreducible F) (hhom : HomogX F) (Q d : ℕ)
    (hQd : 2 ≤ Q / d)
    (hirrk : ∀ k : Fin d, Irreducible (substTQ (Q / d) (rot (Circle.QB.zetaD d k) F)))
    (hna : ∀ k k' : Fin d, k ≠ k' → ¬ Associated (substTQ (Q / d) (rot (Circle.QB.zetaD d k) F))
      (substTQ (Q / d) (rot (Circle.QB.zetaD d k') F)))
    (hwin : ∀ b, listOf b = l → 0 ≤ Circle.QE.loQ T Q b ∧ Circle.QE.loQ T Q b + 3 ≤ Circle.QE.hiQ T Q b)
    (j : Fin d) : PhaseSimplePoint (Circle.QE.redPh T Q d F) j := by
  set Q' := Q / d with hQ'def
  have hQ' : 0 < Q' := by omega
  set lo := Circle.QE.loQ T Q
  set hi := Circle.QE.hiQ T Q
  set f : Fin d → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun k => rot (Circle.QB.zetaD d k) F
  have hζ : ∀ k : Fin d, Circle.QB.zetaD d k ≠ 0 := fun k => Complex.exp_ne_zero _
  have hon : ∀ k, OnlyList l (f k) := fun k => Circle.QE.onlyList_rot (hζ k) hOL
  have hhomk : ∀ k, HomogX (f k) := fun k => Circle.QE.homogX_rot (hζ k) hhom
  have hLPk : ∀ k, LaurentPrimitive (f k) := fun k => laurentPrimitive_rot (hζ k) hLP
  have hirrf : ∀ k, Irreducible (f k) := fun k =>
    (MulEquiv.irreducible_iff (rotEquiv _ (hζ k)).toMulEquiv).mpr hF
  -- the point
  have hnd : ∀ k ∈ univ.erase j, ¬ f j ∣ f k := by
    intro k hk hdv
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    let φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (ZX m₁ m₂ m₃) ℂ := MvPolynomial.aeval
      (fun o : ZX m₁ m₂ m₃ => Option.elim o (MvPolynomial.X none ^ Q') (fun a => MvPolynomial.X (some a)))
    have hass := ((hirrf j).associated_of_dvd (hirrf k) hdv).map φ
    exact hna j k (Ne.symm hkj) hass
  obtain ⟨t₀, v, a, ht0, hv, hla, hf0, hca, havoid⟩ :=
    exists_simple_point_avoid l (f j) (hon j) (hLPk j) (hirrf j) Q' hQ' (univ.erase j) f
      (fun k _ => hon k) hnd
  let D : SD m₁ m₂ m₃ := ⟨Q', l, f j, lo, hi, t₀, v, a⟩
  have hD : D.Good := ⟨ht0, hwin, hv, hla, hf0, hca⟩
  have hDQ : 0 < D.Q := hQ'
  -- the phases are Theorem A's reduced polynomials
  set G : Fin d → (Rξ m₁ m₂ m₃)[X] := fun k => Circle.S5.genRoot Q' lo hi (f k)
  set P : Fin d → (Rξ m₁ m₂ m₃)[X] := fun k => Circle.QE.redPh T Q d F k
  have hGP : ∀ k, G k = X ^ (G k).natTrailingDegree * P k := fun k => Circle.QE.redPoly_spec (G k)
  have hFWk : ∀ k, (aevalQ D.Q D.XW (f k)).eval D.tc = MvPolynomial.C (MvPolynomial.eval D.pt (f k)) :=
    fun k => SD.eval_aeval_H hD (f k)
  have hGne : ∀ k, G k ≠ 0 := by
    intro k h0
    have hm := SD.map_ψ_genRoot_g hD (f k)
    have h0' : Circle.S5.genRoot D.Q D.lo D.hi (f k) = 0 := h0
    rw [h0', Polynomial.map_zero] at hm
    by_cases hkj : k = j
    · subst hkj
      apply SD.FW_deriv2_ne_zero hD
      rw [show D.FW = 0 from hm.symm]
      simp
    · apply havoid k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      have := hFWk k
      rw [← hm, eval_zero, eq_comm, MvPolynomial.C_eq_zero] at this
      exact this
  have hP0 : ∀ k, (P k).coeff 0 ≠ 0 := fun k => by
    rw [show P k = Circle.QE.redPoly (G k) from rfl, Circle.QE.redPoly_coeff_zero, Ne,
      trailingCoeff_eq_zero]
    exact hGne k
  set L : Fin d → ℕ := fun k => (G k).natTrailingDegree
  -- phase `j`
  obtain ⟨Rj, hPRj, hRj0, hRjt⟩ := SD.PW_factor hD (hon j) hDQ (hhomk j) (L j) (P j) (hGP j) (hP0 j)
  -- all phases on the family
  set R' : Fin d → (Rξ m₁ m₂ m₃)[X] := fun k =>
    if k = j then Rj else (P k).map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)
  set ex : Fin d → ℕ := fun k => if k = j then 2 else 0
  have hmapP : ∀ k, (P k).map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) = D.Tt ^ ex k * R' k := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp only [R', ex, if_pos rfl]; exact hPRj
    · simp only [R', ex, if_neg hkj, pow_zero, one_mul]
  have hFWeq : ∀ k, aevalQ D.Q D.XW (f k) = X ^ L k * (P k).map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) :=
    fun k => SD.FW_eq_mul_g hD (f k) (hon k) hDQ (hhomk k) (L k) (P k) (hGP k) (hP0 k)
  have hR'0 : ∀ k, (R' k).coeff 0 ≠ 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp only [R', if_pos rfl]; exact hRj0
    · simp only [R', if_neg hkj]
      exact SD.PW_coeff_zero_g hD (f k) (hon k) hDQ (hhomk k) (L k) (P k) (hGP k) (hP0 k)
  have hR't : ∀ k, (R' k).eval D.tc ≠ 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp only [R', if_pos rfl]; exact hRjt
    · simp only [R', if_neg hkj]
      intro h
      apply havoid k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      have := hFWk k
      rw [hFWeq k, eval_mul, h, mul_zero, eq_comm, MvPolynomial.C_eq_zero] at this
      exact this
  have hw' : ∀ b, listOf b = l → 0 ≤ D.lo' b ∧ D.lo' b ≤ D.hi' b := by
    intro b hb
    rw [SD.lo'_of b hb, SD.hi'_of b hb]
    have := hD.hwin b hb
    omega
  have hCH : ∀ k, CoreHyp Q' l (f k) D.lo' D.hi' t₀ D.A (ex k) (L k) (R' k) := by
    intro k
    refine ⟨hirrk k, hon k, hw', SD.A_vars hD, ?_, hR'0 k, hR't k⟩
    have := hFWeq k
    rw [hmapP k] at this
    change aevalQ D.Q D.XW (f k) = _
    rw [this]
    ring
  have hirrR : ∀ k, Irreducible (R' k) := fun k =>
    irreducible_of_not_gF_dvd (hCH k) (gF_not_dvd_eE_pow D.lo' Q' hQd (f k) (hirrk k) t₀)
  have hsepR : ∀ k, ((R' k).map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable :=
    fun k => simple_core_separable Q' l (f k) (hirrk k) (hon k) (hhomk k) (hLPk k).1 D.lo' D.hi' hw' t₀
      ht0 D.A (SD.A_vars hD) (ex k) (L k) (R' k) (hCH k).hR (hR'0 k) (hR't k)
  have hR'ne : ∀ k, R' k ≠ 0 := fun k h => hR'0 k (by rw [h, coeff_zero])
  have hres2 : ∀ k k', k ≠ k' → resultant (R' k) (R' k') ≠ 0 := by
    intro k k' hkk
    by_cases h0 : (R' k).natDegree = 0
    · exact resultant_ne_zero_of_natDegree_zero _ _ h0 (hR'ne k)
    · exact resultant_ne_zero_of_irreducible _ _ (hirrR k) (hirrR k') (Nat.pos_of_ne_zero h0)
        (not_dvd_of_not_assoc hQd (hCH k) (hCH k') (hna k k' hkk)) (hR'ne k')
  -- the generic point
  set Pi0 : Rξ m₁ m₂ m₃ := (∏ k, (R' k).leadingCoeff) * (∏ k, resultant (R' k) (derivative (R' k))) *
    (∏ k, ∏ k' ∈ univ.erase k, resultant (R' k) (R' k')) * (∏ k, (R' k).eval D.tc)
  have hPi0 : Pi0 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => leadingCoeff_ne_zero.mpr (hR'ne k)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => resultant_ne_zero_of_sep (hsepR k)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun k' hk' =>
        hres2 k k' (Ne.symm (Finset.ne_of_mem_erase hk'))
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => hR't k
  obtain ⟨η, hη⟩ := exists_eval_ne_zero_mv Pi0 hPi0
  set e : Rξ m₁ m₂ m₃ →+* ℂ := MvPolynomial.eval η
  simp only [Pi0, map_mul, map_prod, ne_eq, mul_eq_zero, not_or] at hη
  obtain ⟨⟨⟨hηlc, hηres⟩, hηres2⟩, hηt⟩ := hη
  have hlc : ∀ k, e (R' k).leadingCoeff ≠ 0 := fun k => Finset.prod_ne_zero_iff.mp hηlc k (mem_univ k)
  have hsepS : ∀ k, ((R' k).map e).Separable := fun k =>
    separable_spec e (Finset.prod_ne_zero_iff.mp hηres k (mem_univ k)) (hlc k)
  have hcop : ∀ k k', k ≠ k' → IsCoprime ((R' k).map e) ((R' k').map e) := fun k k' hkk =>
    spec_coprime _ _ e (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hηres2 k (mem_univ k)) k'
      (Finset.mem_erase.mpr ⟨Ne.symm hkk, mem_univ k'⟩)) (hlc k) (hlc k')
  have hSt : ∀ k, ((R' k).map e).eval t₀ ≠ 0 := by
    intro k
    have h1 : ((R' k).map e).eval (e D.tc) = e ((R' k).eval D.tc) := by rw [eval_map, eval₂_at_apply]
    rw [show e D.tc = t₀ from MvPolynomial.eval_C _] at h1
    rw [h1]
    exact Finset.prod_ne_zero_iff.mp hηt k (mem_univ k)
  set S : Fin d → ℂ[X] := fun k => (R' k).map e
  have hSne : ∀ k, S k ≠ 0 := fun k h => hSt k (by simp only [S] at h; rw [h, eval_zero])
  have hspec : ∀ k, (P k).map (MvPolynomial.eval (SD.xi0 D η)) =
      (if k = j then (X - C t₀) ^ 2 else 1) * S k := by
    intro k
    rw [SD.map_xi0, hmapP k, Polynomial.map_mul, Polynomial.map_pow]
    have hT : D.Tt.map e = X - C t₀ := by
      simp only [SD.Tt, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, e, MvPolynomial.eval_C]
      rfl
    rw [hT]
    by_cases hkj : k = j <;> simp [ex, hkj, S, e]
  -- leading coefficients at `ξ₀`
  have hlcP : ∀ k, MvPolynomial.eval (SD.xi0 D η) (P k).leadingCoeff ≠ 0 := by
    intro k
    rw [SD.eval_xi0]
    have htop : ((P k).map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).leadingCoeff = D.ψ (P k).leadingCoeff := by
      by_cases hkj : k = j
      · subst hkj
        exact (SD.PW_top hD (hon k) hDQ (hhomk k) (L k) (P k) (hGP k) (hP0 k)).2.1
      · exact (SD.PW_top_g hD (f k) (hon k) hDQ (hhomk k) (L k) (P k) (hGP k) (hP0 k)).2.1
    rw [← htop, hmapP k, leadingCoeff_mul, leadingCoeff_pow, (monic_X_sub_C _).leadingCoeff, one_pow,
      one_mul]
    exact hlc k
  have hlcProd : ∀ s : Finset (Fin d),
      MvPolynomial.eval (SD.xi0 D η) (∏ k ∈ s, P k).leadingCoeff ≠ 0 := by
    intro s
    rw [leadingCoeff_prod, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hlcP k
  have hdegProd : ∀ s : Finset (Fin d), ((∏ k ∈ s, P k).map (MvPolynomial.eval (SD.xi0 D η))).natDegree =
      (∏ k ∈ s, P k).natDegree := fun s => natDegree_map_of_leadingCoeff_ne_zero _ (hlcProd s)
  have hmapProd : ∀ s : Finset (Fin d), (∏ k ∈ s, P k).map (MvPolynomial.eval (SD.xi0 D η)) =
      ∏ k ∈ s, (if k = j then (X - C t₀) ^ 2 else 1) * S k := fun s => by
    rw [Polynomial.map_prod]; exact Finset.prod_congr rfl fun k _ => hspec k
  have hsepSs : ∀ s : Finset (Fin d), (∏ k ∈ s, S k).Separable := fun s =>
    separable_prod' (fun k _ k' _ hkk => hcop k k' hkk) (fun k _ => hsepS k)
  have hSs_t : ∀ s : Finset (Fin d), (∏ k ∈ s, S k).eval t₀ ≠ 0 := fun s => by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun k _ => hSt k
  have hSsne : ∀ s : Finset (Fin d), (∏ k ∈ s, S k) ≠ 0 := fun s h => hSs_t s (by rw [h, eval_zero])
  have hcardS : ∀ s : Finset (Fin d), (∏ k ∈ s, S k).roots.toFinset.card = (∏ k ∈ s, S k).natDegree :=
    fun s => by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsepSs s)), IsAlgClosed.card_roots_eq_natDegree]
  refine ⟨SD.xi0 D η, t₀, D.ia, hlcProd univ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hspec j, if_pos rfl]; simp
  · rw [hspec j, if_pos rfl]; simp [derivative_mul, sq]
  · exact SD.pderiv_P_eval hD (L j) (P j) (hGP j) η
  · rw [hmapProd]
    have : ∏ k ∈ univ.erase j, (if k = j then (X - C t₀) ^ 2 else 1) * S k = ∏ k ∈ univ.erase j, S k :=
      Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk), one_mul]
    rw [this]; exact hSs_t _
  · -- at most one collision
    have hall : ∏ k, (if k = j then (X - C t₀) ^ 2 else 1) * S k = (X - C t₀) ^ 2 * ∏ k, S k := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ j, if_pos (mem_univ j)]
    rw [← hdegProd univ, hmapProd univ, hall]
    set S0 := ∏ k, S k
    have hne : (X - C t₀) ^ 2 * S0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (hSsne univ)
    have hsub : insert t₀ S0.roots.toFinset ⊆ ((X - C t₀) ^ 2 * S0).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_mul]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · rw [Multiset.mem_toFinset, mem_roots (hSsne univ)] at hx
        rw [hx, mul_zero]
    have hnot : t₀ ∉ S0.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (hSsne univ)]; exact hSs_t univ
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hcardS univ] at hcard
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (hSsne univ), natDegree_pow, natDegree_X_sub_C]
    omega
  · -- the other phases have simple roots
    have : ∏ k ∈ univ.erase j, (if k = j then (X - C t₀) ^ 2 else 1) * S k = ∏ k ∈ univ.erase j, S k :=
      Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk), one_mul]
    rw [← hdegProd, hmapProd, this, hcardS]

end Circle.Mono.QGal
