import P.QC.QIntFrame

/-!
# QC/QIntCases — `lem:w3-integral` off `𝒮`: the places `T = 0`, `T = ∞` and the points with `det G` a unit

The three frames (`QBun.full_frames` at `0`, `∞`; the adjugate of `G` where `det G` is a unit) fed to
`integral_frame`. All eigenforms are integral at these places.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QInt

open QC2 LaurentPolynomial

theorem laurent_sum {K : Type*} [Field K] (f : K[T;T⁻¹]) :
    f = ∑ k ∈ f.coeff.support, (LaurentPolynomial.C (f.coeff k) * LaurentPolynomial.T k : K[T;T⁻¹]) := by
  classical
  ext n
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have h : ∀ i, (LaurentPolynomial.C (f.coeff i) * LaurentPolynomial.T i : K[T;T⁻¹]).coeff n = if i = n then f.coeff i else 0 := by
    intro i
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
  simp only [h]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact Finsupp.notMem_support_iff.1 hn

theorem tF_zpow {m₁ m₂ m₃ : ℕ} (k : ℤ) : (tF 1 : FT m₁ m₂ m₃) ^ k = tF k := by
  have hn : ∀ n : ℕ, (tF 1 : FT m₁ m₂ m₃) ^ n = tF n := by
    intro n; rw [tF, tF, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hn]
  | negSucc n =>
    rw [zpow_negSucc, hn]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [tF_mul, show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by rw [Int.negSucc_eq]; push_cast; ring, tF_zero]

section Val

variable {m₁ m₂ m₃ : ℕ} {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation (FT m₁ m₂ m₃) Γ)

theorem alg_sum (f : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f =
      ∑ k ∈ f.coeff.support, cF (f.coeff k) * tF k := by
  have e := congrArg (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) (laurent_sum f)
  rw [map_sum] at e
  rw [e]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl

theorem val_alg_le (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (f : LaurentPolynomial (Fp m₁ m₂ m₃))
    (h : ∀ k ∈ f.coeff.support, w (tF k) ≤ 1) :
    w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f) ≤ 1 := by
  rw [alg_sum]
  refine Valuation.map_sum_le w fun k hk => ?_
  rw [map_mul]
  exact mul_le_one' (hw _) (h k hk)

theorem val_cF (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) {c : Fp m₁ m₂ m₃} (hc : c ≠ 0) : w (cF c) = 1 := by
  refine le_antisymm (hw c) ?_
  have e : cF c * cF c⁻¹ = (1 : FT m₁ m₂ m₃) := by
    rw [cF, cF, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have e2 := congrArg w e
  rw [map_mul, map_one] at e2
  calc (1 : Γ) = w (cF c) * w (cF c⁻¹) := e2.symm
    _ ≤ w (cF c) * 1 := mul_le_mul' le_rfl (hw _)
    _ = w (cF c) := mul_one _

theorem val_alg_unit (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (f : LaurentPolynomial (Fp m₁ m₂ m₃))
    (h0 : (0 : ℤ) ∈ f.coeff.support) (h : ∀ k ∈ f.coeff.support, k ≠ 0 → w (tF k) < 1) :
    w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f) = 1 := by
  classical
  rw [alg_sum, ← Finset.add_sum_erase _ _ h0, tF_zero, mul_one]
  have h1 : w (cF (f.coeff 0)) = 1 := val_cF w hw (Finsupp.mem_support_iff.1 h0)
  have h2 : w (∑ k ∈ f.coeff.support.erase 0, cF (f.coeff k) * tF k) < 1 := by
    refine Valuation.map_sum_lt w one_ne_zero fun k hk => ?_
    rw [map_mul]
    have hk' := Finset.mem_erase.1 hk
    calc w (cF (f.coeff k)) * w (tF k) ≤ 1 * w (tF k) := mul_le_mul' (hw _) le_rfl
      _ = w (tF k) := one_mul _
      _ < 1 := h k hk'.2 hk'.1
  rw [Valuation.map_add_eq_of_lt_left w (by rw [h1]; exact h2), h1]

end Val

section Zpow

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem zp_le {x : Γ} (hx : x ≤ 1) {k : ℤ} (hk : 0 ≤ k) : x ^ k ≤ 1 := by
  lift k to ℕ using hk
  rw [zpow_natCast]; exact pow_le_one' hx k

theorem zp_lt {x : Γ} (hx : x < 1) {k : ℤ} (hk : 0 < k) : x ^ k < 1 := by
  lift k to ℕ using hk.le
  rw [zpow_natCast]; exact pow_lt_one' hx (by omega)

theorem zp_le' {x : Γ} (hx : 1 ≤ x) {k : ℤ} (hk : k ≤ 0) : x ^ k ≤ 1 := by
  have h0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have : x ^ k = x⁻¹ ^ (-k) := by rw [inv_zpow', neg_neg]
  rw [this]
  exact zp_le ((inv_le_one₀ h0).2 hx) (by omega)

theorem zp_lt' {x : Γ} (hx : 1 < x) {k : ℤ} (hk : k < 0) : x ^ k < 1 := by
  have h0 : 0 < x := lt_trans zero_lt_one hx
  have : x ^ k = x⁻¹ ^ (-k) := by rw [inv_zpow', neg_neg]
  rw [this]
  exact zp_lt ((inv_lt_one₀ h0).2 hx) (by omega)

end Zpow

theorem Bz_le_Ez {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (hG : ∀ l, QC.ListGrid QM Q l) (a : Idx m₁ m₂ m₃) : QBun.Bz QM Q a ≤ QBun.Ez QM Q a := by
  obtain ⟨m, e, B, E, hBE, hord, hwrap, hdig, hU, hj, hR⟩ := hG (listOf a)
  have := hdig ⟨a, rfl⟩
  simp only [Trio.digitsOfArc, if_true] at this
  have h2 := QBun.icc_inj this (hBE _)
  rw [QBun.Bz, QBun.Ez, h2.1, h2.2]; exact hBE _

theorem GF_eq {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    GF QM Q = (QBun.Gm QM Q).map (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) := by
  ext a b; rfl

/-- a Laurent frame identity mapped to `F` -/
theorem frame_map {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (n : Idx m₁ m₂ m₃ → ℤ)
    (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
    (d : LaurentPolynomial (Fp m₁ m₂ m₃))
    (h : QBun.Gm QM Q * (Matrix.of fun a b => LaurentPolynomial.T (-n a) * A a b) =
      d • (1 : Matrix _ _ (LaurentPolynomial (Fp m₁ m₂ m₃)))) :
    GF QM Q * (Matrix.of fun a b => tF (-n a) *
        (A.map (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃))) a b) =
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) d • (1 : Matrix _ _ (FT m₁ m₂ m₃)) := by
  classical
  have e := congrArg (fun M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)) =>
    M.map (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃))) h
  simp only [Matrix.map_mul] at e
  rw [GF_eq]
  have e1 : (Matrix.of fun a b => tF (-n a) *
        (A.map (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃))) a b) =
      (Matrix.of fun a b => LaurentPolynomial.T (-n a) * A a b).map
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) := by
    ext a b
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, map_mul, Matrix.map_apply]; rfl
  have e2 : (d • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))).map
      (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) =
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) d • (1 : Matrix _ _ (FT m₁ m₂ m₃)) := by
    ext a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [e1, e, e2]

/-- **`lem:w3-integral` at the places off `𝒮`** (all eigenforms) -/
theorem integral_offS (hD : PDerExists) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (ψb : Kbar m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃))
    (hψb : ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap _ (Kbar m₁ m₂ m₃) y) =
      algebraMap (FT m₁ m₂ m₃) _ (psiK QM Q hG y))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
    (hv : ∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF c)) ≤ 1)
    (h : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) (hh : h ∈ substSpan (psiK QM Q hG) (Hgen QM.T))
    (hint : ∀ a, v (algebraMap (FT m₁ m₂ m₃) _ (h a)) ≤
      max (v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) ^ QBun.Bz QM Q a)
        (v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) ^ QBun.Ez QM Q a))
    (hcase : v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) ≠ 1 ∨
      v (algebraMap (FT m₁ m₂ m₃) _ (GF QM Q).det) = 1) (s : Fin ED.n) :
    v (lamL ED ψb s (fun a => algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (h a))) ≤ 1 := by
  classical
  set alg := algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) with halgdef
  let w : Valuation (FT m₁ m₂ m₃) Γ := v.comap alg
  have hw : ∀ k, w (cF k) ≤ 1 := hv
  set x : Γ := v (alg (tF 1)) with hx
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (tF_ne_zero 1))
  have hwt : ∀ k : ℤ, w (tF k) = x ^ k := fun k => by
    rw [← tF_zpow, map_zpow₀]; rfl
  have hvt : ∀ k : ℤ, v (alg (tF k)) = x ^ k := hwt
  have hBE := Bz_le_Ez QM Q hG
  -- the generic application of the frame lemma
  have key : ∀ (n : Idx m₁ m₂ m₃ → ℤ)
      (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
      (d : LaurentPolynomial (Fp m₁ m₂ m₃)),
      QBun.Gm QM Q * (Matrix.of fun a b => LaurentPolynomial.T (-n a) * A a b) =
        d • (1 : Matrix _ _ (LaurentPolynomial (Fp m₁ m₂ m₃))) →
      (∀ a b, w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (A a b)) ≤ 1) →
      w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) d) = 1 →
      (∀ a, max (x ^ QBun.Bz QM Q a) (x ^ QBun.Ez QM Q a) ≤ x ^ n a) →
      v (lamL ED ψb s (fun a => alg (h a))) ≤ 1 := by
    intro n A d hGA hA hd1 hn
    refine integral_frame hD QM ED hd Q hG ψb hψb Γ v hv n _ _ (frame_map QM Q n A d hGA)
      (fun a b => hA a b) hd1 h hh (fun a => ?_) s
    rw [map_mul, map_mul, hvt]
    calc x ^ (-n a) * v (alg (h a)) ≤ x ^ (-n a) * x ^ n a :=
          mul_le_mul' le_rfl ((hint a).trans (hn a))
      _ = 1 := by rw [← zpow_add₀ hx0, neg_add_cancel, zpow_zero]
  obtain ⟨A0, Ai, d0, di, h01, h02, h03, h04, hi1, hi2, hi3, hi4⟩ := QBun.full_frames QM Q hG
  rcases lt_trichotomy x 1 with hlt | heq | hgt
  · -- the place `T = 0`
    refine key (QBun.Bz QM Q) A0 d0 h01 (fun a b => val_alg_le w hw _ fun k hk => ?_) ?_ fun a => ?_
    · rw [hwt]; exact zp_le hlt.le (h02 a b k hk)
    · have hs := QC.support_nonempty h03
      have h0 : (0 : ℤ) ∈ d0.coeff.support := by
        have := Finset.min'_mem _ hs
        have e : QC.lo d0 = d0.coeff.support.min' hs := by rw [QC.lo, dif_pos hs]
        rwa [← e, h04] at this
      refine val_alg_unit w hw d0 h0 fun k hk hk0 => ?_
      have := QBun.Lo_of_lo d0 k hk
      rw [h04] at this
      rw [hwt]; exact zp_lt hlt (lt_of_le_of_ne this (Ne.symm hk0))
    · refine max_le le_rfl ?_
      have : x ^ QBun.Ez QM Q a = x ^ QBun.Bz QM Q a * x ^ (QBun.Ez QM Q a - QBun.Bz QM Q a) := by
        rw [← zpow_add₀ hx0]; congr 1; ring
      rw [this]
      calc x ^ QBun.Bz QM Q a * x ^ (QBun.Ez QM Q a - QBun.Bz QM Q a) ≤ x ^ QBun.Bz QM Q a * 1 :=
            mul_le_mul' le_rfl (zp_le hlt.le (by have := hBE a; omega))
        _ = _ := mul_one _
  · -- `v(T) = 1`
    have hdet : v (alg (GF QM Q).det) = 1 := by
      rcases hcase with hc | hc
      · exact absurd heq hc
      · exact hc
    have hall : ∀ f : LaurentPolynomial (Fp m₁ m₂ m₃),
        w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f) ≤ 1 := fun f =>
      val_alg_le w hw f fun k _ => by rw [hwt, heq, one_zpow]
    refine key (fun _ => 0) (QBun.Gm QM Q).adjugate (QBun.Gm QM Q).det ?_ (fun a b => hall _) ?_ fun a => ?_
    · rw [← Matrix.mul_adjugate]
      congr 1
      ext a b
      simp
    · have : (GF QM Q).det = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
          (QBun.Gm QM Q).det := by
        rw [GF_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rw [this] at hdet
      exact hdet
    · rw [heq]; simp
  · -- the place `T = ∞`
    refine key (QBun.Ez QM Q) Ai di hi1 (fun a b => val_alg_le w hw _ fun k hk => ?_) ?_ fun a => ?_
    · rw [hwt]; exact zp_le' hgt.le (hi2 a b k hk)
    · have hs := QC.support_nonempty hi3
      have h0 : (0 : ℤ) ∈ di.coeff.support := by
        have := Finset.max'_mem _ hs
        have e : QC.hi di = di.coeff.support.max' hs := by rw [QC.hi, dif_pos hs]
        rwa [← e, hi4] at this
      refine val_alg_unit w hw di h0 fun k hk hk0 => ?_
      have := QBun.Hi_of_hi di k hk
      rw [hi4] at this
      rw [hwt]; exact zp_lt' hgt (lt_of_le_of_ne this hk0)
    · refine max_le ?_ le_rfl
      have : x ^ QBun.Bz QM Q a = x ^ QBun.Ez QM Q a * x ^ (QBun.Bz QM Q a - QBun.Ez QM Q a) := by
        rw [← zpow_add₀ hx0]; congr 1; ring
      rw [this]
      calc x ^ QBun.Ez QM Q a * x ^ (QBun.Bz QM Q a - QBun.Ez QM Q a) ≤ x ^ QBun.Ez QM Q a * 1 :=
            mul_le_mul' le_rfl (zp_le' hgt.le (by have := hBE a; omega))
        _ = _ := mul_one _

end Circle.QInt

#print axioms Circle.QInt.integral_offS
