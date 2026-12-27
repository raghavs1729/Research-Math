import P.S3.GraphPtSpec
import P.Linalg.Specialize
import P.S45.OrbTransPhi

/-!
# S45/OrbTransSpec — block (B0), part 1: from `K̄` to points

* `spec_ne_zero`: a polynomial in `(z, x)` and the coefficients `λ_s(e_a)` that is nonzero in `K̄` is nonzero at
  every system of values (`S3.G16.BranchVal`) over the points off a proper closed set.
* `tauP`: the polynomial array `z^N τ_z`, and its images (`tauP_map`).
* `lamP`: the polynomial `λ_t(Y)` of a polynomial vector `Y`, with its two evaluations.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

open S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- the polynomial ring in `(z, x)` and the coefficients of the eigenforms -/
abbrev BigR {T : Trio m₁ m₂ m₃} (ED : EigenData T) :=
  MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ

/-- polynomials in `(z, x)` inside `BigR` -/
def inZ {T : Trio m₁ m₂ m₃} (ED : EigenData T) : Rp →+* BigR ED := (rename Sum.inl).toRingHom

/-- evaluation at the generic point and the eigenforms -/
def evG {T : Trio m₁ m₂ m₃} (ED : EigenData T) : BigR ED →+* Kb := (aeval (eigVals ED)).toRingHom

/-- evaluation at a point and a system of values -/
def evP {T : Trio m₁ m₂ m₃} (ED : EigenData T) (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) :
    BigR ED →+* ℂ := eval (Sum.elim p fun sa => Lam sa.1 sa.2)

theorem evG_inZ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (q : Rp) :
    evG ED (inZ ED q) = algebraMap K Kb (algebraMap Rp K q) := aeval_eigVals_inl ED q

theorem evP_inZ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (q : Rp) : evP ED p Lam (inZ ED q) = eval p q := by
  simp only [evP, inZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename]
  rfl

theorem branchVal_evP {T : Trio m₁ m₂ m₃} {ED : EigenData T} {p : ZX m₁ m₂ m₃ → ℂ}
    {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ} (h : BranchVal ED p Lam) {P : BigR ED} (hP : evG ED P = 0) :
    evP ED p Lam P = 0 := h P hP

/-- **nonvanishing passes to points off a proper closed set** -/
theorem spec_ne_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (P : BigR ED) (hP : evG ED P ≠ 0) :
    ∃ c : Rp, c ≠ 0 ∧ ∀ p Lam, BranchVal ED p Lam → eval p c ≠ 0 → evP ED p Lam P ≠ 0 := by
  set y := evG ED P with hy
  have hint : IsIntegral K y := (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  have h0 : (minpoly K y).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hP
  obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Rp) (minpoly K y)
  set N := IsLocalization.integerNormalization (nonZeroDivisors Rp) (minpoly K y) with hN
  have hbK : algebraMap Rp K b ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hbm ((IsFractionRing.injective Rp K) (by rw [h, map_zero]))
  have hc0 : algebraMap Rp K (N.coeff 0) = algebraMap Rp K b * (minpoly K y).coeff 0 := by
    have := congrArg (fun q : Polynomial K => q.coeff 0) hb
    simpa [Algebra.smul_def] using this
  have hN0 : N.coeff 0 ≠ 0 := fun h => by
    rw [h, map_zero] at hc0
    exact mul_ne_zero hbK h0 hc0.symm
  -- the relation in `BigR`
  have hrel : evG ED ((N.map (inZ ED)).eval P) = 0 := by
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map]
    have e : (evG ED).comp (inZ ED) = (algebraMap K Kb).comp (algebraMap Rp K) :=
      RingHom.ext fun q => evG_inZ ED q
    rw [e, ← Polynomial.map_map, hb, ← hy]
    have hsm : b • minpoly K y = Polynomial.C (algebraMap Rp K b) * minpoly K y := by
      ext n; simp [Algebra.smul_def]
    have : ((b • minpoly K y).map (algebraMap K Kb)).eval y = 0 := by
      have h2 : Polynomial.eval₂ (algebraMap K Kb) y (minpoly K y) = 0 := minpoly.aeval K y
      rw [Polynomial.eval_map, hsm, Polynomial.eval₂_mul, h2, mul_zero]
    exact this
  refine ⟨N.coeff 0, hN0, fun p Lam hLam hc hz => hc ?_⟩
  have h1 := branchVal_evP hLam hrel
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map, hz] at h1
  have e : (evP ED p Lam).comp (inZ ED) = (eval p : Rp →+* ℂ) := RingHom.ext fun q => evP_inZ ED p Lam q
  rw [e, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
  exact h1

/-! ## The polynomial array -/

/-- the polynomial array `z^N τ_z` -/
def tauP (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Rp :=
  altExtendR fun i j k => X none ^ T.expo i j k

/-- the image of `tauP` under a ring hom to a field with `z ↦ ζ ≠ 0` -/
theorem tauP_map (T : Trio m₁ m₂ m₃) {F : Type*} [Field F] (φ : Rp →+* F) (hζ : φ (X none) ≠ 0)
    (u v w : Idx m₁ m₂ m₃) :
    φ (tauP T u v w) = φ (X none) ^ T.Nbig.toNat * T.tauZ (φ (X none)) u v w := by
  have h1 := map_altExtendR (φ : Rp →+ F) (fun i j k => (X none : Rp) ^ T.expo i j k) u v w
  have hpow : ∀ i j k, φ (X none) ^ T.expo i j k =
      φ (X none) ^ T.Nbig.toNat * φ (X none) ^ (-(T.K i j k)) := by
    intro i j k
    rw [← zpow_natCast, T.expo_cast, ← zpow_natCast, Int.toNat_of_nonneg T.Nbig_nonneg, sub_eq_add_neg,
      zpow_add₀ hζ]
  have h2 : (φ : Rp →+ F) (tauP T u v w) = φ (tauP T u v w) := rfl
  rw [← h2, tauP, h1]
  simp only [AddMonoidHom.coe_ofClass, map_pow, hpow, altExtendR_mul, altExtendR_eq, Trio.tauZ]

/-- `Mpoly` is the contraction of `tauP` with the variables -/
theorem Mpoly_eq_ctr (T : Trio m₁ m₂ m₃) : T.Mpoly = ctr (tauP T) fun a => X (some a) := rfl

/-! ## The value of an eigenform on a polynomial vector -/

/-- `λ_t(Y) = Σ_a λ_t(e_a) Y_a` as a polynomial -/
def lamP {T : Trio m₁ m₂ m₃} (ED : EigenData T) (t : Fin ED.n) (Y : Idx m₁ m₂ m₃ → Rp) : BigR ED :=
  ∑ a, X (Sum.inr (t, a)) * inZ ED (Y a)

theorem evG_lamP {T : Trio m₁ m₂ m₃} (ED : EigenData T) (t : Fin ED.n) (Y : Idx m₁ m₂ m₃ → Rp) :
    evG ED (lamP ED t Y) = ED.lam t (toBar fun a => algebraMap Rp K (Y a)) := by
  rw [lam_toBar_eq_sum, lamP, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, evG_inZ]
  congr 1
  simp [evG, eigVals]

theorem evP_lamP {T : Trio m₁ m₂ m₃} (ED : EigenData T) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (t : Fin ED.n) (Y : Idx m₁ m₂ m₃ → Rp) :
    evP ED p Lam (lamP ED t Y) = ∑ a, Lam t a * eval p (Y a) := by
  rw [lamP, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, evP_inZ]
  congr 1
  simp [evP]

end OrbTrans

end S45

end Circle
