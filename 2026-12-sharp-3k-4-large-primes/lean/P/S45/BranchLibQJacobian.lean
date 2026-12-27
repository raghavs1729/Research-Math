import P.S45.BranchLibQBase
import P.Circle.S3Statements
import P.Fuchs.Specialize

/-!
# B3.13 (second half): the Jacobian of a polynomial kernel field preserves `H`

positiveorbit.md l.78–83: differentiate `ω(x) Y(x) = 0`. With `P = z^D ω` (a polynomial matrix,
`omegaP`, linear in `x` with coefficient tensor `tauP`):

* `tauP_kernel`: for polynomial vectors `a, b` with `P a = P b = 0`, `τ(e_d, a, b) = 0` for every `d`
  (differentiate `P b = 0` in `x_d` and pair with `a`; `P` is alternating);
* `jacobian_preserves_H`: the original statement, by differentiating `P Y = 0` and clearing the
  denominators of `h ∈ H`.
-/

open Matrix MvPolynomial Circle Fuchs

noncomputable section

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-- the exponent clearing the negative powers of `z` -/
def Dexp (T : Trio m₁ m₂ m₃) : ℤ := ∑ i, ∑ j, ∑ k, |T.K i j k|

theorem K_le_Dexp (T : Trio m₁ m₂ m₃) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : T.K i j k ≤ Dexp T :=
  (le_abs_self _).trans (le_sum3_int (f := fun i j k => |T.K i j k|) (fun _ _ _ => abs_nonneg _) i j k)

/-- coefficient tensor of `z^D ω`, a polynomial in `z` -/
def tauP (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ →
    MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  altExtend' fun i j k => X none ^ (Dexp T - T.K i j k).toNat

/-- `z^D ω(z, x)` as a polynomial matrix -/
def omegaP (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃) ℂ) :=
  fun v w => ∑ u, X (some u) * tauP T u v w

theorem altExtend'_swap23 {R : Type*} [CommRing R] (g : Fin m₁ → Fin m₂ → Fin m₃ → R)
    (u v w : Idx m₁ m₂ m₃) : altExtend' g u w v = -altExtend' g u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend']

theorem altExtend'_swap12 {R : Type*} [CommRing R] (g : Fin m₁ → Fin m₂ → Fin m₃ → R)
    (u v w : Idx m₁ m₂ m₃) : altExtend' g v u w = -altExtend' g u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend']

theorem omegaP_antisymm (T : Trio m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃) :
    omegaP T w v = -omegaP T v w := by
  simp only [omegaP, tauP, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [altExtend'_swap23, mul_neg]

theorem pderiv_tauP (T : Trio m₁ m₂ m₃) (d : Idx m₁ m₂ m₃) (u v w : Idx m₁ m₂ m₃) :
    pderiv (some d) (tauP T u v w) = 0 := by
  have hz : ∀ n : ℕ, pderiv (some d) (X none ^ n : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 := fun n => by
    rw [pderiv_pow, pderiv_X_of_ne (by simp)]; simp
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [tauP, altExtend', hz]

theorem pderiv_omegaP (T : Trio m₁ m₂ m₃) (d v w : Idx m₁ m₂ m₃) :
    pderiv (some d) (omegaP T v w) = tauP T d v w := by
  classical
  simp only [omegaP, map_sum, pderiv_mul, pderiv_tauP, mul_zero, add_zero]
  rw [Finset.sum_eq_single d (fun u _ hu => by
      rw [pderiv_X_of_ne (by simpa using hu), zero_mul]) (by simp), pderiv_X_self, one_mul]

theorem genPt_none_ne_zero : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ≠ 0 := by
  intro h0
  have : (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
    IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (by rw [map_zero]; exact h0)
  exact X_ne_zero _ this

theorem map_omegaP (T : Trio m₁ m₂ m₃) :
    (omegaP T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) =
      (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T • omegaGen T := by
  ext v w
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaP, omegaGen, map_sum, contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, tauP, map_altExtend', Trio.tauZ, mul_left_comm,
    mul_altExtend ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T)]
  congr 1
  congr 1
  funext i j k
  rw [map_pow, zpow_mul_zpow_toNat genPt_none_ne_zero (K_le_Dexp T i j k)]
  rfl

/-- kernel vectors of `P` are paired to zero by every `τ(e_d, ·, ·)` -/
theorem tauP_kernel (T : Trio m₁ m₂ m₃) {a b : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (ha : omegaP T *ᵥ a = 0) (hb : omegaP T *ᵥ b = 0) (d : Idx m₁ m₂ m₃) :
    ∑ v, ∑ w, a v * tauP T d v w * b w = 0 := by
  have hv : ∀ v, ∑ w, (tauP T d v w * b w + omegaP T v w * pderiv (some d) (b w)) = 0 := by
    intro v
    have := congrArg (pderiv (some d)) (congrFun hb v)
    simp only [mulVec, dotProduct, Pi.zero_apply, map_zero, map_sum, pderiv_mul,
      pderiv_omegaP] at this
    exact this
  have ha' : ∀ w, ∑ v, a v * omegaP T v w = 0 := by
    intro w
    have := congrFun ha w
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    calc ∑ v, a v * omegaP T v w = -∑ v, omegaP T w v * a v := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun v _ => by rw [omegaP_antisymm]; ring
      _ = 0 := by rw [this, neg_zero]
  have h2 : ∑ v, ∑ w, a v * omegaP T v w * pderiv (some d) (b w) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun w _ => by rw [← Finset.sum_mul, ha' w, zero_mul]
  have h3 : ∑ v, a v * ∑ w, (tauP T d v w * b w + omegaP T v w * pderiv (some d) (b w)) = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [hv v, mul_zero]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at h3
  have h2' : ∑ v, ∑ w, a v * (omegaP T v w * pderiv (some d) (b w)) = 0 := by
    rw [← h2]; simp only [mul_assoc]
  rw [h2', add_zero] at h3
  rw [← h3]; simp only [mul_assoc]

/-- clearing denominators -/
theorem exists_clear (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    ∃ (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (g : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ), q ≠ 0 ∧
      ∀ a, algebraMap _ (Kzx m₁ m₂ m₃) (g a) = algebraMap _ (Kzx m₁ m₂ m₃) q * h a := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) h
  choose g hg using hb
  exact ⟨b, g, nonZeroDivisors.ne_zero b.2, fun a => by rw [hg a, Algebra.smul_def]⟩

theorem map_mulVec_omegaP (T : Trio m₁ m₂ m₃) {g : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {c : Kzx m₁ m₂ m₃} {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃}
    (hg : ∀ a, algebraMap _ (Kzx m₁ m₂ m₃) (g a) = c * h a) (v : Idx m₁ m₂ m₃) :
    algebraMap _ (Kzx m₁ m₂ m₃) ((omegaP T *ᵥ g) v) =
      (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T * c * (omegaGen T *ᵥ h) v := by
  rw [RingHom.map_mulVec, map_omegaP, smul_mulVec]
  have : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (g a)) = c • h := funext fun a => hg a
  rw [show ((algebraMap _ (Kzx m₁ m₂ m₃)) ∘ g) = c • h from this, mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem omegaP_mulVec_eq_zero (T : Trio m₁ m₂ m₃) {g : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {c : Kzx m₁ m₂ m₃} {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hh : h ∈ Hgen T)
    (hg : ∀ a, algebraMap _ (Kzx m₁ m₂ m₃) (g a) = c * h a) : omegaP T *ᵥ g = 0 := by
  have hk : omegaGen T *ᵥ h = 0 := hh
  funext v
  apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
  rw [map_mulVec_omegaP T hg, hk, Pi.zero_apply, mul_zero, Pi.zero_apply, map_zero]

theorem mem_Hgen_of_omegaP (T : Trio m₁ m₂ m₃) {g : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {c : Kzx m₁ m₂ m₃} (hc : c ≠ 0) {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃}
    (hg : ∀ a, algebraMap _ (Kzx m₁ m₂ m₃) (g a) = c * h a) (h0 : omegaP T *ᵥ g = 0) :
    h ∈ Hgen T := by
  show omegaGen T *ᵥ h = 0
  funext v
  have := map_mulVec_omegaP T hg v
  rw [h0, Pi.zero_apply, map_zero] at this
  have hz : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T * c ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ genPt_none_ne_zero) hc
  exact (mul_eq_zero.mp this.symm).resolve_left hz

/-- **B3.13** (the original statement): the Jacobian of a polynomial kernel field preserves `H`. -/
theorem jacobian_preserves_H (MM : TrioN m₁ m₂ m₃)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField MM.T Y)
    (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (hh : h ∈ Hgen MM.T) :
    (fun a => ∑ b, algebraMap _ (Kzx m₁ m₂ m₃) (MvPolynomial.pderiv (some b) (Y a)) * h b) ∈
      Hgen MM.T := by
  set T := MM.T
  obtain ⟨q, g, hq, hg⟩ := exists_clear h
  have hYP : omegaP T *ᵥ Y = 0 := omegaP_mulVec_eq_zero T hY (c := 1) fun a => by rw [one_mul]
  have hgP : omegaP T *ᵥ g = 0 := omegaP_mulVec_eq_zero T hh hg
  set J : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun a => ∑ b, pderiv (some b) (Y a) * g b
  have hqK : algebraMap _ (Kzx m₁ m₂ m₃) q ≠ 0 := fun h0 =>
    hq (IsFractionRing.injective _ (Kzx m₁ m₂ m₃) (by rw [h0, map_zero]))
  refine mem_Hgen_of_omegaP T hqK (g := J) (fun a => ?_) ?_
  · simp only [J, map_sum, map_mul, hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · funext v
    -- differentiate `(P Y)_v = 0` in `x_b`
    have hd : ∀ b, ∑ w, (tauP T b v w * Y w + omegaP T v w * pderiv (some b) (Y w)) = 0 := by
      intro b
      have := congrArg (pderiv (some b)) (congrFun hYP v)
      simp only [mulVec, dotProduct, Pi.zero_apply, map_zero, map_sum, pderiv_mul,
        pderiv_omegaP] at this
      exact this
    have hsum : ∑ b, g b * ∑ w, (tauP T b v w * Y w + omegaP T v w * pderiv (some b) (Y w)) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hd b, mul_zero]
    have hk := tauP_kernel T hgP hYP v
    have h1 : ∑ b, ∑ w, g b * (tauP T b v w * Y w) = 0 := by
      rw [← neg_eq_zero, ← hk, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [tauP, altExtend'_swap12, ← tauP]; ring
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, h1, zero_add] at hsum
    show ∑ w, omegaP T v w * ∑ b, pderiv (some b) (Y w) * g b = 0
    rw [← hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- the original statement holds -/
theorem jacobian_preserves_H_statement :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : TrioN m₁ m₂ m₃)
      (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ), PolyKernelField MM.T Y →
      ∀ h ∈ Hgen MM.T,
        (fun a => ∑ b, algebraMap _ (Kzx m₁ m₂ m₃) (MvPolynomial.pderiv (some b) (Y a)) * h b) ∈
          Hgen MM.T :=
  fun MM Y hY h hh => jacobian_preserves_H MM Y hY h hh

end S3Q
