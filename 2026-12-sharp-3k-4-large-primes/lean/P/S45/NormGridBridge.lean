import P.S45.NormGridMain
import P.S3.Degree4S

/-!
# S45/NormGridBridge — from the parameter frame of the orbit argument (`K_T`) to `ℂ(T)` at a generic point `p`

* `ρ₀ : ℂ(T)[x] → K_T` (`x_a ↦ varX a`, coefficients by `toKT`) is injective (clearing denominators,
  `optionEquivRight`);
* `Gm` = the grid matrix over `ℂ(T)`, `Hinv = (Gmᵀ)⁻¹`, `toKT` maps them to `Gmat`, `(Gmatᵀ)⁻¹`;
* `ιX : ℂ[p][T^±] → ℂ(T)[x]` (`p ↦ Hinv x`, `T ↦ T`) with `ρ₀ ∘ ιX = IK.phi`, and at `x = G(T)ᵀ p` it is evaluation
  at `p`.
-/

open MvPolynomial Circle S3 S3.O15

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF

/-! ### `ρ₀` and its injectivity -/

/-- `ℂ(T)[x] → K_T` -/
def ρ₀ : RX →+* KTT := eval₂Hom (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom Trio.varX

theorem toKT_X : toKT (RatFunc.X : RF) = (Trio.varT : KTT) := by
  rw [← RatFunc.algebraMap_X, toKT_algebraMap, Polynomial.aeval_X]

theorem toKT_C (z : ℂ) : toKT (RatFunc.C z : RF) = algebraMap ℂ KTT z := by
  rw [← RatFunc.algebraMap_C, toKT_algebraMap, Polynomial.aeval_C]

theorem toKT_injective : Function.Injective (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
  (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom.injective

/-- every `F ∈ ℂ(T)[x]` has a polynomial multiple `d F` with `d ∈ ℂ[T] ∖ 0` -/
theorem exists_clear (F : RX) : ∃ d : Polynomial ℂ, d ≠ 0 ∧ ∃ F' : MvPolynomial (Idx m₁ m₂ m₃) (Polynomial ℂ),
    MvPolynomial.C (algebraMap _ RF d) * F = MvPolynomial.map (algebraMap (Polynomial ℂ) RF) F' := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r.denom, r.denom_ne_zero, MvPolynomial.C r.num, ?_⟩
    rw [map_C, ← map_mul]
    congr 1
    have hd : algebraMap (Polynomial ℂ) RF r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) RF)).2 r.denom_ne_zero
    calc algebraMap (Polynomial ℂ) RF r.denom * r
        = algebraMap (Polynomial ℂ) RF r.denom * (algebraMap _ RF r.num / algebraMap _ RF r.denom) := by
          rw [RatFunc.num_div_denom]
      _ = algebraMap _ RF r.num := by field_simp
  | add F G hF hG =>
    obtain ⟨d₁, h₁, F₁, e₁⟩ := hF
    obtain ⟨d₂, h₂, F₂, e₂⟩ := hG
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, MvPolynomial.C d₂ * F₁ + MvPolynomial.C d₁ * F₂, ?_⟩
    simp only [map_add, map_mul, map_C]
    rw [← e₁, ← e₂]
    ring
  | mul_X F a hF =>
    obtain ⟨d, h, F', e⟩ := hF
    refine ⟨d, h, F' * X a, ?_⟩
    rw [map_mul, map_X, ← e]; ring

theorem optionEquivRight_symm_C (q : Polynomial ℂ) :
    (optionEquivRight ℂ (Idx m₁ m₂ m₃)).symm (MvPolynomial.C q) =
      Polynomial.aeval (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) q := by
  rw [AlgEquiv.symm_apply_eq]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
      optionEquivRight_C, optionEquivRight_X_none]

theorem ρ₀_map (F' : MvPolynomial (Idx m₁ m₂ m₃) (Polynomial ℂ)) :
    ρ₀ (MvPolynomial.map (algebraMap (Polynomial ℂ) RF) F') =
      algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) KTT ((optionEquivRight ℂ (Idx m₁ m₂ m₃)).symm F') := by
  induction F' using MvPolynomial.induction_on with
  | C q =>
    rw [map_C, ρ₀, coe_eval₂Hom, eval₂_C, optionEquivRight_symm_C]
    change toKT (algebraMap _ RF q) = _
    rw [toKT_algebraMap, ← Polynomial.aeval_algebraMap_apply]
    rfl
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]
  | mul_X F a hF =>
    have : (optionEquivRight ℂ (Idx m₁ m₂ m₃)).symm (X a) = X (some a) := by
      rw [AlgEquiv.symm_apply_eq, optionEquivRight_X_some]
    rw [map_mul, map_X, map_mul, hF, map_mul, map_mul, this, ρ₀, coe_eval₂Hom, eval₂_X]
    rfl

theorem ρ₀_injective : Function.Injective (ρ₀ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  obtain ⟨d, hd, F', e⟩ := exists_clear F
  have h1 : ρ₀ (MvPolynomial.map (algebraMap (Polynomial ℂ) RF) F') = 0 := by
    rw [← e, map_mul, hF, mul_zero]
  rw [ρ₀_map] at h1
  have h2 := (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) KTT) (h1.trans (map_zero _).symm)
  have h3 : F' = 0 := (optionEquivRight ℂ (Idx m₁ m₂ m₃)).symm.injective (h2.trans (map_zero _).symm)
  rw [h3, map_zero] at e
  have hd' : (MvPolynomial.C (algebraMap _ RF d) : RX) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) RF)).2 hd
  exact (mul_eq_zero.1 e).resolve_left hd'

/-! ### the grid matrix over `ℂ(T)` -/

section Grid

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- `G(T)` over `ℂ(T)` -/
def Gm : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) RF := fun a' a => Gc T Q cl a' a

theorem toKT_zpow_X (u : ℤ) : toKT ((RatFunc.X : RF) ^ u) = (Trio.varT : KTT) ^ u := by
  rw [map_zpow₀, toKT_X]

theorem Gm_map : (Gm T Q cl).map (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = T.Gmat Q cl := by
  ext a' a
  simp only [Matrix.map_apply, Gm, Gc, Trio.Gmat]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, toKT_C, toKT_zpow_X]
  · exact map_zero _

variable (hne : ∀ a, (T.digitsOfArc Q cl a).Nonempty)

include hne in
theorem Gm_det_ne_zero : (Gm T Q cl).det ≠ 0 := by
  intro h
  have := congrArg (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) h
  rw [map_zero, show toKT (Gm T Q cl).det = ((toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom.mapMatrix
    (Gm T Q cl)).det from RingHom.map_det _ _] at this
  exact IK.Gmat_det_ne_zero T Q cl hne (by rw [← Gm_map T Q cl]; exact this)

/-- `(Gmᵀ)⁻¹` -/
def Hinv : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) RF := (Gm T Q cl).transpose⁻¹

include hne in
theorem Hinv_mul : Hinv T Q cl * (Gm T Q cl).transpose = 1 := by
  refine Matrix.nonsing_inv_mul _ ?_
  rw [Matrix.det_transpose]
  exact (Gm_det_ne_zero T Q cl hne).isUnit

include hne in
theorem Hinv_map : (Hinv T Q cl).map (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = (T.Gmat Q cl).transpose⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv ?_
  have : (Hinv T Q cl * (Gm T Q cl).transpose).map (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 1 := by
    rw [Hinv_mul T Q cl hne, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.map_mul, Matrix.transpose_map, Gm_map] at this
  exact this

end Grid

/-! ### `ιX` and evaluation at `p` -/

section Iota

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- the unit `T` of `ℂ(T)[x]` -/
def unitX : RXˣ :=
  Units.map (MvPolynomial.C : RF →+* RX).toMonoidHom (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- `p ↦ Hinv x` on coefficients -/
def ιc : Rp →+* RX :=
  eval₂Hom ((MvPolynomial.C : RF →+* RX).comp (algebraMap ℂ RF))
    fun a' => ∑ a, MvPolynomial.C (Hinv T Q cl a' a) * X a

/-- `ℂ[p][T^±] → ℂ(T)[x]`, `p ↦ Hinv x`, `T ↦ T` -/
def ιX : LP →+* RX := LaurentPolynomial.eval₂ (ιc T Q cl) unitX

theorem ιX_C (r : Rp) : ιX T Q cl (LaurentPolynomial.C r) = ιc T Q cl r := by
  rw [ιX, LaurentPolynomial.eval₂_C]

theorem ringHom_unitX_zpow {S : Type*} [Field S] (f : RX →+* S) (n : ℤ) :
    f ((unitX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ n).val = f (MvPolynomial.C RatFunc.X) ^ n := by
  rw [show f ((unitX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ n).val =
      ((Units.map f.toMonoidHom (unitX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))) ^ n).val by
    rw [← map_zpow]; rfl, Units.val_zpow_eq_zpow_val]
  rfl

theorem ρ₀_ιX_T (n : ℤ) : ρ₀ (ιX T Q cl (LaurentPolynomial.T n)) = (Trio.varT : KTT) ^ n := by
  rw [ιX, LaurentPolynomial.eval₂_T, ringHom_unitX_zpow, ρ₀, coe_eval₂Hom, eval₂_C]
  change toKT RatFunc.X ^ n = _
  rw [toKT_X]

variable (hne : ∀ a, (T.digitsOfArc Q cl a).Nonempty)

include hne in
theorem ρ₀_ιc (r : Rp) : ρ₀ (ιc T Q cl r) = aeval (T.pOfX Q cl) r := by
  induction r using MvPolynomial.induction_on with
  | C z =>
    rw [ιc, coe_eval₂Hom, eval₂_C, aeval_C, RingHom.comp_apply, ρ₀, coe_eval₂Hom, eval₂_C]
    exact AlgHom.commutes _ z
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f a' hf =>
    have hX : ρ₀ (ιc T Q cl (X a')) = T.pOfX Q cl a' := by
      rw [ιc, coe_eval₂Hom, eval₂_X, map_sum, Trio.pOfX, Matrix.mulVec, dotProduct, ← Hinv_map T Q cl hne]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, ρ₀, coe_eval₂Hom, eval₂_C, eval₂_X, Matrix.map_apply]
      rfl
    rw [map_mul, map_mul, hf, map_mul, aeval_X, hX]

include hne in
theorem ρ₀_ιX (F : LP) : ρ₀ (ιX T Q cl F) = IK.phi T Q cl F := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | C_mul_T n a =>
    rw [map_mul, map_mul, ιX_C, ρ₀_ιc T Q cl hne, ρ₀_ιX_T, map_mul, IK.phi_C, IK.phi_T]

/-- evaluation `x ↦ x(T, p)` -/
def evp (p : Idx m₁ m₂ m₃ → ℂ) : RX →ₐ[RF] RF := aeval (xT T Q cl p)

theorem evp_ιX_T (p : Idx m₁ m₂ m₃ → ℂ) (n : ℤ) :
    evp T Q cl p (ιX T Q cl (LaurentPolynomial.T n)) = (RatFunc.X : RF) ^ n := by
  rw [ιX, LaurentPolynomial.eval₂_T]
  have := ringHom_unitX_zpow (evp T Q cl p).toRingHom n
  exact this.trans (by
    show (evp T Q cl p (MvPolynomial.C RatFunc.X)) ^ n = _
    rw [evp, aeval_C]; rfl)

include hne in
theorem evp_ιc (p : Idx m₁ m₂ m₃ → ℂ) (r : Rp) :
    evp T Q cl p (ιc T Q cl r) = RatFunc.C (MvPolynomial.eval p r) := by
  induction r using MvPolynomial.induction_on with
  | C z =>
    rw [ιc, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, evp, aeval_C, eval_C]
    rfl
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f a' hf =>
    rw [map_mul, map_mul, hf, map_mul, eval_X, map_mul]
    refine congrArg (fun y => RatFunc.C (MvPolynomial.eval p f) * y) ?_
    rw [ιc, coe_eval₂Hom, eval₂_X, map_sum]
    have h1 : ∀ a, evp T Q cl p (MvPolynomial.C (Hinv T Q cl a' a) * X a) =
        ∑ b, Hinv T Q cl a' a * (Gm T Q cl).transpose a b * RatFunc.C (p b) := by
      intro a
      rw [map_mul, evp, aeval_C, aeval_X, xT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.transpose_apply, Gm, mul_assoc]
      rfl
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ b, ∑ a, Hinv T Q cl a' a * (Gm T Q cl).transpose a b * RatFunc.C (p b) =
        (Hinv T Q cl * (Gm T Q cl).transpose) a' b * RatFunc.C (p b) := by
      intro b; rw [Matrix.mul_apply, Finset.sum_mul]
    simp only [h2, Hinv_mul T Q cl hne, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

include hne in
/-- `evp ∘ ιX` as a finite sum -/
theorem evp_ιX (p : Idx m₁ m₂ m₃ → ℂ) (F : LP) (S : Finset ℤ) (hS : ∀ e, F.coeff e ≠ 0 → e ∈ S) :
    evp T Q cl p (ιX T Q cl F) =
      ∑ e ∈ S, RatFunc.C (MvPolynomial.eval p (F.coeff e)) * (RatFunc.X : RF) ^ e := by
  conv_lhs => rw [S3.Orb.eq_sum_coeff F S hS]
  simp only [map_sum, map_mul, ιX_C, evp_ιc T Q cl hne, evp_ιX_T]

end Iota

/-- evaluation at `T = u` of a coefficient Laurent polynomial, then at `p` -/
theorem eval_evalU (p : Idx m₁ m₂ m₃ → ℂ) (u : ℂˣ) (F : LP) (S : Finset ℤ)
    (hS : ∀ e, F.coeff e ≠ 0 → e ∈ S) :
    MvPolynomial.eval p (evalU u F) = ∑ e ∈ S, MvPolynomial.eval p (F.coeff e) * (u : ℂ) ^ e := by
  conv_lhs => rw [S3.Orb.eq_sum_coeff F S hS]
  simp only [map_sum, map_mul, evalU, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [← map_zpow, Units.coe_map]
  simp [Units.val_zpow_eq_zpow_val]

/-! ### finite Laurent sums in `ℂ(T)` -/

/-- `Σ_{e∈S} a_e X^{e−lo}` -/
def lpoly (S : Finset ℤ) (a : ℤ → ℂ) (lo : ℤ) : Polynomial ℂ :=
  ∑ e ∈ S, Polynomial.C (a e) * Polynomial.X ^ (e - lo).toNat

theorem lsum_eq (S : Finset ℤ) (a : ℤ → ℂ) (lo : ℤ) (h : ∀ e ∈ S, lo ≤ e) :
    ∑ e ∈ S, RatFunc.C (a e) * (RatFunc.X : RF) ^ e =
      (RatFunc.X : RF) ^ lo * algebraMap (Polynomial ℂ) RF (lpoly S a lo) := by
  rw [lpoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← zpow_natCast,
    Int.toNat_of_nonneg (by linarith [h e he]), mul_left_comm, ← zpow_add₀ RatFunc.X_ne_zero]
  congr 2; ring

theorem eval_lpoly (S : Finset ℤ) (a : ℤ → ℂ) (lo : ℤ) (h : ∀ e ∈ S, lo ≤ e) {u : ℂ} (hu : u ≠ 0) :
    u ^ lo * (lpoly S a lo).eval u = ∑ e ∈ S, a e * u ^ e := by
  rw [lpoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast,
    Int.toNat_of_nonneg (by linarith [h e he]), mul_left_comm, ← zpow_add₀ hu]
  congr 2; ring

theorem coeff_lpoly (S : Finset ℤ) (a : ℤ → ℂ) (lo : ℤ) (n : ℕ) :
    (lpoly S a lo).coeff n = ∑ e ∈ S, if (e - lo).toNat = n then a e else 0 := by
  rw [lpoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

theorem coeff_lpoly_ne (S : Finset ℤ) (a : ℤ → ℂ) (lo : ℤ) (h : ∀ e ∈ S, lo ≤ e) {n : ℕ}
    (hn : (lpoly S a lo).coeff n ≠ 0) : ∃ e ∈ S, a e ≠ 0 ∧ (n : ℤ) = e - lo := by
  rw [coeff_lpoly] at hn
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  split_ifs at hne with h1
  · refine ⟨e, he, hne, ?_⟩
    have := h e he
    omega
  · exact absurd rfl hne

theorem coeff_lpoly_at (S : Finset ℤ) (a : ℤ → ℂ) (lo : ℤ) (h : ∀ e ∈ S, lo ≤ e) {e₀ : ℤ} (he₀ : e₀ ∈ S) :
    (lpoly S a lo).coeff (e₀ - lo).toNat = a e₀ := by
  rw [coeff_lpoly, Finset.sum_eq_single e₀]
  · rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
  · intro e he hne
    have := h e he; have := h e₀ he₀
    rw [ite_eq_right_iff.2 (fun h' => absurd (by omega) hne)]
  · intro h'; exact absurd he₀ h'

/-- the coefficients of `κ g` -/
theorem κ_coeff (g : LaurentPolynomial ℂ) (e : ℤ) :
    (S3.Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) g).coeff e = MvPolynomial.C (g.coeff e) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_add, Pi.add_apply, hp, hq, map_add]
  | C_mul_T n a =>
    rw [S3.Orb.κ, LaurentPolynomial.eval₂_C_mul_T, S3.Orb.unitT_zpow, S3.Orb.ιL, RingHom.comp_apply,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single n (MvPolynomial.C a) : ℤ →₀ Rp) e = MvPolynomial.C ((Finsupp.single n a : ℤ →₀ ℂ) e)
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-! ### the bridge: an identity in `K_T` gives regularity on the `T`-line at `p` -/

section Bridge

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

/-- the support of a Laurent polynomial -/
abbrev lsupp (F : LP) : Finset ℤ := F.coeff.support

theorem mem_lsupp {F : LP} {e : ℤ} (h : F.coeff e ≠ 0) : e ∈ lsupp F := Finsupp.mem_support_iff.2 h

include hne in
/-- the identity `F · D = N` in `ℂ(T)[x]` from `ρ₀ F · φ D = φ N` -/
theorem eq_of_ρ₀ (F : RX) (D N : LP) (h : ρ₀ F * phiQ T Q D = phiQ T Q N) :
    F * ιX T Q clO D = ιX T Q clO N := by
  apply ρ₀_injective
  rw [map_mul, ρ₀_ιX T Q clO hne, ρ₀_ιX T Q clO hne]
  exact h

include hne in
/-- regularity at `u ≠ 0` at the point `p` -/
theorem regAt_of_eq (F : RX) (D N : LP) (h : ρ₀ F * phiQ T Q D = phiQ T Q N) (p : Idx m₁ m₂ m₃ → ℂ)
    {u : ℂ} (hu : u ≠ 0) (hD : ∑ e ∈ lsupp D, MvPolynomial.eval p (D.coeff e) * u ^ e ≠ 0) :
    RegAt (evp T Q clO p F) u := by
  have h1 := congrArg (evp T Q clO p) (eq_of_ρ₀ T Q hne F D N h)
  set S := lsupp D ∪ lsupp N
  set lo : ℤ := -∑ e ∈ S, |e|
  have hlo : ∀ e ∈ S, lo ≤ e := fun e he => by
    have : |e| ≤ ∑ e ∈ S, |e| := Finset.single_le_sum (f := fun e : ℤ => |e|) (fun _ _ => abs_nonneg _) he
    have := neg_abs_le e
    simp only [lo]; linarith
  have hSD : ∀ e, D.coeff e ≠ 0 → e ∈ S := fun e he => Finset.mem_union_left _ (mem_lsupp he)
  have hSN : ∀ e, N.coeff e ≠ 0 → e ∈ S := fun e he => Finset.mem_union_right _ (mem_lsupp he)
  rw [map_mul, evp_ιX T Q clO hne p D S hSD, evp_ιX T Q clO hne p N S hSN, lsum_eq _ _ _ hlo,
    lsum_eq _ _ _ hlo] at h1
  have hX : (RatFunc.X : RF) ^ lo ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  refine ⟨lpoly S (fun e => MvPolynomial.eval p (N.coeff e)) lo,
    lpoly S (fun e => MvPolynomial.eval p (D.coeff e)) lo, ?_, ?_⟩
  · intro h0
    have := eval_lpoly S (fun e => MvPolynomial.eval p (D.coeff e)) lo hlo hu
    rw [h0, mul_zero] at this
    refine hD ?_
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := lsupp N)) fun e _ he => ?_]
    · exact this.symm
    · rw [Finsupp.notMem_support_iff.1 he, map_zero, zero_mul]
  · apply mul_left_cancel₀ hX
    rw [← h1]; ring

include hne in
/-- `PRegAt` gives regularity at generic `p` -/
theorem regAt_of_pReg (F : RX) {u : ℂˣ} (h : PRegAt T Q u (ρ₀ F)) :
    ∃ hh : Rp, hh ≠ 0 ∧ ∀ p, MvPolynomial.eval p hh ≠ 0 → RegAt (evp T Q clO p F) u := by
  obtain ⟨N, D, hND, hD⟩ := h
  refine ⟨evalU u D, hD, fun p hp => regAt_of_eq T Q hne F D N hND p u.ne_zero ?_⟩
  rwa [← eval_evalU p u D (lsupp D) fun e he => mem_lsupp he]

theorem lsupp_κ (g : LaurentPolynomial ℂ) :
    lsupp (S3.Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) g) = g.coeff.support := by
  ext e
  simp only [Finsupp.mem_support_iff, κ_coeff, ne_eq, MvPolynomial.C_eq_zero]

theorem exists_coeff_ne {g : LaurentPolynomial ℂ} (hg : g ≠ 0) : g.coeff.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
  exact hg (LaurentPolynomial.ext fun e => by rw [h]; rfl)

/-- `g₀ = Σ g_e X^{e − lo}`, `lo` the lowest exponent of `g` -/
theorem lpoly_low_ne (g : LaurentPolynomial ℂ) (hg : g ≠ 0) :
    lpoly g.coeff.support g.coeff (g.coeff.support.min' (exists_coeff_ne hg)) ≠ 0 := by
  intro h0
  have := coeff_lpoly_at g.coeff.support g.coeff (g.coeff.support.min' (exists_coeff_ne hg))
    (fun e he => Finset.min'_le _ e he)
    (Finset.min'_mem _ (exists_coeff_ne hg))
  rw [h0, Polynomial.coeff_zero] at this
  exact Finsupp.mem_support_iff.1 (Finset.min'_mem _ (exists_coeff_ne hg)) this.symm

include hne in
/-- **step 3 on the `T`-line**: away from `0` and finitely many points, regular for every `p` -/
theorem reg_off_finite (F : RX) (g : LaurentPolynomial ℂ) (hg : g ≠ 0) (P : LP)
    (h : ρ₀ F * phiQ T Q (S3.Orb.κ g) = phiQ T Q P) :
    ∃ Z : Finset ℂ, ∀ u : ℂ, u ≠ 0 → u ∉ Z → ∀ p, RegAt (evp T Q clO p F) u := by
  set Sg := g.coeff.support
  set lo := Sg.min' (exists_coeff_ne hg)
  have hlo : ∀ e ∈ Sg, lo ≤ e := fun e he => Finset.min'_le _ e he
  refine ⟨(lpoly Sg g.coeff lo).roots.toFinset, fun u hu hZ p => regAt_of_eq T Q hne F _ P h p hu ?_⟩
  rw [lsupp_κ]
  simp only [κ_coeff, MvPolynomial.eval_C]
  rw [← eval_lpoly Sg g.coeff lo hlo hu]
  refine mul_ne_zero (zpow_ne_zero _ hu) fun h0 => hZ ?_
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (lpoly_low_ne g hg)]
  exact h0

include hne in
/-- **step 5 on the `T`-line**: regular at `0`, and order `≥ jk − C` at `∞` -/
theorem reg0_deg (F : RX) (g : LaurentPolynomial ℂ) (hg : g ≠ 0) (P : LP)
    (h : ρ₀ F * phiQ T Q (S3.Orb.κ g) = phiQ T Q P) (C j k : ℕ)
    (h0 : ∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₁, (S3.Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) g).coeff e₁ ≠ 0 ∧ e₁ ≤ e)
    (hinf : ∀ e : ℤ, P.coeff e ≠ 0 →
      ∃ e₂, (S3.Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) g).coeff e₂ ≠ 0 ∧ e + j * k ≤ e₂ + C)
    (p : Idx m₁ m₂ m₃ → ℂ) :
    RegAt (evp T Q clO p F) 0 ∧
      (evp T Q clO p F ≠ 0 → (evp T Q clO p F).intDegree + (j * k : ℕ) ≤ C) := by
  have hκ : ∀ e, (S3.Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) g).coeff e ≠ 0 ↔ g.coeff e ≠ 0 := fun e => by
    rw [κ_coeff, ne_eq, MvPolynomial.C_eq_zero]
  set Sg := g.coeff.support
  have hSg := exists_coeff_ne hg
  set lo := Sg.min' hSg
  set hi := Sg.max' hSg
  set S := Sg ∪ lsupp P
  have hlo : ∀ e ∈ S, lo ≤ e := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact Finset.min'_le _ e he
    · obtain ⟨e₁, h1, h2⟩ := h0 e (Finsupp.mem_support_iff.1 he)
      exact (Finset.min'_le _ e₁ (Finsupp.mem_support_iff.2 ((hκ e₁).1 h1))).trans h2
  have h1 := congrArg (evp T Q clO p) (eq_of_ρ₀ T Q hne F _ P h)
  have hSD : ∀ e, (S3.Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) g).coeff e ≠ 0 → e ∈ S :=
    fun e he => Finset.mem_union_left _ (Finsupp.mem_support_iff.2 ((hκ e).1 he))
  have hSN : ∀ e, P.coeff e ≠ 0 → e ∈ S := fun e he => Finset.mem_union_right _ (mem_lsupp he)
  rw [map_mul, evp_ιX T Q clO hne p _ S hSD, evp_ιX T Q clO hne p P S hSN, lsum_eq _ _ _ hlo,
    lsum_eq _ _ _ hlo] at h1
  simp only [κ_coeff, MvPolynomial.eval_C] at h1
  set g0 := lpoly S g.coeff lo
  set P0 := lpoly S (fun e => MvPolynomial.eval p (P.coeff e)) lo
  have hX : (RatFunc.X : RF) ^ lo ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have hF : evp T Q clO p F * algebraMap _ RF g0 = algebraMap _ RF P0 := by
    apply mul_left_cancel₀ hX; rw [← h1]; ring
  have hloS : lo ∈ S := Finset.mem_union_left _ (Finset.min'_mem _ hSg)
  have hhiS : hi ∈ S := Finset.mem_union_left _ (Finset.max'_mem _ hSg)
  have hg0 : g0.coeff 0 = g.coeff lo := by
    have := coeff_lpoly_at S g.coeff lo hlo hloS
    rwa [sub_self, Int.toNat_zero] at this
  have hglo : g.coeff lo ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hSg)
  have hghi : g.coeff hi ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ hSg)
  have hg0ne : g0 ≠ 0 := fun h' => hglo (by rw [← hg0, h', Polynomial.coeff_zero])
  refine ⟨⟨P0, g0, ?_, hF⟩, fun hne0 => ?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero, hg0]; exact hglo
  · have hg0a : algebraMap (Polynomial ℂ) RF g0 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) RF)).2 hg0ne
    have hP0 : P0 ≠ 0 := by
      intro h'; rw [h', map_zero] at hF; exact mul_ne_zero hne0 hg0a hF
    have hdeg := congrArg RatFunc.intDegree hF
    rw [RatFunc.intDegree_mul hne0 hg0a, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hdeg
    have hle : ((hi - lo).toNat : ℕ) ≤ g0.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_lpoly_at S g.coeff lo hlo hhiS]; exact hghi
    obtain ⟨e, -, he, hne'⟩ := coeff_lpoly_ne S _ lo hlo (Polynomial.leadingCoeff_ne_zero.2 hP0)
    have hPe : P.coeff e ≠ 0 := fun h' => he (by rw [h', map_zero])
    obtain ⟨e₂, he₂, hle₂⟩ := hinf e hPe
    have he₂hi : e₂ ≤ hi := Finset.le_max' _ e₂ (Finsupp.mem_support_iff.2 ((hκ e₂).1 he₂))
    have hlohi : lo ≤ hi := Finset.min'_le _ hi (Finset.max'_mem _ hSg)
    have : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
    have hne'' : (P0.natDegree : ℤ) = e - lo := hne'
    have hle' : ((hi - lo).toNat : ℤ) ≤ g0.natDegree := by exact_mod_cast hle
    push_cast at hle₂ ⊢
    omega

end Bridge

end NG

end S45

end Circle
