import P.S45.AlgBranchDeg2b
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# S45/AlgBranchDeg3 — step 3 of the degree argument: `S3.O15.Step3`

Source: w2-a6.tex l.946–948 ("a monic divisor of a monic polynomial over an integrally closed ring has coefficients
in that ring"). For a section `sec` and an orbit coefficient `c` (`CoeffPoly`), `f = fSec c sec` satisfies
`f · (det G)^E ∈ φ(ℂ[p][T^±])`.

Proof. `R₀ = ℂ[T, x]`, integrally closed with fraction field `K_T`. With `d = det Gᵀ` and `w = T^M d^N`, `w · JacX` has
entries in `R₀` (`JacX = φ(∂Y/∂p) (Gᵀ)⁻¹`, `φ(p) = (Gᵀ)⁻¹ x`). The roots `λ_t(Y)`, `t ∈ Λ`, of the orbit polynomial are
roots of `χ(JacX)` (step 2), so `w λ_t(Y)` is integral over `R₀`, hence so is `w^j f = e_j(w λ_t(Y))`, and `w^j f ∈ R₀`.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "R0" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-! ## an extension of `ψ_Q` to the algebraic closures -/

/-- the target with the `K`-algebra structure through `ψ_Q` -/
def Tgt (m₁ m₂ m₃ Q : ℕ) := AlgebraicClosure (KT m₁ m₂ m₃)

instance (Q : ℕ) : Field (Tgt m₁ m₂ m₃ Q) := inferInstanceAs (Field (AlgebraicClosure (KT m₁ m₂ m₃)))
instance (Q : ℕ) : IsAlgClosed (Tgt m₁ m₂ m₃ Q) := inferInstanceAs (IsAlgClosed (AlgebraicClosure (KT m₁ m₂ m₃)))
instance (Q : ℕ) [NeZero Q] : Algebra K (Tgt m₁ m₂ m₃ Q) :=
  ((algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))).comp (IK.psiQ Q)).toAlgebra

theorem exists_psib (Q : ℕ) [NeZero Q] : ∃ ψb : Kb →+* AlgebraicClosure (KT m₁ m₂ m₃),
    ∀ y : K, ψb (algebraMap K Kb y) = algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (IK.psiQ Q y) := by
  let f : Kb →ₐ[K] Tgt m₁ m₂ m₃ Q := IsAlgClosed.lift
  exact ⟨(f : Kb →+* Tgt m₁ m₂ m₃ Q), fun y => f.commutes y⟩

/-! ## Laurent polynomials in `T` with polynomial coefficients in `x` -/

/-- `y ∈ ℂ[T^±, x]` -/
def Lt (y : KT m₁ m₂ m₃) : Prop := ∃ (m : ℕ) (r : R0), (varT : KT m₁ m₂ m₃) ^ m * y = algebraMap R0 (KT m₁ m₂ m₃) r

theorem algebraMap_X_none : algebraMap R0 (KT m₁ m₂ m₃) (X none) = varT := rfl

theorem Lt_alg (r : R0) : Lt (algebraMap R0 (KT m₁ m₂ m₃) r) := ⟨0, r, by rw [pow_zero, one_mul]⟩

theorem Lt_mono {y : KT m₁ m₂ m₃} {m : ℕ} {r : R0} (h : (varT : KT m₁ m₂ m₃) ^ m * y = algebraMap R0 _ r) (k : ℕ) :
    ∃ r' : R0, (varT : KT m₁ m₂ m₃) ^ (m + k) * y = algebraMap R0 _ r' :=
  ⟨X none ^ k * r, by rw [map_mul, map_pow, algebraMap_X_none, ← h, pow_add]; ring⟩

theorem Lt_add {y z : KT m₁ m₂ m₃} (hy : Lt y) (hz : Lt z) : Lt (y + z) := by
  obtain ⟨m, r, hr⟩ := hy
  obtain ⟨m', r', hr'⟩ := hz
  obtain ⟨s, hs⟩ := Lt_mono hr m'
  obtain ⟨s', hs'⟩ := Lt_mono hr' m
  exact ⟨m + m', s + s', by rw [map_add, ← hs, ← hs', add_comm m' m]; ring⟩

theorem Lt_mul {y z : KT m₁ m₂ m₃} (hy : Lt y) (hz : Lt z) : Lt (y * z) := by
  obtain ⟨m, r, hr⟩ := hy
  obtain ⟨m', r', hr'⟩ := hz
  exact ⟨m + m', r * r', by rw [map_mul, ← hr, ← hr', pow_add]; ring⟩

theorem Lt_zpow (n : ℤ) : Lt ((varT : KT m₁ m₂ m₃) ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact ⟨0, X none ^ k, by rw [pow_zero, one_mul, map_pow, algebraMap_X_none, zpow_natCast]⟩
  · refine ⟨k, 1, ?_⟩
    rw [map_one, _root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ IK.varT_ne_zero)]

theorem Lt_sum {ι : Type*} (s : Finset ι) (f : ι → KT m₁ m₂ m₃) (h : ∀ i ∈ s, Lt (f i)) : Lt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lt_alg (0 : R0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Lt_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Lt_evT (F : LaurentPolynomial ℂ) : Lt (Orb.evT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) F) := by
  induction F using LaurentPolynomial.induction_on' with
  | add F G hF hG => rw [map_add]; exact Lt_add hF hG
  | C_mul_T n a =>
    rw [map_mul, Orb.evT, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
    refine Lt_mul ⟨0, C a, ?_⟩ (Lt_zpow n)
    rw [pow_zero, one_mul, IsScalarTower.algebraMap_apply ℂ R0 (KT m₁ m₂ m₃), algebraMap_eq]

/-- `y · d^n ∈ ℂ[T^±, x]` for some `n` -/
def Sd (d y : KT m₁ m₂ m₃) : Prop := ∃ n : ℕ, Lt (y * d ^ n)

variable {d : KT m₁ m₂ m₃}

theorem Sd_mono (hd : Lt d) {y : KT m₁ m₂ m₃} {n : ℕ} (h : Lt (y * d ^ n)) (k : ℕ) : Lt (y * d ^ (n + k)) := by
  have hk : Lt (d ^ k) := by
    induction k with
    | zero => simpa using Lt_alg (1 : R0)
    | succ k ih => rw [pow_succ]; exact Lt_mul ih hd
  have : y * d ^ (n + k) = y * d ^ n * d ^ k := by rw [pow_add, mul_assoc]
  rw [this]
  exact Lt_mul h hk

theorem Sd_of_Lt {y : KT m₁ m₂ m₃} (h : Lt y) : Sd d y := ⟨0, by rwa [pow_zero, mul_one]⟩

theorem Sd_add (hd : Lt d) {y z : KT m₁ m₂ m₃} (hy : Sd d y) (hz : Sd d z) : Sd d (y + z) := by
  obtain ⟨n, hn⟩ := hy
  obtain ⟨n', hn'⟩ := hz
  refine ⟨n + n', ?_⟩
  rw [add_mul]
  exact Lt_add (Sd_mono hd hn n') (by rw [add_comm]; exact Sd_mono hd hn' n)

theorem Sd_mul (hd : Lt d) {y z : KT m₁ m₂ m₃} (hy : Sd d y) (hz : Sd d z) : Sd d (y * z) := by
  obtain ⟨n, hn⟩ := hy
  obtain ⟨n', hn'⟩ := hz
  exact ⟨n + n', by rw [pow_add, show y * z * (d ^ n * d ^ n') = y * d ^ n * (z * d ^ n') by ring]; exact Lt_mul hn hn'⟩

theorem Sd_sum (hd : Lt d) {ι : Type*} (s : Finset ι) (f : ι → KT m₁ m₂ m₃) (h : ∀ i ∈ s, Sd d (f i)) :
    Sd d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Sd_of_Lt (by simpa using Lt_alg (0 : R0))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Sd_add hd (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## the parameter frame -/

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

theorem phiQ_Dg : phiQ T Q (Dg T Q) = (T.Gmat Q clO).transpose.det := by
  rw [Dg, ← RingHom.comp_apply, Orb.phi_κ]
  exact Orb.evT_det0 T Q clO

theorem Lt_det : Lt ((T.Gmat Q clO).transpose.det) := by rw [← Orb.evT_det0 T Q clO]; exact Lt_evT _

theorem Lt_adj (i j : D) : Lt ((T.Gmat Q clO).transpose.adjugate i j) := by
  rw [← Orb.evT_adj0, Matrix.map_apply]; exact Lt_evT _

include hne

theorem det_ne : (T.Gmat Q clO).transpose.det ≠ 0 := by
  rw [det_transpose]; exact IK.Gmat_det_ne_zero T Q clO hne

theorem inv_eq : ((T.Gmat Q clO).transpose)⁻¹ = ((T.Gmat Q clO).transpose.det)⁻¹ • (T.Gmat Q clO).transpose.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv']

theorem Sd_pOfX (b : D) : Sd ((T.Gmat Q clO).transpose.det) (T.pOfX Q clO b) := by
  refine ⟨1, ?_⟩
  have h : T.pOfX Q clO b * (T.Gmat Q clO).transpose.det ^ 1 =
      ∑ c, (T.Gmat Q clO).transpose.adjugate b c * varX c := by
    rw [pow_one, Trio.pOfX, inv_eq T Q hne, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      mul_comm, ← mul_assoc, mul_inv_cancel₀ (det_ne T Q hne), one_mul]
  rw [h]
  exact Lt_sum _ _ fun c _ => Lt_mul (Lt_adj T Q b c) (Lt_alg (X (some c)))

theorem Sd_aeval (r : Rp) : Sd ((T.Gmat Q clO).transpose.det) (aeval (T.pOfX Q clO) r) := by
  have hd := Lt_det T Q
  induction r using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C]
    refine Sd_of_Lt ⟨0, C z, ?_⟩
    rw [pow_zero, one_mul, IsScalarTower.algebraMap_apply ℂ R0 (KT m₁ m₂ m₃), algebraMap_eq]
  | add p q hp hq => rw [map_add]; exact Sd_add hd hp hq
  | mul_X p b hp => rw [map_mul, aeval_X]; exact Sd_mul hd hp (Sd_pOfX T Q hne b)

theorem Sd_phi (F : LP) : Sd ((T.Gmat Q clO).transpose.det) (phiQ T Q F) := by
  have hd := Lt_det T Q
  induction F using LaurentPolynomial.induction_on' with
  | add F G hF hG => rw [map_add]; exact Sd_add hd hF hG
  | C_mul_T n a =>
    rw [map_mul, IK.phi_C, IK.phi_T]
    exact Sd_mul hd (Sd_aeval T Q hne a) (Sd_of_Lt (Lt_zpow n))

theorem Sd_jacX (sec : D → ℤ → Rp) (i j : D) : Sd ((T.Gmat Q clO).transpose.det) (JacX T Q sec i j) := by
  have hd := Lt_det T Q
  obtain ⟨n, hn⟩ := Sd_sum hd Finset.univ (fun e => phiQ T Q (JacP sec T Q i e) * (T.Gmat Q clO).transpose.adjugate e j)
    (fun e _ => Sd_mul hd (Sd_phi T Q hne _) (Sd_of_Lt (Lt_adj T Q e j)))
  refine ⟨n + 1, ?_⟩
  have h : JacX T Q sec i j * (T.Gmat Q clO).transpose.det ^ (n + 1) =
      (∑ e, phiQ T Q (JacP sec T Q i e) * (T.Gmat Q clO).transpose.adjugate e j) *
        (T.Gmat Q clO).transpose.det ^ n := by
    rw [JacX, Matrix.mul_apply, inv_eq T Q hne, pow_succ]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : (T.Gmat Q clO).transpose.det * ((T.Gmat Q clO).transpose.det)⁻¹ = 1 := mul_inv_cancel₀ (det_ne T Q hne)
    linear_combination (phiQ T Q (JacP sec T Q i e) * (T.Gmat Q clO).transpose.det ^ n *
      (T.Gmat Q clO).transpose.adjugate e j) * h1
  rw [h]; exact hn

/-- a common multiplier for the entries of `JacX` -/
theorem exists_mult (sec : D → ℤ → Rp) : ∃ (N M : ℕ) (A : Matrix D D R0),
    ((varT : KT m₁ m₂ m₃) ^ M * (T.Gmat Q clO).transpose.det ^ N) • JacX T Q sec = A.map (algebraMap R0 _) := by
  classical
  have hd := Lt_det T Q
  choose n hn using fun p : D × D => Sd_jacX T Q hne sec p.1 p.2
  set N := Finset.univ.sup n
  have h1 : ∀ p : D × D, Lt (JacX T Q sec p.1 p.2 * (T.Gmat Q clO).transpose.det ^ N) := fun p => by
    have := Sd_mono hd (hn p) (N - n p)
    rwa [Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ p))] at this
  choose m r hr using h1
  set M := Finset.univ.sup m
  have h2 : ∀ p : D × D, ∃ r' : R0, (varT : KT m₁ m₂ m₃) ^ M * (JacX T Q sec p.1 p.2 *
      (T.Gmat Q clO).transpose.det ^ N) = algebraMap R0 _ r' := fun p => by
    obtain ⟨r', h⟩ := Lt_mono (hr p) (M - m p)
    rw [Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ p))] at h
    exact ⟨r', h⟩
  choose A hA using h2
  refine ⟨N, M, Matrix.of fun i j => A (i, j), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, ← hA (i, j)]
  ring

/-- the image of `ℂ[T, x]` lies in the image of `φ` -/
theorem alg_mem_phi (r : R0) : ∃ P : LP, phiQ T Q P = algebraMap R0 (KT m₁ m₂ m₃) r := by
  have hG : IsUnit (T.Gmat Q clO).transpose.det := isUnit_iff_ne_zero.2 (det_ne T Q hne)
  induction r using MvPolynomial.induction_on with
  | C z => exact ⟨𝐂 (C z), by rw [IK.phi_C, aeval_C, IsScalarTower.algebraMap_apply ℂ R0 (KT m₁ m₂ m₃), algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp; obtain ⟨P', hP'⟩ := hq
    exact ⟨P + P', by rw [map_add, map_add, hP, hP']⟩
  | mul_X p o hp =>
    obtain ⟨P, hP⟩ := hp
    rcases o with _ | a
    · exact ⟨P * 𝐓 1, by rw [map_mul, map_mul, hP, IK.phi_T, zpow_one, algebraMap_X_none]⟩
    · refine ⟨P * IK.xL T Q clO a, ?_⟩
      rw [map_mul, map_mul, hP, IK.phi_xL, Trio.pOfX, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
      rfl

end T

theorem esymm_mul {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι) (f : ι → F) (a : F) (j : ℕ) :
    (s.val.map fun t => a * f t).esymm j = a ^ j * (s.val.map f).esymm j := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hA).2]

/-- **step 3 at one frame** (for `ED` with all `d ≥ 1`) -/
theorem step3_core (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ)
    (hQ : IK.QInt T Q) (hbal : T.Balanced) (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (s : Fin ED.n) (j : ℕ)
    {c : MvPolynomial D K} (hc : CoeffPoly ED s j c) {sec : D → ℤ → Rp} (hsec : sec ∈ T.GammaSet Rsp Q clO L dF k) :
    ∃ (E : ℕ) (P : LP), fSec T Q c sec * phiQ T Q (Dg T Q ^ E) = phiQ T Q P := by
  classical
  obtain ⟨ψb, hψ⟩ := exists_psib (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q
  have hdvd := jac_core T Q Rsp L dF k hQ hbal hav hL hk hne ED hd ψb hψ s hsec
  set ι := algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))
  set Y := T.fieldX Q clO sec
  set YF : D → AlgebraicClosure (KT m₁ m₂ m₃) := fun a => ι (Y a)
  set μ : Fin ED.n → AlgebraicClosure (KT m₁ m₂ m₃) := fun t => mu ψb ED t YF
  set dd := (T.Gmat Q clO).transpose.det
  obtain ⟨N, M, A, hA⟩ := exists_mult T Q hne sec
  set w := (varT : KT m₁ m₂ m₃) ^ M * dd ^ N
  -- the roots
  have hroot : ∀ t ∈ orbitFinset ED s, ((JacX T Q sec).charpoly.map ι).eval (μ t) = 0 := fun t ht => by
    obtain ⟨g, hg⟩ := dvd_trans (Finset.dvd_prod_of_mem _ ht) hdvd
    rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp [μ, mu, YF, ι]
  have hint : ∀ t ∈ orbitFinset ED s, IsIntegral R0 (ι w * μ t) := fun t ht => by
    refine ⟨A.charpoly, charpoly_monic A, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, ← charpoly_map, IsScalarTower.algebraMap_eq R0 (KT m₁ m₂ m₃)
      (AlgebraicClosure (KT m₁ m₂ m₃)), RingHom.coe_comp, ← Matrix.map_map, ← hA, eval_charpoly]
    have h1 : (w • JacX T Q sec).map ι = ι w • (JacX T Q sec).map ι := by
      ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
    rw [h1, show scalar D (ι w * μ t) - ι w • (JacX T Q sec).map ι =
      ι w • (scalar D (μ t) - (JacX T Q sec).map ι) by
        rw [smul_sub, scalar_apply, scalar_apply, ← smul_one_eq_diagonal, ← smul_one_eq_diagonal, smul_smul],
      det_smul, ← eval_charpoly, charpoly_map, hroot t ht, mul_zero]
  -- the coefficient
  have hf : ι (fSec T Q c sec) = ((orbitFinset ED s).val.map μ).esymm j := by
    rw [← coeff_transfer ψb ED (Y := YF) ?_ hc]
    · rw [fSec, eval_map, hom_eval₂]
      congr 1
      exact RingHom.ext fun y => (hψ y).symm
    · have h0 := IK.fieldX_mem_ker T Q Rsp L dF k hQ hbal hav hL hk hsec
      have hom : ((omegaGen T).map fun y => ψb (algebraMap K Kb y)) = (contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX).map ι := by
        ext v w'; rw [Matrix.map_apply, Matrix.map_apply, ← psiQ_omega T Q, Matrix.map_apply]; exact hψ _
      rw [hom]
      funext v
      have := congrArg ι (congrFun h0 v)
      simpa [mulVec, dotProduct, map_sum, map_mul, YF, Y] using this
  have hwf : IsIntegral R0 (w ^ j * fSec T Q c sec) := by
    rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure (KT m₁ m₂ m₃)), map_mul, map_pow]
    change IsIntegral R0 (ι w ^ j * ι (fSec T Q c sec))
    rw [hf, ← esymm_mul, Finset.esymm_map_val]
    exact IsIntegral.sum _ fun B hB => IsIntegral.prod _ fun t ht => hint t ((Finset.mem_powersetCard.1 hB).1 ht)
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R0)).1 hwf
  obtain ⟨P₀, hP₀⟩ := alg_mem_phi T Q hne r
  refine ⟨N * j, 𝐓 (-((M * j : ℕ) : ℤ)) * P₀, ?_⟩
  rw [map_pow, phiQ_Dg, map_mul, hP₀, IK.phi_T, hr]
  simp only [w]
  rw [mul_pow, ← pow_mul, ← pow_mul, _root_.zpow_neg, zpow_natCast]
  field_simp [IK.varT_ne_zero]
  ring

/-- **step 3**: `Step3` for every `ED` with all `d ≥ 1` -/
theorem step3_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : Step3 MM S3 ED := by
  intro dF L q₀ _ hL η hη
  obtain ⟨Q₁, hQ₁⟩ := frame_aux MM.T L hη
  exact ⟨Q₁, fun Q _ hQ _ hI k hk _ _ s j _ _ c hc sec hsec =>
    let ⟨hLk, hne⟩ := hQ₁ Q hQ hI k hk
    step3_core MM.T Q S3.Rsp L dF k hI MM.balanced MM.liftAvoid hL hLk hne ED hd s j hc hsec⟩

end S3.O15.AlgB
