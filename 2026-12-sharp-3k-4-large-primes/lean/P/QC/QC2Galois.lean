import P.QC.OrbitTrace
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# QC/QC2Galois — Galois conjugation preserves the multiplicities of the joint eigenforms

Source: `w2-a6.tex`, proof of `prop:w2-orbit` (l.920–923: "`Gal` permutes them preserving multiplicities"), used at
the quarter in `w3-orbit.tex` l.149–151 ("Every member of `Δ` has `d_λ = 1` (conjugacy)").

`d_eq_of_conj`: if `σ ∈ Gal(K̄/K)` (`K = ℂ(z,x)`) and `λ_s = σ ∘ λ_{i₀}` on `H`, then `d_s = d_{i₀}`.
Proof: in the coordinates `c` of a `K`-basis of `H` the forms become linear polynomials `L_t(c)`, `M_t(c)` (for
`σ ∘ λ_t`), all equal to `1` at the coordinates of `x`, hence prime and pairwise non-associated (by `distinct`);
`EigenData.factor` and `σ`-invariance of the `K`-rational determinants give `∏ M_t^{2d_t} = ∏ L_t^{2d_t}` at all
`K`-points, hence as polynomials; `M_{i₀} = L_s` and unique factorization compare the exponents.
-/

open MvPolynomial

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

/-! ## conjugate forms -/

/-- the conjugate `y ↦ Σ_a y_a σ(φ(e_a))` of a linear form -/
def conjF (σ : 𝕂 ≃ₐ[Kz] 𝕂) (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 where
  toFun y := ∑ a, y a * σ (φ (fun b => if a = b then 1 else 0))
  map_add' y y' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem conjF_toBar (σ : 𝕂 ≃ₐ[Kz] 𝕂) (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) (h : Idx m₁ m₂ m₃ → Kz) :
    conjF σ φ (toBar h) = σ (φ (toBar h)) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ (toBar h), map_sum]
  simp only [conjF, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, toBar, AlgEquiv.commutes]

/-! ## polynomials on `H` -/

section Poly

variable (T : Trio m₁ m₂ m₃)

/-- dimension of `H` -/
abbrev pH : ℕ := Module.finrank Kz (Hgen T)

/-- a basis of `H` -/
def bH : Module.Basis (Fin (pH T)) Kz (Hgen T) := Module.finBasis Kz (Hgen T)

/-- the vector of `H` with coordinates `c` -/
def vecH (c : Fin (pH T) → Kz) : Idx m₁ m₂ m₃ → Kz := ∑ i, c i • ((bH T i : Hgen T) : Idx m₁ m₂ m₃ → Kz)

theorem vecH_mem (c : Fin (pH T) → Kz) : vecH T c ∈ Hgen T :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bH T i).2

theorem exists_vecH {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ Hgen T) : ∃ c, vecH T c = h := by
  refine ⟨(bH T).repr ⟨h, hh⟩, ?_⟩
  have e := (bH T).sum_repr ⟨h, hh⟩
  have := congrArg (fun y : Hgen T => (y : Idx m₁ m₂ m₃ → Kz)) e
  rw [vecH]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using this

/-- a linear form in the coordinates of `H` -/
def linP (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) : MvPolynomial (Fin (pH T)) 𝕂 :=
  ∑ i, X i * C (φ (toBar ((bH T i : Hgen T) : Idx m₁ m₂ m₃ → Kz)))

/-- `K`-points -/
def kpt (c : Fin (pH T) → Kz) : Fin (pH T) → 𝕂 := fun i => algebraMap Kz 𝕂 (c i)

theorem toBar_sum {ι : Type*} (s : Finset ι) (f : ι → Idx m₁ m₂ m₃ → Kz) :
    toBar (∑ i ∈ s, f i) = ∑ i ∈ s, toBar (f i) := by
  funext a; simp [toBar, Finset.sum_apply]

theorem eval_linP (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) (c : Fin (pH T) → Kz) :
    MvPolynomial.eval (kpt T c) (linP T φ) = φ (toBar (vecH T c)) := by
  rw [vecH, toBar_sum, map_sum, linP, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QC.toBar_smul, map_smul, smul_eq_mul]
  simp [kpt]

theorem eval_linP_zero (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) : MvPolynomial.eval 0 (linP T φ) = 0 := by
  simp [linP]

theorem totalDegree_linP_le (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) : (linP T φ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

instance instInfiniteKz : Infinite Kz :=
  Infinite.of_injective (algebraMap ℂ Kz) (algebraMap ℂ Kz).injective

/-- two polynomials agreeing at all `K`-points are equal -/
theorem poly_eq_of_K {P Q : MvPolynomial (Fin (pH T)) 𝕂}
    (h : ∀ c, MvPolynomial.eval (kpt T c) P = MvPolynomial.eval (kpt T c) Q) : P = Q := by
  refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap Kz 𝕂))
    (fun _ => Set.infinite_range_of_injective (algebraMap Kz 𝕂).injective) fun x hx => ?_
  choose c hc using fun i => hx i (Set.mem_univ i)
  have : x = kpt T c := funext fun i => (hc i).symm
  rw [this]; exact h c

end Poly

/-! ## linear polynomials of total degree one -/

section Lin

variable {σ' K : Type*} [Field K]

theorem totalDegree_eq_one_of {P : MvPolynomial σ' K} (hle : P.totalDegree ≤ 1) {c₁ : σ' → K}
    (h1 : MvPolynomial.eval c₁ P = 1) (h0 : MvPolynomial.eval 0 P = 0) : P.totalDegree = 1 := by
  refine le_antisymm hle ?_
  by_contra hlt
  have hd : P.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
  rw [hd, MvPolynomial.eval_C] at h1 h0
  rw [h0] at h1; exact zero_ne_one h1

theorem prime_of_totalDegree_one {P : MvPolynomial σ' K} (hP : P.totalDegree = 1) : Prime P := by
  have hP0 : P ≠ 0 := fun h => by rw [h] at hP; simp at hP
  refine Irreducible.prime (irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩)
  · obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
    rw [MvPolynomial.totalDegree_C] at hP; exact zero_ne_one hP
  · have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hP0 hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hP0 hab
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
    rw [← hab, hP] at hdeg
    have unit_of : ∀ q : MvPolynomial σ' K, q ≠ 0 → q.totalDegree = 0 → IsUnit q := fun q hq hd => by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
      rw [hd] at hq ⊢
      exact (isUnit_iff_ne_zero.2 fun h => hq (by rw [h, map_zero])).map MvPolynomial.C
    rcases Nat.eq_zero_or_pos a.totalDegree with ha | ha
    · exact Or.inl (unit_of a ha0 ha)
    · exact Or.inr (unit_of b hb0 (by omega))

theorem eq_of_dvd_lin {P P' : MvPolynomial σ' K} (hP : P.totalDegree = 1) (hP' : P'.totalDegree ≤ 1)
    (hP'0 : P' ≠ 0) {c₁ : σ' → K} (h1 : MvPolynomial.eval c₁ P = 1) (h1' : MvPolynomial.eval c₁ P' = 1)
    (hd : P ∣ P') : P' = P := by
  obtain ⟨q, hq⟩ := hd
  have hP0 : P ≠ 0 := fun h => by rw [h] at hP; simp at hP
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hP'0 hq
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hP0 hq0
  rw [← hq, hP] at hdeg
  have hqd : q.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hqd
  have e := congrArg (MvPolynomial.eval c₁) hq
  rw [map_mul, h1, h1', hqd, MvPolynomial.eval_C, one_mul] at e
  rw [hq, hqd, ← e, map_one, mul_one]

/-- exponents of a prime factor not dividing the cofactors -/
theorem pow_eq_of_prime {R : Type*} [CommRing R] [IsDomain R] {q A B : R} (hq : Prime q)
    (hA : ¬ q ∣ A) (hB : ¬ q ∣ B) {m n : ℕ} (h : q ^ m * A = q ^ n * B) : m = n := by
  have hq0 : q ≠ 0 := hq.ne_zero
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exfalso; apply hA
    have : q ^ m * A = q ^ m * (q ^ (n - m) * B) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn.le]
    rw [mul_left_cancel₀ (pow_ne_zero _ hq0) this]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  · exact hmn
  · exfalso; apply hB
    have : q ^ n * B = q ^ n * (q ^ (m - n) * A) := by
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn.le]
    rw [mul_left_cancel₀ (pow_ne_zero _ hq0) this]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _

end Lin

/-! ## the multiplicities are Galois invariant -/

theorem det_map_alg {J : Finset (Idx m₁ m₂ m₃)} (M : Matrix J J Kz) :
    (Matrix.of fun a b : J => algebraMap Kz 𝕂 (M a b)).det = algebraMap Kz 𝕂 M.det := by
  rw [RingHom.map_det]; rfl

/-- `σ`-invariance of the factorization: `∏ σ(λ_t(h))^{2d_t} = ∏ λ_t(h)^{2d_t}` on `H` -/
theorem prod_conj {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (σ : 𝕂 ≃ₐ[Kz] 𝕂) {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ Hgen T) :
    ∏ t, σ (ED.lam t (toBar h)) ^ (2 * ED.d t) = ∏ t, ED.lam t (toBar h) ^ (2 * ED.d t) := by
  have hf : algebraMap Kz 𝕂 (Matrix.of fun a b : J =>
        contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1).det =
      algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det *
        ∏ t, ED.lam t (toBar h) ^ (2 * ED.d t) := by
    rw [← det_map_alg, ← det_map_alg]; exact ED.factor J hJ h hh
  have hσ := congrArg σ hf
  rw [AlgEquiv.commutes, map_mul, AlgEquiv.commutes, map_prod] at hσ
  have hB : algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 :=
    (map_ne_zero _).2 hJ0
  have := mul_left_cancel₀ hB (hσ.symm.trans hf)
  simpa only [map_pow] using this

/-- **Galois conjugation preserves `d`** -/
theorem d_eq_of_conj {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (σ : 𝕂 ≃ₐ[Kz] 𝕂) (i₀ s : Fin ED.n)
    (hs : ∀ h ∈ Hgen T, ED.lam s (toBar h) = σ (ED.lam i₀ (toBar h))) : ED.d s = ED.d i₀ := by
  classical
  set L : Fin ED.n → MvPolynomial (Fin (pH T)) 𝕂 := fun t => linP T (ED.lam t) with hL
  set M : Fin ED.n → MvPolynomial (Fin (pH T)) 𝕂 := fun t => linP T (conjF σ (ED.lam t)) with hM
  have evL : ∀ t c, MvPolynomial.eval (kpt T c) (L t) = ED.lam t (toBar (vecH T c)) := fun t c =>
    eval_linP T _ c
  have evM : ∀ t c, MvPolynomial.eval (kpt T c) (M t) = σ (ED.lam t (toBar (vecH T c))) := fun t c => by
    rw [hM, eval_linP, conjF_toBar]
  -- the coordinates of `x`
  obtain ⟨cx, hcx⟩ := exists_vecH T (QC.genX_mem_Hgen T)
  have hx1 : ∀ t, ED.lam t (toBar (vecH T cx)) = 1 := fun t => by rw [hcx]; exact ED.at_x t
  have L1 : ∀ t, MvPolynomial.eval (kpt T cx) (L t) = 1 := fun t => by rw [evL, hx1]
  have M1 : ∀ t, MvPolynomial.eval (kpt T cx) (M t) = 1 := fun t => by rw [evM, hx1, map_one]
  have Ld : ∀ t, (L t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (L1 t) (eval_linP_zero T _)
  have Md : ∀ t, (M t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (M1 t) (eval_linP_zero T _)
  have ne0 : ∀ P : MvPolynomial (Fin (pH T)) 𝕂, P.totalDegree = 1 → P ≠ 0 := fun P hP h => by
    rw [h] at hP; simp at hP
  -- injectivity
  have distinctH : ∀ t t', (∀ h ∈ Hgen T, ED.lam t (toBar h) = ED.lam t' (toBar h)) → t = t' := by
    intro t t' heq
    by_contra hne
    obtain ⟨h, hh, hne'⟩ := ED.distinct t t' hne
    exact hne' (heq h hh)
  have Minj : ∀ t t', M t = M t' → t = t' := by
    intro t t' he
    refine distinctH t t' fun h hh => ?_
    obtain ⟨c, rfl⟩ := exists_vecH T hh
    have := congrArg (MvPolynomial.eval (kpt T c)) he
    rw [evM, evM] at this
    exact σ.injective this
  have Linj : ∀ t t', L t = L t' → t = t' := by
    intro t t' he
    refine distinctH t t' fun h hh => ?_
    obtain ⟨c, rfl⟩ := exists_vecH T hh
    have := congrArg (MvPolynomial.eval (kpt T c)) he
    rwa [evL, evL] at this
  -- the identities
  have hprod : ∏ t, M t ^ (2 * ED.d t) = ∏ t, L t ^ (2 * ED.d t) := by
    refine poly_eq_of_K T fun c => ?_
    simp only [map_prod, map_pow, evM, evL]
    exact prod_conj ED J hJ hJ0 σ (vecH_mem T c)
  have hLM : L s = M i₀ := by
    refine poly_eq_of_K T fun c => ?_
    rw [evL, evM]; exact hs _ (vecH_mem T c)
  -- unique factorization
  have hqp : Prime (L s) := prime_of_totalDegree_one (Ld s)
  have hA : ¬ L s ∣ ∏ t ∈ Finset.univ.erase i₀, M t ^ (2 * ED.d t) := by
    intro hd
    obtain ⟨t, ht, hdt⟩ := (Prime.dvd_finsetProd_iff hqp _).1 hd
    have h1 := hqp.dvd_of_dvd_pow hdt
    have e := eq_of_dvd_lin (Ld s) (Md t).le (ne0 _ (Md t)) (L1 s) (M1 t) h1
    exact (Finset.mem_erase.1 ht).1 (Minj t i₀ (e.trans hLM))
  have hB : ¬ L s ∣ ∏ t ∈ Finset.univ.erase s, L t ^ (2 * ED.d t) := by
    intro hd
    obtain ⟨t, ht, hdt⟩ := (Prime.dvd_finsetProd_iff hqp _).1 hd
    have h1 := hqp.dvd_of_dvd_pow hdt
    have e := eq_of_dvd_lin (Ld s) (Ld t).le (ne0 _ (Ld t)) (L1 s) (L1 t) h1
    exact (Finset.mem_erase.1 ht).1 (Linj t s e)
  have hsplit : L s ^ (2 * ED.d i₀) * ∏ t ∈ Finset.univ.erase i₀, M t ^ (2 * ED.d t) =
      L s ^ (2 * ED.d s) * ∏ t ∈ Finset.univ.erase s, L t ^ (2 * ED.d t) := by
    calc L s ^ (2 * ED.d i₀) * ∏ t ∈ Finset.univ.erase i₀, M t ^ (2 * ED.d t)
        = M i₀ ^ (2 * ED.d i₀) * ∏ t ∈ Finset.univ.erase i₀, M t ^ (2 * ED.d t) := by rw [hLM]
      _ = ∏ t, M t ^ (2 * ED.d t) :=
          Finset.mul_prod_erase _ (fun t => M t ^ (2 * ED.d t)) (Finset.mem_univ i₀)
      _ = ∏ t, L t ^ (2 * ED.d t) := hprod
      _ = L s ^ (2 * ED.d s) * ∏ t ∈ Finset.univ.erase s, L t ^ (2 * ED.d t) :=
          (Finset.mul_prod_erase _ (fun t => L t ^ (2 * ED.d t)) (Finset.mem_univ s)).symm
  have := pow_eq_of_prime hqp hA hB hsplit
  omega

end Circle.QC2
