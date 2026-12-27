import P.S45.BranchLibQBase
import P.S45.BranchLibQTangencyField
import P.S3.VanishFin

/-!
# B3.9(b) `tangency`: the algebraic half

* `cramerVec`: Cramer kernel vectors of a matrix of rank `≤ k` from a nonsingular `k × k` minor
  (`cramer_rows`, `cramer_ker`, `cramer_span`);
* `dvd_of_family`: if a holomorphic family `φ : U → ℂ^{ZX}` has injective derivative at a point, `dim U + 1 = |ZX|`,
  and the irreducible `f` vanishes on `φ(U)`, then every polynomial vanishing on `φ(U)` is a multiple of `f`
  (L2, L3 and M9 through `exists_irreducible_vanishingIdeal'`);
* `tangencyAt_of_dense`: tangency at the maximal-rank points of such a family gives tangency at
  every maximal-rank point of `f = 0` (w2-a6.tex Lemma `w2-tangency`(a), last paragraph: regular functions
  vanishing on a nonempty open subset of the irreducible cylinder vanish on it).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

section Cramer

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Cramer kernel vector of column `b` for the minor `(r, c)` -/
def cramerVec (A : Matrix n n R) {k : ℕ} (r c : Fin k → n) (b : n) : n → R :=
  (A.submatrix r c).det • Pi.single b 1 -
    ∑ a : Fin k, ((A.submatrix r c).adjugate *ᵥ (fun i => A (r i) b)) a • Pi.single (c a) 1

theorem mulVec_single_sum (A : Matrix n n R) {k : ℕ} (c : Fin k → n) (x : Fin k → R) (ρ : n) :
    (A *ᵥ ∑ a : Fin k, x a • Pi.single (c a) 1) ρ = ∑ a, A ρ (c a) * x a := by
  rw [mulVec_sum]
  simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_single_one]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]; rfl

theorem cramer_rows (A : Matrix n n R) {k : ℕ} (r c : Fin k → n) (b : n) (i : Fin k) :
    (A *ᵥ cramerVec A r c b) (r i) = 0 := by
  rw [cramerVec, mulVec_sub, Pi.sub_apply, mulVec_smul, Pi.smul_apply, mulVec_single_one, mulVec_single_sum]
  have h := congrFun (congrArg (fun M => M *ᵥ (fun i => A (r i) b)) (mul_adjugate (A.submatrix r c))) i
  simp only [← mulVec_mulVec, smul_mulVec, one_mulVec] at h
  rw [show ∑ a, A (r i) (c a) * ((A.submatrix r c).adjugate *ᵥ fun i => A (r i) b) a =
    ((A.submatrix r c) *ᵥ ((A.submatrix r c).adjugate *ᵥ fun i => A (r i) b)) i by
      simp [mulVec, dotProduct], h]
  simp [smul_eq_mul]

theorem cramer_span (A : Matrix n n R) {k : ℕ} (r c : Fin k → n) {h : n → R} (hh : A *ᵥ h = 0) :
    ∑ b, h b • cramerVec A r c b = (A.submatrix r c).det • h := by
  have e2 : ∑ b, h b • ∑ a : Fin k, ((A.submatrix r c).adjugate *ᵥ (fun i => A (r i) b)) a •
      (Pi.single (c a) 1 : n → R) = 0 := by
    have : ∀ a : Fin k, ∑ b, h b * ((A.submatrix r c).adjugate *ᵥ (fun i => A (r i) b)) a = 0 := by
      intro a
      have hr : (fun i => ∑ b, A (r i) b * h b) = 0 := funext fun i => by
        have := congrFun hh (r i); simpa [mulVec, dotProduct] using this
      calc ∑ b, h b * ((A.submatrix r c).adjugate *ᵥ (fun i => A (r i) b)) a
          = ((A.submatrix r c).adjugate *ᵥ (fun i => ∑ b, A (r i) b * h b)) a := by
            simp only [mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [hr, mulVec_zero]; rfl
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_smul, this a, zero_smul]
  simp only [cramerVec, smul_sub, Finset.sum_sub_distrib, e2, sub_zero, smul_smul]
  funext ρ
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- over a field: a minor of size `≥ rank` gives kernel vectors -/
theorem cramer_ker {A : Matrix n n ℂ} {k : ℕ} (r c : Fin k → n) (hΔ : (A.submatrix r c).det ≠ 0)
    (hrk : A.rank ≤ k) (b : n) : A *ᵥ cramerVec A r c b = 0 := by
  set L := A.mulVecLin
  set P : (n → ℂ) →ₗ[ℂ] (Fin k → ℂ) := (LinearMap.pi fun i => LinearMap.proj (r i)).comp L
  have hsurj : Function.Surjective P := by
    intro s
    have hu : IsUnit (A.submatrix r c) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hΔ)
    refine ⟨∑ a : Fin k, (((A.submatrix r c)⁻¹ *ᵥ s) a) • Pi.single (c a) 1, funext fun i => ?_⟩
    show (A *ᵥ _) (r i) = s i
    rw [mulVec_single_sum]
    have := congrFun (congrArg (fun M => M *ᵥ s) (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))) i
    simp only [← mulVec_mulVec, one_mulVec] at this
    rw [← this]; simp [mulVec, dotProduct]
  have hK2 : finrank ℂ (LinearMap.ker P) = Fintype.card n - k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker P
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hle : LinearMap.ker L ≤ LinearMap.ker P := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢; rw [LinearMap.comp_apply, hv, map_zero]
  have hK1 : Fintype.card n - k ≤ finrank ℂ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have : finrank ℂ (LinearMap.range L) = A.rank := Matrix.finrank_range_mulVecLin A
    rw [Module.finrank_fintype_fun_eq_card] at h1
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hK2]; exact hK1)
  have hmem : cramerVec A r c b ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker]; funext i; exact cramer_rows A r c b i
  rw [← heq, LinearMap.mem_ker] at hmem
  exact hmem

theorem map_cramerVec {S : Type*} [CommRing S] (φ : R →+* S) (A : Matrix n n R) {k : ℕ} (r c : Fin k → n) (b : n) :
    (fun a => φ (cramerVec A r c b a)) = cramerVec (A.map φ) r c b := by
  funext a
  simp only [cramerVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sub, map_mul,
    map_sum, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  · simp only [Pi.single_apply, apply_ite φ, map_one, map_zero]; rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · rw [RingHom.map_mulVec, show (A.map φ).submatrix r c = (A.submatrix r c).map φ from rfl,
        ← RingHom.mapMatrix_apply φ (A.submatrix r c).adjugate, RingHom.map_adjugate]
      rfl
    · simp only [Pi.single_apply, apply_ite φ, map_one, map_zero]

end Cramer

/-- **density of a holomorphic family in `f = 0`** -/
theorem dvd_of_family {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    {σ : Type} [Fintype σ] {φ : E' → σ → ℂ} {U : Set E'} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : DifferentiableOn ℂ φ U) {u₀ : E'} (hu₀ : u₀ ∈ U) (hinj : Function.Injective (fderiv ℂ φ u₀))
    (hdim : finrank ℂ E' + 1 = Fintype.card σ) {f : MvPolynomial σ ℂ} (hf : Irreducible f)
    (hvan : ∀ u ∈ U, eval (φ u) f = 0) (g : MvPolynomial σ ℂ) (hg : ∀ u ∈ U, eval (φ u) g = 0) : f ∣ g := by
  have hr : finrank ℂ (LinearMap.range (fderiv ℂ φ u₀ : E' →ₗ[ℂ] σ → ℂ)) + 1 = Fintype.card σ := by
    rw [LinearMap.finrank_range_of_inj (by exact hinj), hdim]
  obtain ⟨f', hf', hI⟩ := exists_irreducible_vanishingIdeal' hU hUc hφ hu₀ hr hf.ne_zero hvan
  have mem : ∀ q : MvPolynomial σ ℂ, (∀ u ∈ U, eval (φ u) q = 0) → q ∈ Ideal.span {f'} := fun q hq => by
    rw [← hI, mem_vanishingIdeal_iff]
    rintro _ ⟨u, hu, rfl⟩; exact hq u hu
  have h1 := Ideal.mem_span_singleton.1 (mem f hvan)
  have h2 := Ideal.mem_span_singleton.1 (mem g hg)
  obtain ⟨u, hu⟩ := h1
  have hunit : IsUnit u := (hf.isUnit_or_isUnit hu).resolve_left hf'.not_isUnit
  exact (Associated.dvd_iff_dvd_left ⟨hunit.unit, hu.symm⟩).1 h2

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

theorem eval_pt (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    eval (fun o => Option.elim o z x) g = evalZX (z, x) g := rfl

/-- the tangency function -/
def tanSum (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (h : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), evalZX pt (pderiv (some a) f) * h a

theorem tanSum_smul (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (c : ℂ)
    (h : Idx m₁ m₂ m₃ → ℂ) : tanSum f l pt (c • h) = c * tanSum f l pt h := by
  simp only [tanSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem tanSum_sum (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ))
    (h : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) : tanSum f l pt (∑ b, h b) = ∑ b, tanSum f l pt (h b) := by
  simp only [tanSum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
/-- **tangency everywhere from tangency on a dense family** -/
theorem tangencyAt_of_dense {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (l : Fin 3) (S : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (hS : ∀ g : MvPolynomial (ZX m₁ m₂ m₃) ℂ, (∀ pt ∈ S, evalZX pt g = 0) → f ∣ g)
    (hz : ∀ pt ∈ S, pt.1 ≠ 0)
    (htan : ∀ pt ∈ S, (contract (T.tauZ pt.1) pt.2).rank = twoR T →
      ∀ h, contract (T.tauZ pt.1) pt.2 *ᵥ h = 0 → tanSum f l pt h = 0) :
    TangencyAt T f l := by
  classical
  intro z hz0 x hf0 hrk h hh
  obtain ⟨r, c, hrc⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (contract (T.tauZ z) x)
  revert r c hrc
  rw [hrk]
  intro r c hrc
  set M := omegaP T
  have hev : ∀ (z' : ℂ) (x' : Idx m₁ m₂ m₃ → ℂ), z' ≠ 0 →
      M.map (eval (fun o => Option.elim o z' x')) = z' ^ Dexp T • contract (T.tauZ z') x' :=
    fun z' x' hz' => map_eval_omegaP T hz' x'
  have hdet : ∀ (z' : ℂ) (x' : Idx m₁ m₂ m₃ → ℂ), z' ≠ 0 →
      eval (fun o => Option.elim o z' x') (M.submatrix r c).det =
        (z' ^ Dexp T) ^ twoR T * ((contract (T.tauZ z') x').submatrix r c).det := by
    intro z' x' hz'
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show (M.submatrix r c).map (eval (fun o => Option.elim o z' x')) =
        (M.map (eval (fun o => Option.elim o z' x'))).submatrix r c from rfl, hev z' x' hz',
      show (z' ^ Dexp T • contract (T.tauZ z') x').submatrix r c =
        z' ^ Dexp T • (contract (T.tauZ z') x').submatrix r c from rfl, det_smul, Fintype.card_fin]
  have hY : ∀ (z' : ℂ) (x' : Idx m₁ m₂ m₃ → ℂ) (b : Idx m₁ m₂ m₃),
      (fun a => eval (fun o => Option.elim o z' x') (cramerVec M r c b a)) =
        cramerVec (M.map (eval (fun o => Option.elim o z' x'))) r c b :=
    fun z' x' b => map_cramerVec _ M r c b
  -- the polynomials `z Δ dF(Y_b)` vanish on `S`
  have hΦ : ∀ b, f ∣ X none * (M.submatrix r c).det *
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pderiv (some a) f * cramerVec M r c b a := by
    intro b
    refine hS _ fun pt hpt => ?_
    obtain ⟨z', x'⟩ := pt
    have hz' : z' ≠ 0 := hz _ hpt
    show eval (fun o => Option.elim o z' x') _ = 0
    rw [map_mul, map_mul, eval_X]
    by_cases hd : eval (fun o => Option.elim o z' x') (M.submatrix r c).det = 0
    · rw [hd, mul_zero, zero_mul]
    have hd' := hd
    rw [hdet z' x' hz'] at hd'
    have hminor := right_ne_zero_of_mul hd'
    have hrk' : (contract (T.tauZ z') x').rank = twoR T :=
      le_antisymm (rank_contract_tauZ_le_twoR T hz' x')
        (Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c hminor)
    have hker : contract (T.tauZ z') x' *ᵥ
        (fun a => eval (fun o => Option.elim o z' x') (cramerVec M r c b a)) = 0 := by
      rw [hY, hev z' x' hz']
      have hk := cramer_ker (A := z' ^ Dexp T • contract (T.tauZ z') x') r c (by
          rw [show (z' ^ Dexp T • contract (T.tauZ z') x').submatrix r c =
            z' ^ Dexp T • (contract (T.tauZ z') x').submatrix r c from rfl, det_smul]
          exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ hz')) hminor)
        (by rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (zpow_ne_zero _ hz')), hrk']) b
      rw [smul_mulVec] at hk
      exact (smul_eq_zero.1 hk).resolve_left (zpow_ne_zero _ hz')
    have := htan (z', x') hpt hrk' _ hker
    rw [show eval (fun o => Option.elim o z' x') (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
        pderiv (some a) f * cramerVec M r c b a) = tanSum f l (z', x')
          (fun a => eval (fun o => Option.elim o z' x') (cramerVec M r c b a)) by
        simp only [tanSum, map_sum, map_mul]; rfl, this, mul_zero]
  -- evaluate at the target point
  have hΔ : eval (fun o => Option.elim o z x) (M.submatrix r c).det ≠ 0 := by
    rw [hdet z x hz0]; exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ hz0)) hrc
  have hb : ∀ b, tanSum f l (z, x) (fun a => eval (fun o => Option.elim o z x) (cramerVec M r c b a)) = 0 := by
    intro b
    obtain ⟨u, hu⟩ := hΦ b
    have h3 := congrArg (eval (fun o => Option.elim o z x)) hu
    rw [map_mul, map_mul, map_mul, eval_X, show eval (fun o => Option.elim o z x) f = evalZX (z, x) f from rfl,
      hf0, zero_mul] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hz0 hΔ)
    rw [← h4]; simp only [tanSum, map_sum, map_mul]; rfl
  -- `Δ h = Σ_b h_b Y_b`
  have hh' : M.map (eval (fun o => Option.elim o z x)) *ᵥ h = 0 := by
    rw [hev z x hz0, smul_mulVec, hh, smul_zero]
  have hspan := cramer_span (M.map (eval (fun o => Option.elim o z x))) r c hh'
  have key : (M.map (eval (fun o => Option.elim o z x))).submatrix r c = (M.submatrix r c).map
      (eval (fun o => Option.elim o z x)) := rfl
  have hdet' : ((M.map (eval (fun o => Option.elim o z x))).submatrix r c).det =
      eval (fun o => Option.elim o z x) (M.submatrix r c).det := by
    rw [key, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have := congrArg (tanSum f l (z, x)) hspan
  rw [tanSum_sum, tanSum_smul] at this
  simp only [tanSum_smul] at this
  rw [Finset.sum_eq_zero fun b _ => by rw [← hY, hb b, mul_zero], hdet'] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hΔ

end S3Q
