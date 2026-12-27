import P.Fuchs.RestrictRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots

/-!
# S3/Graph16Lin — the pencil `μ M − γ J_r` on a principal minor (linear algebra for B3.16)

Over a field `K`, for a square matrix `M` on a finite type `ι` with lists `lst : ι → Fin 3`:
`F3 lst` is the matrix of list indicators (`F3ᵀ x` = list sums, `F3 c` = the form `a ↦ c (lst a)`), and
`Xc r` the cross-product matrix (`J_r = F3 · Xc r · F3ᵀ` is the contraction `ι_ρ J` of a vector `ρ` with
list sums `r`). `pencil_det`: if
* `rank M = |J|` and `det M_J ≠ 0` (a principal minor of maximal size),
* (K) every `ξ` with `M ξ = F3 c` has `c = Xc r (F3ᵀ ξ)`,
* (I) `F3 (Xc r w)` lies in the image of `M` for every `w`,
then `det(μ M_J − γ (J_r)_J) = det M_J · μ^{|J|−2} (μ − γ)²`.
Proof: the matrix determinant lemma reduces to `det(1 − (γ/μ) G Xc r)` with `G = F3_Jᵀ M_J⁻¹ F3_J`, and (K), (I) give
`G Xc r w ≡ w` modulo `r` (`key_mod_r`); a `3 × 3` matrix `P` with `P r = 0` and `w − P w ∈ K r` has
`det(1 − λ P) = (1 − λ)²` (`det_three`).
-/

open Matrix

noncomputable section

namespace S3.G16

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- list indicators -/
def F3 (lst : ι → Fin 3) : Matrix ι (Fin 3) K := fun a i => if lst a = i then 1 else 0

/-- the cross-product matrix -/
def Xc (r : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K := fun i j => ∑ l, r l * Fuchs.lcF l i j

theorem Xc_eq (r : Fin 3 → K) : Xc r = !![0, r 2, -r 1; -r 2, 0, r 0; r 1, -r 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xc, Fuchs.lcF, Fin.sum_univ_three]

theorem Xc_mulVec (r w : Fin 3 → K) :
    Xc r *ᵥ w = ![r 2 * w 1 - r 1 * w 2, r 0 * w 2 - r 2 * w 0, r 1 * w 0 - r 0 * w 1] := by
  rw [Xc_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem Xc_mulVec_self (r : Fin 3 → K) : Xc r *ᵥ r = 0 := by
  rw [Xc_mulVec]; ext i; fin_cases i <;> simp <;> ring

theorem ker_Xc {r z : Fin 3 → K} (hr : r ≠ 0) (hz : Xc r *ᵥ z = 0) : ∃ a : K, z = a • r := by
  rw [Xc_mulVec] at hz
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h; push Not at h; exact hr (funext h)
  refine ⟨z i / r i, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> fin_cases j <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    first
    | ring1
    | linear_combination h0 | linear_combination -h0
    | linear_combination h1 | linear_combination -h1
    | linear_combination h2 | linear_combination -h2

/-- `J_r = F3 · Xc r · F3ᵀ` -/
def Jr (lst : ι → Fin 3) (r : Fin 3 → K) : Matrix ι ι K := F3 lst * Xc r * (F3 lst)ᵀ

/-- extension by zero from `J` -/
def extJ (J : Finset ι) (ζ : J → K) : ι → K := fun a => if h : a ∈ J then ζ ⟨a, h⟩ else 0

theorem sum_extJ (J : Finset ι) (f : ι → K) (ζ : J → K) :
    ∑ b, f b * extJ J ζ b = ∑ b : J, f b * ζ b := by
  rw [← Finset.sum_subset (Finset.subset_univ J) (fun b _ hb => by simp [extJ, hb])]
  rw [← Finset.sum_coe_sort J]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [extJ, b.2]

theorem mulVec_extJ (M : Matrix ι ι K) (J : Finset ι) (ζ : J → K) (a : ι) :
    (M *ᵥ extJ J ζ) a = (M.submatrix (fun x => x) (Subtype.val : J → ι) *ᵥ ζ) a := by
  simp only [mulVec, dotProduct, submatrix_apply]
  exact sum_extJ J (M a) ζ

/-- **rows lemma**: a vector in the image of `M` vanishing on `J` vanishes -/
theorem rows_lemma (M : Matrix ι ι K) (J : Finset ι) (hrank : M.rank = J.card)
    (hdet : (M.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) (θ : ι → K)
    (h : ∀ a : J, (M *ᵥ θ) a = 0) : M *ᵥ θ = 0 := by
  set R := LinearMap.range M.mulVecLin
  let res : (ι → K) →ₗ[K] (J → K) :=
    { toFun := fun y a => y a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : R →ₗ[K] (J → K) := res.comp R.subtype
  have hsurj : Function.Surjective f := by
    intro y
    set M' := M.submatrix (Subtype.val : J → ι) Subtype.val
    set ζ := M'⁻¹ *ᵥ y
    refine ⟨⟨M *ᵥ extJ J ζ, ⟨_, rfl⟩⟩, funext fun a => ?_⟩
    show (M *ᵥ extJ J ζ) a.1 = y a
    rw [mulVec_extJ]
    have : M' *ᵥ ζ = y := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    rw [← this]; rfl
  have hfin : Module.finrank K R = Module.finrank K (J → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← hrank]; exact finrank_range_mulVecLin M
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj
  have h0 : f ⟨M *ᵥ θ, ⟨θ, rfl⟩⟩ = 0 := funext fun a => h a
  have := hinj (h0.trans (map_zero f).symm)
  exact congrArg Subtype.val this

/-- **a `3 × 3` matrix with `P r = 0` and `w − P w ∈ K r`** -/
theorem det_three (P : Matrix (Fin 3) (Fin 3) K) (r : Fin 3 → K) (hr : r ≠ 0) (hPr : P *ᵥ r = 0)
    (h : ∀ w, ∃ a : K, w - P *ᵥ w = a • r) (l : K) : (1 - l • P).det = (1 - l) ^ 2 := by
  choose hh hhh using fun j : Fin 3 => h (Pi.single j 1)
  have hP : ∀ i j, P i j = (if i = j then 1 else 0) - r i * hh j := by
    intro i j
    have := congrFun (hhh j) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    have e2 : (P *ᵥ Pi.single j 1) i = P i j := by simp [mulVec, dotProduct, Pi.single_apply]
    rw [e2] at this
    rw [show r i * hh j = hh j * r i by ring, ← this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdot : ∑ j, r j * hh j = 1 := by
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra hc; push Not at hc; exact hr (funext hc)
    have := congrFun hPr i
    simp only [mulVec, dotProduct, hP, Pi.zero_apply] at this
    have e : ∑ x, ((if i = x then (1 : K) else 0) - r i * hh x) * r x = r i * (1 - ∑ j, r j * hh j) := by
      rw [Finset.sum_congr rfl fun x _ => sub_mul _ _ _, Finset.sum_sub_distrib]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_sub, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e] at this
    have := (mul_eq_zero.1 this).resolve_left hi
    exact (sub_eq_zero.1 this).symm
  rw [Fin.sum_univ_three] at hdot
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hP]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  linear_combination (l * (1 - l) ^ 2) * hdot

/-- the list sums of a vector extended by zero -/
theorem F3T_extJ (lst : ι → Fin 3) (J : Finset ι) (ζ : J → K) :
    (F3 lst)ᵀ *ᵥ extJ J ζ = ((F3 lst).submatrix (Subtype.val : J → ι) id)ᵀ *ᵥ ζ := by
  funext i
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id]
  exact sum_extJ J (fun b => F3 lst b i) ζ

/-- **`G Xc r w ≡ w` modulo `r`** -/
theorem key_mod_r (lst : ι → Fin 3) (M : Matrix ι ι K) (J : Finset ι) (hrank : M.rank = J.card)
    (hdet : (M.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) (r : Fin 3 → K) (hr : r ≠ 0)
    (hK : ∀ ξ c, M *ᵥ ξ = F3 lst *ᵥ c → c = Xc r *ᵥ ((F3 lst)ᵀ *ᵥ ξ))
    (hI : ∀ w, ∃ θ, M *ᵥ θ = F3 lst *ᵥ (Xc r *ᵥ w)) (w : Fin 3 → K) :
    ∃ a : K, w - (((F3 lst).submatrix (Subtype.val : J → ι) id)ᵀ *
      (M.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ * (F3 lst).submatrix (Subtype.val : J → ι) id *
        Xc r) *ᵥ w = a • r := by
  set M' := M.submatrix (Subtype.val : J → ι) Subtype.val
  set F' := (F3 lst : Matrix ι (Fin 3) K).submatrix (Subtype.val : J → ι) id
  set c := Xc r *ᵥ w
  obtain ⟨θ, hθ⟩ := hI w
  set ζ := M'⁻¹ *ᵥ (F' *ᵥ c)
  set ξ := extJ J ζ
  have hM'ζ : M' *ᵥ ζ = F' *ᵥ c := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  have hξ : M *ᵥ ξ = F3 lst *ᵥ c := by
    have h0 := rows_lemma M J hrank hdet (ξ - θ) (fun a => by
      rw [mulVec_sub, Pi.sub_apply, mulVec_extJ, hθ]
      have : (M.submatrix (fun x => x) (Subtype.val : J → ι) *ᵥ ζ) a = (M' *ᵥ ζ) a := rfl
      rw [this, hM'ζ, sub_eq_zero]; rfl)
    rw [mulVec_sub, sub_eq_zero] at h0
    rw [h0, hθ]
  have hc := hK ξ c hξ
  rw [F3T_extJ] at hc
  have hz : Xc r *ᵥ (w - (F'ᵀ * M'⁻¹ * F' * Xc r) *ᵥ w) = 0 := by
    rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    change c - Xc r *ᵥ (F'ᵀ *ᵥ ζ) = 0
    rw [← hc, sub_self]
  exact ker_Xc hr hz

/-- **the pencil on a maximal principal minor** -/
theorem pencil_det [Infinite K] (lst : ι → Fin 3) (M : Matrix ι ι K) (J : Finset ι)
    (hrank : M.rank = J.card) (hJ2 : 2 ≤ J.card)
    (hdet : (M.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) (r : Fin 3 → K) (hr : r ≠ 0)
    (hK : ∀ ξ c, M *ᵥ ξ = F3 lst *ᵥ c → c = Xc r *ᵥ ((F3 lst)ᵀ *ᵥ ξ))
    (hI : ∀ w, ∃ θ, M *ᵥ θ = F3 lst *ᵥ (Xc r *ᵥ w)) (γ μ : K) :
    (μ • M.submatrix (Subtype.val : J → ι) Subtype.val -
      γ • (Jr lst r).submatrix (Subtype.val : J → ι) Subtype.val).det =
    (M.submatrix (Subtype.val : J → ι) Subtype.val).det * μ ^ (J.card - 2) * (μ - γ) ^ 2 := by
  set M' := M.submatrix (Subtype.val : J → ι) Subtype.val
  set F' := (F3 lst : Matrix ι (Fin 3) K).submatrix (Subtype.val : J → ι) id
  set B := (Jr lst r).submatrix (Subtype.val : J → ι) Subtype.val
  have hB : B = F' * Xc r * F'ᵀ := by
    simp only [B, F', Jr]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  set P := F'ᵀ * M'⁻¹ * F' * Xc r
  have hPr : P *ᵥ r = 0 := by
    simp only [P]; rw [← mulVec_mulVec, Xc_mulVec_self, mulVec_zero]
  have hP := key_mod_r lst M J hrank hdet r hr hK hI
  -- nonzero `μ`
  have hmain : ∀ μ : K, μ ≠ 0 → (μ • M' - γ • B).det = M'.det * μ ^ (J.card - 2) * (μ - γ) ^ 2 := by
    intro μ hμ
    have hA : IsUnit (μ • M').det := by
      rw [det_smul]; exact (isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hμ) hdet))
    have e1 : μ • M' - γ • B = μ • M' + (-γ • (F' * Xc r)) * F'ᵀ := by
      rw [hB, Matrix.smul_mul, Matrix.mul_assoc, sub_eq_add_neg, neg_smul, ← Matrix.mul_assoc]
    rw [e1, det_add_mul _ _ hA]
    have e2 : (1 + F'ᵀ * (μ • M')⁻¹ * (-γ • (F' * Xc r))) = 1 - (γ / μ) • P := by
      have hinv : (μ • M')⁻¹ = μ⁻¹ • M'⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
          nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
      rw [hinv]
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2; field_simp
    rw [e2, det_three P r hr hPr hP, det_smul, Fintype.card_coe]
    obtain ⟨n, hn⟩ : ∃ n, J.card = n + 2 := ⟨J.card - 2, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    field_simp
    ring
  -- all `μ`: polynomial identity
  open Polynomial in
  have hpoly : ((Polynomial.X : K[X]) • M'.map Polynomial.C - Polynomial.C γ • B.map Polynomial.C).det =
      Polynomial.C M'.det * Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C γ) ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (fun x (hx : x ∈ ({0}ᶜ : Set K)) => ?_) (Set.finite_singleton (0 : K)).infinite_compl
    simp only [Set.mem_ofPred_eq]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    have : (RingHom.mapMatrix (Polynomial.evalRingHom x))
        ((Polynomial.X : K[X]) • M'.map Polynomial.C - Polynomial.C γ • B.map Polynomial.C) = x • M' - γ • B := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      try ring1
    rw [this, hmain x hx]; simp
  have := congrArg (Polynomial.eval μ) hpoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det] at this
  have e3 : (RingHom.mapMatrix (Polynomial.evalRingHom μ))
      ((Polynomial.X : Polynomial K) • M'.map Polynomial.C - Polynomial.C γ • B.map Polynomial.C) = μ • M' - γ • B := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    try ring1
  rw [e3] at this
  rw [this]; simp

end S3.G16
