import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.GroupTheory.Perm.Sign

/-!
# QC/Compound — Plücker coordinates and compound matrices indexed by functions

For `X : κ × Fin n` and `f : Fin n → κ`, `pl X f = det X_{f,·}`; for `A : κ × κ`, `cmp A f g = det A_{f,g}`.
Function-indexed coordinates avoid sorting subsets: `pl X (f ∘ π) = sign π · pl X f`, and `pl X f = 0`
for non-injective `f`.

* `det_mul_eq_sum_fun'` — Cauchy–Binet as a sum over functions (the claim 4 block's `det_mul_eq_sum_fun`,
  for any finite index type);
* `sum_symm` — symmetrization: `n! Σ_g (∏_j X_{g j, j}) F g = Σ_g F g · det X_{g,·}` for `F` alternating;
* `pl_mul` — `n! · pl (A X) = cmp A *ᵥ pl X`;
* `cmp_mul` — `n! · cmp (A B) = cmp A * cmp B`.
-/

open Matrix Finset Equiv

noncomputable section

namespace Circle.QC

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Cauchy–Binet as a sum over functions -/
theorem det_mul_eq_sum_fun' {n : ℕ} (A : Matrix (Fin n) κ R) (B : Matrix κ (Fin n) R) :
    (A * B).det = ∑ f : Fin n → κ, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  rw [← det_transpose]
  have hrow : (A * B)ᵀ = Matrix.of fun j => ∑ k, B k j • (Aᵀ k) := by
    ext j i; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hrow]
  have e1 := (detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_sum
    (fun (j : Fin n) (k : κ) => B k j • Aᵀ k)
  change detRowAlternating (fun j => ∑ k, B k j • Aᵀ k) = _
  refine e1.trans (Finset.sum_congr rfl fun f _ => ?_)
  rw [(detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_smul_univ
    (fun j => B (f j) j) (fun j => Aᵀ (f j)), smul_eq_mul]
  congr 1
  rw [← det_transpose]; rfl

/-- Plücker coordinates of the columns of `X` -/
def pl {n : ℕ} (X : Matrix κ (Fin n) R) : (Fin n → κ) → R := fun f => (X.submatrix f id).det

/-- the compound matrix -/
def cmp (n : ℕ) (A : Matrix κ κ R) : Matrix (Fin n → κ) (Fin n → κ) R := fun f g => (A.submatrix f g).det

/-- **symmetrization** -/
theorem sum_symm {n : ℕ} (X : Matrix κ (Fin n) R) (F : (Fin n → κ) → R)
    (hF : ∀ g (π : Perm (Fin n)), F (g ∘ π) = (Perm.sign π : ℤ) • F g) :
    (n.factorial : R) * ∑ g : Fin n → κ, (∏ j, X (g j) j) * F g =
      ∑ g : Fin n → κ, F g * (X.submatrix g id).det := by
  have hcard : (n.factorial : R) = ∑ _π : Perm (Fin n), (1 : R) := by
    simp [Fintype.card_perm]
  have hR : ∑ g : Fin n → κ, F g * (X.submatrix g id).det =
      ∑ π : Perm (Fin n), ∑ g : Fin n → κ, (Perm.sign π : ℤ) • (F g * ∏ i, X (g (π i)) i) := by
    simp only [det_apply, submatrix_apply, id, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun g _ => ?_
    rw [Units.smul_def, mul_smul_comm]
  rw [hR, hcard, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [one_mul]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl κ)) _ _ fun g => ?_
  have he : (Equiv.arrowCongr π.symm (Equiv.refl κ)) g = g ∘ π := by
    ext; simp [Equiv.arrowCongr_apply]
  rw [he, hF, mul_smul_comm, mul_comm (F g)]
  rfl

/-- `pl X` alternates under permutations -/
theorem pl_perm {n : ℕ} (X : Matrix κ (Fin n) R) (g : Fin n → κ) (π : Perm (Fin n)) :
    pl X (g ∘ π) = (Perm.sign π : ℤ) • pl X g := by
  simp only [pl]
  rw [show X.submatrix (g ∘ π) id = (X.submatrix g id).submatrix π id from rfl, det_permute]
  simp [Units.smul_def]

/-- **Plücker coordinates of a product** -/
theorem pl_mul {n : ℕ} (A : Matrix κ κ R) (X : Matrix κ (Fin n) R) (f : Fin n → κ) :
    (n.factorial : R) * pl (A * X) f = (cmp n A *ᵥ pl X) f := by
  simp only [pl, mulVec, dotProduct, cmp]
  rw [show (A * X).submatrix f id = A.submatrix f id * X from by ext; simp [Matrix.mul_apply],
    det_mul_eq_sum_fun']
  rw [sum_symm X (fun g => ((A.submatrix f id).submatrix id g).det) fun g π => ?_]
  · rfl
  · rw [show (A.submatrix f id).submatrix id (g ∘ π) = ((A.submatrix f id).submatrix id g).submatrix id π
      from rfl, det_permute']
    simp [Units.smul_def]

/-- **compound matrices multiply** (up to `n!`) -/
theorem cmp_mul (n : ℕ) (A B : Matrix κ κ R) : (n.factorial : R) • cmp n (A * B) = cmp n A * cmp n B := by
  ext f h
  have := pl_mul A (B.submatrix id h) f
  simp only [pl] at this
  have e1 : cmp n (A * B) f h = ((A * B.submatrix id h).submatrix f id).det := by
    unfold cmp; congr 1
  rw [Matrix.smul_apply, smul_eq_mul, e1, this]
  rfl

/-- alternating coordinate vectors -/
def Alt {n : ℕ} (v : (Fin n → κ) → R) : Prop :=
  (∀ f (π : Perm (Fin n)), v (f ∘ π) = (Perm.sign π : ℤ) • v f) ∧ ∀ f, ¬ Function.Injective f → v f = 0

theorem pl_alt {n : ℕ} (X : Matrix κ (Fin n) R) : Alt (pl X) := by
  refine ⟨pl_perm X, fun f hf => ?_⟩
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact det_zero_of_row_eq hne (by ext; simp [hij])

theorem alt_smul {n : ℕ} {v : (Fin n → κ) → R} (hv : Alt v) (c : R) : Alt (c • v) :=
  ⟨fun f π => by simp only [Pi.smul_apply, hv.1 f π, smul_comm c], fun f hf => by simp [hv.2 f hf]⟩

theorem alt_map {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} {v : (Fin n → κ) → R} (hv : Alt v) :
    Alt (fun f => φ (v f)) :=
  ⟨fun f π => by simp only [hv.1 f π, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast],
   fun f hf => by simp [hv.2 f hf]⟩

theorem pl_mul_right {n : ℕ} (X : Matrix κ (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) :
    pl (X * Y) = Y.det • pl X := by
  funext f
  simp only [pl, Pi.smul_apply, smul_eq_mul]
  rw [show (X * Y).submatrix f id = X.submatrix f id * Y from by ext; simp [Matrix.mul_apply], det_mul,
    mul_comm]

theorem pl_map {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} (X : Matrix κ (Fin n) R) (f : Fin n → κ) :
    pl (X.map φ) f = φ (pl X f) := by
  simp only [pl]; rw [RingHom.map_det]; rfl

theorem cmp_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (A : Matrix κ κ R) (f g : Fin n → κ) :
    cmp n (A.map φ) f g = φ (cmp n A f g) := by
  simp only [cmp]; rw [RingHom.map_det]; rfl

theorem cmp_smul (n : ℕ) (c : R) (A : Matrix κ κ R) : cmp n (c • A) = c ^ n • cmp n A := by
  ext f g
  simp only [cmp, Matrix.smul_apply, smul_eq_mul]
  rw [show (c • A).submatrix f g = c • A.submatrix f g from rfl, det_smul, Fintype.card_fin]

/-- `cmp 1` is `n!` on alternating vectors -/
theorem cmp_one_mulVec {n : ℕ} {v : (Fin n → κ) → R} (hv : Alt v) :
    cmp n (1 : Matrix κ κ R) *ᵥ v = (n.factorial : R) • v := by
  funext f
  simp only [mulVec, dotProduct, cmp, Pi.smul_apply, smul_eq_mul]
  by_cases hf : Function.Injective f
  · -- only `g = f ∘ π` contribute
    have hterm : ∀ g : Fin n → κ, (1 : Matrix κ κ R).submatrix f g = Matrix.of fun i j => if f i = g j then 1 else 0 := by
      intro g; ext i j; simp [Matrix.one_apply]
    have h0 : ∀ g : Fin n → κ, g ∉ Set.range (fun π : Perm (Fin n) => f ∘ π) →
        ((1 : Matrix κ κ R).submatrix f g).det * v g = 0 := by
      intro g hg
      by_cases hgi : Function.Injective g
      · -- some column of `g` is not hit by `f`, or the rows are a permutation
        by_cases hsub : ∀ j, ∃ i, f i = g j
        · exfalso; apply hg
          choose σ hσ using hsub
          have hσi : Function.Injective σ := fun a b h => hgi (by rw [← hσ a, ← hσ b, h])
          refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi), ?_⟩
          funext j; simp [hσ]
        · push_neg at hsub
          obtain ⟨j, hj⟩ := hsub
          rw [det_eq_zero_of_column_eq_zero j (fun i => by simp [Matrix.one_apply, hj i]), zero_mul]
      · rw [hv.2 g hgi, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun π : Perm (Fin n) => f ∘ π))
      (fun g _ hg => h0 g (by simpa using hg))]
    rw [Finset.sum_image (fun π _ π' _ h => by
      ext i; exact congrArg Fin.val (Equiv.ext_iff.1 (show π = π' from Equiv.ext fun j => hf (congrFun h j)) i))]
    have : ∀ π : Perm (Fin n), ((1 : Matrix κ κ R).submatrix f (f ∘ π)).det * v (f ∘ π) = v f := by
      intro π
      rw [hv.1 f π, show (1 : Matrix κ κ R).submatrix f (f ∘ π) = (1 : Matrix (Fin n) (Fin n) R).submatrix id π from by
        ext i j; simp [Matrix.one_apply, hf.eq_iff], det_permute', det_one, mul_one]
      rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [hv.2 f hf, mul_zero]
    refine Finset.sum_eq_zero fun g _ => ?_
    simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    rw [det_zero_of_row_eq hne (by ext x; show (1 : Matrix κ κ R) (f i) (g x) = (1 : Matrix κ κ R) (f j) (g x); rw [hij]),
      zero_mul]

/-- powers of compound matrices -/
theorem cmp_pow (n : ℕ) (A : Matrix κ κ R) (k : ℕ) :
    cmp n A ^ (k + 1) = (n.factorial : R) ^ k • cmp n (A ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← cmp_mul, pow_succ A (k + 1), smul_smul, pow_succ (n.factorial : R) k]

/-- **eigenvalues of compound matrices of a matrix of finite order** -/
theorem cmp_eigen {F : Type*} [Field F] [DecidableEq κ] {n : ℕ} (A : Matrix κ κ F) {v : (Fin n → κ) → F}
    (hv : Alt v) (hv0 : v ≠ 0) {lam μ : F} (h : cmp n A *ᵥ v = lam • v) {q₀ : ℕ} (hq₀ : 0 < q₀)
    (hA : A ^ q₀ = μ • 1) : lam ^ q₀ = (n.factorial : F) ^ q₀ * μ ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, q₀ = k + 1 := ⟨q₀ - 1, by omega⟩
  have hpow : ∀ j : ℕ, cmp n A ^ j *ᵥ v = lam ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have h1 := hpow (k + 1)
  rw [cmp_pow, hA, cmp_smul, smul_mulVec, smul_mulVec, cmp_one_mulVec hv, smul_smul,
    smul_smul] at h1
  obtain ⟨f, hf⟩ : ∃ f, v f ≠ 0 := by by_contra hc; push_neg at hc; exact hv0 (funext hc)
  have := congrFun h1 f
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← mul_right_cancel₀ hf this]
  ring

end Circle.QC
