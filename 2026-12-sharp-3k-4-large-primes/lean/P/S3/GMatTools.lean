import P.Claim4.GForm
import P.S3.Block

/-!
# Tools for `Claim4.gMat` (B3.3)

* `gMat_submatrix`: the block of `gMat` on a set of indices containing the eliminated block is the `gMat` of the
  blocks;
* `gMat_resp`: for `g = K γ`, `g' = K γ'` whose functionals kill `ker M`, the Gram number of the block responses
  is `δ⁻¹ γᵀ gMat γ'`;
* `contDiffAt_blkK`, `contDiffAt_gMat`: smooth dependence on the entries.
-/

open Matrix Claim4

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

section Sub

variable {R : Type*} [CommRing R] {n n' k m : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype k] [DecidableEq k] [Fintype m] (ι : n' → n)

/-- coordinate inclusion -/
def incl (R : Type*) [CommRing R] (ι : n' → n) : Matrix n n' R := (1 : Matrix n n R).submatrix id ι

theorem submatrix_eq_incl (X : Matrix n n R) : X.submatrix ι ι = (incl R ι)ᵀ * X * incl R ι := by
  ext i j; simp [incl, Matrix.mul_apply, Matrix.one_apply]

theorem incl_mul_one (c : k → n') : incl R ι * (1 : Matrix n' n' R).submatrix id c =
    (1 : Matrix n n R).submatrix id (ι ∘ c) := by
  ext i j; simp [incl, Matrix.mul_apply, Matrix.one_apply]

theorem one_mul_incl (r : k → n') : (1 : Matrix n' n' R).submatrix r id * (incl R ι)ᵀ =
    (1 : Matrix n n R).submatrix (ι ∘ r) id := by
  have := congrArg Matrix.transpose (incl_mul_one (R := R) ι r)
  rwa [transpose_mul, transpose_submatrix, transpose_submatrix, transpose_one, transpose_one] at this

theorem blkA_incl (M : Matrix n n R) (r c : k → n') :
    Claim4.blkA M (ι ∘ r) (ι ∘ c) = incl R ι * Claim4.blkA (M.submatrix ι ι) r c * (incl R ι)ᵀ := by
  rw [Claim4.blkA, Claim4.blkA, ← incl_mul_one, ← one_mul_incl]
  simp only [Matrix.mul_assoc]
  rfl

theorem blkK_incl (M : Matrix n n R) (r c : k → n') :
    blkK M (ι ∘ r) (ι ∘ c) * incl R ι = incl R ι * blkK (M.submatrix ι ι) r c := by
  have hd : (M.submatrix (ι ∘ r) (ι ∘ c)).det = ((M.submatrix ι ι).submatrix r c).det := rfl
  rw [blkK, blkK, blkA_incl, hd, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, submatrix_eq_incl ι M]
  simp only [Matrix.mul_assoc]

theorem gMat_submatrix (M : Matrix n n R) (r c : k → n') (coef : m → R) (Φ Ψ : m → Matrix n n R) :
    (gMat M (ι ∘ r) (ι ∘ c) coef Φ Ψ).submatrix ι ι =
      gMat (M.submatrix ι ι) r c coef (fun a => (Φ a).submatrix ι ι) (fun a => (Ψ a).submatrix ι ι) := by
  rw [submatrix_eq_incl, gMat, gMat, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  have e1 : (incl R ι)ᵀ * ((blkK M (ι ∘ r) (ι ∘ c))ᵀ *
      (∑ a, coef a • (Φ a * Claim4.blkA M (ι ∘ r) (ι ∘ c) * (Ψ a)ᵀ)) * blkK M (ι ∘ r) (ι ∘ c)) * incl R ι =
      (blkK M (ι ∘ r) (ι ∘ c) * incl R ι)ᵀ *
        (∑ a, coef a • (Φ a * Claim4.blkA M (ι ∘ r) (ι ∘ c) * (Ψ a)ᵀ)) *
        (blkK M (ι ∘ r) (ι ∘ c) * incl R ι) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, blkK_incl, transpose_mul]
  have e2 : ∀ X : Matrix n n R, (blkK (M.submatrix ι ι) r c)ᵀ * (incl R ι)ᵀ * X *
      (incl R ι * blkK (M.submatrix ι ι) r c) =
      (blkK (M.submatrix ι ι) r c)ᵀ * ((incl R ι)ᵀ * X * incl R ι) * blkK (M.submatrix ι ι) r c := fun X => by
    simp only [Matrix.mul_assoc]
  rw [e2, Matrix.mul_sum, Matrix.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, blkA_incl, submatrix_eq_incl ι (Φ a), submatrix_eq_incl ι (Ψ a)]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

end Sub

section Resp

variable {K : Type*} [Field K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] {M : Matrix n n K} {r c : k → n}

/-- block response to the functional `gᵀ Φ` -/
def bResp (M : Matrix n n K) (r c : k → n) (Φ : Matrix n n K) (g : n → K) : n → K :=
  (M.submatrix r c).det⁻¹ • ((Claim4.blkA M r c)ᵀ *ᵥ (Φᵀ *ᵥ g))

theorem transpose_mulVec_dot (B : Matrix n n K) (h z : n → K) : (Bᵀ *ᵥ h) ⬝ᵥ z = h ⬝ᵥ (B *ᵥ z) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

theorem bResp_spec (hδ : (M.submatrix r c).det ≠ 0) (hrk : M.rank = Fintype.card k) {Φ : Matrix n n K}
    {g : n → K} (hφ : ∀ v, M *ᵥ v = 0 → g ⬝ᵥ (Φ *ᵥ v) = 0) (v : n → K) :
    bResp M r c Φ g ⬝ᵥ (M *ᵥ v) = g ⬝ᵥ (Φ *ᵥ v) := by
  have h := blk_response hδ hrk (Φᵀ *ᵥ g) (fun v hv => by rw [transpose_mulVec_dot]; exact hφ v hv)
  rw [← transpose_mulVec_dot M, bResp, Matrix.mulVec_smul, h, smul_smul, inv_mul_cancel₀ hδ, one_smul,
    transpose_mulVec_dot]

/-- the Gram number of block responses through `gMat` -/
theorem gMat_resp (hδ : (M.submatrix r c).det ≠ 0) (hrk : M.rank = Fintype.card k) (halt : Mᵀ = -M)
    (coef : m → K) (Φ Ψ : m → Matrix n n K) (γ γ' : n → K)
    (hψ : ∀ a v, M *ᵥ v = 0 → (blkK M r c *ᵥ γ') ⬝ᵥ (Ψ a *ᵥ v) = 0) :
    ∑ a, coef a * (bResp M r c (Φ a) (blkK M r c *ᵥ γ) ⬝ᵥ (M *ᵥ bResp M r c (Ψ a) (blkK M r c *ᵥ γ'))) =
      (M.submatrix r c).det⁻¹ * (γ ⬝ᵥ (gMat M r c coef Φ Ψ *ᵥ γ')) := by
  set g := blkK M r c *ᵥ γ
  set g' := blkK M r c *ᵥ γ'
  have h1 : ∀ a, M *ᵥ bResp M r c (Ψ a) g' = -((Ψ a)ᵀ *ᵥ g') := by
    intro a
    have h := blk_response hδ hrk ((Ψ a)ᵀ *ᵥ g') (fun v hv => by rw [transpose_mulVec_dot]; exact hψ a v hv)
    rw [halt, Matrix.neg_mulVec] at h
    rw [bResp, Matrix.mulVec_smul, ← neg_eq_iff_eq_neg.2 h.symm, smul_neg, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have h2 : γ ⬝ᵥ (gMat M r c coef Φ Ψ *ᵥ γ') =
      -∑ a, coef a * (g ⬝ᵥ (Φ a *ᵥ (Claim4.blkA M r c *ᵥ ((Ψ a)ᵀ *ᵥ g')))) := by
    rw [gMat, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h2, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1, dotProduct_neg, bResp, smul_dotProduct, transpose_mulVec_dot, transpose_mulVec_dot, smul_eq_mul]
  ring

end Resp

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {N : WithTop ℕ∞}
  {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

theorem contDiffAt_mul_apply {p q s : Type*} [Fintype q] {f : X → Matrix p q ℂ} {g : X → Matrix q s ℂ} {x : X}
    (hf : ∀ i j, ContDiffAt ℂ N (fun y => f y i j) x) (hg : ∀ i j, ContDiffAt ℂ N (fun y => g y i j) x)
    (i : p) (j : s) : ContDiffAt ℂ N (fun y => (f y * g y) i j) x := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (hf i l).mul (hg l j)

theorem contDiffAt_blkA' {f : X → Matrix n n ℂ} {x : X} (hf : ∀ i j, ContDiffAt ℂ N (fun y => f y i j) x)
    (r c : k → n) (i j : n) : ContDiffAt ℂ N (fun y => Claim4.blkA (f y) r c i j) x := by
  have hadj : ∀ a b, ContDiffAt ℂ N (fun y => ((f y).submatrix r c).adjugate a b) x := by
    intro a b
    simp only [adjugate_apply]
    refine contDiffAt_det' (f := fun y => ((f y).submatrix r c).updateRow b (Pi.single a 1)) fun u v => ?_
    simp only [updateRow_apply]
    split_ifs
    · exact contDiffAt_const
    · exact hf _ _
  have h1 : ∀ a b, ContDiffAt ℂ N
      (fun y => ((1 : Matrix n n ℂ).submatrix id c * ((f y).submatrix r c).adjugate) a b) x :=
    contDiffAt_mul_apply (f := fun _ => (1 : Matrix n n ℂ).submatrix id c)
      (g := fun y => ((f y).submatrix r c).adjugate) (fun _ _ => contDiffAt_const) hadj
  exact contDiffAt_mul_apply
    (f := fun y => (1 : Matrix n n ℂ).submatrix id c * ((f y).submatrix r c).adjugate)
    (g := fun _ => (1 : Matrix n n ℂ).submatrix r id) h1 (fun _ _ => contDiffAt_const) i j

theorem contDiffAt_blkK {f : X → Matrix n n ℂ} {x : X} (hf : ∀ i j, ContDiffAt ℂ N (fun y => f y i j) x)
    (r c : k → n) (i j : n) : ContDiffAt ℂ N (fun y => blkK (f y) r c i j) x := by
  simp only [blkK, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 := contDiffAt_mul_apply (f := fun y => Claim4.blkA (f y) r c) (g := f) (contDiffAt_blkA' hf r c) hf i j
  exact ((contDiffAt_det' (f := fun y => (f y).submatrix r c) fun a b => hf _ _).mul contDiffAt_const).sub h1

theorem contDiffAt_gMat {f : X → Matrix n n ℂ} {Φ Ψ : m → X → Matrix n n ℂ} {x : X}
    (hf : ∀ i j, ContDiffAt ℂ N (fun y => f y i j) x)
    (hΦ : ∀ a i j, ContDiffAt ℂ N (fun y => Φ a y i j) x) (hΨ : ∀ a i j, ContDiffAt ℂ N (fun y => Ψ a y i j) x)
    (r c : k → n) (coef : m → ℂ) (i j : n) :
    ContDiffAt ℂ N (fun y => gMat (f y) r c coef (fun a => Φ a y) (fun a => Ψ a y) i j) x := by
  simp only [gMat, Matrix.neg_apply]
  have h1 : ∀ e a b, ContDiffAt ℂ N (fun y => (Φ e y * Claim4.blkA (f y) r c * (Ψ e y)ᵀ) a b) x := fun e =>
    contDiffAt_mul_apply (f := fun y => Φ e y * Claim4.blkA (f y) r c) (g := fun y => (Ψ e y)ᵀ)
      (contDiffAt_mul_apply (f := Φ e) (g := fun y => Claim4.blkA (f y) r c) (hΦ e) (contDiffAt_blkA' hf r c))
      (fun u v => hΨ e v u)
  have h2 : ∀ a b, ContDiffAt ℂ N
      (fun y => (∑ e, coef e • (Φ e y * Claim4.blkA (f y) r c * (Ψ e y)ᵀ)) a b) x := fun a b => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun e _ => contDiffAt_const.mul (h1 e a b)
  have h3 := contDiffAt_mul_apply (f := fun y => (blkK (f y) r c)ᵀ)
    (g := fun y => ∑ e, coef e • (Φ e y * Claim4.blkA (f y) r c * (Ψ e y)ᵀ))
    (fun a b => contDiffAt_blkK hf r c b a) h2
  exact (contDiffAt_mul_apply (f := fun y => (blkK (f y) r c)ᵀ *
    (∑ e, coef e • (Φ e y * Claim4.blkA (f y) r c * (Ψ e y)ᵀ))) (g := fun y => blkK (f y) r c) h3
    (contDiffAt_blkK hf r c) i j).neg

end Smooth

end S3
