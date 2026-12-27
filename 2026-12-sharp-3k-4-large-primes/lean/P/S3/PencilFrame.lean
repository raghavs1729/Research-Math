import P.S3.Principal
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Polynomial.Basic

/-!
# S3/PencilFrame — a principal minor of a skew pencil of order exactly two (U3, linear algebra)

`A`, `B` skew, `I` a nonsingular principal block of `A`, `a, b ∉ I`, kernel vectors `ua, ub` of `A` supported on
`I ∪ {a}`, `I ∪ {b}` with `ua a = 1`, `ub b = 1` and `σ = ua ⬝ B ub ≠ 0`. On `J = I ∪ {a, b}` the change of frame
`(e_i (i ∈ I), ua, ub)` turns the pencil `A_J + β B_J` into `[[A_I + β ·, β ·], [β ·, β ·]]`, so the minor is
`β² h(β)` with `h(0) = det A_I · σ² ≠ 0`: it is not divisible by `β⁴`.

* `frame_apply`: entries of `Wᵀ M W`;
* `not_X4_dvd_of_frame`: the polynomial step on `α ⊕ Fin 2`;
* `pencil_minor_of_pair`: the minor on `J = I ∪ {a, b}`.
-/

open Matrix Polynomial

noncomputable section

namespace S3

section Frame

variable {K : Type*} [Field K]

/-- entries of `Wᵀ M W` for a frame of columns -/
theorem frame_apply {κ : Type*} [Fintype κ] (M : Matrix κ κ K) (col : κ → κ → K) (i j : κ) :
    ((of fun a b => col b a)ᵀ * M * (of fun a b => col b a)) i j = col i ⬝ᵥ M *ᵥ col j := by
  simp only [Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem skew_dot {κ : Type*} [Fintype κ] (M : Matrix κ κ K) (hM : ∀ a b, M b a = -M a b) (x y : κ → K) :
    x ⬝ᵥ M *ᵥ y = -(y ⬝ᵥ M *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [hM a b]; ring

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- the polynomial step: if the rows of `Wᵀ A W` in the last two places vanish and the matrix with the first
rows of `Wᵀ A W` and the last two rows of `Wᵀ B W` is nonsingular, the pencil determinant has order two -/
theorem not_X4_dvd_of_frame (A B W : Matrix (α ⊕ Fin 2) (α ⊕ Fin 2) K)
    (h0 : ∀ l j, (Wᵀ * A * W) (Sum.inr l) j = 0)
    (h1 : (of fun i j => Sum.elim (fun i' => (Wᵀ * A * W) (Sum.inl i') j)
        (fun l => (Wᵀ * B * W) (Sum.inr l) j) i).det ≠ 0) :
    ¬ (X ^ 4 ∣ (of fun i j => C (A i j) + X * C (B i j) : Matrix (α ⊕ Fin 2) (α ⊕ Fin 2) K[X]).det) := by
  intro hdvd
  set P : Matrix (α ⊕ Fin 2) (α ⊕ Fin 2) K[X] := of fun i j => C (A i j) + X * C (B i j) with hPdef
  set H : Matrix (α ⊕ Fin 2) (α ⊕ Fin 2) K[X] := of fun i j =>
    Sum.elim (fun i' => C ((Wᵀ * A * W) (Sum.inl i') j) + X * C ((Wᵀ * B * W) (Sum.inl i') j))
      (fun l => C ((Wᵀ * B * W) (Sum.inr l) j)) i with hHdef
  have hP : P = A.map C + (X : K[X]) • B.map C := by
    ext i j; simp [P]
  have hmap : ∀ M : Matrix (α ⊕ Fin 2) (α ⊕ Fin 2) K,
      (Wᵀ * M * W).map C = (W.map C)ᵀ * M.map C * W.map C := fun M => by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
  have key : (W.map C)ᵀ * P * W.map C = diagonal (Sum.elim (fun _ => 1) (fun _ => X)) * H := by
    have e1 : (W.map C)ᵀ * P * W.map C = (Wᵀ * A * W).map C + (X : K[X]) • (Wᵀ * B * W).map C := by
      rw [hP, hmap, hmap, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, diagonal_mul, smul_eq_mul]
    rcases i with i | l
    · simp only [Sum.elim_inl, one_mul, H, of_apply]
    · simp only [Sum.elim_inr, H, of_apply, h0 l j, map_zero, zero_add]
  have hdet := congrArg det key
  rw [det_mul, det_mul, det_mul, det_diagonal, Fintype.prod_sum_type] at hdet
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hdet
  have h2 : (X : K[X]) ^ 4 ∣ X ^ 2 * H.det := by
    rw [← hdet]; exact (hdvd.mul_left _).mul_right _
  have h3 : (X : K[X]) ^ 2 ∣ H.det := by
    have e : (X : K[X]) ^ 4 = X ^ 2 * X ^ 2 := by ring
    rw [e] at h2
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)).mp h2
  have h4 : (X : K[X]) ∣ H.det := (dvd_pow_self X two_ne_zero).trans h3
  have h5 : eval 0 H.det = 0 := by
    rw [← coeff_zero_eq_eval_zero]; exact X_dvd_iff.mp h4
  apply h1
  rw [← h5, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases i with i | l <;> simp [H]

end Frame

section Minor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **the minor on `J = I ∪ {a, b}`** -/
theorem pencil_minor_of_pair (A B : Matrix ι ι ℂ) (hA : ∀ a b, A b a = -A a b)
    (hB : ∀ a b, B b a = -B a b) (I : Finset ι) (a b : ι) (ua ub : ι → ℂ)
    (hdet : (blkA I A).det ≠ 0) (haI : a ∉ I) (hbI : b ∉ I) (hab : a ≠ b)
    (hAa : A *ᵥ ua = 0) (hAb : A *ᵥ ub = 0)
    (hsa : ∀ c, c ∉ I → c ≠ a → ua c = 0) (hsb : ∀ c, c ∉ I → c ≠ b → ub c = 0)
    (hσ : ua ⬝ᵥ B *ᵥ ub ≠ 0) :
    ∃ J : Finset ι, J.card = I.card + 2 ∧
      ¬ (X ^ 4 ∣ (of fun x y : J => C (A x.1 y.1) + X * C (B x.1 y.1) : Matrix J J ℂ[X]).det) := by
  classical
  set emb : I ⊕ Fin 2 → ι := Sum.elim Subtype.val ![a, b] with hemb
  have hinj : Function.Injective emb := by
    rintro (i | l) (j | l') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      have h' : (i : ι) = ![a, b] l' := h
      fin_cases l'
      · exact haI ((show (i : ι) = a from h') ▸ i.2)
      · exact hbI ((show (i : ι) = b from h') ▸ i.2)
    · exfalso
      have h' : ![a, b] l = (j : ι) := h
      fin_cases l
      · exact haI ((show (j : ι) = a from h'.symm) ▸ j.2)
      · exact hbI ((show (j : ι) = b from h'.symm) ▸ j.2)
    · have h' : ![a, b] l = ![a, b] l' := h
      fin_cases l <;> fin_cases l' <;> simp_all
  have hrange : ∀ c, c ∉ Set.range emb → c ∉ I ∧ c ≠ a ∧ c ≠ b := fun c hc =>
    ⟨fun h => hc ⟨Sum.inl ⟨c, h⟩, rfl⟩, fun h => hc ⟨Sum.inr 0, by simp [emb, h]⟩,
      fun h => hc ⟨Sum.inr 1, by simp [emb, h]⟩⟩
  have hsa' : ∀ c, c ∉ Set.range emb → ua c = 0 := fun c hc => hsa c (hrange c hc).1 (hrange c hc).2.1
  have hsb' : ∀ c, c ∉ Set.range emb → ub c = 0 := fun c hc => hsb c (hrange c hc).1 (hrange c hc).2.2
  set J : Finset ι := insert a (insert b I) with hJ
  have hmemJ : ∀ k, emb k ∈ J := by
    rintro (i | l)
    · simp [emb, J, i.2]
    · fin_cases l <;> simp [emb, J]
  set e : I ⊕ Fin 2 ≃ J := Equiv.ofBijective (fun k => ⟨emb k, hmemJ k⟩)
    ⟨fun k l h => hinj (congrArg Subtype.val h), fun x => by
      rcases Finset.mem_insert.mp x.2 with h | h
      · exact ⟨Sum.inr 0, Subtype.ext (by simp [emb, h])⟩
      · rcases Finset.mem_insert.mp h with h | h
        · exact ⟨Sum.inr 1, Subtype.ext (by simp [emb, h])⟩
        · exact ⟨Sum.inl ⟨x.1, h⟩, rfl⟩⟩
  refine ⟨J, ?_, ?_⟩
  · rw [hJ, Finset.card_insert_of_notMem (by simp [hab, haI]), Finset.card_insert_of_notMem hbI]
  set A' : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℂ := A.submatrix emb emb with hA'
  set B' : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℂ := B.submatrix emb emb with hB'
  have hre : (of fun x y : J => C (A x.1 y.1) + X * C (B x.1 y.1) : Matrix J J ℂ[X]).det =
      (of fun i j => C (A' i j) + X * C (B' i j) : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℂ[X]).det := by
    rw [← det_submatrix_equiv_self e]; rfl
  rw [hre]
  -- transfer along `emb`
  have F1 : ∀ (M : Matrix ι ι ℂ) (u : ι → ℂ), (∀ c, c ∉ Set.range emb → u c = 0) →
      M.submatrix emb emb *ᵥ (u ∘ emb) = (M *ᵥ u) ∘ emb := by
    intro M u hu
    funext i
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_of_injective emb hinj _ _ (fun c hc => by rw [hu c hc, mul_zero]) fun _ => rfl
  have F2 : ∀ u v : ι → ℂ, (∀ c, c ∉ Set.range emb → u c = 0) → (u ∘ emb) ⬝ᵥ (v ∘ emb) = u ⬝ᵥ v := by
    intro u v hu
    simp only [dotProduct, Function.comp_apply]
    exact Fintype.sum_of_injective emb hinj _ _ (fun c hc => by rw [hu c hc, zero_mul]) fun _ => rfl
  have hA's : ∀ x y, A' y x = -A' x y := fun x y => hA _ _
  have hB's : ∀ x y, B' y x = -B' x y := fun x y => hB _ _
  set va : I ⊕ Fin 2 → ℂ := ua ∘ emb with hva
  set vb : I ⊕ Fin 2 → ℂ := ub ∘ emb with hvb
  have hva0 : A' *ᵥ va = 0 := by rw [hva, hA', F1 A ua hsa', hAa]; rfl
  have hvb0 : A' *ᵥ vb = 0 := by rw [hvb, hA', F1 A ub hsb', hAb]; rfl
  have hσ' : va ⬝ᵥ B' *ᵥ vb = ua ⬝ᵥ B *ᵥ ub := by rw [hva, hvb, hB', F1 B ub hsb', F2 _ _ hsa']
  have hvaa : va ⬝ᵥ B' *ᵥ va = 0 := by
    have := skew_dot B' hB's va va
    linear_combination (1 / 2 : ℂ) * this
  have hvbb : vb ⬝ᵥ B' *ᵥ vb = 0 := by
    have := skew_dot B' hB's vb vb
    linear_combination (1 / 2 : ℂ) * this
  have hvba : vb ⬝ᵥ B' *ᵥ va = -(va ⬝ᵥ B' *ᵥ vb) := skew_dot B' hB's vb va
  set col : I ⊕ Fin 2 → I ⊕ Fin 2 → ℂ :=
    Sum.elim (fun i => Pi.single (Sum.inl i) 1) ![va, vb] with hcol
  have hcolr : ∀ l, A' *ᵥ col (Sum.inr l) = 0 := fun l => by
    fin_cases l
    · simpa [col] using hva0
    · simpa [col] using hvb0
  have hG : ∀ (M : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℂ) i j,
      ((of fun x y => col y x)ᵀ * M * (of fun x y => col y x)) i j = col i ⬝ᵥ M *ᵥ col j :=
    fun M i j => frame_apply M col i j
  refine not_X4_dvd_of_frame A' B' (of fun x y => col y x) (fun l j => ?_) ?_
  · rw [hG, skew_dot A' hA's, hcolr, dotProduct_zero, neg_zero]
  · set H0 : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℂ := of fun i j =>
      Sum.elim (fun i' => ((of fun x y => col y x)ᵀ * A' * (of fun x y => col y x)) (Sum.inl i') j)
        (fun l => ((of fun x y => col y x)ᵀ * B' * (of fun x y => col y x)) (Sum.inr l) j) i with hH0
    have h12 : H0.toBlocks₁₂ = 0 := by
      ext i l
      simp only [toBlocks₁₂, of_apply, H0, Sum.elim_inl]
      rw [hG, hcolr, dotProduct_zero]
      rfl
    have h11 : H0.toBlocks₁₁ = blkA I A := by
      ext i j
      simp only [toBlocks₁₁, of_apply, H0, Sum.elim_inl]
      rw [hG]
      simp [col, A', emb, blkA]
    have h22 : H0.toBlocks₂₂ = !![0, ua ⬝ᵥ B *ᵥ ub; -(ua ⬝ᵥ B *ᵥ ub), 0] := by
      ext l l'
      simp only [toBlocks₂₂, of_apply, H0, Sum.elim_inr]
      rw [hG]
      fin_cases l <;> fin_cases l' <;> simp [col, hvaa, hvbb, hvba, hσ']
    rw [← fromBlocks_toBlocks H0, h12, det_fromBlocks_zero₁₂, h11, h22, det_fin_two_of]
    refine mul_ne_zero hdet ?_
    have : (0 : ℂ) * 0 - ua ⬝ᵥ B *ᵥ ub * -(ua ⬝ᵥ B *ᵥ ub) = (ua ⬝ᵥ B *ᵥ ub) ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 hσ

end Minor

end S3
