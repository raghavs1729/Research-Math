import P.Circle.Tensor
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Linalg/TensorFacts — elementary facts on `altExtend`, `contract`, `Jform`

* `altExtend` is antisymmetric in every pair of slots; contractions are skew matrices.
* `uvec x = (u_A x, u_B x, u_C x)`; `E = ker uvec`; `uvec` is onto when the lists are nonempty, so
  `dim E = |Idx| − 3`.
* `Jform` is the triple product of the list sums: `w ⬝ (ι_p J) y = uvec p ⬝ (uvec w × uvec y)`.
* matrix rank as `dim − dim (radical of the bilinear form)`; `restrictRad` as `W ⊓ W^⊥`.
-/

open Matrix Module

noncomputable section

namespace Circle

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

theorem altExtend_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend g a b c = -altExtend g a c b := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtend]

theorem altExtend_swap12 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend g a b c = -altExtend g b a c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtend]

theorem altExtend_diag23 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b : Idx m₁ m₂ m₃) :
    altExtend g a b b = 0 := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [altExtend]

theorem contract_transpose (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (x : Idx m₁ m₂ m₃ → F) :
    (contract (altExtend g) x)ᵀ = -contract (altExtend g) x := by
  ext v w
  simp only [transpose_apply, contract, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [altExtend_swap23]; ring

theorem contract_diag (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (x : Idx m₁ m₂ m₃ → F)
    (v : Idx m₁ m₂ m₃) : contract (altExtend g) x v v = 0 := by
  simp [contract, altExtend_diag23]

/-- the vector of list sums -/
def uvec : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Fin 3 → F) := LinearMap.pi fun l => listSum l

theorem uvec_apply (x : Idx m₁ m₂ m₃ → F) (l : Fin 3) :
    uvec x l = ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), x v := rfl

theorem uvec_eq_sum (x : Idx m₁ m₂ m₃ → F) :
    uvec x = ∑ a, x a • (Pi.single (listOf a) (1 : F) : Fin 3 → F) := by
  funext l
  rw [uvec_apply, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : listOf a = l
  · subst h; simp
  · simp [h, Ne.symm h]

theorem zeroSum_eq_ker : (zeroSum : Submodule F (Idx m₁ m₂ m₃ → F)) = LinearMap.ker uvec := by
  ext x
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker, uvec]
  constructor
  · intro h; funext l; exact h l
  · intro h l; exact congrFun h l

theorem uvec_of_mem {x : Idx m₁ m₂ m₃ → F} (hx : x ∈ zeroSum) : uvec x = 0 := by
  rw [zeroSum_eq_ker] at hx; exact hx

/-- a representative coordinate of each list -/
def rep (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) : Fin 3 → Idx m₁ m₂ m₃ :=
  ![Sum.inl ⟨0, h₁⟩, Sum.inr (Sum.inl ⟨0, h₂⟩), Sum.inr (Sum.inr ⟨0, h₃⟩)]

theorem listOf_rep (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    listOf (rep h₁ h₂ h₃ l) = l := by
  fin_cases l <;> rfl

theorem uvec_single (l : Fin 3) (a : Idx m₁ m₂ m₃) (hl : listOf a = l) :
    uvec (Pi.single a (1 : F)) = Pi.single l 1 := by
  rw [uvec_eq_sum]
  rw [Finset.sum_eq_single a]
  · simp [hl]
  · intro b _ hb; simp [hb]
  · simp

theorem uvec_surjective (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    Function.Surjective (uvec : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Fin 3 → F)) := by
  intro c
  refine ⟨∑ l, c l • Pi.single (rep h₁ h₂ h₃ l) (1 : F), ?_⟩
  rw [map_sum]
  simp_rw [map_smul, uvec_single _ _ (listOf_rep h₁ h₂ h₃ _)]
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

theorem finrank_zeroSum (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    finrank F (zeroSum : Submodule F (Idx m₁ m₂ m₃ → F)) + 3 = Fintype.card (Idx m₁ m₂ m₃) := by
  have h := LinearMap.finrank_range_add_finrank_ker (uvec : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Fin 3 → F))
  rw [LinearMap.range_eq_top.2 (uvec_surjective h₁ h₂ h₃), finrank_top, ← zeroSum_eq_ker] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- `Jform` is the Levi-Civita symbol of the lists -/
theorem Jform_eq (c a b : Idx m₁ m₂ m₃) :
    (Jform c a b : F) = (Pi.single (listOf c) 1 : Fin 3 → F) ⬝ᵥ
      ((Pi.single (listOf a) 1 : Fin 3 → F) ⨯₃ Pi.single (listOf b) 1) := by
  rcases c with c | c | c <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [Jform, altExtend, listOf, cross_apply, dotProduct, Pi.single_apply]

/-- the triple-product formula for `ι_p J` -/
theorem dot_contract_Jform (p w y : Idx m₁ m₂ m₃ → F) :
    w ⬝ᵥ (contract Jform p *ᵥ y) = uvec p ⬝ᵥ (uvec w ⨯₃ uvec y) := by
  have hR : uvec p ⬝ᵥ (uvec w ⨯₃ uvec y) = ∑ b, y b * ∑ a, w a * ∑ c, p c * Jform c a b := by
    rw [uvec_eq_sum p, uvec_eq_sum w, uvec_eq_sum y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_dotProduct,
      dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp only [Jform_eq]
  rw [hR]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

theorem contract_Jform_of_mem {x : Idx m₁ m₂ m₃ → F} (hx : x ∈ zeroSum) :
    contract Jform x = 0 := by
  ext v w
  have h := dot_contract_Jform x (Pi.single v 1) (Pi.single w 1)
  rw [uvec_of_mem hx, zero_dotProduct] at h
  simpa [mulVec_single, single_dotProduct] using h

/-- a matrix rank is the dimension minus that of the radical of its bilinear form -/
theorem rank_eq_sub_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    A.rank = Fintype.card ι - finrank F (LinearMap.BilinForm.orthogonal (Matrix.toBilin' A) ⊤) := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hk : LinearMap.BilinForm.orthogonal (Matrix.toBilin' A) ⊤ = LinearMap.ker A.mulVecLin := by
    ext y
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, true_implies,
      Matrix.toBilin'_apply', LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h; funext i; simpa [single_dotProduct] using h (Pi.single i 1)
    · intro h w; rw [h, dotProduct_zero]
  rw [hk, ← finrank_range_mulVecLin]
  simp only [Module.finrank_fintype_fun_eq_card] at h
  omega

theorem restrictRad_eq (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F)
    (W : Submodule F (Idx m₁ m₂ m₃ → F)) :
    restrictRad M W = W ⊓ LinearMap.BilinForm.orthogonal (Matrix.toBilin' M) W := by
  ext y
  simp [restrictRad, LinearMap.BilinForm.mem_orthogonal_iff, Matrix.toBilin'_apply']

theorem finrank_map_add_inf_ker {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (H : Submodule F V) :
    finrank F (H.map f) + finrank F (H ⊓ LinearMap.ker f : Submodule F V) = finrank F H := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict H)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end Circle
