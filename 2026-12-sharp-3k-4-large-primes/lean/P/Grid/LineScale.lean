import P.Grid.LineAlg

/-!
# Grid/LineScale — homogeneity of the residual vector (gradientoverlap.md l.166–172)

"Scaling each list of `v, p` by an independent constant scales the projection in the same way."
With `Λ` the scaling by `λ_l` on list `l`, `ι_{Λv} S = (λ₀λ₁λ₂) Λ⁻¹ (ι_v S) Λ⁻¹` (`S` lives on triples of
distinct lists), so `K₀` moves by `Λ`, `j = 0` is preserved, and the residual vector becomes `λ ∘ κ`
(`kappa_scale`): `κ_l` is homogeneous of degree one in the data of list `l` and of degree zero in
the data of the other lists. (Separation, i.e. independence of the other lists, is not implied.)
-/

open Matrix Module Finset

noncomputable section

namespace Circle.Grid

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

/-- scaling by `λ_l` on list `l` -/
def lscale (ls : Fin 3 → F) (x : Idx m₁ m₂ m₃ → F) : Idx m₁ m₂ m₃ → F :=
  fun a => ls (listOf a) * x a

theorem uvec_lscale (ls : Fin 3 → F) (x : Idx m₁ m₂ m₃ → F) (l : Fin 3) :
    uvec (lscale ls x) l = ls l * uvec x l := by
  rw [uvec_apply, uvec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [lscale, (Finset.mem_filter.1 ha).2]

theorem lscale_mem (ls : Fin 3 → F) {x : Idx m₁ m₂ m₃ → F} (hx : x ∈ (zeroSum : Submodule F _)) :
    lscale ls x ∈ (zeroSum : Submodule F _) := by
  apply mem_zeroSum_of_uvec
  funext l
  rw [uvec_lscale, uvec_of_mem hx]
  simp

theorem lscale_lscale (ls ms : Fin 3 → F) (x : Idx m₁ m₂ m₃ → F) :
    lscale ls (lscale ms x) = lscale (ls * ms) x := by
  funext a; simp only [lscale, Pi.mul_apply]; ring

theorem lscale_one (x : Idx m₁ m₂ m₃ → F) : lscale (1 : Fin 3 → F) x = x := by
  funext a; simp [lscale]

/-- `altExtend` is supported on triples of distinct lists -/
theorem altExtend_ne_zero_lists (g : Fin m₁ → Fin m₂ → Fin m₃ → F) {u a b : Idx m₁ m₂ m₃}
    (h : altExtend g u a b ≠ 0) (ls : Fin 3 → F) :
    ls (listOf u) * ls (listOf a) * ls (listOf b) = ls 0 * ls 1 * ls 2 := by
  rcases u with u | u | u <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    first | (exact absurd rfl h) | (simp only [listOf]; done) | (simp only [listOf]; ring)

/-- `ι_{Λv} S = (Πλ) Λ⁻¹ ι_v S Λ⁻¹`, as a bilinear identity -/
theorem dot_contract_lscale (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (ls : Fin 3 → F)
    (hl : ∀ l, ls l ≠ 0) (v x y : Idx m₁ m₂ m₃ → F) :
    x ⬝ᵥ (contract (altExtend g) (lscale ls v) *ᵥ y) =
      (ls 0 * ls 1 * ls 2) * (lscale ls⁻¹ x ⬝ᵥ (contract (altExtend g) v *ᵥ lscale ls⁻¹ y)) := by
  simp only [dotProduct, mulVec, contract, lscale, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun u _ => ?_
  by_cases h : altExtend g u a b = 0
  · simp [h]
  · have e := altExtend_ne_zero_lists g h ls
    have h0 := hl (listOf a)
    have h1 := hl (listOf b)
    simp only [Pi.inv_apply]
    field_simp
    linear_combination (x a * v u * y b) * e

theorem InK0_lscale (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (ls : Fin 3 → F) (hl : ∀ l, ls l ≠ 0)
    (v y : Idx m₁ m₂ m₃ → F) :
    InK0 (contract (altExtend g) (lscale ls v)) (lscale ls y) ↔
      InK0 (contract (altExtend g) v) y := by
  have hinv : ∀ z : Idx m₁ m₂ m₃ → F, lscale ls⁻¹ (lscale ls z) = z := fun z => by
    rw [lscale_lscale]
    convert lscale_one z
    funext l; simp [hl l]
  constructor
  · intro h e he
    have := h (lscale ls e) (lscale_mem _ he)
    rw [dot_contract_lscale g ls hl, hinv, hinv] at this
    have hp : ls 0 * ls 1 * ls 2 ≠ 0 := by simp [hl]
    exact (mul_eq_zero.1 this).resolve_left hp
  · intro h e he
    rw [dot_contract_lscale g ls hl, hinv, h _ (lscale_mem _ he), mul_zero]

/-- `j = 0` is preserved by list scalings -/
theorem JZero_lscale (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (ls : Fin 3 → F) (hl : ∀ l, ls l ≠ 0)
    (v : Idx m₁ m₂ m₃ → F) (hj : JZero (contract (altExtend g) v)) :
    JZero (contract (altExtend g) (lscale ls v)) := by
  have hl' : ∀ l, ls⁻¹ l ≠ 0 := fun l => by simp [hl l]
  have hinv : ∀ z : Idx m₁ m₂ m₃ → F, lscale ls (lscale ls⁻¹ z) = z := fun z => by
    rw [lscale_lscale]
    convert lscale_one z
    funext l; simp [hl l]
  intro h hE hK
  rw [← hinv h] at hK
  have hK' := (InK0_lscale g ls hl v _).1 hK
  have h0 := hj _ (lscale_mem _ hE) hK'
  apply mulVec_eq_zero_of_dot
  intro x
  rw [dot_contract_lscale g ls hl, h0, dotProduct_zero, mul_zero]

/-- the cross-product identity behind the scaling -/
theorem cross_scale (ls κ s t : Fin 3 → F) (hl : ∀ l, ls l ≠ 0) :
    (ls 0 * ls 1 * ls 2) * ((ls⁻¹ * s) ⬝ᵥ (κ ⨯₃ (ls⁻¹ * t))) = s ⬝ᵥ ((ls * κ) ⨯₃ t) := by
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.mul_apply, Pi.inv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  field_simp

/-- **homogeneity of the residual vector**: `κ(Λv) = λ ∘ κ(v)` -/
theorem kappa_scale (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (ls : Fin 3 → F) (hl : ∀ l, ls l ≠ 0)
    (v : Idx m₁ m₂ m₃ → F) (κ : Fin 3 → F)
    (hκ : ∀ y, InK0 (contract (altExtend g) v) y → ∀ x,
      x ⬝ᵥ (contract (altExtend g) v *ᵥ y) = uvec x ⬝ᵥ (κ ⨯₃ uvec y)) :
    ∀ y, InK0 (contract (altExtend g) (lscale ls v)) y → ∀ x,
      x ⬝ᵥ (contract (altExtend g) (lscale ls v) *ᵥ y) = uvec x ⬝ᵥ ((ls * κ) ⨯₃ uvec y) := by
  have hinv : ∀ z : Idx m₁ m₂ m₃ → F, lscale ls (lscale ls⁻¹ z) = z := fun z => by
    rw [lscale_lscale]
    convert lscale_one z
    funext l; simp [hl l]
  intro y hy x
  rw [← hinv y] at hy
  have hy' := (InK0_lscale g ls hl v _).1 hy
  rw [dot_contract_lscale g ls hl, hκ _ hy', ← cross_scale ls κ (uvec x) (uvec y) hl]
  congr 2
  · funext l; rw [uvec_lscale]; rfl
  · congr 1; funext l; rw [uvec_lscale]; rfl

end Circle.Grid
