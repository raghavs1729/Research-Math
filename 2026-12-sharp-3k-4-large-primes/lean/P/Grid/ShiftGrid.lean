import P.Grid.EvalSpace
import P.Grid.Coef

/-!
# Grid/ShiftGrid — the grid half of B2.14 (gradientoverlap.md l.278–290)

Require the coefficient of each extension `Y_l^f` at the last digit of every run of `X₀ l` to vanish
(`shiftable`, codimension at most `Σ_l #ends_l` in `P`). Multiplying by the character `χ₁ = ζ^s`
then shifts every digit sequence by one inside its digit set, so `χ₁ f` is again a multiplier, with
extensions `χ₁ Y_l^f` and evaluations `ζ^s u_s(f)` on the run.
-/

open Finset Module

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q] (R : ℕ)

/-- digits that end a run -/
def ends (X0 : Finset (ZMod Q)) : Finset (ZMod Q) := X0.filter fun u => u + 1 ∉ X0

/-- **shift inside the digit set** -/
theorem chi_one_mul_mem (X0 : Finset (ZMod Q)) {Y : ZMod Q → ℂ} (hY : Y ∈ Vspace Q X0)
    (hend : ∀ u ∈ ends Q X0, coefL Q u Y = 0) : chi Q 1 * Y ∈ Vspace Q X0 := by
  obtain ⟨hsum, hout⟩ := eq_sum_coef Q X0 hY
  rw [hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun u _ => ?_
  rw [mul_smul_comm, chi_mul, add_comm]
  by_cases hu : u ∈ X0
  · by_cases hu1 : u + 1 ∈ X0
    · exact Submodule.smul_mem _ _ (chi_mem_Vspace Q X0 _ hu1)
    · rw [hend u (mem_filter.2 ⟨hu, hu1⟩), zero_smul]; exact Submodule.zero_mem _
  · rw [hout u hu, zero_smul]; exact Submodule.zero_mem _

variable (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)

/-- the extension as a linear map on `P` -/
def extL (hR : ∀ l, R + (X0 l).card ≤ Q) (l : Fin 3) :
    multipliers Q R X0 x →ₗ[ℂ] (ZMod Q → ℂ) where
  toFun f := extOf Q R X0 x l f.1
  map_add' f g := isExt_unique Q R X0 x hR (extOf_spec Q R X0 x (add_mem f.2 g.2) l)
    ⟨add_mem (extOf_spec Q R X0 x f.2 l).1 (extOf_spec Q R X0 x g.2 l).1, fun t ht => by
      simp [(extOf_spec Q R X0 x f.2 l).2 t ht, (extOf_spec Q R X0 x g.2 l).2 t ht, add_mul]⟩
  map_smul' c f := isExt_unique Q R X0 x hR
    (extOf_spec Q R X0 x (Submodule.smul_mem _ c f.2) l)
    ⟨Submodule.smul_mem _ c (extOf_spec Q R X0 x f.2 l).1, fun t ht => by
      simp [(extOf_spec Q R X0 x f.2 l).2 t ht, mul_assoc]⟩

/-- the end-coefficient map -/
def endMap (hR : ∀ l, R + (X0 l).card ≤ Q) :
    multipliers Q R X0 x →ₗ[ℂ] ((Σ l : Fin 3, ends Q (X0 l)) → ℂ) :=
  LinearMap.pi fun p => (coefL Q p.2.1).comp (extL Q R X0 x hR p.1)

/-- the shiftable multipliers -/
abbrev shiftable (hR : ∀ l, R + (X0 l).card ≤ Q) : Submodule ℂ (multipliers Q R X0 x) :=
  LinearMap.ker (endMap Q R X0 x hR)

theorem finrank_shiftable (hR : ∀ l, R + (X0 l).card ≤ Q) :
    finrank ℂ (multipliers Q R X0 x) ≤
      finrank ℂ (shiftable Q R X0 x hR) + ∑ l, (ends Q (X0 l)).card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (endMap Q R X0 x hR)
  have h1 := Submodule.finrank_le (LinearMap.range (endMap Q R X0 x hR))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at h1
  simp only [Fintype.card_coe] at h1
  have e : finrank ℂ (shiftable Q R X0 x hR) = finrank ℂ (LinearMap.ker (endMap Q R X0 x hR)) := rfl
  omega

/-- **the shift of a shiftable multiplier is a multiplier** -/
theorem shift_mem (hR : ∀ l, R + (X0 l).card ≤ Q) (f : shiftable Q R X0 x hR) :
    chi Q 1 * f.1.1 ∈ multipliers Q R X0 x ∧
      ∀ l, extOf Q R X0 x l (chi Q 1 * f.1.1) = chi Q 1 * extOf Q R X0 x l f.1.1 := by
  have hend : ∀ l, ∀ u ∈ ends Q (X0 l), coefL Q u (extOf Q R X0 x l f.1.1) = 0 := by
    intro l u hu
    have := congrFun (LinearMap.mem_ker.1 f.2) ⟨l, u, hu⟩
    simpa [endMap, extL] using this
  have hext : ∀ l, IsExt Q R X0 x l (chi Q 1 * f.1.1) (chi Q 1 * extOf Q R X0 x l f.1.1) :=
    fun l => ⟨chi_one_mul_mem Q (X0 l) (extOf_spec Q R X0 x f.1.2 l).1 (hend l), fun t ht => by
      simp only [Pi.mul_apply, (extOf_spec Q R X0 x f.1.2 l).2 t ht]; ring⟩
  have hmem : chi Q 1 * f.1.1 ∈ multipliers Q R X0 x :=
    ⟨fun s hs => by simp [f.1.2.1 s hs], fun l => ⟨_, (hext l).1, fun t ht => ((hext l).2 t ht).symm⟩⟩
  exact ⟨hmem, fun l => isExt_unique Q R X0 x hR (extOf_spec Q R X0 x hmem l) (hext l)⟩

end Circle.Grid
