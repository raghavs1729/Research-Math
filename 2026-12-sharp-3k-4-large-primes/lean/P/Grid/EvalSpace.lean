import P.Grid.Derivative
import P.Grid.OverlapCore

/-!
# Grid/EvalSpace — `dim W_X = |X₀| − R` and `dim U ≥ dim P − dim W` (gradientoverlap.md l.250–252)

* `finrank_Wspace_le`: the `R` run conditions are independent on `V_X` (consecutive Vandermonde on
  the characters), so `dim W_X ≤ |X₀| − R`.
* `evalVec_eq`: `evalVec` is the evaluation of the (unique) extension `extOf`.
* `finrank_multipliers_le`: if `x_l` does not vanish on `Ω`, the multipliers whose `l`-extension
  vanishes on the run embed into `W_l`, so `dim P ≤ dim U + dim W_l` with `U = evalSpace … l`.
-/

open Finset Module

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q] (R : ℕ)

/-- the run conditions on `V_X` -/
def runEval (X0 : Finset (ZMod Q)) : Vspace Q X0 →ₗ[ℂ] (Fin R → ℂ) where
  toFun f k := f.1 (sk Q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem runEval_surjective (hRQ : R < Q) (X0 : Finset (ZMod Q)) (hR : R ≤ X0.card) :
    Function.Surjective (runEval Q R X0) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ LinearMap.range (runEval Q R X0) := by
    by_contra h; push_neg at h; exact hne (eq_top_iff.2 fun y _ => h y)
  obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have hrep : ∀ z : Fin R → ℂ, φ z = ∑ k, z k * φ (fun j => if k = j then 1 else 0) := by
    intro z; rw [LinearMap.pi_apply_eq_sum_univ φ z]; simp [smul_eq_mul]
  have hzero := run_chars_indep Q R X0 hR (fun k => φ (fun j => if k = j then 1 else 0)) (by
    intro u hu
    have h1 : φ (runEval Q R X0 ⟨chi Q u, chi_mem_Vspace Q X0 u hu⟩) = 0 := by
      have hm : φ (runEval Q R X0 ⟨chi Q u, chi_mem_Vspace Q X0 u hu⟩) ∈
          Submodule.map φ (LinearMap.range (runEval Q R X0)) :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      rw [hφ] at hm
      exact (Submodule.mem_bot ℂ).1 hm
    rw [hrep] at h1
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
    simp only [runEval, LinearMap.coe_mk, AddHom.coe_mk, chi, sk_val Q hRQ]
    ring)
  apply hφy
  rw [hrep]
  simp [hzero]

theorem finrank_Wspace_le (hRQ : R < Q) (X0 : Finset (ZMod Q)) (hR : R ≤ X0.card) :
    finrank ℂ (Wspace Q X0 R) + R ≤ X0.card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (runEval Q R X0)
  rw [LinearMap.range_eq_top.2 (runEval_surjective Q R hRQ X0 hR), finrank_top,
    Module.finrank_fin_fun, finrank_Vspace] at hrn
  -- `W` embeds into the kernel
  let ι : Wspace Q X0 R →ₗ[ℂ] LinearMap.ker (runEval Q R X0) :=
    { toFun := fun w => ⟨⟨w.1, w.2.1⟩, by
        rw [LinearMap.mem_ker]; funext k
        exact w.2.2 (sk Q k) (by
          rw [Srun, Set.mem_setOf_eq, sk_val Q hRQ]; omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun a b h => by
    have := congrArg (fun z => (z.1.1 : ZMod Q → ℂ)) h
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hι
  omega

variable (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)

theorem evalVec_eq (hR : ∀ l, R + (X0 l).card ≤ Q) {f : ZMod Q → ℂ}
    (hf : f ∈ multipliers Q R X0 x) (l : Fin 3) :
    evalVec Q R X0 x l f = fun s => extOf Q R X0 x l f s.1 := by
  have h := exists_isExt Q R X0 x hf l
  unfold evalVec
  rw [dif_pos h]
  funext s
  rw [isExt_unique Q R X0 x hR h.choose_spec (extOf_spec Q R X0 x hf l)]

/-- `evalVec` as a linear map on `P` -/
def evalL (hR : ∀ l, R + (X0 l).card ≤ Q) (l : Fin 3) :
    multipliers Q R X0 x →ₗ[ℂ] (Srun Q R → ℂ) where
  toFun f s := evalExt Q R X0 x hR l s.1 f
  map_add' f g := by funext s; simp
  map_smul' c f := by funext s; simp

theorem range_evalL (hR : ∀ l, R + (X0 l).card ≤ Q) (l : Fin 3) :
    LinearMap.range (evalL Q R X0 x hR l) = evalSpace Q R X0 x l := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    refine ⟨f.1, f.2, ?_⟩
    rw [evalVec_eq Q R X0 x hR f.2]
    rfl
  · rw [evalSpace, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    rw [evalVec_eq Q R X0 x hR hf]
    rfl

/-- **`dim P ≤ dim U + dim W_l`** when `x_l` does not vanish on `Ω` -/
theorem finrank_multipliers_le (hR : ∀ l, R + (X0 l).card ≤ Q) (l : Fin 3)
    (hx0 : ∀ s ∈ Omega Q R, x l s ≠ 0) :
    finrank ℂ (multipliers Q R X0 x) ≤
      finrank ℂ (evalSpace Q R X0 x l) + finrank ℂ (Wspace Q (X0 l) R) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalL Q R X0 x hR l)
  rw [range_evalL] at hrn
  let κ : LinearMap.ker (evalL Q R X0 x hR l) →ₗ[ℂ] Wspace Q (X0 l) R :=
    { toFun := fun f => ⟨extOf Q R X0 x l f.1.1, (extOf_spec Q R X0 x f.1.2 l).1, fun s hs => by
        have := congrFun (LinearMap.mem_ker.1 f.2) ⟨s, hs⟩
        simpa [evalL, evalExt] using this⟩
      map_add' := fun f g => Subtype.ext (by
        have := (evalExt Q R X0 x hR l 0).map_add f.1 g.1
        funext t
        have e := isExt_unique Q R X0 x hR (extOf_spec Q R X0 x (add_mem f.1.2 g.1.2) l)
          ⟨add_mem (extOf_spec Q R X0 x f.1.2 l).1 (extOf_spec Q R X0 x g.1.2 l).1, fun t ht => by
            simp [(extOf_spec Q R X0 x f.1.2 l).2 t ht, (extOf_spec Q R X0 x g.1.2 l).2 t ht,
              add_mul]⟩
        simp [e])
      map_smul' := fun c f => Subtype.ext (by
        funext t
        have e := isExt_unique Q R X0 x hR
          (extOf_spec Q R X0 x (Submodule.smul_mem _ c f.1.2) l)
          ⟨Submodule.smul_mem _ c (extOf_spec Q R X0 x f.1.2 l).1, fun t ht => by
            simp [(extOf_spec Q R X0 x f.1.2 l).2 t ht, mul_assoc]⟩
        simp [e]) }
  have hκ : Function.Injective κ := by
    intro f g hfg
    have hY : extOf Q R X0 x l f.1.1 = extOf Q R X0 x l g.1.1 := congrArg Subtype.val hfg
    apply Subtype.ext; apply Subtype.ext
    funext t
    by_cases ht : t ∈ Omega Q R
    · have h1 := (extOf_spec Q R X0 x f.1.2 l).2 t ht
      have h2 := (extOf_spec Q R X0 x g.1.2 l).2 t ht
      rw [hY] at h1
      exact mul_right_cancel₀ (hx0 t ht) (h1.symm.trans h2)
    · have hs : t ∈ Srun Q R := by simpa [Omega] using ht
      rw [f.1.2.1 t hs, g.1.2.1 t hs]
  have := LinearMap.finrank_le_finrank_of_injective hκ
  omega

end Circle.Grid
