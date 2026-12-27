import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.LinearCombination

/-!
# QA/Kappa — the kernel step of `lem:w3-kappa` (w3second.tex l.317–347)

* `ker_J_iff`: for `f = (f₁, f₂, f₃) : D → L³` onto, and `J_f(a, b, c) = f(a) · (f(b) × f(c))` (the alternating
  extension of `f₁ f₂ f₃`), `h` is in the kernel of `ι_x J_f` iff `f(x) × f(h) = 0`, i.e.
  `f_i(x) f_j(h) = f_j(x) f_i(h)` for all `i, j`.
* `eq_smul_of_forall_dual`: lists in two different blocks carry independent covectors.  If
  `φ(a) ψ(h') = ψ(a') φ(h)` for all covectors `φ` on `V` and `ψ` on `W`, and `a, a' ≠ 0`, then
  `(h, h') = c (a, a')`.
* `eq_smul_of_forall_dual_same`: two lists in one block carry the same covector (after the identification
  `T_ij`).  If `φ(a) φ(v) = φ(u) φ(b)` for all covectors `φ` and `a, b` are independent, then `(u, v) = c (a, b)`
  (the source uses unique factorization in the symmetric square; polarization suffices, over any field).
-/

open Matrix

open Module

namespace QA

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem ker_J_iff {L D : Type*} [Field L] [AddCommGroup D] [Module L D] (f : D →ₗ[L] (Fin 3 → L))
    (hf : Function.Surjective f) (x h : D) :
    (∀ c : D, f x ⬝ᵥ (f h ⨯₃ f c) = 0) ↔ f x ⨯₃ f h = 0 := by
  have key : ∀ c : D, f x ⬝ᵥ (f h ⨯₃ f c) = f c ⬝ᵥ (f x ⨯₃ f h) := fun c => by
    rw [triple_product_permutation, triple_product_permutation]
  constructor
  · intro H
    funext i
    obtain ⟨c, hc⟩ := hf (Pi.single i 1)
    have := H c
    rw [key, hc, single_dotProduct, one_mul] at this
    simpa using this
  · intro H c
    rw [key, H, dotProduct_zero]

theorem exists_dual_eq_one {v : V} (hv : v ≠ 0) : ∃ φ : Dual K V, φ v = 1 := by
  have : ¬ ∀ φ : Dual K V, φ v = 0 := fun H => hv ((forall_dual_apply_eq_zero_iff K v).1 H)
  push Not at this
  obtain ⟨φ, hφ⟩ := this
  exact ⟨(φ v)⁻¹ • φ, by simp [hφ]⟩

theorem eq_smul_of_forall_dual {a h : V} {a' h' : W} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (H : ∀ (φ : Dual K V) (ψ : Dual K W), φ a * ψ h' = ψ a' * φ h) :
    ∃ c : K, h = c • a ∧ h' = c • a' := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_dual_eq_one (K := K) ha'
  obtain ⟨φ₀, hφ₀⟩ := exists_dual_eq_one (K := K) ha
  refine ⟨ψ₀ h', ?_, ?_⟩
  · rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff K]
    intro φ
    have := H φ ψ₀
    rw [hψ₀, one_mul] at this
    simp [← this, mul_comm]
  · have hc : φ₀ h = ψ₀ h' := by have := H φ₀ ψ₀; rw [hψ₀, hφ₀] at this; simpa using this.symm
    rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff K]
    intro ψ
    have := H φ₀ ψ
    rw [hφ₀, one_mul, hc] at this
    simp [this, mul_comm]

theorem exists_dual_one_zero {a b : V} (hab : ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    ∃ α : Dual K V, α a = 1 ∧ α b = 0 := by
  have ha : a ∉ K ∙ b := by
    intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
    have := (hab 1 (-t) (by rw [← ht]; simp)).1
    exact one_ne_zero this
  obtain ⟨f, hf, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hb : f b = 0 := by
    have : f b ∈ (K ∙ b).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self b)
    rwa [hfp, Submodule.mem_bot] at this
  exact ⟨(f a)⁻¹ • f, by simp [hf], by simp [hb]⟩

theorem eq_smul_of_forall_dual_same {a b u v : V} (hab : LinearIndependent K ![a, b])
    (H : ∀ φ : Dual K V, φ a * φ v = φ u * φ b) : ∃ c : K, u = c • a ∧ v = c • b := by
  rw [LinearIndependent.pair_iff] at hab
  obtain ⟨α, hαa, hαb⟩ := exists_dual_one_zero hab
  obtain ⟨β, hβb, hβa⟩ := exists_dual_one_zero (a := b) (b := a) (fun s t h => by
    rw [add_comm] at h; exact (hab t s h).symm)
  have P : ∀ φ ψ : Dual K V, φ a * ψ v + ψ a * φ v = φ u * ψ b + ψ u * φ b := fun φ ψ => by
    have h1 := H (φ + ψ); have h2 := H φ; have h3 := H ψ
    simp only [LinearMap.add_apply] at h1
    linear_combination h1 - h2 - h3
  have hβu : β u = 0 := by have := H β; rw [hβa, hβb] at this; simpa using this.symm
  have hαv : α v = 0 := by have := H α; rw [hαa, hαb] at this; simpa using this
  have hc : β v = α u := by have := P α β; rw [hαa, hαb, hβa, hβb] at this; simpa using this
  refine ⟨α u, ?_, ?_⟩
  · rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff K]
    intro φ
    have := P φ β
    rw [hβa, hβb, hβu, hc] at this
    simp only [map_sub, map_smul, smul_eq_mul]
    linear_combination -this
  · rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff K]
    intro φ
    have := P φ α
    rw [hαa, hαb, hαv] at this
    simp only [map_sub, map_smul, smul_eq_mul]
    linear_combination this

end QA
