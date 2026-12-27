import Mathlib

/-!
# QC/QSLin — the change `P ↦ (v, t)` at a point of `𝒮` is invertible onto `E × ℂ³` (linear algebra)

`Γ` (the grid matrix at `ξ`, rows with list sums `0`) and `τ` (the derivative of the list sums) define
`Φ(P) = (PΓ, Pτ)`, injective by hypothesis, with image in `E × ℂ³`, `E` = vectors with all list sums `0`. By
dimension `Φ` is onto `E × ℂ³`: there are `μ`, `ν` with `Φ ∘ (μ, ν) = id` and `(μ, ν) ∘ Φ` = the projection
`w ↦ w − u(w) e` on the first factor, the identity on the second (`lem:w3-grid`(a), `w3-orbit.tex` l.200–201).
-/

namespace QSums

theorem proj_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (lst : ι → Fin 3) (hl : Function.Surjective lst)
    (e : ι → ℂ) (he : ∀ l, ∑ a ∈ Finset.univ.filter (fun a => lst a = l), e a = 1)
    (Γ : Matrix ι ι ℂ) (τ : Matrix ι (Fin 3) ℂ)
    (hΓ : ∀ a' l, ∑ a ∈ Finset.univ.filter (fun a => lst a = l), Γ a' a = 0)
    (hinj : ∀ n : ι → ℂ, (∀ a, ∑ a', n a' * Γ a' a = 0) → (∀ l, ∑ a', n a' * τ a' l = 0) → n = 0) :
    ∃ (μ : Matrix ι ι ℂ) (ν : Matrix ι (Fin 3) ℂ),
      (∀ b a', ∑ a, Γ b a * μ a' a + ∑ l, τ b l * ν a' l = if a' = b then 1 else 0) ∧
      (∀ a b, ∑ a', μ a' b * Γ a' a = (if a = b then 1 else 0) - (if lst a = lst b then e a else 0)) ∧
      (∀ a l, ∑ a', ν a' l * Γ a' a = 0) ∧
      (∀ b l, ∑ a', μ a' b * τ a' l = 0) ∧
      (∀ l l', ∑ a', ν a' l' * τ a' l = if l = l' then 1 else 0) := by
  classical
  let F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) × (Fin 3 → ℂ) :=
    (Matrix.vecMulLinear Γ).prod (Matrix.vecMulLinear τ)
  let G : (ι → ℂ) × (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x l => ∑ a ∈ Finset.univ.filter (fun a => lst a = l), x.1 a
      map_add' := by
        intro x y; funext l; simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x; funext l; simp [Finset.mul_sum] }
  have hF1 : ∀ n a, (F n).1 a = ∑ a', n a' * Γ a' a := by
    intro n a; simp [F, Matrix.vecMul, dotProduct]
  have hF2 : ∀ n l, (F n).2 l = ∑ a', n a' * τ a' l := by
    intro n l; simp [F, Matrix.vecMul, dotProduct]
  have hG : ∀ x l, G x l = ∑ a ∈ Finset.univ.filter (fun a => lst a = l), x.1 a := fun _ _ => rfl
  have hFinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    apply hinj n
    · intro a; rw [← hF1, hn]; rfl
    · intro l; rw [← hF2, hn]; rfl
  have hGsurj : Function.Surjective G := by
    intro c
    refine ⟨(fun a => e a * c (lst a), 0), ?_⟩
    funext l
    rw [hG]
    have : ∀ a ∈ Finset.univ.filter (fun a => lst a = l), e a * c (lst a) = e a * c l := by
      intro a ha
      rw [(Finset.mem_filter.1 ha).2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, he, one_mul]
  have hGF : ∀ n, G (F n) = 0 := by
    intro n; funext l
    rw [hG]
    simp only [hF1]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hΓ]
  have hrange : LinearMap.range F = LinearMap.ker G := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨n, rfl⟩
      exact hGF n
    · have h1 := LinearMap.finrank_range_of_inj hFinj
      have h2 := LinearMap.finrank_range_add_finrank_ker G
      rw [LinearMap.range_eq_top.2 hGsurj, finrank_top] at h2
      simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
      omega
  have hex : ∀ x, G x = 0 → ∃ n, F n = x := by
    intro x hx
    have : x ∈ LinearMap.range F := by rw [hrange]; exact hx
    exact this
  have h1 : ∀ b : ι, ∃ n, F n =
      ((fun a => (if a = b then 1 else 0) - (if lst a = lst b then e a else 0)), (0 : Fin 3 → ℂ)) := by
    intro b
    apply hex
    funext l
    rw [hG]
    simp only [Finset.sum_sub_distrib, Pi.zero_apply]
    rw [Finset.sum_ite_eq']
    by_cases h : lst b = l
    · subst h
      have : ∀ a ∈ Finset.univ.filter (fun a => lst a = lst b),
          (if lst a = lst b then e a else 0) = e a := by
        intro a ha
        simp [(Finset.mem_filter.1 ha).2]
      rw [Finset.sum_congr rfl this, he]
      simp
    · have : ∀ a ∈ Finset.univ.filter (fun a => lst a = l),
          (if lst a = lst b then e a else 0) = 0 := by
        intro a ha
        rw [(Finset.mem_filter.1 ha).2]
        simp only [ite_eq_right_iff]
        exact fun h' => absurd h'.symm h
      rw [Finset.sum_congr rfl this]
      simp [h]
  have h2 : ∀ l : Fin 3, ∃ n, F n = ((0 : ι → ℂ), (Pi.single l 1 : Fin 3 → ℂ)) := by
    intro l
    apply hex
    funext l'
    rw [hG]
    simp
  choose n1 hn1 using h1
  choose n2 hn2 using h2
  refine ⟨fun a' b => n1 b a', fun a' l => n2 l a', ?_, ?_, ?_, ?_, ?_⟩
  · intro b a'
    have key : (∑ a, Γ b a • n1 a + ∑ l, τ b l • n2 l) = Pi.single b 1 := by
      apply hFinj
      rw [map_add, map_sum, map_sum]
      simp only [map_smul, hn1, hn2]
      refine Prod.ext ?_ ?_
      · funext a0
        rw [hF1]
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        have hR : ∑ a', (Pi.single b 1 : ι → ℂ) a' * Γ a' a0 = Γ b a0 := by
          simp [Pi.single_apply]
        rw [hR]
        simp only [Finset.mem_univ, ite_true]
        rw [← Finset.sum_filter]
        rw [← Finset.sum_mul]
        have h3 := hΓ b (lst a0)
        have h4 : Finset.univ.filter (fun a => lst a0 = lst a)
            = Finset.univ.filter (fun a => lst a = lst a0) := by
          ext a; simp [eq_comm]
        rw [h4, h3]
        simp
      · funext l0
        rw [hF2]
        simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        simp [Pi.single_apply]
    have := congrFun key a'
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    exact this
  · intro a b
    rw [← hF1, hn1]
  · intro a l
    rw [← hF1, hn2]; rfl
  · intro b l
    rw [← hF2, hn1]; rfl
  · intro l l'
    rw [← hF2, hn2]
    simp [Pi.single_apply]

end QSums
