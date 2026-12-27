import P.S3.PolarIIGeneric

/-!
# S3/PolarIIEps — the section fields at `T = τ`

`ε : ℂ(T,x) → Ω` (PolarIIOmega1) applied to `p(T,x) = (G(T)ᵀ)⁻¹ x` (`pOfX`) gives a solution of
`G_l(τ)ᵀ P_l = ι(x_l)` on every list (`eps_pOfX`; `det G ≠ 0` from `det_Gx`, `Del_simple`), and to a section field
`fieldX c` gives `Σ_u c_{a,u}(P) τ^u` (`eps_fieldX`).
-/

open MvPolynomial Circle Finset
open Circle.Trio (KT varT varX)
open scoped Matrix

noncomputable section

namespace S3.PII

open PV PI S3.Orb

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)

theorem eps_aeval {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (v : Idx m₁ m₂ m₃ → KT m₁ m₂ m₃)
    (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : eps Q hτ (aeval v f) = aeval (fun a => eps Q hτ (v a)) f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [aeval_C, aeval_C, eps_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p a hp => rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]

theorem eps_Gmat_same {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) {a' a : Idx m₁ m₂ m₃} (h : listOf a' = listOf a) :
    eps Q hτ (T.Gmat Q IK.cl a' a) = ∑ u ∈ T.digitsOfArc Q IK.cl a, cΩ (gam T Q a' a u) * τ ^ u := by
  rw [Trio.Gmat, if_pos h, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul, eps_C, map_zpow₀, eps_varT, gam]

theorem eps_Gmat_ne {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) {a' a : Idx m₁ m₂ m₃} (h : listOf a' ≠ listOf a) :
    eps Q hτ (T.Gmat Q IK.cl a' a) = 0 := by
  rw [Trio.Gmat, if_neg h, map_zero]

theorem det_Gx_ne (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {n : ℕ} {l : Fin 3}
    (hn : n + Fintype.card (Al m₁ m₂ m₃ l) < (T.digitsOfList Q IK.cl l).card)
    {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) : (Gx T Q τ l).det ≠ 0 := by
  obtain ⟨D', hDel, hD'⟩ := Del_simple T Q hne hn
  have hτv := tau_val Q hτn
  have hτ0 : τ ≠ 0 := fun h => by rw [h, map_zero] at hτv; exact zero_ne_one hτv
  rw [det_Gx T Q hτ0 l, hDel, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ hτ0) (mul_ne_zero (tau_ne Q hτ) ?_)
  have := val_eq_one_of_cong (val_cΩ_ne hD') (poly_cong Q hτn D')
  intro h; rw [h, map_zero] at this; exact zero_ne_one this

theorem sum_list_restrict {M : Type*} [AddCommMonoid M] (l : Fin 3) (f : Idx m₁ m₂ m₃ → M)
    (hf : ∀ x, listOf x ≠ l → f x = 0) : ∑ x, f x = ∑ a : Al m₁ m₂ m₃ l, f a.1 := by
  classical
  rw [← Finset.sum_subset (filter_subset (fun x => listOf x = l) univ) (fun x _ hx => hf x (by simpa using hx))]
  exact Finset.sum_subtype _ (by simp) f

/-- **`ε(p(T,x))` solves the input equations at `τ`** -/
theorem eps_pOfX (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {n : ℕ}
    (hn : ∀ l, n + Fintype.card (Al m₁ m₂ m₃ l) < (T.digitsOfList Q IK.cl l).card)
    {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) (l : Fin 3) (a : Al m₁ m₂ m₃ l) :
    ∑ a' : Al m₁ m₂ m₃ l, Gx T Q τ l a' a * eps Q hτ (T.pOfX Q IK.cl a'.1) = φ (xsE a.1) := by
  classical
  set G := T.Gmat Q IK.cl
  -- `det G ≠ 0`
  have hG : G.transpose.det ≠ 0 := by
    intro h0
    obtain ⟨q, hq0, hq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨a₁, ha₁⟩ := Function.ne_iff.1 hq0
    set l₁ := listOf a₁
    have hsub : (Gx T Q τ l₁).transpose *ᵥ (fun b : Al m₁ m₂ m₃ l₁ => eps Q hτ (q b.1)) = 0 := by
      funext b
      have := congrArg (eps Q hτ) (congrFun hq b.1)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul, Pi.zero_apply,
        map_zero] at this
      rw [sum_list_restrict l₁ _ (fun x hx => by
        rw [eps_Gmat_ne T Q hτ (fun e => hx (e.trans b.2)), zero_mul])] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      rw [← this]
      refine sum_congr rfl fun a' _ => ?_
      rw [eps_Gmat_same T Q hτ (a'.2.trans b.2.symm)]; rfl
    have hdet : (Gx T Q τ l₁).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]; exact det_Gx_ne T Q hne (hn l₁) hτ hτn
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet hsub
    have h1 := congrFun this ⟨a₁, rfl⟩
    simp only [Pi.zero_apply, map_eq_zero_iff _ (eps Q hτ).injective] at h1
    exact ha₁ h1
  -- `Gᵀ p = x`
  have hGp : G.transpose *ᵥ T.pOfX Q IK.cl = varX := by
    rw [Trio.pOfX, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG), Matrix.one_mulVec]
  have := congrArg (eps Q hτ) (congrFun hGp a.1)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul, eps_varX] at this
  rw [sum_list_restrict l _ (fun x hx => by
    rw [eps_Gmat_ne T Q hτ (fun e => hx (e.trans a.2)), zero_mul])] at this
  rw [← this]
  refine sum_congr rfl fun a' _ => ?_
  rw [eps_Gmat_same T Q hτ (a'.2.trans a.2.symm)]; rfl

theorem eps_fieldX {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (a : Idx m₁ m₂ m₃) :
    eps Q hτ (T.fieldX Q IK.cl c a) =
      ∑ u ∈ T.digitsOfArc Q IK.cl a, aeval (fun b => eps Q hτ (T.pOfX Q IK.cl b)) (c a u) * τ ^ u := by
  rw [Trio.fieldX, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul, eps_aeval, map_zpow₀, eps_varT]

end S3.PII
