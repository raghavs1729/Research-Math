import P.S45.GalCanon

/-!
# S45/Canon — canonicity of `S` from uniqueness of conormals (Galois side)

the open item "`σ` fixes `ℓ` ⇒ `σ` fixes `S_ℓ`" (the hypothesis `hcan` of `mixed_mem_kzx`,
`canonical_of`, `mixed_rat_of`): "`S_λ` is intrinsic" (w2-a7.tex l.293). Here it is derived from the
exact minimal B4.3-type input **`ConormalUnique`: for `t ∈ Δ` and each list `i`, any two conormals of
`(t, i)` are proportional** (the image of list `i` in `K_t/H` is a line):

* `sval_unique` — two active forms of the same `t` have the same `S = ρ ∏ n_i(x_i)`: the conormals differ
  by scalars `c_i`, `Normalized` forces `ρ' ∏ c_i = ρ` at a point where `τ` does not vanish on
  `K_t × K_t × D`, and `S` scales by `∏ c_i`.
* `tau_nondeg` — that point exists when `d_t ≠ 0`: `x ∈ H ⊆ K_t`, some `z ∈ K_t \ H`, and
  `τ(x, z, e_v) = ±(ω z)_v ≠ 0` (alternation of `τ`).
* `hcan_of_unique` — `hcan` (conjugation carries `S_s` to `S_t`), via `ActiveForm.conj`.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- conormals of `(t, i)` are unique up to scalars -/
def ConormalUnique (ED : EigenData T) (t : Fin ED.n) : Prop :=
  ∀ i : Fin 3, ∀ n n' : Idx m₁ m₂ m₃ → 𝕂, IsConormal 𝕂 T ED.lam i t n → IsConormal 𝕂 T ED.lam i t n' →
    ∃ c : 𝕂, n' = c • n

/-- **two active forms of the same eigenform have the same `S`** -/
theorem sval_unique {t : Fin ED.n} (hU : ConormalUnique ED t)
    (hnd : ∃ h ∈ jointSpace 𝕂 T (ED.lam t), ∃ l ∈ jointSpace 𝕂 T (ED.lam t), ∃ p,
      tauF 𝕂 T h l p ≠ 0)
    (AF1 AF2 : ActiveForm ED Δ Dx t) :
    Sval 𝕂 T AF1.ρ AF1.nv = Sval 𝕂 T AF2.ρ AF2.nv := by
  choose c hc using fun i => hU i _ _ (AF1.conormal i) (AF2.conormal i)
  obtain ⟨h, hh, l, hl, p, hτ⟩ := hnd
  have e1 := AF1.normalized h hh l hl p
  have e2 := AF2.normalized h hh l hl p
  set M : Matrix (Fin 3) (Fin 3) 𝕂 := Matrix.of fun i j => ∑ v, AF1.nv i v * ![h, l, p] j v
  have hM2 : (Matrix.of fun i j : Fin 3 => ∑ v, AF2.nv i v * ![h, l, p] j v) =
      Matrix.of fun i j => c i * M i j := by
    ext i j
    simp only [M, Matrix.of_apply, hc i, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hdet : simpleForm 𝕂 AF2.ρ AF2.nv h l p = AF2.ρ * ((∏ i, c i) * M.det) := by
    rw [simpleForm, hM2, det_mul_column]
  have hρ : AF2.ρ * ∏ i, c i = AF1.ρ := by
    have h1 : simpleForm 𝕂 AF1.ρ AF1.nv h l p = AF1.ρ * M.det := rfl
    have hM0 : M.det ≠ 0 := by
      intro h0; apply hτ; rw [← e1, h1, h0, mul_zero]
    have : AF2.ρ * ((∏ i, c i) * M.det) = AF1.ρ * M.det := by rw [← hdet, ← h1, e1, e2]
    exact mul_right_cancel₀ hM0 (by rw [← this]; ring)
  simp only [Sval, hc, Pi.smul_apply, smul_eq_mul]
  rw [← hρ]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib]

theorem altExtend_swap13' {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u v w : Idx m₁ m₂ m₃) : altExtend g u v w = -altExtend g w v u := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [altExtend, neg_neg, neg_zero]

theorem altExtend_swap23' {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u v w : Idx m₁ m₂ m₃) : altExtend g u v w = -altExtend g u w v := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [altExtend, neg_neg, neg_zero]

/-- **`τ` does not vanish on `K_t × K_t × D`** when `d_t ≠ 0` -/
theorem tau_nondeg {t : Fin ED.n} (hd : ED.d t ≠ 0) :
    ∃ h ∈ jointSpace 𝕂 T (ED.lam t), ∃ l ∈ jointSpace 𝕂 T (ED.lam t), ∃ p, tauF 𝕂 T h l p ≠ 0 := by
  classical
  obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED t hd
  have hx : xF 𝕂 T ∈ kerF 𝕂 T := by
    show (contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T)).mulVec (xF 𝕂 T) = 0
    funext v
    set x := xF 𝕂 T
    set τ := T.tauZ (zF 𝕂 T)
    have hsw : ∀ u w, τ w v u = -τ u v w := fun u w => by
      simp only [τ, Trio.tauZ]; exact altExtend_swap13' _ w v u
    have e1 : ∑ w, (∑ u, x u * τ u v w) * x w = ∑ w, ∑ u, x u * x w * τ u v w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
    have e2 : ∑ w, ∑ u, x u * x w * τ u v w = -∑ w, ∑ u, x u * x w * τ u v w := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hsw w u]; ring
    have h2 : (2 : 𝕂) * ∑ w, ∑ u, x u * x w * τ u v w = 0 := by linear_combination e2
    have h3 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [← e1] at h3
    simpa [Matrix.mulVec, dotProduct, contract] using h3
  have hxK : xF 𝕂 T ∈ jointSpace 𝕂 T (ED.lam t) := ker_le_joint ED t hx
  -- `ω z ≠ 0`
  have hωz : (contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T)).mulVec z ≠ 0 := hz0
  obtain ⟨v, hv⟩ : ∃ v, (contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T)).mulVec z v ≠ 0 := by
    by_contra hall; push_neg at hall; exact hωz (funext hall)
  refine ⟨xF 𝕂 T, hxK, z, hz, Pi.single v 1, fun h0 => hv ?_⟩
  have e : tauF 𝕂 T (xF 𝕂 T) z (Pi.single v 1) =
      -(contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T)).mulVec z v := by
    simp only [tauF, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.mulVec, dotProduct, contract,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show T.tauZ (zF 𝕂 T) i j v = -T.tauZ (zF 𝕂 T) i v j by
      simp only [Trio.tauZ]; exact altExtend_swap23' _ i j v]
    ring
  rw [e] at h0; exact neg_eq_zero.1 h0

/-- **`hcan` from unique conormals** -/
theorem hcan_of_unique (hDx : PdExt Dx) (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    (hU : ∀ t ∈ Δ, ConormalUnique ED t) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) :
    ∀ (σ : Gal m₁ m₂ m₃) (s t : Δ), Conj ED σ s t →
      σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF t).ρ (AF t).nv := by
  intro σ s t hst
  have hσS : σ (Sval 𝕂 T (AF s).ρ (AF s).nv) =
      Sval 𝕂 T ((AF s).conj hDx hcl σ hst).ρ ((AF s).conj hDx hcl σ hst).nv := by
    simp only [Sval, map_mul, map_prod, map_sum, ActiveForm.conj, act, xF, AlgEquiv.commutes]
  rw [hσS]
  exact sval_unique (hU t t.2) (tau_nondeg (hd t t.2)) _ _

end S45

end Circle
