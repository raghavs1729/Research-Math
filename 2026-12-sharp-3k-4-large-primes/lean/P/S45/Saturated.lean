import P.S45.PoleInertia
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# S45/Saturated — "`d_iD` kills the reduced `G`" in form `≤ expNeg 1`

The source (mixednorm.md l.48–54, 104; activelog.md) says `d_iD` *kills the specialization of the
saturated space* `G`: `v(d_iD(g)) < 1` for regular `g ∈ G`. `poleOrder` (ii), `ramification`
(ii) and the hypothesis `htan` of `tangentDivisor` ask for `v(d_iD(g)) ≤ expNeg 1`. Over `K̄` these differ
(a regular `g` may give the value `expNeg (1/2)`); they agree when `G` is spanned by vectors over
`ℂ(z,x)` with regular entries and a unit maximal minor (a *saturated rational basis*; `G` is rational by
invariance under conjugation, mixednorm.md l.54). Then (Cramer) every regular `g ∈ G` has regular
coefficients, and the values of `v` on `ℂ(z,x)` are integral powers.

* `IF.det_le_one`, `IF.coeff_le_one` (Cramer with a unit determinant), `IF.span_bound` — abstract.
* `v_algebraMap_eq` — `v` on `ℂ(z,x)` takes values `expNeg k`, `k ∈ ℤ`; `v_kzx_le_expNeg_one`.
* `kills_le_expNeg` — from `v < 1` on a saturated rational spanning family to `≤ expNeg 1` on all
  regular vectors of its span.
* `inertia_fixed_tangency` — with `inertia_fixed_pole`: form of `poleOrder` (ii) in the
  branch "inertia fixes `ℓ`", when `G` has a saturated rational basis.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem det_le_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul, map_prod]; exact Finset.prod_le_one fun i _ => hM _ _
  · rw [Units.neg_smul, one_smul, Valuation.map_neg, map_prod]
    exact Finset.prod_le_one fun i _ => hM _ _

theorem adjugate_le_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, v (M i j) ≤ 1) (i j : n) : v (M.adjugate i j) ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine det_le_one v _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hM a b

/-- **Cramer with a unit determinant**: `A t` regular ⇒ `t` regular -/
theorem coeff_le_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (hA : ∀ i j, v (A i j) ≤ 1) (hdet : v A.det = 1) (t : n → K) (ht : ∀ j, v (A.mulVec t j) ≤ 1)
    (k : n) : v (t k) ≤ 1 := by
  have hd0 : A.det ≠ 0 := fun h => by rw [h, map_zero] at hdet; exact zero_ne_one hdet
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hd0
  have e : t = A⁻¹.mulVec (A.mulVec t) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
  rw [e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul,
    map_inv₀, hdet, inv_one, one_mul]
  exact Valuation.map_sum_le _ fun j _ => by
    rw [map_mul]; exact mul_le_one (adjugate_le_one v A hA k j) (ht j)

/-- a functional small on a spanning family with a unit minor is small on every regular vector of the
span -/
theorem span_bound {ι : Type*} [Fintype ι] {m : ℕ} (gs : Fin m → ι → K) (J : Fin m → ι)
    (hreg : ∀ k a, v (gs k a) ≤ 1) (hdet : v (Matrix.of fun j k => gs k (J j)).det = 1)
    (c : ι → K) (ε : Γ₀) (hc : ∀ k, v (∑ a, c a * gs k a) ≤ ε)
    (x : ι → K) (hx : x ∈ Submodule.span K (Set.range gs)) (hxr : ∀ a, v (x a) ≤ 1) :
    v (∑ a, c a * x a) ≤ ε := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  have ht : ∀ k, v (t k) ≤ 1 := coeff_le_one v (Matrix.of fun j k => gs k (J j)) (fun j k => hreg k (J j)) hdet t fun j => by
    have : (Matrix.of fun j k => gs k (J j)).mulVec t j = (∑ k, t k • gs k) (J j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [this]; exact hxr _
  have e : ∑ a, c a * (∑ k, t k • gs k) a = ∑ k, t k * ∑ a, c a * gs k a := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' (ht k)) (hc k)

end IF

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

theorem expNeg_sub' (a c : ℚ) : expNeg a / expNeg c = expNeg (a - c) := by
  rw [expNeg, expNeg, expNeg, ← WithZero.coe_div, ← ofAdd_sub, neg_sub_neg, neg_sub]

/-- `v` on `ℂ(z,x)` takes the values `expNeg k`, `k ∈ ℤ` -/
theorem v_algebraMap_eq (hD : Irreducible D) (hv : IsPadicExt D v) {y : Kzx m₁ m₂ m₃} (hy : y ≠ 0) :
    ∃ k : ℤ, v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 y) = expNeg k := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) y
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hP0 : P ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨n, P', hP', rfl⟩ := WfDvdMonoid.max_power_factor hP0 hD
  obtain ⟨k, Q', hQ', rfl⟩ := WfDvdMonoid.max_power_factor hQ0 hD
  have hP'0 : P' ≠ 0 := by rintro rfl; simp at hP0
  have hQ'0 : Q' ≠ 0 := by rintro rfl; simp at hQ0
  refine ⟨(n : ℤ) - k, ?_⟩
  rw [map_div₀, map_div₀]
  change v (polyBar _) / v (polyBar _) = _
  rw [hv P' n hP'0 hP', hv Q' k hQ'0 hQ', expNeg_sub']
  push_cast; rfl

theorem v_kzx_le_expNeg_one (hD : Irreducible D) (hv : IsPadicExt D v) {y : Kzx m₁ m₂ m₃}
    (hy : v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 y) < 1) : v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 y) ≤ expNeg 1 := by
  by_cases h0 : y = 0
  · rw [h0, map_zero, map_zero]; exact zero_le
  obtain ⟨k, hk⟩ := v_algebraMap_eq hD hv h0
  rw [hk] at hy ⊢
  rw [← expNeg_zero', expNeg, expNeg, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    neg_lt_neg_iff] at hy
  rw [expNeg, expNeg, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff]
  have : (0 : ℤ) < k := by exact_mod_cast hy
  exact_mod_cast (show (1 : ℤ) ≤ k by omega)

theorem dListApply_toBar (i : Fin 3) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    dListApply D i (toBar h) = algebraMap (Kzx m₁ m₂ m₃) 𝕂
      (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        algebraMap _ (Kzx m₁ m₂ m₃) (pderiv (some a) D) * h a) := by
  simp only [dListApply, polyBar, toBar, map_sum, map_mul]

theorem dListApply_eq_sum (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) :
    dListApply D i g = ∑ a, (if listOf a = i then polyBar (pderiv (some a) D) else 0) * g a := by
  simp only [dListApply, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **from `v < 1` on a saturated rational spanning family to `≤ expNeg 1`** -/
theorem kills_le_expNeg (hD : Irreducible D) (hv : IsPadicExt D v) (i : Fin 3) {m : ℕ}
    (hs : Fin m → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (J : Fin m → Idx m₁ m₂ m₃)
    (hreg : ∀ k a, v (toBar (hs k) a) ≤ 1)
    (hdet : v (Matrix.of fun j k => toBar (hs k) (J j)).det = 1)
    (hkill : ∀ k, v (dListApply D i (toBar (hs k))) < 1) :
    ∀ g ∈ Submodule.span 𝕂 (Set.range fun k => toBar (hs k)), (∀ a, v (g a) ≤ 1) →
      v (dListApply D i g) ≤ expNeg 1 := by
  intro g hg hgr
  rw [dListApply_eq_sum]
  refine IF.span_bound v (fun k => toBar (hs k)) J hreg hdet _ (expNeg 1) (fun k => ?_) g hg hgr
  rw [← dListApply_eq_sum, dListApply_toBar] at *
  have := hkill k
  rw [dListApply_toBar] at this
  exact v_kzx_le_expNeg_one hD hv this

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s : Fin ED.n}

/-- **B4.9 (ii) in form, branch "inertia fixes `ℓ`"**, when `G` has a saturated rational
basis (hypotheses of `inertia_fixed_pole` otherwise) -/
theorem inertia_fixed_tangency (hDx : PdExt Dx) (hD : Irreducible D) (hv : IsPadicExt D v)
    (AF : ActiveForm ED Δ Dx s)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    (q : ℤ) (r : Idx m₁ m₂ m₃ → 𝕂) (hr : ∀ a, v (r a) ≤ 1) (hr' : ∀ a c, v (Dx c (r a)) ≤ 1)
    (hexp : ∀ i a, listOf a = i → polyBar D * alphaLog 𝕂 T AF.nv i a =
      (q : 𝕂) * polyBar (pderiv (some a) D) + polyBar D * r a)
    (u w : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w)
    (hpole : 1 < v (Dx u (Dx w (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv)))
    {m : ℕ} (hs : Fin m → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (J : Fin m → Idx m₁ m₂ m₃)
    (hG : Gsp ED Δ = Submodule.span 𝕂 (Set.range fun k => toBar (hs k)))
    (hreg : ∀ k a, v (toBar (hs k) a) ≤ 1)
    (hdet : v (Matrix.of fun j k => toBar (hs k) (J j)).det = 1) :
    ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := by
  have h1 := (inertia_fixed_pole hDx hD hv AF hS hi hii hiii q r hr hr' hexp u w huw hpole).1
  intro i g hg hgr
  rw [hG] at hg
  refine kills_le_expNeg hD hv i hs J hreg hdet (fun k => h1 i _ ?_ (hreg k)) g hg hgr
  rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩

end S45

end Circle
