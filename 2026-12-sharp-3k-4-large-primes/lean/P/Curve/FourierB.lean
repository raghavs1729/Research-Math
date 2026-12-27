import Mathlib

/-!
# The residue relation at an unramified point over `z = 1`

`K ⊇ ℂ` a field, `O` a valuation subring of `K` containing `ℂ`, `z ∈ K` with `z - 1` in the maximal ideal of `O`,
`Q > 0`. If in `K[T]/(T^Q - z)`: `c(T) · Σ_k u_k T^k = Σ_k e_k T^k` (sums over `k < Q`) with `c ∈ ℂ[T]` and all
`u_k ∈ O`, then all `e_k ∈ O`, and for every `ξ ∈ ℂ` with `ξ^Q = 1`, `c(ξ) = 0`: `Σ_k ξ^k e_k` lies in the maximal
ideal of `O`. (Divide `c · Σ u_k X^k` by the monic `X^Q - z` over `O`: the remainder is `Σ e_k X^k`; evaluate at
`ξ`, where `ξ^Q - z = 1 - z`.)
-/

open Polynomial

namespace CirclePlan.Curve

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem residue_relation (O : ValuationSubring K) (hO : ∀ c : ℂ, algebraMap ℂ K c ∈ O)
    (z : K) (hz : O.valuation (z - 1) < 1) {Q : ℕ} (hQ : 0 < Q) (u e : ℕ → K) (hu : ∀ k < Q, u k ∈ O)
    (c : ℂ[X])
    (h : Polynomial.aeval (AdjoinRoot.root (X ^ Q - C z : K[X])) c *
        (∑ k ∈ Finset.range Q, AdjoinRoot.of (X ^ Q - C z : K[X]) (u k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k) =
      ∑ k ∈ Finset.range Q, AdjoinRoot.of (X ^ Q - C z : K[X]) (e k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k) :
    (∀ k < Q, e k ∈ O) ∧
      ∀ ξ : ℂ, ξ ^ Q = 1 → c.eval ξ = 0 →
        O.valuation (∑ k ∈ Finset.range Q, algebraMap ℂ K ξ ^ k * e k) < 1 := by
  classical
  set g : K[X] := X ^ Q - C z with hg
  have hzO : z ∈ O := by
    have h1 : z - 1 ∈ O := (O.valuation_le_one_iff _).1 hz.le
    have : z = (z - 1) + 1 := by ring
    rw [this]; exact O.add_mem _ _ h1 O.one_mem
  let φ : O →+* K := O.subtype
  have hφ : ∀ x : K, x ∈ O → x ∈ Set.range φ := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  set cK : K[X] := c.map (algebraMap ℂ K) with hcK
  set U : K[X] := ∑ k ∈ Finset.range Q, C (u k) * X ^ k with hU
  set E : K[X] := ∑ k ∈ Finset.range Q, C (e k) * X ^ k with hE
  have hgm : g.Monic := monic_X_pow_sub_C z hQ.ne'
  have hgdeg : g.degree = Q := degree_X_pow_sub_C hQ z
  have hEdeg : E.degree < g.degree := by
    rw [hgdeg]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe Q)).2 ?_
    intro k hk
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.1 hk
  -- lifts
  have hcL : cK ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]; intro n
    rw [hcK, coeff_map]; exact hφ _ (hO _)
  have hUL : U ∈ lifts φ := by
    refine Subsemiring.sum_mem _ fun k hk => ?_
    refine Subsemiring.mul_mem _ ?_ (Subsemiring.pow_mem _ (X_mem_lifts φ) k)
    obtain ⟨y, hy⟩ := hφ _ (hu k (Finset.mem_range.1 hk))
    rw [← hy]; exact C_mem_lifts φ y
  obtain ⟨cO, hcO⟩ := hcL
  obtain ⟨UO, hUO⟩ := hUL
  replace hcO : map φ cO = cK := hcO
  replace hUO : map φ UO = U := hUO
  let gO : O[X] := X ^ Q - C (⟨z, hzO⟩ : O)
  have hgOm : gO.Monic := monic_X_pow_sub_C _ hQ.ne'
  have hgO : gO.map φ = g := by
    simp only [gO, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hg]; rfl
  -- the relation
  have hmk : AdjoinRoot.mk g (cK * U) = AdjoinRoot.mk g E := by
    have h1 : Polynomial.aeval (AdjoinRoot.root g) c = AdjoinRoot.mk g cK := by
      rw [← AdjoinRoot.aeval_eq, hcK, aeval_map_algebraMap]
    rw [h1] at h
    simpa [hU, hE, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  obtain ⟨q1, hq1⟩ := AdjoinRoot.mk_eq_mk.1 hmk
  have huniq := div_modByMonic_unique q1 E hgm ⟨(show E + g * q1 = cK * U by rw [← hq1]; ring), hEdeg⟩
  have hEq : E = ((cO * UO) %ₘ gO).map φ := by
    rw [map_modByMonic _ hgOm, hgO, Polynomial.map_mul, ← huniq.2]
    rw [hcO, hUO]
  have hqq : q1 = ((cO * UO) /ₘ gO).map φ := by
    rw [map_divByMonic _ hgOm, hgO, Polynomial.map_mul, ← huniq.1]
    rw [hcO, hUO]
  have hEcoeff : ∀ k < Q, E.coeff k = e k := by
    intro k hk
    rw [hE, Polynomial.finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    simp [hk]
  refine ⟨fun k hk => ?_, fun ξ hξ hc => ?_⟩
  · rw [← hEcoeff k hk, hEq, coeff_map]; exact Subtype.property _
  · have hev := congrArg (Polynomial.eval (algebraMap ℂ K ξ)) hq1
    have hcev : cK.eval (algebraMap ℂ K ξ) = 0 := by
      rw [hcK, eval_map, eval₂_at_apply, hc, map_zero]
    have hgev : g.eval (algebraMap ℂ K ξ) = 1 - z := by
      simp [hg, ← map_pow, hξ]
    have hEev : E.eval (algebraMap ℂ K ξ) = ∑ k ∈ Finset.range Q, algebraMap ℂ K ξ ^ k * e k := by
      rw [hE, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    have hqO : q1.eval (algebraMap ℂ K ξ) ∈ O := by
      have : algebraMap ℂ K ξ = φ ⟨_, hO ξ⟩ := rfl
      rw [hqq, this, eval_map, eval₂_at_apply]
      exact Subtype.property _
    rw [eval_sub, eval_mul, eval_mul, hcev, hgev, hEev, zero_mul] at hev
    have hS : ∑ k ∈ Finset.range Q, algebraMap ℂ K ξ ^ k * e k
        = (z - 1) * q1.eval (algebraMap ℂ K ξ) := by linear_combination -hev
    rw [hS, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hqO)) hz

end CirclePlan.Curve
