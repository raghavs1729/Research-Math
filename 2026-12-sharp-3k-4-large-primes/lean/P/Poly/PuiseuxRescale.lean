import P.Poly.PuiseuxAux
import P.Poly.CyclicNorm

/-!
# Newton–Puiseux, the rescaling step

For a monic `F ∈ K[[t]][X]` of degree `n` with some nonzero coefficient below `X^n`, put `e = n!` and
`μ = min_i e·ord(a_i)/(n − i)` over the nonzero lower coefficients `a_i`. Substituting `t = s^e`,
`X = s^μ Z` and dividing by `s^{μn}` gives a monic `G ∈ K[[s]][Z]` whose reduction `G(0, Z)` has a
nonzero coefficient below `Z^n` (`exists_rescale`):
`F(s^e, s^μ Z) = s^{μ n} G(s, Z)`.
-/

open Polynomial

namespace CirclePlan.Poly.Puiseux

variable {K : Type*} [Field K]

/-- the substitution `t ↦ t^e` as a ring homomorphism -/
noncomputable abbrev ex (e : ℕ) (he : e ≠ 0) : PowerSeries K →+* PowerSeries K :=
  (PowerSeries.expand e he (R := K)).toRingHom

theorem exists_rescale {F : (PowerSeries K)[X]} (hF : F.Monic) {n : ℕ} (hn : F.natDegree = n)
    (hS : ∃ i < n, F.coeff i ≠ 0) :
    ∃ (e : ℕ) (he : e ≠ 0) (μ : ℕ) (G : (PowerSeries K)[X]), G.Monic ∧ G.natDegree = n ∧
      (F.map (ex e he)).comp (C (PowerSeries.X ^ μ) * X) = C (PowerSeries.X ^ (μ * n)) * G ∧
      (∀ i < n, F.coeff i = 0 → G.coeff i = 0) ∧
      ∃ i₀ < n, PowerSeries.constantCoeff (G.coeff i₀) ≠ 0 := by
  classical
  set S := (Finset.range n).filter fun i => F.coeff i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, hci⟩ := hS
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hci⟩⟩
  set e := n.factorial
  have he : e ≠ 0 := Nat.factorial_ne_zero n
  set ord : ℕ → ℕ := fun i => (F.coeff i).order.toNat
  set q : ℕ → ℕ := fun i => e * ord i / (n - i)
  set μ := S.inf' hSne q
  have hdvd : ∀ i ∈ S, (n - i) ∣ e * ord i := by
    intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact (Nat.dvd_factorial (by omega) (by omega)).mul_right _
  have hμle : ∀ i ∈ S, μ * (n - i) ≤ e * ord i := by
    intro i hi
    have h1 : μ ≤ q i := Finset.inf'_le _ hi
    calc μ * (n - i) ≤ q i * (n - i) := Nat.mul_le_mul_right _ h1
      _ = e * ord i := Nat.div_mul_cancel (hdvd i hi)
  -- order of the expanded coefficients
  have hord : ∀ i ∈ S, ((ex e he) (F.coeff i)).order = (e * ord i : ℕ) := by
    intro i hi
    have hne : F.coeff i ≠ 0 := (Finset.mem_filter.mp hi).2
    have htop : (F.coeff i).order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    show (PowerSeries.expand e he (F.coeff i)).order = _
    rw [PowerSeries.order_expand, ← ENat.coe_toNat htop, nsmul_eq_mul]
    push_cast; rfl
  -- divisibility by `X^{μ(n−i)}`
  have hX : ∀ i ∈ S, (PowerSeries.X : PowerSeries K) ^ (μ * (n - i)) ∣ (ex e he) (F.coeff i) := by
    intro i hi
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    apply PowerSeries.coeff_of_lt_order
    rw [hord i hi]
    exact_mod_cast lt_of_lt_of_le hm (hμle i hi)
  set c : ℕ → PowerSeries K := fun i => if h : i ∈ S then (hX i h).choose else 0
  have hc : ∀ i < n, (ex e he) (F.coeff i) = PowerSeries.X ^ (μ * (n - i)) * c i := by
    intro i hi
    by_cases h : i ∈ S
    · simp only [c, dif_pos h]; exact (hX i h).choose_spec
    · have : F.coeff i = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h'⟩)
      simp [c, dif_neg h, this]
  set G : (PowerSeries K)[X] := X ^ n + ∑ i ∈ Finset.range n, C (c i) * X ^ i
  have hdegsum : (∑ i ∈ Finset.range n, C (c i) * X ^ i).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.mp hi)
  have hGm : G.Monic := monic_X_pow_add hdegsum
  have hGcoeff : ∀ d, G.coeff d = if d < n then c d else if d = n then 1 else 0 := by
    intro d
    simp only [G, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    by_cases h1 : d < n
    · rw [if_pos h1, if_pos h1, if_neg (by omega), zero_add]
    · rw [if_neg h1, if_neg h1, add_zero]
  have hGn : G.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro d hd
      have hd' : n < d := by exact_mod_cast hd
      rw [hGcoeff, if_neg (by omega), if_neg (by omega)]
    · rw [hGcoeff, if_neg (lt_irrefl n), if_pos rfl]; exact one_ne_zero
  obtain ⟨i₀, hi₀S, hi₀⟩ := S.exists_mem_eq_inf' hSne q
  have hi₀n : i₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₀S).1
  refine ⟨e, he, μ, G, hGm, hGn, ?_, ?_, i₀, hi₀n, ?_⟩
  · refine Polynomial.ext fun d => ?_
    rw [show (F.map (ex e he)).comp (C (PowerSeries.X ^ μ) * X) =
      CyclicNorm.rot (PowerSeries.X ^ μ) (F.map (ex e he)) from rfl, CyclicNorm.coeff_rot,
      coeff_map, coeff_C_mul, hGcoeff]
    split_ifs with h1 h2
    · rw [hc d h1, ← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      rw [← Nat.mul_add, Nat.add_sub_cancel' h1.le, mul_comm]
    · subst h2
      rw [← hn, hF.coeff_natDegree, map_one, mul_one, mul_one, ← pow_mul, mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, mul_zero, mul_zero]
  · intro i hi hFi
    rw [hGcoeff, if_pos hi]
    have : i ∉ S := fun h => (Finset.mem_filter.mp h).2 hFi
    simp [c, dif_neg this]
  · rw [hGcoeff, if_pos hi₀n]
    have hcoeff := PowerSeries.coeff_order (φ := (ex e he) (F.coeff i₀)) (by
      intro h0
      have := hord i₀ hi₀S
      rw [h0, PowerSeries.order_zero] at this
      exact ENat.top_ne_coe _ this)
    have hμeq : μ * (n - i₀) = e * ord i₀ := by
      have hμq : μ = q i₀ := hi₀
      rw [hμq]
      exact Nat.div_mul_cancel (hdvd i₀ hi₀S)
    rw [hord i₀ hi₀S, ENat.toNat_natCast, hc i₀ hi₀n, hμeq, PowerSeries.coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff] at hcoeff
    exact hcoeff

end CirclePlan.Poly.Puiseux
