import P.S45.InertiaFixed

/-!
# S45/RamCore — B4.5 (ii), branch "inertia moves `ℓ`": the order `η − 2` comparison

Source: activelog.md l.96–171, "Local expansions" and "Tangency of `G`". Two
conjugate eigenforms `ℓ`, `μ = ℓ^σ` (`σ` in the inertia group) have logarithmic differentials
`α^ℓ = q dP/P + r`, `α^μ = q dP/P + r'` (same `q = ord S_ℓ = ord S_μ`) and difference
`α^ℓ − α^μ = d u = η c P^{η−1} dP + o(P^{η−1})` with `η > 0` **nonintegral** (3). Write `π` for `P^η`
(any `π ≠ 0` with `P ∂_b π = η π ∂_b P`, e.g. a root of `π^e = P^k`, `η = k/e`). Subtracting the
logarithmic equations (1) of the two branches and comparing at order `η − 2` gives, at every covector
index `b`, `η c r ((η − 1) + 2q [b ∈ list i]) ∂_bP ≡ 0` with `r = d_iP(g)`. For an **integral** `q`
both scalars `η − 1`, `η − 1 + 2q` are nonzero for `η ∉ ℤ`, so no case split is needed
(`moved_tangency_lt`). For a **rational** `q` (the order of the algebraic `S_ℓ`, as in the source) the
source's two cases are needed (`moved_tangency_lt_rat`): `q = 0` gives `η = 1`; `q ≠ 0` and the order `−2`
part of the equation of `ℓ` alone (`own_order_two`: `q r (q [b ∈ L] − 1) ∂_bP ≡ 0`) give `q = 1` and the
unit `∂_{b₀}P` on list `i`, then `η = −1`.

* `der_E` — `P² ∂_b E_a = π (η c (η−1) ∂_bP ∂_aP + η P (∂_b c ∂_aP + c ∂_b∂_aP)) + P² ∂_b e_a` from
  `P E_a = η c π ∂_aP + P e_a`.
* `moved_tangency` — `v(d_iP(g)) < 1` for every regular `g` satisfying both logarithmic equations.

Inputs kept as hypotheses (they are the Puiseux part of the source): the expansions with the stated
error bounds (remainders of `α^ℓ`, `α^μ` are `o(P⁻¹)`: `v(P r) < 1`; `v(P e_a) < v π`,
`v(P² ∂_b e_a) < v π`: differentiating an `o(P^{η−1})` term gives `o(P^{η−2})`), `v` trivial on nonzero
rationals, and `c` a unit with `v(P ∂c) < 1` (its derivatives are `o(P⁻¹)`).
-/

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
variable {R : Type*} [CommRing R] [Algebra R K]

/-- differentiate `P E = η c π ∂P + P e`, multiplied by `P` -/
theorem der_E (d : Derivation R K K) {P π η c E e dPa dPb : K} (hη : d η = 0) (hPb : d P = dPb)
    (hπ : P * d π = η * π * dPb) (hE : P * E = η * c * π * dPa + P * e) :
    P ^ 2 * d E = π * (η * c * (η - 1) * dPb * dPa + η * P * (d c * dPa + c * d dPa)) +
      P ^ 2 * d e := by
  have h := congrArg d hE
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hη, hPb, mul_zero, add_zero] at h
  linear_combination P * h - dPb * hE + (η * c * dPa) * hπ

theorem der_ratCast (d : Derivation R K K) (x : ℚ) : d (x : K) = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div, Derivation.map_intCast, Derivation.map_natCast]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lt_of_mul_lt {π x : K} (hπ0 : π ≠ 0) (h : v (π * x) < v π) : v x < 1 := by
  rw [map_mul] at h
  have hv : v π ≠ 0 := (Valuation.ne_zero_iff v).2 hπ0
  by_contra hx
  exact absurd h (not_lt.2 (le_mul_of_one_le_right' (not_lt.1 hx)))

theorem mul_lt_of_lt {π x y : K} (hx : v x < v π) (hy : v y ≤ 1) : v (x * y) < v π := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) hx

theorem mul_P_lt {π P B : K} (hπ0 : π ≠ 0) (hP : v P < 1) (hB : v B ≤ 1) :
    v (π * (P * B)) < v π := by
  have hv : v π ≠ 0 := (Valuation.ne_zero_iff v).2 hπ0
  rw [map_mul, map_mul]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hv) (lt_of_le_of_lt (mul_le_of_le_one_right' hB) hP)

/-- **B4.5 (ii), branch "inertia moves `ℓ`"**: the order `η − 2` part of the difference of the two
logarithmic equations forces `d_iP(g) ≡ 0` for every regular `g`. -/
theorem moved_tangency (Dx : ι → Derivation R K K) (L : Finset ι) (αl αm : ι → K)
    (P π η c q : K) (dP r r' e : ι → K)
    (hl0 : ∀ b ∉ L, αl b = 0) (hm0 : ∀ b ∉ L, αm b = 0)
    (hP : v P < 1) (hπ0 : π ≠ 0) (hη' : ∀ b, Dx b η = 0) (hDx : ∀ b, Dx b P = dP b)
    (hπ : ∀ b, P * Dx b π = η * π * dP b)
    (hη1 : v η ≤ 1) (hc : v c ≤ 1) (hc' : ∀ b, v (P * Dx b c) < 1) (hq : v q ≤ 1)
    (hdP : ∀ a, v (dP a) ≤ 1) (hdP' : ∀ a b, v (Dx b (dP a)) ≤ 1)
    (hr : ∀ a, v (P * r a) < 1) (hr' : ∀ a, v (P * r' a) < 1)
    (hl : ∀ a ∈ L, P * αl a = q * dP a + P * r a) (hm : ∀ a ∈ L, P * αm a = q * dP a + P * r' a)
    (hE : ∀ a ∈ L, P * (αl a - αm a) = η * c * π * dP a + P * e a)
    (he : ∀ a, v (P * e a) < v π) (he' : ∀ a b, v (P ^ 2 * Dx b (e a)) < v π)
    (g : ι → K) (hg : ∀ a, v (g a) ≤ 1)
    (hEl : ∀ b, ∑ a, Dx b (αl a) * g a + αl b * ∑ a, αl a * g a = 0)
    (hEm : ∀ b, ∑ a, Dx b (αm a) * g a + αm b * ∑ a, αm a * g a = 0) (b : ι) :
    v (η * c * (∑ a ∈ L, dP a * g a) *
      ((η - 1 + 2 * q * (if b ∈ L then 1 else 0)) * dP b)) < 1 := by
  classical
  set rr := ∑ a ∈ L, dP a * g a
  set E : ι → K := fun a => αl a - αm a
  have hE0 : ∀ a ∉ L, E a = 0 := fun a ha => by simp [E, hl0 a ha, hm0 a ha]
  -- restrict the sums to `L`
  have hsub : ∀ f : ι → K, (∀ a ∉ L, f a = 0) → ∑ a, f a * g a = ∑ a ∈ L, f a * g a := fun f hf =>
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hf a ha, zero_mul]).symm
  -- the difference of the two equations
  set γl := ∑ a ∈ L, αl a * g a
  set δ := ∑ a ∈ L, E a * g a
  have hdiff : ∑ a ∈ L, Dx b (E a) * g a + E b * γl + αm b * δ = 0 := by
    have h1 := hEl b
    have h2 := hEm b
    rw [hsub _ hl0, hsub _ fun a ha => by rw [hl0 a ha, map_zero]] at h1
    rw [hsub _ hm0, hsub _ fun a ha => by rw [hm0 a ha, map_zero]] at h2
    have : ∑ a ∈ L, Dx b (E a) * g a = ∑ a ∈ L, Dx b (αl a) * g a - ∑ a ∈ L, Dx b (αm a) * g a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [E, map_sub]; ring
    rw [this]
    have hδ : δ = γl - ∑ a ∈ L, αm a * g a := by
      simp only [δ, γl, E, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hδ]
    simp only [E]
    linear_combination h1 - h2
  -- the pieces, multiplied by `P²`
  set B1 := ∑ a ∈ L, η * (Dx b c * dP a + c * Dx b (dP a)) * g a
  set S1 := ∑ a ∈ L, P ^ 2 * Dx b (e a) * g a
  have hB1 : v (P * B1) < 1 := by
    rw [Finset.mul_sum]
    refine Valuation.map_sum_lt' _ zero_lt_one fun a _ => ?_
    rw [show P * (η * (Dx b c * dP a + c * Dx b (dP a)) * g a) =
        η * ((P * Dx b c) * dP a + P * (c * Dx b (dP a))) * g a by ring]
    refine mul_lt_one_of_lt_le v ?_ (hg a)
    rw [mul_comm]
    refine mul_lt_one_of_lt_le v (Valuation.map_add_lt _ (mul_lt_one_of_lt_le v (hc' b) (hdP a)) ?_) hη1
    exact mul_lt_one_of_lt_le v hP (mul_le_one_v v hc (hdP' a b))
  have hS1 : v S1 < v π := Valuation.map_sum_lt' _ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hπ0))
    fun a _ => mul_lt_of_lt v (he' a b) (hg a)
  have p1 : P ^ 2 * ∑ a ∈ L, Dx b (E a) * g a =
      π * (η * c * (η - 1) * dP b * rr) + π * (P * B1) + S1 := by
    rw [Finset.mul_sum]
    simp only [rr, B1, S1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, der_E (Dx b) (hη' b) (hDx b) (hπ b) (hE a ha)]
    ring
  set ρ := ∑ a ∈ L, r a * g a
  set σe := ∑ a ∈ L, e a * g a
  have hγ : P * γl = q * rr + P * ρ := by
    simp only [γl, rr, ρ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by linear_combination g a * hl a ha
  have hδ' : P * δ = η * c * π * rr + P * σe := by
    simp only [δ, rr, σe, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by
      have := hE a ha
      simp only [E] at this ⊢
      linear_combination g a * this
  have hPσ : v (P * σe) < v π := by
    rw [Finset.mul_sum]
    exact Valuation.map_sum_lt' _ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hπ0)) fun a _ => by
      rw [← mul_assoc]; exact mul_lt_of_lt v (he a) (hg a)
  have hPρ : v (P * ρ) < 1 := by
    rw [Finset.mul_sum]
    exact Valuation.map_sum_lt' _ zero_lt_one fun a _ => by
      rw [← mul_assoc]; exact mul_lt_one_of_lt_le v (hr a) (hg a)
  have hsmall : ∀ X : K, v X < 1 → v (π * X) < v π := fun X hX => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hπ0)) hX
  have hrr : v rr ≤ 1 := Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hdP a) (hg a)
  have hσ1 : v σe ≤ 1 ∨ True := Or.inr trivial
  -- the identity at order `η − 2`, multiplied by `P²`
  have key : π * (η * c * rr * ((η - 1 + 2 * q * (if b ∈ L then 1 else 0)) * dP b)) =
      -(π * (P * B1) + S1 + (if b ∈ L then
        (π * (P * (η * c * dP b * ρ)) + P * e b * (q * rr + P * ρ) +
          q * dP b * (P * σe) + π * (P * (r' b * η * c * rr)) + P * (r' b * (P * σe))) else 0)) := by
    have h0 := congrArg (fun x => P ^ 2 * x) hdiff
    simp only [mul_zero] at h0
    split_ifs with hb
    · have hEb : P * E b = η * c * π * dP b + P * e b := hE b hb
      have hmb := hm b hb
      linear_combination h0 - p1 - (q * rr + P * ρ) * hEb - (P * E b) * hγ
        - (η * c * π * rr + P * σe) * hmb - (P * αm b) * hδ'
    · have hEb : E b = 0 := hE0 b hb
      have hmb : αm b = 0 := hm0 b hb
      rw [hEb, hmb] at h0
      linear_combination h0 - p1
  refine lt_of_mul_lt v hπ0 ?_
  rw [key, Valuation.map_neg]
  have hπpos : (0 : Γ₀) < v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hπ0)
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (by
    rw [map_mul]; exact mul_lt_of_lt_one_right hπpos hB1) hS1) ?_
  split_ifs with hb
  · refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_
    · rw [show P * (η * c * dP b * ρ) = (P * ρ) * (η * c * dP b) by ring]
      exact hsmall _ (mul_lt_one_of_lt_le v hPρ (mul_le_one_v v (mul_le_one_v v hη1 hc) (hdP b)))
    · exact mul_lt_of_lt v (he b) (Valuation.map_add_le _ (mul_le_one_v v hq hrr)
        hPρ.le)
    · rw [mul_comm]; exact mul_lt_of_lt v hPσ (mul_le_one_v v hq (hdP b))
    · rw [show P * (r' b * η * c * rr) = (P * r' b) * (η * c * rr) by ring]
      exact hsmall _ (mul_lt_one_of_lt_le v (hr' b) (mul_le_one_v v (mul_le_one_v v hη1 hc) hrr))
    · rw [show P * (r' b * (P * σe)) = (P * σe) * (P * r' b) by ring]
      exact mul_lt_of_lt v hPσ (hr' b).le
  · simpa using hπpos

/-- **B4.5 (ii), branch "inertia moves `ℓ`"**: with `η ∉ ℤ` (so `η − 1` and `η − 1 + 2q` are nonzero
rationals, units for `v`), `c` a unit and `∂_bP` a unit for some `b` (`P` involves `x`):
`d_iP(g)` is not a unit, i.e. `d_iP` kills the reduced `G`. -/
theorem moved_tangency_lt [CharZero K] (Dx : ι → Derivation R K K) (L : Finset ι) (αl αm : ι → K)
    (P π c : K) (ηq : ℚ) (qz : ℤ) (dP r r' e : ι → K)
    (hl0 : ∀ b ∉ L, αl b = 0) (hm0 : ∀ b ∉ L, αm b = 0)
    (hP : v P < 1) (hπ0 : π ≠ 0) (hDx : ∀ b, Dx b P = dP b)
    (hπ : ∀ b, P * Dx b π = (ηq : K) * π * dP b)
    (hrat : ∀ x : ℚ, x ≠ 0 → v (x : K) = 1) (hηZ : ∀ n : ℤ, ηq ≠ n)
    (hc : v c = 1) (hc' : ∀ b, v (P * Dx b c) < 1)
    (hdP : ∀ a, v (dP a) ≤ 1) (hdP' : ∀ a b, v (Dx b (dP a)) ≤ 1)
    (hr : ∀ a, v (P * r a) < 1) (hr' : ∀ a, v (P * r' a) < 1)
    (hl : ∀ a ∈ L, P * αl a = (qz : K) * dP a + P * r a)
    (hm : ∀ a ∈ L, P * αm a = (qz : K) * dP a + P * r' a)
    (hE : ∀ a ∈ L, P * (αl a - αm a) = (ηq : K) * c * π * dP a + P * e a)
    (he : ∀ a, v (P * e a) < v π) (he' : ∀ a b, v (P ^ 2 * Dx b (e a)) < v π)
    (b₀ : ι) (hb₀ : v (dP b₀) = 1)
    (g : ι → K) (hg : ∀ a, v (g a) ≤ 1)
    (hEl : ∀ b, ∑ a, Dx b (αl a) * g a + αl b * ∑ a, αl a * g a = 0)
    (hEm : ∀ b, ∑ a, Dx b (αm a) * g a + αm b * ∑ a, αm a * g a = 0) :
    v (∑ a ∈ L, dP a * g a) < 1 := by
  have hη0 : ηq ≠ 0 := fun h => hηZ 0 (by simp [h])
  have hqv : v (qz : K) ≤ 1 := by
    by_cases h : qz = 0
    · simp [h]
    · have := hrat qz (by exact_mod_cast h); rw [Rat.cast_intCast] at this; exact this.le
  have h := moved_tangency v Dx L αl αm P π (ηq : K) c (qz : K) dP r r' e hl0 hm0 hP hπ0
    (fun b => der_ratCast (Dx b) ηq) hDx hπ (hrat ηq hη0).le hc.le hc' hqv hdP hdP' hr hr'
    hl hm hE he he' g hg hEl hEm b₀
  by_contra hlt
  have hr1 : v (∑ a ∈ L, dP a * g a) = 1 :=
    le_antisymm (Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hdP a) (hg a)) (not_lt.1 hlt)
  have hs : v ((ηq : K) - 1 + 2 * (qz : K) * (if b₀ ∈ L then 1 else 0)) = 1 := by
    have e : (ηq : K) - 1 + 2 * (qz : K) * (if b₀ ∈ L then 1 else 0) =
        ((ηq - 1 + 2 * qz * (if b₀ ∈ L then 1 else 0) : ℚ) : K) := by
      by_cases hb : b₀ ∈ L
      · rw [if_pos hb, if_pos hb]; push_cast; ring
      · rw [if_neg hb, if_neg hb]; push_cast; ring
    rw [e]
    refine hrat _ fun h0 => ?_
    split_ifs at h0
    · exact hηZ (1 - 2 * qz) (by push_cast; linarith)
    · exact hηZ 1 (by push_cast; linarith)
  simp only [map_mul, hrat ηq hη0, hc, hr1, hs, hb₀, mul_one] at h
  exact lt_irrefl _ h

/-- **the order `−2` part of one logarithmic equation** with remainder `o(P⁻¹)` (`v(P r) < 1`,
`v(P² ∂r) < 1`): `q r ((q [b ∈ L]) − 1) ∂_bP ≡ 0` (activelog.md l.150–155: "`q d_iP = dP` on reduction") -/
theorem own_order_two (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K) (P q : K)
    (dP r : ι → K) (hα0 : ∀ b ∉ L, α b = 0) (hP : v P < 1) (hq' : ∀ b, Dx b q = 0)
    (hDx : ∀ b, Dx b P = dP b) (hq : v q ≤ 1) (hdP : ∀ a, v (dP a) ≤ 1)
    (hdP' : ∀ a b, v (Dx b (dP a)) ≤ 1) (hr : ∀ a, v (P * r a) < 1)
    (hr'' : ∀ a b, v (P ^ 2 * Dx b (r a)) < 1) (hα : ∀ a ∈ L, P * α a = q * dP a + P * r a)
    (g : ι → K) (hg : ∀ a, v (g a) ≤ 1)
    (hE : ∀ b, ∑ a, Dx b (α a) * g a + α b * ∑ a, α a * g a = 0) (b : ι) :
    v (q * (∑ a ∈ L, dP a * g a) * (q * (if b ∈ L then 1 else 0) - 1) * dP b) < 1 := by
  classical
  set rr := ∑ a ∈ L, dP a * g a
  have hsub : ∀ f : ι → K, (∀ a ∉ L, f a = 0) → ∑ a, f a * g a = ∑ a ∈ L, f a * g a := fun f hf =>
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hf a ha, zero_mul]).symm
  have h1 := hE b
  rw [hsub _ hα0, hsub _ fun a ha => by rw [hα0 a ha, map_zero]] at h1
  set γ := ∑ a ∈ L, α a * g a
  set ρ := ∑ a ∈ L, r a * g a
  set B1 := ∑ a ∈ L, (P * q * Dx b (dP a) + P ^ 2 * Dx b (r a)) * g a
  have hB1 : v B1 < 1 := Valuation.map_sum_lt' _ zero_lt_one fun a _ => by
    refine mul_lt_one_of_lt_le v (Valuation.map_add_lt _ ?_ (hr'' a b)) (hg a)
    rw [mul_assoc]; exact mul_lt_one_of_lt_le v hP (mul_le_one_v v hq (hdP' a b))
  have hd : P ^ 2 * ∑ a ∈ L, Dx b (α a) * g a = -(q * dP b * rr) + B1 := by
    simp only [rr, B1, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, D_sq_mul_der (Dx b) (hq' b) (hDx b) (hα a ha)]
    ring
  have hγ : P * γ = q * rr + P * ρ := by
    simp only [γ, rr, ρ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by linear_combination g a * hα a ha
  have hPρ : v (P * ρ) < 1 := by
    rw [Finset.mul_sum]
    exact Valuation.map_sum_lt' _ zero_lt_one fun a _ => by
      rw [← mul_assoc]; exact mul_lt_one_of_lt_le v (hr a) (hg a)
  have hrr : v rr ≤ 1 := Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hdP a) (hg a)
  have key : q * rr * (q * (if b ∈ L then 1 else 0) - 1) * dP b =
      -(B1 + (if b ∈ L then q * dP b * (P * ρ) + P * r b * (q * rr + P * ρ) else 0)) := by
    have h0 := congrArg (fun x => P ^ 2 * x) h1
    simp only [mul_zero] at h0
    split_ifs with hb
    · have hb' := hα b hb
      linear_combination h0 - hd - (q * rr + P * ρ) * hb' - P * α b * hγ
    · rw [hα0 b hb] at h0
      linear_combination h0 - hd
  rw [key, Valuation.map_neg]
  refine Valuation.map_add_lt _ hB1 ?_
  split_ifs
  · refine Valuation.map_add_lt _ ?_ ?_
    · rw [mul_comm]; exact mul_lt_one_of_lt_le v hPρ (mul_le_one_v v hq (hdP b))
    · exact mul_lt_one_of_lt_le v (hr b)
        (Valuation.map_add_le _ (mul_le_one_v v hq hrr) hPρ.le)
  · simp

/-- **B4.5 (ii), branch "inertia moves `ℓ`", with a rational order `q`** (the source's argument,
activelog.md l.142–171): if `q ≠ 0`, the order `−2` part of the equation of `ℓ` forces `q = 1` and the
unit `∂_{b₀}P` on list `i`; then the difference identity gives `η = −1`; if `q = 0` it gives `η = 1`;
both are excluded by `η ∉ ℤ`. -/
theorem moved_tangency_lt_rat [CharZero K] (Dx : ι → Derivation R K K) (L : Finset ι)
    (αl αm : ι → K) (P π c : K) (ηq qq : ℚ) (dP r r' e : ι → K)
    (hl0 : ∀ b ∉ L, αl b = 0) (hm0 : ∀ b ∉ L, αm b = 0)
    (hP : v P < 1) (hπ0 : π ≠ 0) (hDx : ∀ b, Dx b P = dP b)
    (hπ : ∀ b, P * Dx b π = (ηq : K) * π * dP b)
    (hrat : ∀ x : ℚ, x ≠ 0 → v (x : K) = 1) (hηZ : ∀ n : ℤ, ηq ≠ n)
    (hc : v c = 1) (hc' : ∀ b, v (P * Dx b c) < 1)
    (hdP : ∀ a, v (dP a) ≤ 1) (hdP' : ∀ a b, v (Dx b (dP a)) ≤ 1)
    (hr : ∀ a, v (P * r a) < 1) (hr'' : ∀ a b, v (P ^ 2 * Dx b (r a)) < 1)
    (hr' : ∀ a, v (P * r' a) < 1)
    (hl : ∀ a ∈ L, P * αl a = (qq : K) * dP a + P * r a)
    (hm : ∀ a ∈ L, P * αm a = (qq : K) * dP a + P * r' a)
    (hE : ∀ a ∈ L, P * (αl a - αm a) = (ηq : K) * c * π * dP a + P * e a)
    (he : ∀ a, v (P * e a) < v π) (he' : ∀ a b, v (P ^ 2 * Dx b (e a)) < v π)
    (b₀ : ι) (hb₀ : v (dP b₀) = 1)
    (g : ι → K) (hg : ∀ a, v (g a) ≤ 1)
    (hEl : ∀ b, ∑ a, Dx b (αl a) * g a + αl b * ∑ a, αl a * g a = 0)
    (hEm : ∀ b, ∑ a, Dx b (αm a) * g a + αm b * ∑ a, αm a * g a = 0) :
    v (∑ a ∈ L, dP a * g a) < 1 := by
  have hη0 : ηq ≠ 0 := fun h => hηZ 0 (by simp [h])
  have hunit : ∀ x : ℚ, v (x : K) ≤ 1 := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (hrat x h).le
  have hd := moved_tangency v Dx L αl αm P π (ηq : K) c (qq : K) dP r r' e hl0 hm0 hP hπ0
    (fun b => der_ratCast (Dx b) ηq) hDx hπ (hunit ηq) hc.le hc' (hunit qq) hdP hdP' hr hr'
    hl hm hE he he' g hg hEl hEm b₀
  by_contra hlt
  have hr1 : v (∑ a ∈ L, dP a * g a) = 1 :=
    le_antisymm (Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hdP a) (hg a)) (not_lt.1 hlt)
  have hcast : ∀ t : ℚ, ((t : ℚ) : K) = (t : K) := fun _ => rfl
  -- the scalar of the difference identity at `b₀`
  have hdiff : ∀ t : ℚ, ((ηq : K) - 1 + 2 * (qq : K) * (if b₀ ∈ L then 1 else 0)) = (t : K) →
      t ≠ 0 → False := fun t ht ht0 => by
    rw [ht, map_mul, map_mul, map_mul, map_mul, hrat ηq hη0, hc, hr1, hrat t ht0, hb₀] at hd
    simp at hd
  by_cases hq0 : qq = 0
  · subst hq0
    refine hdiff (ηq - 1) (by push_cast; ring) fun h => hηZ 1 (by push_cast; linarith)
  · have ho := own_order_two v Dx L αl P (qq : K) dP r hl0 hP (fun b => der_ratCast (Dx b) qq) hDx
      (hunit qq) hdP hdP' hr hr'' hl g hg hEl b₀
    by_cases hb : b₀ ∈ L
    · rw [if_pos hb, mul_one] at ho hdiff
      by_cases hq1 : qq = 1
      · subst hq1
        exact hdiff (ηq + 1) (by push_cast; ring) fun h => hηZ (-1) (by push_cast; linarith)
      · have e : ((qq : K) - 1) = ((qq - 1 : ℚ) : K) := by push_cast; ring
        rw [e, map_mul, map_mul, map_mul, hrat qq hq0, hr1, hrat _ (sub_ne_zero.2 hq1), hb₀] at ho
        simp at ho
    · rw [if_neg hb, mul_zero, zero_sub, map_mul, map_mul, map_mul, Valuation.map_neg, map_one,
        hrat qq hq0, hr1, hb₀] at ho
      simp at ho

end IF

end S45

end Circle
