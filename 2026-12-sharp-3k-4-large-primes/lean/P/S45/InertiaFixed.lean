import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# S45/InertiaFixed — B4.9, the branch "inertia fixes `ℓ`", in an abstract valued differential field

Source: mixednorm.md l.84–117, w2-a7.tex l.410–420. Let `v` be a valuation on a field
`K` with derivations `∂_b`, `D ∈ K` with `v D < 1`, and suppose the logarithmic differential of `S = S_ℓ`
has the form `d log S = q dD/D + r` with `r` regular with regular derivatives ("integral powers"):
`D α_{i,a} = q ∂_aD + D r_a` for `a` in list `i`, `α_{i,a} = 0` off list `i`. The logarithmic equation
B4.4 (ii) is `∑_a ∂_b(α_{i,a}) g_a + α_{i,b} α_i(g) = 0` for all `b` and `g ∈ G` (
`M_i(v, g) = 0` with `v = e_b`; equivalently `(J_gᵗ − γ_i) α_i = dγ_i`, a **covector** identity).

* `D_sq_mul_der` — `D² ∂_b α_a = −q ∂_bD ∂_aD + D (q ∂_b∂_aD + D ∂_b r_a)`.
* `pole_requires` — a pole of `m = ∂_u α_w` forces `q ≠ 0`, `∂_uD ≠ 0`, `∂_wD ≠ 0` (so `D` involves
  two lists when `u`, `w` are on different lists).
* `tangent_lt_one` — the order `−2` part at a covector index `b` off list `i`:
  `v(q ∂_bD · d_iD(g)) < 1` for every regular `g ∈ G`.
* `eigen_congr` — the order `−1` part with `g = Y`, `γ = α_i(Y)` regular with regular derivatives:
  `J_Yᵗ d_iD ≡ γ d_iD` modulo the maximal ideal.
* `lt_one_of_nil` — nilpotence of `J_Yᵗ` on a covector `c` with a unit entry and `J_Yᵗ c ≡ γ c` forces
  `v γ < 1`.
* `inertia_fixed_branch` — the two assertions of the branch: every `d_iD` kills the reduced `G`, and
  `ord ℓ(Y) ≥ 1` (the last from `v γ < 1` by the integrality of the exponents, a hypothesis).
* `prod_le_one_of_poles` — adding over `Δ`: `v(M · N²) ≤ 1`.

Hypotheses kept as inputs (they are the deeper parts of the source): the expansion of `d log S` with
regular remainder having regular derivatives (inertia fixes `ℓ` ⇒ integral exponents), nilpotence of
`J_Yᵗ` on the annihilator of the reduced `G` (the induced map of `J_Y` on the quotient by `G`), and
"`v γ < 1` ⇒ `v γ ≤ v D`" (integral exponents).
-/

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem mul_lt_one_of_lt_le {x y : K} (hx : v x < 1) (hy : v y ≤ 1) : v (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) hx

theorem mul_le_one_v {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact _root_.mul_le_one hx hy

theorem lt_one_of_mul_unit {x y : K} (h : v (x * y) < 1) (hy : v y = 1) : v x < 1 := by
  rwa [map_mul, hy, mul_one] at h

theorem mul_D_lt_one {D B : K} (hD : v D < 1) (hB : v B ≤ 1) : v (D * B) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hB) hD

variable {R : Type*} [CommRing R] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- differentiate `D α = q ∂D + D r`, multiplied by `D` -/
theorem D_sq_mul_der (d : Derivation R K K) {D q dDa dDb αa ra : K} (hq : d q = 0) (hDb : d D = dDb)
    (hα : D * αa = q * dDa + D * ra) :
    D ^ 2 * d αa = -(q * dDb * dDa) + D * (q * d dDa + D * d ra) := by
  have h := congrArg d hα
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hq, hDb] at h
  linear_combination D * h - dDb * hα

/-- **a pole of `m = ∂_u α_w` forces `q ≠ 0`, `∂_uD ≠ 0`, `∂_wD ≠ 0`** -/
theorem pole_requires (d : Derivation R K K) {D q dDu dDw αw rw : K} (hD0 : D ≠ 0) (hq : d q = 0)
    (hDu : d D = dDu) (hα : D * αw = q * dDw + D * rw) (hr : v (d rw) ≤ 1)
    (hcomm : dDu = 0 ∨ dDw = 0 → d dDw = 0) (hpole : 1 < v (d αw)) :
    q ≠ 0 ∧ dDu ≠ 0 ∧ dDw ≠ 0 := by
  have key := D_sq_mul_der d hq hDu hα
  have reg : (q = 0 ∨ dDu = 0 ∨ dDw = 0) → d αw = d rw := by
    intro h
    have h0 : q * dDu * dDw = 0 ∧ q * d dDw = 0 := by
      rcases h with h | h | h
      · simp [h]
      · simp [h, hcomm (Or.inl h)]
      · simp [h]
    have : D ^ 2 * d αw = D ^ 2 * d rw := by
      rw [key]; linear_combination (-1 : K) * h0.1 + D * h0.2
    exact mul_left_cancel₀ (pow_ne_zero 2 hD0) this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := reg (by tauto)
    rw [this] at hpole
    exact absurd hr (not_le.2 hpole)

variable (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K) (D q : K) (dD r : ι → K)

/-- **the order `−2` part** at an index `b` off the list: `v(q ∂_bD · d_iD(g)) < 1` -/
theorem tangent_lt_one (hα0 : ∀ b ∉ L, α b = 0) (hD : v D < 1) (hq : v q ≤ 1)
    (hq' : ∀ b, Dx b q = 0) (hDx : ∀ b, Dx b D = dD b) (hdD' : ∀ a c, v (Dx c (dD a)) ≤ 1)
    (hr' : ∀ a c, v (Dx c (r a)) ≤ 1) (hα : ∀ a ∈ L, D * α a = q * dD a + D * r a)
    (g : ι → K) (hg : ∀ a, v (g a) ≤ 1)
    (b : ι) (hb : b ∉ L) (hE : ∑ a, Dx b (α a) * g a + α b * ∑ a, α a * g a = 0) :
    v (q * dD b * ∑ a ∈ L, dD a * g a) < 1 := by
  rw [hα0 b hb, zero_mul, add_zero] at hE
  have hE' : ∑ a ∈ L, Dx b (α a) * g a = 0 := by
    rw [← hE]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    rw [hα0 a ha, map_zero, zero_mul]
  set B := ∑ a ∈ L, (q * Dx b (dD a) + D * Dx b (r a)) * g a
  have hB : v B ≤ 1 := Valuation.map_sum_le _ fun a _ =>
    mul_le_one_v v (Valuation.map_add_le _ (mul_le_one_v v hq (hdD' a b))
      (mul_le_one_v v hD.le (hr' a b))) (hg a)
  have heq : q * dD b * ∑ a ∈ L, dD a * g a = D * B := by
    have h2 : D ^ 2 * ∑ a ∈ L, Dx b (α a) * g a =
        -(q * dD b * ∑ a ∈ L, dD a * g a) + D * B := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← mul_assoc, D_sq_mul_der (Dx b) (hq' b) (hDx b) (hα a ha)]
      ring
    rw [hE', mul_zero] at h2
    linear_combination h2
  rw [heq]
  exact mul_D_lt_one v hD hB

/-- **the order `−1` part** with `g = Y`: `q (J_Yᵗ d_iD − γ d_iD)_b ≡ 0` -/
theorem eigen_congr (hα0 : ∀ b ∉ L, α b = 0) (hD : v D < 1)
    (hr : ∀ a, v (r a) ≤ 1) (hα : ∀ a ∈ L, D * α a = q * dD a + D * r a)
    (Y : ι → K) (hY' : ∀ a c, v (Dx c (Y a)) ≤ 1)
    (hγ : v (∑ a, α a * Y a) ≤ 1) (hγ' : ∀ c, v (Dx c (∑ a, α a * Y a)) ≤ 1)
    (b : ι) (hE : ∑ a, Dx b (α a) * Y a + α b * ∑ a, α a * Y a = 0) :
    v (q * (∑ a ∈ L, Dx b (Y a) * dD a - (if b ∈ L then (∑ a, α a * Y a) * dD b else 0))) < 1 := by
  set γ := ∑ a, α a * Y a
  -- `∑_a α_a ∂_b Y_a = ∂_b γ + α_b γ`
  have h1 : ∑ a ∈ L, α a * Dx b (Y a) = Dx b γ + α b * γ := by
    have hsub : ∑ a ∈ L, α a * Dx b (Y a) = ∑ a, α a * Dx b (Y a) :=
      Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hα0 a ha, zero_mul]
    have hd : Dx b γ = ∑ a, (α a * Dx b (Y a) + Y a * Dx b (α a)) := by
      simp only [γ, map_sum, Derivation.leibniz, smul_eq_mul]
    rw [hsub, hd, Finset.sum_add_distrib]
    have : ∑ a, Y a * Dx b (α a) = ∑ a, Dx b (α a) * Y a := by simp only [mul_comm]
    rw [this]; linear_combination (-1 : K) * hE
  set B := Dx b γ + (if b ∈ L then r b * γ else 0) - ∑ a ∈ L, r a * Dx b (Y a)
  have hB : v B ≤ 1 := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (hγ' b) ?_)
      (Valuation.map_sum_le _ fun a _ => mul_le_one_v v (hr a) (hY' a b))
    split_ifs
    · exact mul_le_one_v v (hr b) hγ
    · simp
  have heq : q * (∑ a ∈ L, Dx b (Y a) * dD a - (if b ∈ L then γ * dD b else 0)) = D * B := by
    have hDα : D * α b = if b ∈ L then q * dD b + D * r b else 0 := by
      split_ifs with hb
      · exact hα b hb
      · rw [hα0 b hb, mul_zero]
    have h2 : D * ∑ a ∈ L, α a * Dx b (Y a) =
        q * ∑ a ∈ L, Dx b (Y a) * dD a + D * ∑ a ∈ L, r a * Dx b (Y a) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      linear_combination Dx b (Y a) * hα a ha
    rw [h1] at h2
    simp only [B]
    split_ifs with hb
    · rw [if_pos hb] at hDα; linear_combination (-1 : K) * h2 + γ * hDα
    · rw [if_neg hb] at hDα; linear_combination (-1 : K) * h2 + γ * hDα
  rw [heq]
  exact mul_D_lt_one v hD hB

/-- **nilpotence forces positive order**: `M c ≡ γ c`, `M^N c ≡ 0`, `c` with a unit entry ⇒ `v γ < 1` -/
theorem lt_one_of_nil (M : Matrix ι ι K) (hM : ∀ b a, v (M b a) ≤ 1) (c : ι → K) (γ : K)
    (hγ : v γ ≤ 1) (hc : ∀ b, v (M.mulVec c b - γ * c b) < 1) (N : ℕ)
    (hN : ∀ b, v ((M ^ N).mulVec c b) < 1) (b₀ : ι) (hb₀ : v (c b₀) = 1) : v γ < 1 := by
  have step : ∀ n, ∀ b, v ((M ^ n).mulVec c b - γ ^ n * c b) < 1 := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      have : (M ^ (n + 1)).mulVec c b - γ ^ (n + 1) * c b =
          ∑ a, M b a * ((M ^ n).mulVec c a - γ ^ n * c a) + γ ^ n * (M.mulVec c b - γ * c b) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [show ∑ a, M b a * (γ ^ n * c a) = ∑ a, γ ^ n * (M b a * c a) from
          Finset.sum_congr rfl fun a _ => by ring]
        ring
      rw [this]
      refine Valuation.map_add_lt _ (Valuation.map_sum_lt' _ zero_lt_one fun a _ => ?_) ?_
      · rw [mul_comm]; exact mul_lt_one_of_lt_le v (ih a) (hM b a)
      · rw [mul_comm]; exact mul_lt_one_of_lt_le v (hc b) (by rw [map_pow]; exact pow_le_one₀ zero_le hγ)
  have h1 : v (γ ^ N * c b₀) < 1 := by
    have : γ ^ N * c b₀ = (M ^ N).mulVec c b₀ - ((M ^ N).mulVec c b₀ - γ ^ N * c b₀) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hN b₀) (step N b₀))
  rw [map_mul, hb₀, mul_one, map_pow] at h1
  by_contra h
  exact absurd h1 (not_lt.2 (one_le_pow₀ (not_lt.1 h)))

/-- **adding over `Δ`**: at each `t`, either no pole and a regular eigenvalue, or a pole of order at
most two and an eigenvalue of order at least one; then `v(∏ m_t · (∏ γ_t)²) ≤ 1` -/
theorem prod_le_one_of_poles {τ : Type*} (s : Finset τ) (m γ : τ → K) (D : K)
    (h : ∀ t ∈ s, (v (m t) ≤ 1 ∧ v (γ t) ≤ 1) ∨ (v (D ^ 2 * m t) ≤ 1 ∧ v (γ t) ≤ v D)) :
    v ((∏ t ∈ s, m t) * (∏ t ∈ s, γ t) ^ 2) ≤ 1 := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_le_one fun t ht => ?_
  rcases h t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [map_mul, map_pow]; exact _root_.mul_le_one h1 (pow_le_one₀ zero_le h2)
  · rw [map_mul, map_pow]
    calc v (m t) * v (γ t) ^ 2 ≤ v (m t) * v D ^ 2 :=
          by gcongr; exact zero_le
      _ = v (D ^ 2 * m t) := by rw [map_mul, map_pow, mul_comm]
      _ ≤ 1 := h1

/-- **B4.9, the branch "inertia fixes `ℓ`"** (mixednorm.md l.94–117). With the expansion
`D α_{i,a} = q ∂_aD + D r_a` (regular `r` with regular derivatives), the logarithmic equations on `G`,
`v q = 1` and `D` involving two lists (`∂_uD`, `∂_wD` units, `u`, `w` on different lists):
(i) every `d_iD` kills the reduced `G`; (ii) if `J_Yᵗ` is nilpotent modulo `D` on every regular covector
killing the reduced `G`, then `γ = ℓ(Y) = α_i(Y)` (regular, with regular derivatives) has `v γ < 1`. -/
theorem inertia_fixed_branch (lst : ι → Fin 3) (α : Fin 3 → ι → K) (G : Set (ι → K))
    (hα0 : ∀ i b, lst b ≠ i → α i b = 0) (hD : v D < 1) (hq : v q = 1) (hq' : ∀ b, Dx b q = 0)
    (hDx : ∀ b, Dx b D = dD b) (hdD : ∀ a, v (dD a) ≤ 1) (hdD' : ∀ a c, v (Dx c (dD a)) ≤ 1)
    (hr : ∀ a, v (r a) ≤ 1) (hr' : ∀ a c, v (Dx c (r a)) ≤ 1)
    (hα : ∀ i a, lst a = i → D * α i a = q * dD a + D * r a)
    (hE : ∀ i, ∀ g ∈ G, ∀ b, ∑ a, Dx b (α i a) * g a + α i b * ∑ a, α i a * g a = 0)
    (u w : ι) (huw : lst u ≠ lst w) (hu : v (dD u) = 1) (hw : v (dD w) = 1) :
    (∀ i, ∀ g ∈ G, (∀ a, v (g a) ≤ 1) →
      v (∑ a ∈ Finset.univ.filter (fun a => lst a = i), dD a * g a) < 1) ∧
    ∀ Y ∈ G, (∀ a c, v (Dx c (Y a)) ≤ 1) → ∀ γ : K,
      (∀ i, ∑ a, α i a * Y a = γ) → v γ ≤ 1 → (∀ c, v (Dx c γ) ≤ 1) →
      (∀ c : ι → K, (∀ a, v (c a) ≤ 1) →
        (∀ g ∈ G, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1) →
        ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a => Dx b (Y a)) ^ N).mulVec c b) < 1) →
      v γ < 1 := by
  have hq1 : v q ≤ 1 := hq.le
  have part1 : ∀ i, ∀ g ∈ G, (∀ a, v (g a) ≤ 1) →
      v (∑ a ∈ Finset.univ.filter (fun a => lst a = i), dD a * g a) < 1 := by
    intro i g hg hgr
    obtain ⟨b, hb, hbu⟩ : ∃ b, lst b ≠ i ∧ v (dD b) = 1 := by
      by_cases h : lst u = i
      · exact ⟨w, fun h' => huw (h.trans h'.symm), hw⟩
      · exact ⟨u, h, hu⟩
    have := tangent_lt_one v Dx (Finset.univ.filter (fun a => lst a = i)) (α i) D q dD r
      (fun b hb => hα0 i b fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) hD hq1 hq'
      hDx hdD' hr' (fun a ha => hα i a (Finset.mem_filter.1 ha).2) g hgr b
      (fun h => hb (Finset.mem_filter.1 h).2) (hE i g hg b)
    rw [mul_comm] at this
    exact lt_one_of_mul_unit v this (by rw [map_mul, hq, hbu, one_mul])
  refine ⟨part1, fun Y hY hY' γ hγeq hγ hγ' hnil => ?_⟩
  set i := lst u
  set L := Finset.univ.filter (fun a => lst a = i)
  let c : ι → K := fun a => if lst a = i then dD a else 0
  have hc : ∀ a, v (c a) ≤ 1 := fun a => by
    simp only [c]; split_ifs
    · exact hdD a
    · simp
  have hcG : ∀ g ∈ G, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1 := fun g hg hgr => by
    have : ∑ a, c a * g a = ∑ a ∈ L, dD a * g a := by
      simp only [c, L, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [this]; exact part1 i g hg hgr
  obtain ⟨N, hN⟩ := hnil c hc hcG
  set M := Matrix.of fun b a => Dx b (Y a)
  have hMc : ∀ b, v (M.mulVec c b - γ * c b) < 1 := fun b => by
    have h := eigen_congr v Dx L (α i) D q dD r
      (fun b hb => hα0 i b fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) hD hr
      (fun a ha => hα i a (Finset.mem_filter.1 ha).2) Y hY' (by rw [hγeq i]; exact hγ)
      (by rw [hγeq i]; exact hγ') b (hE i Y hY b)
    rw [hγeq i] at h
    have e : ∑ a ∈ L, Dx b (Y a) * dD a - (if b ∈ L then γ * dD b else 0) =
        M.mulVec c b - γ * c b := by
      simp only [M, c, L, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [e, mul_comm] at h
    exact lt_one_of_mul_unit v h hq
  exact lt_one_of_nil v M (fun b a => hY' a b) c γ hγ hMc N hN u (by simp [c, i, hu])

end IF

end S45

end Circle
