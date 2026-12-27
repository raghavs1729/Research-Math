import P.S45.RamCore
import Mathlib.Algebra.BigOperators.Fin

/-!
# S45/RamEigen — B4.5 (i), (iii), branch "inertia moves `ℓ`": order `η − 1` and nilpotence

Source: activelog.md l.173–209, "Positive fields". Notation as in `S45/RamCore`; `Y` a
field of `G` with `γ^ℓ = ℓ(Y) = α^ℓ(Y)`, `γ^μ = μ(Y)` regular, and `δ = γ^ℓ − γ^μ = b π + ε` with
`v ε < v π` (order `≥ η`, by tangency), `v(P ∂ε) < v π`.

* `moved_order_eta` — the order `η − 1` part of the difference of the two logarithmic equations, i.e. the
  source's (5) multiplied by `η c`: `η c J_Yᵗ d_iP ≡ (η c γ^ℓ + q b) d_iP + η b dP` modulo the maximal ideal
  (indexing: `(J_Yᵗ w)_b = ∑_a ∂_b Y_a w_a`).
* `moved_eigen` — from (5) for the three lists, nilpotence of `J_Yᵗ` on regular covectors killing the
  reduced `G`, and the disjoint supports of `d_1P, d_2P, d_3P`: `v(ℓ(Y)) < 1` and `J_Yᵗ d_iP ≡ 0` (the
  (iii)). The source's two cases ("one `d_iP` vanishes on reduction" / "the three are
  independent") are the two cases of the proof.
* `moved_no_fractional` — exclusion of an order `0 < θ < 1` of `ℓ(Y)` by the order `θ − 1` part of (1):
  `θ dP ≡ −q d_iP` for every list, impossible by disjoint supports.
-/

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
variable {R : Type*} [CommRing R] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∂_b γ = ∑ ∂_b α_a Y_a + ∑ α_a ∂_b Y_a`, so log equation at `g = Y` reads
`∂_b γ − ∑ α_a ∂_b Y_a + α_b γ = 0` -/
theorem logEq_Y (d : Derivation R K K) (α Y : ι → K) (b : K)
    (h : ∑ a, d (α a) * Y a + b * ∑ a, α a * Y a = 0) :
    d (∑ a, α a * Y a) - ∑ a, α a * d (Y a) + b * ∑ a, α a * Y a = 0 := by
  have e : d (∑ a, α a * Y a) = ∑ a, d (α a) * Y a + ∑ a, α a * d (Y a) := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]; linear_combination h

/-- **(5)**, multiplied by `η c`: the order `η − 1` part of the difference of the two log equations at
`g = Y` -/
theorem moved_order_eta (Dx : ι → Derivation R K K) (L : Finset ι) (αl αm : ι → K)
    (P π η c q bb ε : K) (dP r' e Y : ι → K)
    (hl0 : ∀ b ∉ L, αl b = 0) (hm0 : ∀ b ∉ L, αm b = 0)
    (hP : v P < 1) (hπ0 : π ≠ 0) (hπ : ∀ b, P * Dx b π = η * π * dP b)
    (hc : v c ≤ 1) (hη1 : v η ≤ 1) (hq : v q ≤ 1)
    (hdP : ∀ a, v (dP a) ≤ 1) (hr' : ∀ a, v (P * r' a) < 1)
    (hm : ∀ a ∈ L, P * αm a = q * dP a + P * r' a)
    (hE : ∀ a ∈ L, P * (αl a - αm a) = η * c * π * dP a + P * e a)
    (he : ∀ a, v (P * e a) < v π)
    (hY' : ∀ a b, v (Dx b (Y a)) ≤ 1)
    (hγl : v (∑ a, αl a * Y a) ≤ 1)
    (hδ : ∑ a, αl a * Y a - ∑ a, αm a * Y a = bb * π + ε)
    (hbb : v bb ≤ 1) (hbb' : ∀ b, v (Dx b bb) ≤ 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
    (hEl : ∀ b, ∑ a, Dx b (αl a) * Y a + αl b * ∑ a, αl a * Y a = 0)
    (hEm : ∀ b, ∑ a, Dx b (αm a) * Y a + αm b * ∑ a, αm a * Y a = 0) (b : ι) :
    v (bb * η * dP b - η * c * ∑ a ∈ L, Dx b (Y a) * dP a +
      (if b ∈ L then (η * c * ∑ a, αl a * Y a + q * bb) * dP b else 0)) < 1 := by
  set γl := ∑ a, αl a * Y a
  set γm := ∑ a, αm a * Y a
  have hπpos : (0 : Γ₀) < v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hπ0)
  have h1 := logEq_Y (Dx b) αl Y (αl b) (hEl b)
  have h2 := logEq_Y (Dx b) αm Y (αm b) (hEm b)
  -- the difference, with the sums restricted to `L`
  have hsub : ∀ f : ι → K, (∀ a ∉ L, f a = 0) →
      ∑ a, f a * Dx b (Y a) = ∑ a ∈ L, f a * Dx b (Y a) := fun f hf =>
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hf a ha, zero_mul]).symm
  rw [hsub _ hl0] at h1
  rw [hsub _ hm0] at h2
  have hdδ : P * Dx b (γl - γm) = π * (P * Dx b bb) + bb * (η * π * dP b) + P * Dx b ε := by
    rw [hδ]
    simp only [map_add, Derivation.leibniz, smul_eq_mul]
    linear_combination bb * hπ b
  set S2 := ∑ a ∈ L, P * e a * Dx b (Y a)
  have hS2 : v S2 < v π := Valuation.map_sum_lt' _ hπpos fun a _ => mul_lt_of_lt v (he a) (hY' a b)
  have hJ : P * ∑ a ∈ L, (αl a - αm a) * Dx b (Y a) =
      η * c * π * ∑ a ∈ L, Dx b (Y a) * dP a + S2 := by
    simp only [S2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by linear_combination Dx b (Y a) * hE a ha
  have hsplit : ∑ a ∈ L, (αl a - αm a) * Dx b (Y a) =
      ∑ a ∈ L, αl a * Dx b (Y a) - ∑ a ∈ L, αm a * Dx b (Y a) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have hbase : P * Dx b (γl - γm) - P * ∑ a ∈ L, (αl a - αm a) * Dx b (Y a) +
      P * (αl b * γl - αm b * γm) = 0 := by
    rw [map_sub, hsplit]; linear_combination P * h1 - P * h2
  -- the small terms
  set Ssm := P * Dx b ε - S2 + (if b ∈ L then P * e b * γl + q * dP b * ε + P * r' b * ε else 0)
  have hSsm : v Ssm < v π := by
    refine Valuation.map_add_lt _ (Valuation.map_sub_lt _ (hε' b) hS2) ?_
    split_ifs
    · refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (mul_lt_of_lt v (he b) hγl) ?_) ?_
      · rw [mul_comm]; exact mul_lt_of_lt v hε (mul_le_one_v v hq (hdP b))
      · rw [mul_comm]; exact mul_lt_of_lt v hε (hr' b).le
    · simpa using hπpos
  set B := Dx b bb + (if b ∈ L then r' b * bb else 0)
  have hB : v (P * B) < 1 := by
    rw [mul_add]
    refine Valuation.map_add_lt _ (mul_lt_one_of_lt_le v hP (hbb' b)) ?_
    split_ifs
    · rw [← mul_assoc]; exact mul_lt_one_of_lt_le v (hr' b) hbb
    · simp
  have key : π * (bb * η * dP b - η * c * ∑ a ∈ L, Dx b (Y a) * dP a +
      (if b ∈ L then (η * c * γl + q * bb) * dP b else 0)) = -(π * (P * B) + Ssm) := by
    simp only [B, Ssm]
    split_ifs with hb
    · have hEb : P * (αl b - αm b) = η * c * π * dP b + P * e b := hE b hb
      have hmb := hm b hb
      linear_combination hbase - hdδ + hJ - γl * hEb - (bb * π + ε) * hmb - P * αm b * hδ
    · rw [hl0 b hb, hm0 b hb] at hbase
      linear_combination hbase - hdδ + hJ
  refine lt_of_mul_lt v hπ0 ?_
  rw [key, Valuation.map_neg]
  refine Valuation.map_add_lt _ ?_ hSsm
  rw [map_mul]
  exact mul_lt_of_lt_one_right hπpos hB

theorem sm_add {x y : K} (hx : v x < 1) (hy : v y < 1) : v (x + y) < 1 := Valuation.map_add_lt _ hx hy

theorem sm_sub {x y : K} (hx : v x < 1) (hy : v y < 1) : v (x - y) < 1 := Valuation.map_sub_lt _ hx hy

theorem sm_of_eq {x y : K} (h : x = y) (hy : v y < 1) : v x < 1 := h ▸ hy

theorem sm_cancel_unit {x u : K} (h : v (u * x) < 1) (hu : v u = 1) : v x < 1 := by
  rwa [map_mul, hu, one_mul] at h

theorem mulVec_small (M : Matrix ι ι K) (hM : ∀ b a, v (M b a) ≤ 1) (w : ι → K) (hw : ∀ a, v (w a) < 1)
    (b : ι) : v (M.mulVec w b) < 1 :=
  Valuation.map_sum_lt' _ zero_lt_one fun a _ => by
    rw [mul_comm]; exact mul_lt_one_of_lt_le v (hw a) (hM b a)

/-- **the nilpotence step of B4.5 (i), (iii)**: from (5) `κ J c_i ≡ β dP + λ c_i` for the three list
parts `c_i` of `dP` (disjoint supports), nilpotence of `J` on their combinations, a unit entry of `dP`
and `v 3 = 1`: `λ ≡ 0`, `β ≡ 0` and `J c_i ≡ 0`. -/
theorem moved_eigen (lst : ι → Fin 3) (dP : ι → K) (M : Matrix ι ι K) (β lam κ : K)
    (hM : ∀ b a, v (M b a) ≤ 1) (hdP : ∀ a, v (dP a) ≤ 1) (b₀ : ι) (hb₀ : v (dP b₀) = 1)
    (hκ : v κ = 1) (hβ : v β ≤ 1) (hlam : v lam ≤ 1) (h3 : v (3 : K) = 1)
    (h5 : ∀ i b, v (β * dP b - κ * M.mulVec (fun a => if lst a = i then dP a else 0) b +
      lam * (if lst b = i then dP b else 0)) < 1)
    (hnil : ∀ x : Fin 3 → K, (∀ i, v (x i) ≤ 1) →
      ∃ N : ℕ, ∀ b, v ((M ^ N).mulVec (fun a => ∑ i, x i * if lst a = i then dP a else 0) b) < 1) :
    v lam < 1 ∧ v β < 1 ∧
      ∀ i b, v (M.mulVec (fun a => if lst a = i then dP a else 0) b) < 1 := by
  set c : Fin 3 → ι → K := fun i a => if lst a = i then dP a else 0 with hcdef
  have hc : ∀ i a, v (c i a) ≤ 1 := fun i a => by
    simp only [c]; split_ifs
    · exact hdP a
    · simp
  have hκ0 : κ ≠ 0 := fun h => by rw [h, map_zero] at hκ; exact zero_ne_one hκ
  have hκκ : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ0
  have hκi : v κ⁻¹ = 1 := by rw [map_inv₀, hκ, inv_one]
  have hsumc : ∀ a, c 0 a + c 1 a + c 2 a = dP a := fun a => by
    simp only [c]
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) (lst a) with h | h | h <;>
      simp [h]
  have hcomb : ∀ x : Fin 3 → K, ∀ b, M.mulVec (fun a => ∑ i, x i * c i a) b =
      x 0 * M.mulVec (c 0) b + x 1 * M.mulVec (c 1) b + x 2 * M.mulVec (c 2) b := fun x b => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1; congr 1
    all_goals exact Finset.sum_congr rfl fun a _ => by ring
  have hcs : ∀ (x : Fin 3 → K) b, ∑ i, x i * c i b = x 0 * c 0 b + x 1 * c 1 b + x 2 * c 2 b :=
    fun x b => Fin.sum_univ_three _
  -- the eigenvalue test on a combination `w = ∑ x_i c_i` with a unit entry
  have test : ∀ (x : Fin 3 → K) (μ : K), (∀ i, v (x i) ≤ 1) → v μ ≤ 1 →
      (∀ b, v (M.mulVec (fun a => ∑ i, x i * c i a) b - μ * ∑ i, x i * c i b) < 1) →
      (∃ a, v (∑ i, x i * c i a) = 1) → v μ < 1 := fun x μ hx hμ hev ⟨a, ha⟩ => by
    obtain ⟨N, hN⟩ := hnil x hx
    exact lt_one_of_nil v M hM _ μ hμ hev N hN a ha
  have h5' : ∀ i b, v (β * dP b - κ * M.mulVec (c i) b + lam * c i b) < 1 := h5
  -- `x = 1`: `J dP ≡ κ⁻¹ (λ + 3β) dP`
  set one : Fin 3 → K := fun _ => 1
  have hone : ∀ b, M.mulVec (fun a => ∑ i, one i * c i a) b - κ⁻¹ * (lam + 3 * β) * ∑ i, one i * c i b
      = -κ⁻¹ * ((β * dP b - κ * M.mulVec (c 0) b + lam * c 0 b) +
          (β * dP b - κ * M.mulVec (c 1) b + lam * c 1 b) +
          (β * dP b - κ * M.mulVec (c 2) b + lam * c 2 b)) := fun b => by
    rw [hcomb, hcs]
    simp only [one]
    linear_combination (-(M.mulVec (c 0) b + M.mulVec (c 1) b + M.mulVec (c 2) b)) * hκκ
      + (-κ⁻¹ * 3 * β) * hsumc b
  have hsum : ∀ b, v (M.mulVec (fun a => ∑ i, one i * c i a) b -
      κ⁻¹ * (lam + 3 * β) * ∑ i, one i * c i b) < 1 := fun b => by
    rw [hone, map_mul, Valuation.map_neg, hκi, one_mul]
    exact sm_add v (sm_add v (h5' 0 b) (h5' 1 b)) (h5' 2 b)
  have hone1 : ∀ a, ∑ i, one i * c i a = dP a := fun a => by
    rw [hcs]; simp only [one, one_mul]; exact hsumc a
  have hlamβ : v lam < 1 ∧ v β < 1 := by
    by_cases hA : ∃ j, ∀ a, v (c j a) < 1
    · obtain ⟨j, hj⟩ := hA
      have hβs : v β < 1 := by
        have e : β * dP b₀ = (β * dP b₀ - κ * M.mulVec (c j) b₀ + lam * c j b₀)
            + κ * M.mulVec (c j) b₀ - lam * c j b₀ := by ring
        have : v (β * dP b₀) < 1 := by
          rw [e]
          refine sm_sub v (sm_add v (h5' j b₀) ?_) ?_
          · rw [mul_comm]; exact mul_lt_one_of_lt_le v (mulVec_small v M hM _ hj b₀) hκ.le
          · rw [mul_comm]; exact mul_lt_one_of_lt_le v (hj b₀) hlam
        rwa [map_mul, hb₀, mul_one] at this
      refine ⟨?_, hβs⟩
      have hμ := test one (κ⁻¹ * lam) (fun _ => by simp [one]) (mul_le_one_v v hκi.le hlam)
        (fun b => by
          have e : M.mulVec (fun a => ∑ i, one i * c i a) b - κ⁻¹ * lam * ∑ i, one i * c i b =
              (M.mulVec (fun a => ∑ i, one i * c i a) b - κ⁻¹ * (lam + 3 * β) * ∑ i, one i * c i b)
                + κ⁻¹ * (3 * β) * dP b := by rw [hone1]; ring
          rw [e]
          refine sm_add v (hsum b) ?_
          rw [show κ⁻¹ * (3 * β) * dP b = κ⁻¹ * 3 * (β * dP b) by ring, map_mul, map_mul, hκi, h3,
            one_mul, one_mul]
          exact mul_lt_one_of_lt_le v hβs (hdP b))
        ⟨b₀, by rw [hone1]; exact hb₀⟩
      rw [map_mul, hκi, one_mul] at hμ
      exact hμ
    · push Not at hA
      obtain ⟨a₀, ha₀⟩ := hA 0
      have ha₀1 : v (c 0 a₀) = 1 := le_antisymm (hc 0 a₀) ha₀
      have hl0 : lst a₀ = 0 := by
        by_contra h; simp [c, h] at ha₀1
      have hc1 : c 1 a₀ = 0 := by simp [c, hl0]
      have hc2 : c 2 a₀ = 0 := by simp [c, hl0]
      set x : Fin 3 → K := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
      have hx0 : x 0 = 1 := rfl
      have hx1 : x 1 = -1 := rfl
      have hx2 : x 2 = 0 := rfl
      have hx : ∀ i, v (x i) ≤ 1 := fun i => by
        simp only [x]; split_ifs <;> simp
      have hμ := test x (κ⁻¹ * lam) hx (mul_le_one_v v hκi.le hlam) (fun b => by
          have e : M.mulVec (fun a => ∑ i, x i * c i a) b - κ⁻¹ * lam * ∑ i, x i * c i b =
              -κ⁻¹ * ((β * dP b - κ * M.mulVec (c 0) b + lam * c 0 b) -
                (β * dP b - κ * M.mulVec (c 1) b + lam * c 1 b)) := by
            rw [hcomb, hcs, hx0, hx1, hx2]
            linear_combination (-(M.mulVec (c 0) b - M.mulVec (c 1) b)) * hκκ
          rw [e, map_mul, Valuation.map_neg, hκi, one_mul]
          exact sm_sub v (h5' 0 b) (h5' 1 b))
        ⟨a₀, by rw [hcs, hx0, hx1, hx2, hc1, hc2]; simpa using ha₀1⟩
      have hlams : v lam < 1 := by rwa [map_mul, hκi, one_mul] at hμ
      refine ⟨hlams, ?_⟩
      have hμ2 := test one (κ⁻¹ * (3 * β)) (fun _ => by simp [one])
        (mul_le_one_v v hκi.le (mul_le_one_v v h3.le hβ)) (fun b => by
          have e : M.mulVec (fun a => ∑ i, one i * c i a) b - κ⁻¹ * (3 * β) * ∑ i, one i * c i b =
              (M.mulVec (fun a => ∑ i, one i * c i a) b - κ⁻¹ * (lam + 3 * β) * ∑ i, one i * c i b)
                + κ⁻¹ * lam * dP b := by rw [hone1]; ring
          rw [e]
          refine sm_add v (hsum b) ?_
          rw [map_mul, map_mul, hκi, one_mul, ← map_mul]
          exact mul_lt_one_of_lt_le v hlams (hdP b))
        ⟨b₀, by rw [hone1]; exact hb₀⟩
      rw [map_mul, hκi, one_mul] at hμ2
      exact sm_cancel_unit v hμ2 h3
  refine ⟨hlamβ.1, hlamβ.2, fun i b => ?_⟩
  refine sm_cancel_unit v (x := M.mulVec (c i) b) (u := κ) ?_ hκ
  have e : κ * M.mulVec (c i) b = -(β * dP b - κ * M.mulVec (c i) b + lam * c i b) + β * dP b +
      lam * c i b := by ring
  rw [e]
  refine sm_add v (sm_add v (by rw [Valuation.map_neg]; exact h5' i b)
    (mul_lt_one_of_lt_le v hlamβ.2 (hdP b))) (mul_lt_one_of_lt_le v hlamβ.1 (hc i b))

/-- **exclusion of a fractional order** (activelog.md l.198–207): if `ℓ(Y) = λ₀ π + ε` with `π = P^θ`,
`0 < θ < 1` (`v P < v π`), then the order `θ − 1` part of the log equation (1) gives
`λ₀ (θ + q [b ∈ list i]) ∂_bP ≡ 0` at every index `b`. Inputs: the negative-order part of `α` is a multiple
of `d_iP` (`P α = φ dP + P s`, `φ ≡ q`, `s` regular) and `P ∣ J_Yᵗ d_iP` (B4.5 (iii)). -/
theorem moved_theta (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K)
    (P π θ φ q l0 ε : K) (dP s Y : ι → K)
    (hα0 : ∀ b ∉ L, α b = 0) (hP : v P < 1) (hπ0 : π ≠ 0) (hθ : v P < v π)
    (hπ : ∀ b, P * Dx b π = θ * π * dP b)
    (hφ : v φ ≤ 1) (hφq : v (φ - q) < 1) (hs : ∀ a, v (s a) ≤ 1)
    (hα : ∀ a ∈ L, P * α a = φ * dP a + P * s a)
    (hdP : ∀ a, v (dP a) ≤ 1) (hY' : ∀ a b, v (Dx b (Y a)) ≤ 1)
    (hJ : ∀ b, v (∑ a ∈ L, Dx b (Y a) * dP a) ≤ v P)
    (hγ : v (∑ a, α a * Y a) ≤ 1) (hdec : ∑ a, α a * Y a = l0 * π + ε)
    (hl0 : v l0 ≤ 1) (hl0' : ∀ b, v (Dx b l0) ≤ 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
    (hE : ∀ b, ∑ a, Dx b (α a) * Y a + α b * ∑ a, α a * Y a = 0) (b : ι) :
    v (l0 * (θ + q * (if b ∈ L then 1 else 0)) * dP b) < 1 := by
  set γ := ∑ a, α a * Y a
  have hπpos : (0 : Γ₀) < v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hπ0)
  have h1 := logEq_Y (Dx b) α Y (α b) (hE b)
  have hsub : ∑ a, α a * Dx b (Y a) = ∑ a ∈ L, α a * Dx b (Y a) :=
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hα0 a ha, zero_mul]).symm
  rw [hsub] at h1
  have hdγ : P * Dx b γ = π * (P * Dx b l0) + l0 * (θ * π * dP b) + P * Dx b ε := by
    rw [hdec]
    simp only [map_add, Derivation.leibniz, smul_eq_mul]
    linear_combination l0 * hπ b
  set S3 := ∑ a ∈ L, P * s a * Dx b (Y a)
  have hJα : P * ∑ a ∈ L, α a * Dx b (Y a) = φ * ∑ a ∈ L, Dx b (Y a) * dP a + S3 := by
    simp only [S3, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by linear_combination Dx b (Y a) * hα a ha
  have hlt : ∀ x : K, v x ≤ v P → v x < v π := fun x hx => lt_of_le_of_lt hx hθ
  have hPreg : ∀ x : K, v x ≤ 1 → v (P * x) < v π := fun x hx =>
    hlt _ (by rw [map_mul]; exact mul_le_of_le_one_right' hx)
  set Ssm := π * (P * Dx b l0) + P * Dx b ε - φ * ∑ a ∈ L, Dx b (Y a) * dP a - S3 +
    (if b ∈ L then (φ - q) * l0 * π * dP b + φ * dP b * ε + P * s b * γ else 0)
  have hSsm : v Ssm < v π := by
    refine Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
      (Valuation.map_add_lt _ ?_ (hε' b)) ?_) ?_) ?_
    · exact mul_P_lt v hπ0 hP (hl0' b)
    · exact hlt _ (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hφ) (hJ b))
    · exact Valuation.map_sum_lt' _ hπpos fun a _ => by
        rw [mul_assoc]; exact hPreg _ (mul_le_one_v v (hs a) (hY' a b))
    · split_ifs
      · refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
        · rw [show (φ - q) * l0 * π * dP b = π * ((φ - q) * (l0 * dP b)) by ring]
          rw [map_mul]
          exact mul_lt_of_lt_one_right hπpos
            (mul_lt_one_of_lt_le v hφq (mul_le_one_v v hl0 (hdP b)))
        · rw [mul_comm]; exact mul_lt_of_lt v hε (mul_le_one_v v hφ (hdP b))
        · rw [mul_assoc]; exact hPreg _ (mul_le_one_v v (hs b) hγ)
      · simpa using hπpos
  have key : π * (l0 * (θ + q * (if b ∈ L then 1 else 0)) * dP b) = -Ssm := by
    simp only [Ssm]
    split_ifs with hb
    · have hb' := hα b hb
      linear_combination P * h1 - hdγ + hJα - γ * hb' - (q * dP b) * hdec
        + (q * dP b - φ * dP b) * hdec
    · rw [hα0 b hb] at h1
      linear_combination P * h1 - hdγ + hJα
  refine lt_of_mul_lt v hπ0 ?_
  rw [key, Valuation.map_neg]
  exact hSsm

/-- **B4.5 (i) (first half) and (iii), branch "inertia moves `ℓ`"**: (5) for the three lists
(`moved_order_eta`) and the nilpotence step (`moved_eigen`) give `v(ℓ(Y)) < 1` and `J_Yᵗ d_iP ≡ 0`. -/
theorem moved_positive (Dx : ι → Derivation R K K) (lst : ι → Fin 3) (αl αm r' e : Fin 3 → ι → K)
    (P π η c q bb ε γ γm : K) (dP Y : ι → K)
    (hl0 : ∀ i b, lst b ≠ i → αl i b = 0) (hm0 : ∀ i b, lst b ≠ i → αm i b = 0)
    (hP : v P < 1) (hπ0 : π ≠ 0) (hπ : ∀ b, P * Dx b π = η * π * dP b)
    (hc : v c = 1) (hη : v η = 1) (hq : v q ≤ 1) (h3 : v (3 : K) = 1)
    (hdP : ∀ a, v (dP a) ≤ 1) (b₀ : ι) (hb₀ : v (dP b₀) = 1) (hr' : ∀ i a, v (P * r' i a) < 1)
    (hm : ∀ i a, lst a = i → P * αm i a = q * dP a + P * r' i a)
    (hE : ∀ i a, lst a = i → P * (αl i a - αm i a) = η * c * π * dP a + P * e i a)
    (he : ∀ i a, v (P * e i a) < v π)
    (hY' : ∀ a b, v (Dx b (Y a)) ≤ 1)
    (hγl : ∀ i, ∑ a, αl i a * Y a = γ) (hγm : ∀ i, ∑ a, αm i a * Y a = γm) (hγ : v γ ≤ 1)
    (hδ : γ - γm = bb * π + ε)
    (hbb : v bb ≤ 1) (hbb' : ∀ b, v (Dx b bb) ≤ 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
    (hEl : ∀ i b, ∑ a, Dx b (αl i a) * Y a + αl i b * ∑ a, αl i a * Y a = 0)
    (hEm : ∀ i b, ∑ a, Dx b (αm i a) * Y a + αm i b * ∑ a, αm i a * Y a = 0)
    (hnil : ∀ x : Fin 3 → K, (∀ i, v (x i) ≤ 1) →
      ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a => Dx b (Y a)) ^ N).mulVec
        (fun a => ∑ i, x i * if lst a = i then dP a else 0) b) < 1) :
    v γ < 1 ∧ ∀ i b, v (∑ a ∈ Finset.univ.filter (fun a => lst a = i), Dx b (Y a) * dP a) < 1 := by
  set M : Matrix ι ι K := Matrix.of fun b a => Dx b (Y a)
  have hMc : ∀ i b, M.mulVec (fun a => if lst a = i then dP a else 0) b =
      ∑ a ∈ Finset.univ.filter (fun a => lst a = i), Dx b (Y a) * dP a := fun i b => by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite,
      Finset.sum_const_zero, add_zero]
  have h5 : ∀ i b, v (bb * η * dP b - η * c * M.mulVec (fun a => if lst a = i then dP a else 0) b +
      (η * c * γ + q * bb) * (if lst b = i then dP b else 0)) < 1 := fun i b => by
    have h := moved_order_eta v Dx (Finset.univ.filter (fun a => lst a = i)) (αl i) (αm i) P π η c q
      bb ε dP (r' i) (e i) Y
      (fun b hb => hl0 i b fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      (fun b hb => hm0 i b fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      hP hπ0 hπ hc.le hη.le hq hdP (hr' i) (fun a ha => hm i a (Finset.mem_filter.1 ha).2)
      (fun a ha => hE i a (Finset.mem_filter.1 ha).2) (he i) hY' (by rw [hγl i]; exact hγ)
      (by rw [hγl i, hγm i]; exact hδ) hbb hbb' hε hε' (hEl i) (hEm i) b
    rw [hγl i, ← hMc] at h
    convert h using 2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_ite, mul_zero]
  have hκ : v (η * c) = 1 := by rw [map_mul, hη, hc, one_mul]
  obtain ⟨hlam, hβ, hJ⟩ := moved_eigen v lst dP M (bb * η) (η * c * γ + q * bb) (η * c)
    (fun b a => hY' a b) hdP b₀ hb₀ hκ (mul_le_one_v v hbb hη.le)
    (Valuation.map_add_le _ (mul_le_one_v v hκ.le hγ) (mul_le_one_v v hq hbb)) h3 h5 hnil
  refine ⟨?_, fun i b => by rw [← hMc]; exact hJ i b⟩
  have hbb1 : v bb < 1 := by rwa [map_mul, hη, mul_one] at hβ
  have : v (η * c * γ) < 1 := by
    have e : η * c * γ = (η * c * γ + q * bb) - q * bb := by ring
    rw [e]; exact sm_sub v hlam (by rw [mul_comm]; exact mul_lt_one_of_lt_le v hbb1 hq)
  rwa [map_mul, hκ, one_mul] at this

/-- **no fractional order `0 < θ < 1`**: with `θ` a nonzero rational (a unit), `λ₀` a unit and `∂_{b₀}P` a
unit for an index `b₀` off list `i`, the data of `moved_theta` are contradictory. -/
theorem moved_no_fractional (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K)
    (P π θ φ q l0 ε : K) (dP s Y : ι → K)
    (hα0 : ∀ b ∉ L, α b = 0) (hP : v P < 1) (hπ0 : π ≠ 0) (hθ : v P < v π)
    (hπ : ∀ b, P * Dx b π = θ * π * dP b)
    (hφ : v φ ≤ 1) (hφq : v (φ - q) < 1) (hs : ∀ a, v (s a) ≤ 1)
    (hα : ∀ a ∈ L, P * α a = φ * dP a + P * s a)
    (hdP : ∀ a, v (dP a) ≤ 1) (hY' : ∀ a b, v (Dx b (Y a)) ≤ 1)
    (hJ : ∀ b, v (∑ a ∈ L, Dx b (Y a) * dP a) ≤ v P)
    (hγ : v (∑ a, α a * Y a) ≤ 1) (hdec : ∑ a, α a * Y a = l0 * π + ε)
    (hl0 : v l0 = 1) (hl0' : ∀ b, v (Dx b l0) ≤ 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
    (hE : ∀ b, ∑ a, Dx b (α a) * Y a + α b * ∑ a, α a * Y a = 0)
    (hθ1 : v θ = 1) (b₀ : ι) (hb₀L : b₀ ∉ L) (hb₀ : v (dP b₀) = 1) : False := by
  have h := moved_theta v Dx L α P π θ φ q l0 ε dP s Y hα0 hP hπ0 hθ hπ hφ hφq hs hα hdP hY' hJ hγ
    hdec hl0.le hl0' hε hε' hE b₀
  rw [if_neg hb₀L, mul_zero, add_zero, map_mul, map_mul, hl0, hθ1, hb₀, one_mul, one_mul] at h
  exact lt_irrefl _ h

end IF

end S45

end Circle
