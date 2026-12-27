import P.S45.RamEigen

/-!
# S45/RamEigenW — `moved_order_eta`, `moved_positive` with `o(P⁻¹)` derivatives of `b`

`IF.moved_order_eta` and `IF.moved_positive` (`S45/RamEigen`) with the hypothesis
`v(∂_b b) ≤ 1` on the coefficient `b` of `δ = b π + ε` weakened to `v(P ∂_b b) < 1` (it enters only
through `v(π · P ∂_b b) < v π`). At the Puiseux embedding `b = δ/π` has order `≥ 0`, so `P ∂_b b ↦ Θ_b(ι b)`
has positive order, while `∂_b b` itself may have a pole of order `< 1` (`b` need not have integral
exponents). Proofs are those of `S45/RamEigen`, with that one step changed.
-/

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
variable {R : Type*} [CommRing R] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `moved_order_eta` with `v(P ∂ b) < 1` -/
theorem moved_order_eta_w (Dx : ι → Derivation R K K) (L : Finset ι) (αl αm : ι → K)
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
    (hbb : v bb ≤ 1) (hbb' : ∀ b, v (P * Dx b bb) < 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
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
    refine Valuation.map_add_lt _ (hbb' b) ?_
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

/-- `moved_positive` with `v(P ∂ b) < 1` -/
theorem moved_positive_w (Dx : ι → Derivation R K K) (lst : ι → Fin 3) (αl αm r' e : Fin 3 → ι → K)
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
    (hbb : v bb ≤ 1) (hbb' : ∀ b, v (P * Dx b bb) < 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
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
    have h := moved_order_eta_w v Dx (Finset.univ.filter (fun a => lst a = i)) (αl i) (αm i) P π η c q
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

/-- `moved_theta` with `v(P s) < v π`, `v(P ∂ l₀) < 1` -/
theorem moved_theta_w (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K)
    (P π θ φ q l0 ε : K) (dP s Y : ι → K)
    (hα0 : ∀ b ∉ L, α b = 0) (hP : v P < 1) (hπ0 : π ≠ 0) (hθ : v P < v π)
    (hπ : ∀ b, P * Dx b π = θ * π * dP b)
    (hφ : v φ ≤ 1) (hφq : v (φ - q) < 1) (hs : ∀ a, v (P * s a) < v π)
    (hα : ∀ a ∈ L, P * α a = φ * dP a + P * s a)
    (hdP : ∀ a, v (dP a) ≤ 1) (hY' : ∀ a b, v (Dx b (Y a)) ≤ 1)
    (hJ : ∀ b, v (∑ a ∈ L, Dx b (Y a) * dP a) ≤ v P)
    (hγ : v (∑ a, α a * Y a) ≤ 1) (hdec : ∑ a, α a * Y a = l0 * π + ε)
    (hl0 : v l0 ≤ 1) (hl0' : ∀ b, v (P * Dx b l0) < 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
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
    · rw [map_mul]; exact mul_lt_of_lt_one_right hπpos (hl0' b)
    · exact hlt _ (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hφ) (hJ b))
    · exact Valuation.map_sum_lt' _ hπpos fun a _ => by
        exact mul_lt_of_lt v (hs a) (hY' a b)
    · split_ifs
      · refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
        · rw [show (φ - q) * l0 * π * dP b = π * ((φ - q) * (l0 * dP b)) by ring]
          rw [map_mul]
          exact mul_lt_of_lt_one_right hπpos
            (mul_lt_one_of_lt_le v hφq (mul_le_one_v v hl0 (hdP b)))
        · rw [mul_comm]; exact mul_lt_of_lt v hε (mul_le_one_v v hφ (hdP b))
        · exact mul_lt_of_lt v (hs b) hγ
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

/-- `moved_no_fractional` with the same weak hypotheses -/
theorem moved_no_fractional_w (Dx : ι → Derivation R K K) (L : Finset ι) (α : ι → K)
    (P π θ φ q l0 ε : K) (dP s Y : ι → K)
    (hα0 : ∀ b ∉ L, α b = 0) (hP : v P < 1) (hπ0 : π ≠ 0) (hθ : v P < v π)
    (hπ : ∀ b, P * Dx b π = θ * π * dP b)
    (hφ : v φ ≤ 1) (hφq : v (φ - q) < 1) (hs : ∀ a, v (P * s a) < v π)
    (hα : ∀ a ∈ L, P * α a = φ * dP a + P * s a)
    (hdP : ∀ a, v (dP a) ≤ 1) (hY' : ∀ a b, v (Dx b (Y a)) ≤ 1)
    (hJ : ∀ b, v (∑ a ∈ L, Dx b (Y a) * dP a) ≤ v P)
    (hγ : v (∑ a, α a * Y a) ≤ 1) (hdec : ∑ a, α a * Y a = l0 * π + ε)
    (hl0 : v l0 = 1) (hl0' : ∀ b, v (P * Dx b l0) < 1) (hε : v ε < v π) (hε' : ∀ b, v (P * Dx b ε) < v π)
    (hE : ∀ b, ∑ a, Dx b (α a) * Y a + α b * ∑ a, α a * Y a = 0)
    (hθ1 : v θ = 1) (b₀ : ι) (hb₀L : b₀ ∉ L) (hb₀ : v (dP b₀) = 1) : False := by
  have h := moved_theta_w v Dx L α P π θ φ q l0 ε dP s Y hα0 hP hπ0 hθ hπ hφ hφq hs hα hdP hY' hJ hγ
    hdec hl0.le hl0' hε hε' hE b₀
  rw [if_neg hb₀L, mul_zero, add_zero, map_mul, map_mul, hl0, hθ1, hb₀, one_mul, one_mul] at h
  exact lt_irrefl _ h

end IF

end S45

end Circle
