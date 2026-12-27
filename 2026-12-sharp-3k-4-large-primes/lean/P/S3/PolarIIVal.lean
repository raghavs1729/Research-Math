import P.S3.PolarIISat

/-!
# S3/PolarIIVal — coefficients along a saturated basis are integral

Source: w2-a6.tex, proof of Lemma `lem:w2-polar`(a), l.863–867: the lattice at `T_n` is the same as the
`s`-adic one after identifying the parameter. In a valued field `(K, A)`: if `w_1, …, w_r` are integral vectors with
a unit maximal minor, an integral combination `Σ Φ_j w_j` has integral coefficients (`coeffs_integral`). For a
saturated basis `b_j` of `ℂ(s,v,t)`-vectors pushed to `Ω` (with the valuation ring `V` of the spectral argument) the unit minor
comes from the linear independence of the reductions (`coeffs_integral_Ω`).
-/

open MvPolynomial Circle
open scoped Matrix

noncomputable section

namespace S3.PII

open PV

section generic

variable {K : Type*} [Field K] (A : ValuationSubring K)

theorem v_adj_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ p q, A.valuation (M p q) ≤ 1) (p q : n) : A.valuation (M.adjugate p q) ≤ 1 := by
  let MA : Matrix n n A := fun p q => ⟨M p q, (A.valuation_le_one_iff _).1 (hM p q)⟩
  have : M = A.subtype.mapMatrix MA := by ext; rfl
  rw [this, ← RingHom.map_adjugate]
  exact A.valuation_le_one _

theorem v_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ p q, A.valuation (M p q) ≤ 1) : A.valuation M.det ≤ 1 := by
  let MA : Matrix n n A := fun p q => ⟨M p q, (A.valuation_le_one_iff _).1 (hM p q)⟩
  have : M = A.subtype.mapMatrix MA := by ext; rfl
  rw [this, ← RingHom.map_det]
  exact A.valuation_le_one _

/-- **integral coefficients** along integral vectors with a unit maximal minor -/
theorem coeffs_integral {ι : Type*} {r : ℕ} (w : Fin r → ι → K) (hw : ∀ j i, A.valuation (w j i) ≤ 1)
    (I : Fin r → ι) (hdet : A.valuation (Matrix.of fun p q => w q (I p)).det = 1)
    (Φ : Fin r → K) (hY : ∀ i, A.valuation (∑ j, Φ j * w j i) ≤ 1) : ∀ j, A.valuation (Φ j) ≤ 1 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨j1, hj1⟩ := h
  obtain ⟨j0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => A.valuation (Φ j)) ⟨j1, Finset.mem_univ _⟩
  have h0 : 1 < A.valuation (Φ j0) := lt_of_lt_of_le hj1 (hmax j1 (Finset.mem_univ _))
  have hΦ0 : Φ j0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; simp at h0
  have hv0 : A.valuation (Φ j0) ≠ 0 := (Valuation.ne_zero_iff _).2 hΦ0
  set lam : Fin r → K := fun j => Φ j / Φ j0
  set M := Matrix.of fun p q => w q (I p)
  have hMl : ∀ p, A.valuation ((M *ᵥ lam) p) < 1 := by
    intro p
    have e : (M *ᵥ lam) p = (∑ j, Φ j * w j (I p)) / Φ j0 := by
      simp only [M, lam, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, map_div₀, div_lt_one₀ (pos_iff_ne_zero.2 hv0)]
    exact lt_of_le_of_lt (hY _) h0
  have key : M.det * lam j0 = (M.adjugate *ᵥ (M *ᵥ lam)) j0 := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hlt : A.valuation (M.det * lam j0) < 1 := by
    rw [key]
    simp only [Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_lt _ one_ne_zero fun p _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_adj_le A M (fun p q => hw q (I p)) j0 p)) (hMl p)
  have hl0 : lam j0 = 1 := div_self hΦ0
  rw [hl0, mul_one, hdet] at hlt
  exact lt_irrefl _ hlt

end generic

variable {m₁ m₂ m₃ : ℕ}

/-- **integral coefficients along a saturated basis**, in `Ω` -/
theorem coeffs_integral_Ω {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (bb : Fin r → Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃) (hb : ∀ j a, RegRed (b j a) (bb j a))
    (hli : LinearIndependent (Kvt m₁ m₂ m₃) bb) (Φ : Fin r → Ω m₁ m₂ m₃)
    (hY : ∀ a, val (∑ j, Φ j * φ (b j a)) ≤ 1) : ∀ j, val (Φ j) ≤ 1 := by
  classical
  let B : Matrix (Idx m₁ m₂ m₃) (Fin r) (Kvt m₁ m₂ m₃) := Matrix.of fun a j => bb j a
  have hrank : B.rank = r := by
    rw [← Matrix.finrank_span_range_col]
    have : Set.range B.col = Set.range bb := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨ρ, κ, hdet⟩ := Matrix.exists_submatrix_det_ne_zero B
  have hκ : Function.Injective κ := by
    intro i i' h
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (by intro p; simp [Matrix.submatrix, h]))
  have hκb : Function.Bijective κ := by
    rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hκ, by rw [Fintype.card_fin, Fintype.card_fin, hrank]⟩
  -- the unit minor
  have hRR := regRed_det (Matrix.of fun p q => b (κ q) (ρ p)) (B.submatrix ρ κ) fun p q => hb (κ q) (ρ p)
  obtain ⟨hv1, hv2⟩ := regRed_val hRR
  have hu := val_ψ_unit hdet
  have hdetΩ : val (Matrix.of fun p q => φ (b (κ q) (ρ p))).det = 1 := by
    have e : (Matrix.of fun p q => φ (b (κ q) (ρ p))).det = φ (Matrix.of fun p q => b (κ q) (ρ p)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]
    have := Valuation.map_add_eq_of_lt_left val (lt_of_lt_of_eq hv2 hu.symm)
    rwa [add_sub_cancel, hu] at this
  have hw : ∀ j a, val (φ (b j a)) ≤ 1 := fun j a => (regRed_val (hb j a)).1
  have hY' : ∀ a, val (∑ j, Φ (κ j) * φ (b (κ j) a)) ≤ 1 := by
    intro a
    rw [Fintype.sum_bijective κ hκb (fun j => Φ (κ j) * φ (b (κ j) a)) (fun j => Φ j * φ (b j a))
      (fun _ => rfl)]
    exact hY a
  have := coeffs_integral (V : ValuationSubring (Ω m₁ m₂ m₃)) (fun j a => φ (b (κ j) a)) (fun j a => hw _ a) ρ
    hdetΩ (fun j => Φ (κ j)) hY'
  intro j
  obtain ⟨j', rfl⟩ := hκb.2 j
  exact this j'

end S3.PII
