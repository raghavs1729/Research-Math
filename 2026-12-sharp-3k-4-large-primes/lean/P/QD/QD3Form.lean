import P.QD.QD3Conv

/-!
# QD/QD3Form — **`QuarterTranslatesForm` proved**

From `sigma_pow_pOfX_rep` (translates of `p` with `Q`-independent degrees), a common denominator (`common_denom`),
`conv_poly` (back to coefficients in `ℂ[p]` of degree `≤ C`) and the window reindexing (`window_sum`):
`π_j(T) σ^j Y₀` is of form with `π_j = Δ_j^C`, upper exponent raised by `C · |Idx| · Dseq |Idx| n₀`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Kf" => Kzx m₁ m₂ m₃

/-- a common denominator -/
theorem common_denom {D : ℕ} {w v : Idx m₁ m₂ m₃ → Kf} (h : PolyLinRep D w v) :
    ∃ (Δ : Polynomial ℂ) (A : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Polynomial ℂ), Δ ≠ 0 ∧
      Δ.natDegree ≤ Fintype.card (Idx m₁ m₂ m₃) * D ∧
      (∀ i j, (A i j).natDegree ≤ Fintype.card (Idx m₁ m₂ m₃) * D) ∧
      ∀ i, w i = (Polynomial.aeval (Trio.varT : Kf) Δ)⁻¹ * ∑ j, Polynomial.aeval (Trio.varT : Kf) (A i j) * v j := by
  classical
  choose δ A hδ0 hδd hAd hw using h
  set n := Fintype.card (Idx m₁ m₂ m₃)
  refine ⟨∏ i, δ i, fun i j => (∏ i' ∈ Finset.univ.erase i, δ i') * A i j,
    Finset.prod_ne_zero_iff.2 fun i _ => hδ0 i, ?_, fun i j => ?_, fun i => ?_⟩
  · refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hδd i).trans ?_)
    simp [n]
  · refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add (Polynomial.natDegree_prod_le _ _) (hAd i j)).trans ?_
    refine (add_le_add (Finset.sum_le_sum fun i' _ => hδd i') le_rfl).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, smul_eq_mul]
    have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨i⟩
    have : (n - 1) * D + D = n * D := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    simp only [n] at this ⊢
    omega
  · have hZ0 : ∀ b, Polynomial.aeval (Trio.varT : Kf) (δ b) ≠ 0 := fun b => aeval_varT_ne_zero (hδ0 b)
    have hE : ∏ i' ∈ Finset.univ.erase i, Polynomial.aeval (Trio.varT : Kf) (δ i') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b _ => hZ0 b
    rw [hw i]
    simp only [map_prod, map_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Finset.mul_sum]
    field_simp

theorem sigmaK_aeval_mv {ξ : ℂ} (hξ : ξ ≠ 0) (v : Idx m₁ m₂ m₃ → Kf) (c : R₀) :
    sigmaK ξ hξ (aeval v c) = aeval (fun a => sigmaK ξ hξ (v a)) c := by
  induction c using MvPolynomial.induction_on with
  | C r => simp only [aeval_C]; exact sigmaK_algebraMap_C hξ r
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, aeval_X, map_mul, aeval_X]

/-- the window reindexing -/
theorem window_sum (lo hi : ℤ) (K : ℕ) (g : ℤ → ℕ → Kf) :
    ∑ u ∈ Finset.Icc lo hi, ∑ k ∈ Finset.range (K + 1), g u k * (Trio.varT : Kf) ^ (u + k) =
      ∑ t ∈ Finset.Icc lo (hi + K), (∑ u ∈ Finset.Icc lo hi,
        if 0 ≤ t - u ∧ t - u ≤ K then g u (t - u).toNat else 0) * (Trio.varT : Kf) ^ t := by
  classical
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have himg : (Finset.Icc lo (hi + K)).filter (fun t => 0 ≤ t - u ∧ t - u ≤ K) =
      (Finset.range (K + 1)).image (fun k : ℕ => u + k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨(t - u).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [himg, Finset.sum_image (fun k _ k' _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2; omega

theorem Dseq_mono (n : ℕ) (hn : 1 ≤ n) {j j' : ℕ} (h : j ≤ j') : Dseq n j ≤ Dseq n j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [Dseq]; nlinarith)

/-- **`QuarterTranslatesForm` (proved)** -/
theorem quarterTranslatesForm : QuarterTranslatesForm := by
  intro m₁ m₂ m₃ QM n₀ ε hε C
  set n := Fintype.card (Idx m₁ m₂ m₃)
  set K := C * (n * Dseq n n₀)
  refine ⟨C + K, fun Q _ hgrid c₀ hc₀ j hj => ?_⟩
  classical
  set ξ := zeta Q ^ j
  have hξ : ξ ≠ 0 := zeta_pow_ne_zero Q j
  set p := QM.T.pOfX Q (fun _ => true)
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨Sum.inl ⟨0, by have := QM.counts.1; omega⟩⟩
  obtain ⟨Δ, A, hΔ0, hΔd, hAd, hw⟩ := common_denom (sigma_pow_pOfX_rep QM Q hgrid j)
  have hDj : n * Dseq n j ≤ n * Dseq n n₀ := Nat.mul_le_mul_left _ (Dseq_mono n hn hj.le)
  have hΔ : Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) Δ ≠ 0 := aeval_varT_ne_zero hΔ0
  have H := fun (a : Idx m₁ m₂ m₃) (u : ℤ) => conv_poly p (fun b => sigmaK ξ hξ (p b)) Δ hΔ A
    (D := n * Dseq n n₀) (hΔd.trans hDj) (fun i j => (hAd i j).trans hDj) hw (c₀ a u) (hc₀ a u)
  choose F hFd hF using H
  set lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
  set hiC : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
  refine ⟨fun a t => ∑ u ∈ Finset.Icc (lo a) (hiC a),
      if 0 ≤ t - u ∧ t - u ≤ K then MvPolynomial.C (ξ ^ u) * F a u (t - u).toNat else 0,
    Δ ^ C, pow_ne_zero _ hΔ0, fun a t => ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ => ?_)
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (hFd a u _).trans (Nat.le_add_right _ _)
    · simp
  · funext a
    simp only [fieldXRange, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, sigmaK_aeval_mv, sigmaK_zpow_varT,
      Finset.mul_sum]
    have hhi : ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + ((C + K : ℕ) : ℤ) = hiC a + K := by
      simp only [hiC]; push_cast; ring
    rw [hhi]
    have e1 : ∀ u ∈ Finset.Icc (lo a) (hiC a), Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) (Δ ^ C) *
        (aeval (fun b => sigmaK ξ hξ (p b)) (c₀ a u) * (algebraMap ℂ (Kzx m₁ m₂ m₃) (ξ ^ u) * Trio.varT ^ u)) =
        ∑ k ∈ Finset.range (K + 1), (algebraMap ℂ (Kzx m₁ m₂ m₃) (ξ ^ u) * aeval p (F a u k)) * Trio.varT ^ (u + k) := by
      intro u _
      rw [map_pow, ← mul_assoc, hF a u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_add₀ varT_ne_zero, zpow_natCast]
      ring
    rw [Finset.sum_congr rfl e1, window_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [map_mul, aeval_C]
    · rw [map_zero]

end Circle.QD3
