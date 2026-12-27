import P.S45.SatBasis
import P.S45.Saturated
import Mathlib.FieldTheory.Galois.Infinite

/-!
# S45/NilRed — the nilpotence hypothesis from the source's linear algebra (B3.15)

The proofs of B4.5 and B4.9 use: "`J_Y` preserves the saturated lattice of `G` and induces on `D/G` an
operator whose eigenvalues are the inactive `λ'(Y) = 0`; so on reduction `J_Yᵀ` is nilpotent on the
annihilator of the reduced `G`" (w2-a7.tex l.315–318). `poleOrder_puiseux` takes the last clause as the
hypothesis `hnil`. Here it is derived from the first two, in the exact form **`J_Y^N D ⊆ G` for some `N`**
(`J_Y` preserves `G` and is nilpotent on `D/G`), using a saturated rational basis of `G`:
a regular covector killing the reduced `G` is congruent to one killing `G` (Cramer with a unit minor).

* `IF.nil_reduce` — abstract core (any valued field).
* `hnil_of` — the hypothesis `hnil` of `poleOrder_puiseux` for every extension `v` of the `D`-adic order,
  for a polynomial field `Y`, from `GStable` (written out) and `∃ N, ∀ d, J_Y^N d ∈ G`.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace IF

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem pow_le_one_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (hM : ∀ i j, v (M i j) ≤ 1) (N : ℕ) : ∀ i j, v ((M ^ N) i j) ≤ 1 := by
  induction N with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Valuation.map_sum_le _ fun k _ => by rw [map_mul]; exact mul_le_one' (ih i k) (hM k j)

/-- **nilpotence on the annihilator of the reduced `G`** from `M^N D ⊆ G` (for `M = J_Yᵀ`... in the
indexing `Mt b a = ∂_b Y_a`, the hypothesis is on `Mtᵀ = J_Y`) -/
theorem nil_reduce {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (G : Submodule K (ι → K))
    (gs : Fin m → ι → K) (J : Fin m → ι) (hG : G = Submodule.span K (Set.range gs))
    (hreg : ∀ k a, v (gs k a) ≤ 1) (hdet : v (Matrix.of fun j k => gs k (J j)).det = 1)
    (Mt : Matrix ι ι K) (hM : ∀ b a, v (Mt b a) ≤ 1) (N : ℕ)
    (hN : ∀ d : ι → K, (Mtᵀ ^ N).mulVec d ∈ G)
    (c : ι → K) (hc : ∀ a, v (c a) ≤ 1)
    (hkill : ∀ g ∈ G, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1) :
    ∀ b, v ((Mt ^ N).mulVec c b) < 1 := by
  set A : Matrix (Fin m) (Fin m) K := Matrix.of fun j k => gs k (J j)
  have hd0 : A.det ≠ 0 := fun h => by rw [h, map_zero] at hdet; exact zero_ne_one hdet
  have hAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hd0
  set r : Fin m → K := fun k => ∑ a, c a * gs k a
  have hr : ∀ k, v (r k) < 1 := fun k =>
    hkill _ (by rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩) (hreg k)
  set x : Fin m → K := (Aᵀ)⁻¹.mulVec r
  have hx : ∀ j, v (x j) < 1 := fun j => by
    simp only [x, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [map_mul, map_inv₀, Matrix.det_transpose, hdet]
    simp only [inv_one, one_mul]
    show v (∑ k, Aᵀ.adjugate j k * r k) < 1
    refine Valuation.map_sum_lt' _ (zero_lt_one' Γ₀) fun k _ => ?_
    rw [mul_comm]
    exact mul_lt_one_of_lt_le v (hr k)
      (adjugate_le_one v _ (fun i' j' => by show v (gs i' (J j')) ≤ 1; exact hreg _ _) j k)
  have hAx : Aᵀ.mulVec x = r := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
  set d : ι → K := fun a => ∑ j, x j * if J j = a then 1 else 0
  have hdsmall : ∀ a, v (d a) < 1 := fun a =>
    Valuation.map_sum_lt' _ zero_lt_one fun j _ => by
      rw [map_mul]
      split_ifs
      · rw [map_one, mul_one]; exact hx j
      · rw [map_zero, mul_zero]; exact zero_lt_one
  -- `c' = c − d` kills `G`
  have hkill' : ∀ k, ∑ a, (c a - d a) * gs k a = 0 := fun k => by
    have h1 : ∑ a, d a * gs k a = r k := by
      rw [← hAx]
      simp only [d, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    simp only [sub_mul, Finset.sum_sub_distrib, h1, r, sub_self]
  have hkillG : ∀ g ∈ G, ∑ a, (c a - d a) * g a = 0 := by
    intro g hg
    rw [hG] at hg
    induction hg using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hkill' k
    | zero => simp
    | add y z _ _ hy hz => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy, hz, add_zero]
    | smul t y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ∑ a, (c a - d a) * (t * y a) = t * ∑ a, (c a - d a) * y a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, hy, mul_zero]
  -- `M^N c' = 0`
  have hzero : ∀ b, (Mt ^ N).mulVec (c - d) b = 0 := fun b => by
    have h := hkillG _ (hN (Pi.single b 1))
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.transpose_pow, Matrix.transpose_apply,
      Pi.sub_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [← Matrix.transpose_pow, Matrix.transpose_apply]; ring
  intro b
  have e : (Mt ^ N).mulVec c b = (Mt ^ N).mulVec d b := by
    have := hzero b
    rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at this
    exact this
  rw [e]
  refine Valuation.map_sum_lt' _ zero_lt_one fun a _ => ?_
  show v ((Mt ^ N) b a * d a) < 1
  rw [mul_comm]
  exact mul_lt_one_of_lt_le v (hdsmall a) (pow_le_one_entries v Mt hM N b a)

end IF

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem fixed_mem_bot_nr (y : 𝕂) (hy : ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, σ y = y) :
    ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = y := by
  have h : y ∈ (⊥ : IntermediateField (Kzx m₁ m₂ m₃) 𝕂) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hy σ
  exact IntermediateField.mem_bot.1 h

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
  {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ}

/-- **the hypothesis `hnil` of `poleOrder_puiseux`** from `G` stable under automorphisms (`GStable`,
written out) and the source's B3.15 in the form `J_Y^N D ⊆ G` (`(J_Y)_{ab} = ∂_b Y_a`) -/
theorem hnil_of (hst : ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, ∀ g ∈ Gsp ED Δ, (fun a => σ (g a)) ∈ Gsp ED Δ)
    (hDx : PdExt Dx) (hD : Irreducible D)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hJN : ∃ N : ℕ, ∀ d : Idx m₁ m₂ m₃ → 𝕂, ((Matrix.of fun a b =>
      Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec d ∈ Gsp ED Δ) :
    ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v' (c a) ≤ 1) →
      (∀ g ∈ Gsp ED Δ, (∀ a, v' (g a) ≤ 1) → v' (∑ a, c a * g a) < 1) →
      ∃ N : ℕ, ∀ b, v' (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec c b) < 1 := by
  intro v' hv' c hc hkill
  obtain ⟨N, hN⟩ := hJN
  obtain ⟨m, gs, J, hG, hreg, hdet⟩ := IF.exists_sat_basis v' fixed_mem_bot_nr (Gsp ED Δ) hst
  refine ⟨N, IF.nil_reduce v' (Gsp ED Δ) (fun k a => algebraMap _ 𝕂 (gs k a)) J hG hreg hdet _
    (fun b a => ?_) N (fun d => ?_) c hc hkill⟩
  · show v' (Dx b (polyBar (Y a))) ≤ 1
    rw [polyBar_pderiv Dx hDx]; exact v_polyBar_le_one hD hv' _
  · have e : (Matrix.of fun b a =>
        Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a))ᵀ =
        Matrix.of fun a b => Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a) := by
      ext a b; rfl
    rw [e]; exact hN d

end S45

end Circle
