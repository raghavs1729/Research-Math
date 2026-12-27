import P.Claim4.LeadTransfer
import P.Claim4.Sections

/-!
# Adapted bases for the pencil `M₀ + δ M` (paper Lemma schur2 and Lemma leadminor, assembled)

`Adapted M₀ M`: a change of basis `G` (inverse `H`) with `Gᵀ M₀ G = diag(A, 0)`, `A` invertible, and
`Gᵀ M G = [[a, b], [c, 0]]` (the zero block is the first-order vanishing, Lemma schur2(a)). Then:
* `pencil_eq_adapted`: `M₀ + δ M = Hᵀ 𝓛'(δ) H` with `𝓛'` the adapted pencil of LeadBlock.lean, so Lemma leadminor
  applies (`lead_minor_adapted`) with `𝓛_* = Hᵀ diag(A, Γ) H`;
* `rank_lstar`: `rank 𝓛_* = r + rank Γ`;
* `mulVec_lstar_eq_zero_iff`: the right kernel of `𝓛_*` is the radical space `radSpace M₀ M` of the rank bound
  (Sections.lean) — the kernel of the quadratic coefficient `Γ` read in the original basis.
-/

open Matrix Polynomial

noncomputable section

namespace Claim4

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **an adapted basis** for the pencil `M₀ + δ M` -/
structure Adapted (M₀ M : Matrix ι ι K) where
  r : ℕ
  s : ℕ
  G : Matrix ι (Fin r ⊕ Fin s) K
  H : Matrix (Fin r ⊕ Fin s) ι K
  hGH : G * H = 1
  hHG : H * G = 1
  A : Matrix (Fin r) (Fin r) K
  a : Matrix (Fin r) (Fin r) K
  b : Matrix (Fin r) (Fin s) K
  c : Matrix (Fin s) (Fin r) K
  hA : IsUnit A.det
  h₀ : Gᵀ * M₀ * G = fromBlocks A 0 0 0
  h₁ : Gᵀ * M * G = fromBlocks a b c 0

namespace Adapted

variable {M₀ M : Matrix ι ι K} (D : Adapted M₀ M)

/-- `Γ` -/
def Γ : Matrix (Fin D.s) (Fin D.s) K := gam D.A D.b D.c

/-- `𝓛_* = Hᵀ diag(A, Γ) H` -/
def lstar : Matrix ι ι K := D.Hᵀ * dstar D.A D.b D.c * D.H

theorem back (N : Matrix ι ι K) : N = D.Hᵀ * (D.Gᵀ * N * D.G) * D.H := by
  have h1 : D.Hᵀ * D.Gᵀ = 1 := by rw [← transpose_mul, D.hGH, transpose_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, D.hGH, Matrix.mul_one]

/-- the pencil in the original basis -/
theorem pencil_eq_adapted :
    M₀.map C + (X : K[X]) • M.map C = D.Hᵀ.map C * pencil D.A D.a D.b D.c * D.H.map C := by
  have e0 : M₀.map C = (D.Hᵀ * (D.Gᵀ * M₀ * D.G) * D.H).map C :=
    congrArg (fun N => N.map C) (D.back M₀)
  have e1 : M.map C = (D.Hᵀ * (D.Gᵀ * M * D.G) * D.H).map C :=
    congrArg (fun N => N.map C) (D.back M)
  rw [D.h₀] at e0
  rw [D.h₁] at e1
  rw [e0, e1]
  simp only [Matrix.map_mul, pencil]
  have hb : fromBlocks (D.A.map C + (X : K[X]) • D.a.map C) ((X : K[X]) • D.b.map C) ((X : K[X]) • D.c.map C) 0 =
      (fromBlocks D.A 0 0 0).map C + (X : K[X]) • (fromBlocks D.a D.b D.c 0).map C := by
    rw [fromBlocks_map, fromBlocks_map, fromBlocks_smul, fromBlocks_add]; simp
  rw [hb]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- **Lemma leadminor for an adapted pencil** -/
theorem lead_minor_adapted {q β : ℕ} (hq : q = D.r + β) (hΓ : D.Γ.rank ≤ β) (I J : Fin q → ι) :
    ∃ u : K[X], (((M₀.map C + (X : K[X]) • M.map C)).submatrix I J).det = X ^ (2 * β) * u ∧
      u.eval 0 = (D.lstar.submatrix I J).det := by
  rw [D.pencil_eq_adapted]
  exact lead_minor D.A D.a D.b D.c D.Hᵀ D.H D.hA hq hΓ I J

/-- conjugation by `H` preserves the rank -/
theorem rank_conj (N : Matrix (Fin D.r ⊕ Fin D.s) (Fin D.r ⊕ Fin D.s) K) : (D.Hᵀ * N * D.H).rank = N.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h1 : D.Gᵀ * D.Hᵀ = 1 := by rw [← transpose_mul, D.hHG, transpose_one]
    have : N = D.Gᵀ * (D.Hᵀ * N * D.H) * D.G := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, D.hHG,
        Matrix.mul_one]
    calc N.rank = (D.Gᵀ * (D.Hᵀ * N * D.H) * D.G).rank := by rw [← this]
      _ ≤ (D.Hᵀ * N * D.H).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- the kernel of `diag(A, Γ)` is that of `Γ` -/
theorem mulVec_dstar_eq_zero_iff (v : Fin D.r ⊕ Fin D.s → K) :
    dstar D.A D.b D.c *ᵥ v = 0 ↔ v ∘ Sum.inl = 0 ∧ D.Γ *ᵥ (v ∘ Sum.inr) = 0 := by
  simp only [dstar, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  constructor
  · intro h
    have h1 : D.A *ᵥ (v ∘ Sum.inl) = 0 := funext fun i => congrFun h (Sum.inl i)
    have h2 : gam D.A D.b D.c *ᵥ (v ∘ Sum.inr) = 0 := funext fun i => congrFun h (Sum.inr i)
    exact ⟨Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 D.hA) h1, h2⟩
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · simp [h1]
    · simpa [Γ] using congrFun h2 i

/-- the rank of `diag(A, Γ)` -/
theorem rank_dstar : (dstar D.A D.b D.c).rank = D.r + D.Γ.rank := by
  let f : LinearMap.ker (dstar D.A D.b D.c).mulVecLin →ₗ[K] LinearMap.ker D.Γ.mulVecLin :=
    { toFun := fun v => ⟨v.1 ∘ Sum.inr, ((D.mulVec_dstar_eq_zero_iff v.1).1 v.2).2⟩
      map_add' := fun v w => rfl
      map_smul' := fun t v => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      have h1 := (D.mulVec_dstar_eq_zero_iff v.1).1 v.2
      have h2 := (D.mulVec_dstar_eq_zero_iff w.1).1 w.2
      have h3 : v.1 ∘ Sum.inr = w.1 ∘ Sum.inr := congrArg Subtype.val h
      apply Subtype.ext; funext i
      rcases i with i | i
      · exact (congrFun h1.1 i).trans (congrFun h2.1 i).symm
      · exact congrFun h3 i
    · intro y
      refine ⟨⟨Sum.elim 0 y.1, (D.mulVec_dstar_eq_zero_iff _).2 ⟨rfl, y.2⟩⟩, rfl⟩
  have e := LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hf)
  have h1 := LinearMap.finrank_range_add_finrank_ker (dstar D.A D.b D.c).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker D.Γ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h1 h2
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
  rw [Module.finrank_fin_fun] at h2
  omega

/-- the rank of `𝓛_*` -/
theorem rank_lstar : D.lstar.rank = D.r + D.Γ.rank := by
  rw [lstar, rank_conj, rank_dstar]

theorem GH_mulVec (Y : ι → K) : D.G *ᵥ (D.H *ᵥ Y) = Y := by
  rw [Matrix.mulVec_mulVec, D.hGH, Matrix.one_mulVec]

theorem HG_mulVec (v : Fin D.r ⊕ Fin D.s → K) : D.H *ᵥ (D.G *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, D.hHG, Matrix.one_mulVec]

theorem HT_inj (u : Fin D.r ⊕ Fin D.s → K) (h : D.Hᵀ *ᵥ u = 0) : u = 0 := by
  have h1 : D.Gᵀ * D.Hᵀ = 1 := by rw [← transpose_mul, D.hHG, transpose_one]
  have := congrArg (fun z => D.Gᵀ *ᵥ z) h
  simpa [Matrix.mulVec_mulVec, h1] using this

theorem mulVec_conj (N : Matrix ι ι K) (Y : ι → K) :
    N *ᵥ Y = D.Hᵀ *ᵥ ((D.Gᵀ * N * D.G) *ᵥ (D.H *ᵥ Y)) := by
  conv_lhs => rw [D.back N]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem dot_conj (N : Matrix ι ι K) (Z W : ι → K) :
    Z ⬝ᵥ (N *ᵥ W) = (D.H *ᵥ Z) ⬝ᵥ ((D.Gᵀ * N * D.G) *ᵥ (D.H *ᵥ W)) := by
  conv_lhs => rw [← D.GH_mulVec Z, ← D.GH_mulVec W]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (D.H *ᵥ Z) D.Gᵀ,
    Matrix.vecMul_transpose]

/-- the kernel of `diag(A,0)` in adapted coordinates -/
theorem mulVec_h₀ (v : Fin D.r ⊕ Fin D.s → K) :
    fromBlocks D.A 0 0 (0 : Matrix (Fin D.s) (Fin D.s) K) *ᵥ v = Sum.elim (D.A *ᵥ (v ∘ Sum.inl)) 0 := by
  funext i; rcases i with i | i <;> simp [fromBlocks_mulVec]

theorem mulVec_h₁ (v : Fin D.r ⊕ Fin D.s → K) :
    fromBlocks D.a D.b D.c (0 : Matrix (Fin D.s) (Fin D.s) K) *ᵥ v =
      Sum.elim (D.a *ᵥ (v ∘ Sum.inl) + D.b *ᵥ (v ∘ Sum.inr)) (D.c *ᵥ (v ∘ Sum.inl)) := by
  funext i; rcases i with i | i <;> simp [fromBlocks_mulVec]

theorem mulVec_M₀_eq_zero_iff (Y : ι → K) : M₀ *ᵥ Y = 0 ↔ (D.H *ᵥ Y) ∘ Sum.inl = 0 := by
  rw [D.mulVec_conj M₀ Y, D.h₀, D.mulVec_h₀]
  constructor
  · intro h
    have h1 := D.HT_inj _ h
    have h2 : D.A *ᵥ ((D.H *ᵥ Y) ∘ Sum.inl) = 0 := funext fun i => congrFun h1 (Sum.inl i)
    exact Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 D.hA) h2
  · intro h
    rw [h, Matrix.mulVec_zero]
    have : (Sum.elim (0 : Fin D.r → K) (0 : Fin D.s → K)) = 0 := by funext i; rcases i <;> rfl
    rw [this, Matrix.mulVec_zero]

/-- **the right kernel of `𝓛_*` is the radical space of the pencil** -/
theorem mulVec_lstar_eq_zero_iff (Y : ι → K) : D.lstar *ᵥ Y = 0 ↔ Y ∈ Circle.radSpace M₀ M := by
  set v := D.H *ᵥ Y with hv
  have hl : D.lstar *ᵥ Y = 0 ↔ dstar D.A D.b D.c *ᵥ v = 0 := by
    rw [lstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ⟨D.HT_inj _, fun h => by rw [h, Matrix.mulVec_zero]⟩
  rw [hl, D.mulVec_dstar_eq_zero_iff]
  have hA' : IsUnit D.A := (Matrix.isUnit_iff_isUnit_det _).2 D.hA
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(D.mulVec_M₀_eq_zero_iff Y).2 h1, D.G *ᵥ Sum.elim (D.A⁻¹ *ᵥ (D.b *ᵥ (v ∘ Sum.inr))) 0, ?_, ?_⟩
    · rw [D.mulVec_conj M₀, D.mulVec_conj M Y, D.h₀, D.h₁, D.HG_mulVec, D.mulVec_h₀, D.mulVec_h₁, ← hv, h1]
      congr 1
      funext i
      rcases i with i | i
      · show (D.A *ᵥ (D.A⁻¹ *ᵥ (D.b *ᵥ (v ∘ Sum.inr)))) i = (D.a *ᵥ 0 + D.b *ᵥ (v ∘ Sum.inr)) i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ D.hA, Matrix.one_mulVec, Matrix.mulVec_zero,
          zero_add]
      · simp
    · intro Z hZ
      rw [D.dot_conj M, D.h₁, D.HG_mulVec, D.mulVec_h₁]
      have hz := (D.mulVec_M₀_eq_zero_iff Z).1 hZ
      have h2' : D.c *ᵥ (D.A⁻¹ *ᵥ (D.b *ᵥ (v ∘ Sum.inr))) = 0 := by
        have := h2
        simp only [Γ, gam, Matrix.neg_mulVec, neg_eq_zero, ← Matrix.mulVec_mulVec] at this
        exact this
      rw [dotProduct, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def]
      have hz' : ∀ i, (D.H *ᵥ Z) (Sum.inl i) = 0 := fun i => congrFun hz i
      simp only [hz', zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h3 := congrFun h2' i
      simp only [Function.comp_def, Pi.zero_apply] at h3 ⊢
      rw [h3, mul_zero]
  · rintro ⟨h0, W, hW, hZ⟩
    have h1 := (D.mulVec_M₀_eq_zero_iff Y).1 h0
    refine ⟨h1, ?_⟩
    -- `A w₁ = b y`
    set w := D.H *ᵥ W
    have hW' : D.A *ᵥ (w ∘ Sum.inl) = D.b *ᵥ (v ∘ Sum.inr) := by
      have := hW
      rw [D.mulVec_conj M₀, D.mulVec_conj M Y, D.h₀, D.h₁, D.mulVec_h₀, D.mulVec_h₁, ← hv, h1] at this
      have h2 := D.HT_inj _ (by rw [Matrix.mulVec_sub, this, sub_self] :
        D.Hᵀ *ᵥ (Sum.elim (D.A *ᵥ (w ∘ Sum.inl)) 0 -
          Sum.elim (D.a *ᵥ 0 + D.b *ᵥ (v ∘ Sum.inr)) (D.c *ᵥ 0)) = 0)
      funext i
      have := congrFun h2 (Sum.inl i)
      simpa [sub_eq_zero] using this
    have hw1 : w ∘ Sum.inl = D.A⁻¹ *ᵥ (D.b *ᵥ (v ∘ Sum.inr)) := by
      rw [← hW', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ D.hA, Matrix.one_mulVec]
    -- test with `Z = G (0, z)`
    funext j
    have hZj := hZ (D.G *ᵥ Sum.elim 0 (Pi.single j 1)) (by
      rw [D.mulVec_M₀_eq_zero_iff, D.HG_mulVec]; funext i; rfl)
    rw [D.dot_conj M, D.h₁, D.HG_mulVec, D.mulVec_h₁, hw1] at hZj
    rw [dotProduct, Fintype.sum_sum_type] at hZj
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hZj
    simp only [Γ, gam, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, ← Matrix.mulVec_mulVec]
    exact hZj

end Adapted

end Claim4
