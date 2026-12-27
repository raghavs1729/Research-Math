import P.Linalg.Statements
import P.Linalg.AltReduction
import P.Linalg.TensorFacts
import Mathlib.Algebra.CharP.Algebra

/-!
# Linalg/LocalTest — B2.1, the local test formula (kernelvariation.md l.32–55)

`max_p rank (ι_v S + ι_p J) = 2k + 2j + 2⌊(3−j)/2⌋` for `v ∈ E`, nonempty lists.

Proof (coordinate-free form of the Schur-complement argument): apply `AltReduction.rank_eq` to the
form `B_p = ι_v S + ι_p J` along `W = E`. Since `ι_p J` is the triple product of the list sums
(`dot_contract_Jform`), it vanishes as soon as one argument lies in `E`; so `E^⊥`, the radical
`H = E ∩ E^⊥` and the term `j` do not depend on `p`, and only the residual `rankOn B_p E^⊥`
does. That residual is even, at most `dim E^⊥ − dim H = 3 − j`, and is nonzero for some `p` when
`3 − j ≥ 2`, because the list sums map `E^⊥` onto a subspace of `F³` of dimension `3 − j`, and a
subspace of dimension `≥ 2` contains two vectors with nonzero cross product.
-/

open Matrix Module LinearMap.BilinForm

noncomputable section

namespace Circle

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

theorem isAlt_of_skew [CharZero F] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F)
    (hA : Aᵀ = -A) : (Matrix.toBilin' A).IsAlt := by
  intro w
  rw [Matrix.toBilin'_apply']
  have h1 : w ⬝ᵥ A *ᵥ w = w ⬝ᵥ Aᵀ *ᵥ w := by
    rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  rw [hA, neg_mulVec, dotProduct_neg] at h1
  have h2 : (2 : F) * (w ⬝ᵥ A *ᵥ w) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem orth_top_eq_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    (Matrix.toBilin' A).orthogonal ⊤ = LinearMap.ker A.mulVecLin := by
  ext y
  simp only [mem_orthogonal_iff, Submodule.mem_top, true_implies, Matrix.toBilin'_apply',
    LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h; funext i; simpa [single_dotProduct] using h (Pi.single i 1)
  · intro h w; rw [h, dotProduct_zero]

theorem finrank_le_one_of_cross (S : Submodule F (Fin 3 → F))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ⨯₃ b = 0) : finrank F S ≤ 1 := by
  by_cases h0 : S = ⊥
  · rw [h0, finrank_bot]; exact zero_le_one
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hle : S ≤ F ∙ a := by
    intro b hb
    have hli : ¬ LinearIndependent F ![a, b] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]; exact hS a ha b hb
    rw [LinearIndependent.pair_iff' ha0] at hli
    push Not at hli
    obtain ⟨c, hc⟩ := hli
    exact Submodule.mem_span_singleton.2 ⟨c, hc⟩
  calc finrank F S ≤ finrank F (F ∙ a) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton ha0

/-- the core of B2.1 for any skew `M` -/
theorem localTest_core [CharZero F] (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) (hM : Mᵀ = -M)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    let j := finrank F (Submodule.map Mᵀ.mulVecLin (restrictRad M zeroSum))
    (∀ p, (M + contract Jform p).rank ≤ restrictRank M zeroSum + 2 * j + 2 * ((3 - j) / 2)) ∧
    ∃ p, (M + contract Jform p).rank = restrictRank M zeroSum + 2 * j + 2 * ((3 - j) / 2) := by
  intro j
  have hjdef : j = finrank F (Submodule.map Mᵀ.mulVecLin (restrictRad M zeroSum)) := rfl
  clear_value j
  set E : Submodule F (Idx m₁ m₂ m₃ → F) := zeroSum
  set β := Matrix.toBilin' M
  set W := β.orthogonal E
  set H := E ⊓ W
  set R := β.orthogonal ⊤
  have hEE : restrictRank M E = restrictRank M zeroSum := rfl
  have hβr : β.IsRefl := (isAlt_of_skew M hM).isRefl
  -- the form `B_p`
  have hBp : ∀ p w y, Matrix.toBilin' (M + contract Jform p) w y =
      β w y + uvec p ⬝ᵥ (uvec w ⨯₃ uvec y) := by
    intro p w y
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', add_mulVec, dotProduct_add,
      dot_contract_Jform]
  have hskew : ∀ p, (M + contract Jform p)ᵀ = -(M + contract Jform p) := by
    intro p; rw [transpose_add, hM, Jform, contract_transpose, neg_add]
  have hAlt : ∀ p, (Matrix.toBilin' (M + contract Jform p)).IsAlt :=
    fun p => isAlt_of_skew _ (hskew p)
  have hBpE : ∀ p, ∀ w y, (w ∈ E ∨ y ∈ E) →
      Matrix.toBilin' (M + contract Jform p) w y = β w y := by
    intro p w y h
    rw [hBp]
    rcases h with h | h <;> simp [uvec_of_mem h]
  have hWp : ∀ p, (Matrix.toBilin' (M + contract Jform p)).orthogonal E = W := by
    intro p; ext y
    simp only [mem_orthogonal_iff, W]
    exact forall₂_congr fun e he => by rw [hBpE p e y (Or.inl he)]
  have hHR : ∀ p, H ⊓ (Matrix.toBilin' (M + contract Jform p)).orthogonal ⊤ = H ⊓ R := by
    intro p; ext y
    simp only [Submodule.mem_inf, mem_orthogonal_iff, Submodule.mem_top, true_implies, R]
    exact and_congr_right fun hy => forall_congr' fun w => by rw [hBpE p w y (Or.inr hy.1)]
  -- `j` is `dim H − dim (H ∩ R)`
  have hrad : restrictRad M zeroSum = H := by rw [restrictRad_eq]
  have hj : j + finrank F (H ⊓ R : Submodule F _) = finrank F H := by
    have := finrank_map_add_inf_ker Mᵀ.mulVecLin H
    have hk : LinearMap.ker Mᵀ.mulVecLin = R := by
      rw [show R = LinearMap.ker M.mulVecLin from orth_top_eq_ker M, hM]
      ext y; simp
    rw [hk] at this
    rw [hjdef, hrad]; exact this
  -- dimension of `W`
  have hEdim : finrank F E + 3 = Fintype.card (Idx m₁ m₂ m₃) := finrank_zeroSum h₁ h₂ h₃
  have hW : finrank F E + finrank F W = Fintype.card (Idx m₁ m₂ m₃) +
      finrank F (E ⊓ R : Submodule F _) := by
    have := finrank_add_finrank_orthogonal hβr E
    simpa only [Module.finrank_fintype_fun_eq_card] using this
  have hER : E ⊓ R = H ⊓ R := by
    apply le_antisymm
    · exact le_inf (le_inf inf_le_left (inf_le_right.trans (orthogonal_le le_top))) inf_le_right
    · exact inf_le_inf_right _ inf_le_left
  rw [hER] at hW
  have hHW : finrank F H ≤ finrank F W := Submodule.finrank_mono inf_le_right
  have hWH : finrank F W + j = 3 + finrank F H := by omega
  -- rank formula for each `p`
  have hrank : ∀ p, (M + contract Jform p).rank = restrictRank M zeroSum + 2 * j +
      rankOn (Matrix.toBilin' (M + contract Jform p)) W := by
    intro p
    have h := AltReduction.rank_eq (Matrix.toBilin' (M + contract Jform p)) (hAlt p).isRefl E
    rw [hWp p] at h
    have h2 := hHR p
    rw [show E ⊓ W = H from rfl, h2] at h
    rw [rank_eq_sub_orth]
    simp only [Module.finrank_fintype_fun_eq_card] at h
    rw [h]
    have hrr : rankOn (Matrix.toBilin' (M + contract Jform p)) E = restrictRank M zeroSum := by
      rw [rankOn, hWp p, restrictRank, restrictRad_eq]
    rw [hrr]
    have hHR' : finrank F (H ⊓ R : Submodule F _) ≤ finrank F H :=
      Submodule.finrank_mono inf_le_left
    omega
  -- the residual is even and at most `3 − j`
  have hres_le : ∀ p, rankOn (Matrix.toBilin' (M + contract Jform p)) W ≤ 3 - j := by
    intro p
    have hle : H ≤ W ⊓ (Matrix.toBilin' (M + contract Jform p)).orthogonal W := by
      intro h hh
      refine Submodule.mem_inf.2 ⟨hh.2, ?_⟩
      rw [mem_orthogonal_iff]
      intro w hw
      rw [hBpE p w h (Or.inr hh.1)]
      exact hβr _ _ (hw h hh.1)
    have := Submodule.finrank_mono hle
    unfold rankOn
    omega
  have hres_even : ∀ p, Even (rankOn (Matrix.toBilin' (M + contract Jform p)) W) :=
    fun p => even_rankOn _ (hAlt p) _ W rfl
  refine ⟨fun p => ?_, ?_⟩
  · rw [hrank p]
    obtain ⟨r, hr⟩ := hres_even p
    have := hres_le p
    omega
  · by_cases hj1 : j ≤ 1
    · -- some `p` gives a nonzero residual
      by_contra hcon
      push Not at hcon
      have hzero : ∀ p, ∀ w ∈ W, ∀ y ∈ W, Matrix.toBilin' (M + contract Jform p) w y = 0 := by
        intro p
        have hp := hcon p
        rw [hrank p] at hp
        have h0 : rankOn (Matrix.toBilin' (M + contract Jform p)) W = 0 := by
          obtain ⟨r, hr⟩ := hres_even p
          have := hres_le p
          by_contra hne
          apply hp
          omega
        have hsub : W ⊓ (Matrix.toBilin' (M + contract Jform p)).orthogonal W = W := by
          apply Submodule.eq_of_le_of_finrank_le inf_le_left
          unfold rankOn at h0
          have := Submodule.finrank_mono
            (inf_le_left : W ⊓ (Matrix.toBilin' (M + contract Jform p)).orthogonal W ≤ W)
          omega
        intro w hw y hy
        have := (hsub.symm ▸ hy : y ∈ W ⊓ _).2
        exact this w hw
      have hcross : ∀ a ∈ W.map uvec, ∀ b ∈ W.map uvec, a ⨯₃ b = 0 := by
        rintro _ ⟨w, hw, rfl⟩ _ ⟨y, hy, rfl⟩
        funext l
        have h0 := hzero 0 w hw y hy
        have hl := hzero (Pi.single (rep h₁ h₂ h₃ l) 1) w hw y hy
        rw [hBp] at h0 hl
        simp only [map_zero, zero_dotProduct, add_zero] at h0
        rw [h0, zero_add, uvec_single l _ (listOf_rep h₁ h₂ h₃ l), single_dotProduct,
          one_mul] at hl
        simpa using hl
      have h1 := finrank_le_one_of_cross _ hcross
      have h2 := finrank_map_add_inf_ker (uvec : (Idx m₁ m₂ m₃ → F) →ₗ[F] _) W
      rw [← zeroSum_eq_ker, inf_comm] at h2
      change finrank F (W.map uvec) + finrank F H = finrank F W at h2
      omega
    · refine ⟨0, ?_⟩
      rw [hrank 0]
      obtain ⟨r, hr⟩ := hres_even 0
      have := hres_le 0
      omega

/-- **B2.1** (corrected statement: nonempty lists) -/
theorem localTest_rank_proof : LocalTestRankStmt := by
  intro F _ _ m₁ m₂ m₃ T v _ h₁ h₂ h₃
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  have hM : (contract T.Sexp v)ᵀ = -contract T.Sexp v := contract_transpose _ v
  obtain ⟨hle, p, hp⟩ := localTest_core (contract T.Sexp v) hM h₁ h₂ h₃
  have hj : jOf T v = finrank F (Submodule.map (contract T.Sexp v)ᵀ.mulVecLin
      (restrictRad (contract T.Sexp v) zeroSum)) := rfl
  rw [hj]
  apply IsGreatest.csSup_eq
  refine ⟨⟨p, hp.symm⟩, ?_⟩
  rintro n ⟨q, rfl⟩
  exact hle q

end Circle
