import P.QA.FhatAlg
import P.QA.Minors3

/-!
# QA/BasisAt — adapted bases at a point of maximal rank (for `lem:w3-pole`)

At `v ∈ E` of maximal rank (`MaxPt`): a basis `hb` of `H` extended by `wb` (`twoK` vectors) to a basis of `E`
(`exists_basisE`); the Gram matrix `S(v, wb_i, wb_j)` is invertible (`det_gram_ne_zero`); `S(h, d, h') = 0` for `h, h' ∈ H`,
`d ∈ D` (`MaxPt.S_HDH`).
-/

open Matrix Module Circle

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L}

/-- a basis of `E` whose first part is a basis of `H` -/
theorem exists_basisE (M : MaxPt T v) :
    ∃ (hb : Fin (finrank L (HL T v)) → Idx m₁ m₂ m₃ → L) (wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L),
      (∀ j, hb j ∈ HL T v) ∧ (∀ j, wb j ∈ EL m₁ m₂ m₃ L) ∧
      (∀ e ∈ EL m₁ m₂ m₃ L, ∃ (a : Fin (finrank L (HL T v)) → L) (c : Fin (twoK T) → L),
        e = ∑ j, a j • hb j + ∑ j, c j • wb j) ∧
      (∀ (a : Fin (finrank L (HL T v)) → L) (c : Fin (twoK T) → L),
        ∑ j, a j • hb j + ∑ j, c j • wb j = 0 → a = 0 ∧ c = 0) := by
  set E := EL m₁ m₂ m₃ L
  set Hc : Submodule L E := (HL T v).comap E.subtype
  have hHc : finrank L Hc = finrank L (HL T v) := (Submodule.comapSubtypeEquivOfLe HL_le_EL).finrank_eq
  obtain ⟨c, b, hb⟩ := exists_adapted_gen Hc
  have hc : c = twoK T := by
    have h1 := finrank_eq_card_basis b
    simp only [Fintype.card_sum, Fintype.card_fin] at h1
    have h2 := M.finrank_H_eq
    rw [hHc] at h1
    have h3 : finrank L E = finrank L (EL m₁ m₂ m₃ L) := rfl
    omega
  subst hc
  set e₁ : Fin (finrank L (HL T v)) ≃ Fin (finrank L Hc) := finCongr hHc.symm
  refine ⟨fun j => (b (Sum.inl (e₁ j)) : E), fun j => (b (Sum.inr j) : E), fun j => hb _, fun j => (b _).2,
    fun e he => ?_, fun a c hac => ?_⟩
  · have h1 := b.sum_repr ⟨e, he⟩
    rw [Fintype.sum_sum_type] at h1
    refine ⟨fun j => b.repr ⟨e, he⟩ (Sum.inl (e₁ j)), fun j => b.repr ⟨e, he⟩ (Sum.inr j), ?_⟩
    have h2 := congrArg Subtype.val h1
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans ?_
    congr 1
    exact (Equiv.sum_comp e₁ fun j => b.repr ⟨e, he⟩ (Sum.inl j) • ((b (Sum.inl j) : E) : Idx m₁ m₂ m₃ → L)).symm
  · have h1 : ∑ i, (Sum.elim (fun j => a (e₁.symm j)) c i) • b i = 0 := by
      apply Subtype.ext
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
        Submodule.coe_zero]
      rw [← hac]
      congr 1
      have := Equiv.sum_comp e₁ (fun j => a (e₁.symm j) • ((b (Sum.inl j) : E) : Idx m₁ m₂ m₃ → L))
      simp only [Equiv.symm_apply_apply] at this
      exact this.symm
    have h2 := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at h2
    have h3 := h2 _ h1
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · have := h3 (Sum.inl (e₁ j)); simpa using this
    · exact h3 (Sum.inr j)

/-- `hb` spans `H` -/
theorem span_H {hb : Fin (finrank L (HL T v)) → Idx m₁ m₂ m₃ → L} {wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L}
    (hhb : ∀ j, hb j ∈ HL T v)
    (hind : ∀ (a : Fin (finrank L (HL T v)) → L) (c : Fin (twoK T) → L),
        ∑ j, a j • hb j + ∑ j, c j • wb j = 0 → a = 0 ∧ c = 0) (y : Idx m₁ m₂ m₃ → L) (hy : y ∈ HL T v) :
    ∃ a : Fin (finrank L (HL T v)) → L, y = ∑ j, a j • hb j := by
  have hli : LinearIndependent L hb := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have := (hind a 0 (by simp [ha])).1
    exact fun j => congrFun this j
  have hle : Submodule.span L (Set.range hb) ≤ HL T v := Submodule.span_le.mpr (Set.range_subset_iff.mpr hhb)
  have heq : Submodule.span L (Set.range hb) = HL T v :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, Fintype.card_fin])
  rw [← heq] at hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hy
  exact ⟨a, ha.symm⟩

variable (M : MaxPt T v)
include M

/-- `S(h, d, h') = 0` -/
theorem MaxPt.S_HDH {h h' : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (hh' : h' ∈ HL T v) (d : Idx m₁ m₂ m₃ → L) :
    S3 T h d h' = 0 := by
  obtain ⟨k, hk, hks⟩ := M.exists_sum (fun i => listSum i d)
  have hdE : d - k ∈ EL m₁ m₂ m₃ L := by
    rw [mem_E_iff_uvec]
    funext i
    simp [uvec_eq_listSum, hks]
  have h1 : S3 T h (d - k) h' = 0 := by
    rw [S_swap12, M.killE hdE hh hh', neg_zero]
  have h2 : S3 T h k h' = 0 := M.HKE hh hk (HL_le_EL hh')
  have : d = (d - k) + k := by abel
  rw [this, map_add, LinearMap.add_apply, h1, h2, add_zero]

/-- the Gram matrix of `ω` on the complement is invertible -/
theorem MaxPt.det_gram_ne_zero {hb : Fin (finrank L (HL T v)) → Idx m₁ m₂ m₃ → L}
    {wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L} (hhb : ∀ j, hb j ∈ HL T v) (hwb : ∀ j, wb j ∈ EL m₁ m₂ m₃ L)
    (hspan : ∀ e ∈ EL m₁ m₂ m₃ L, ∃ (a : Fin (finrank L (HL T v)) → L) (c : Fin (twoK T) → L),
        e = ∑ j, a j • hb j + ∑ j, c j • wb j)
    (hind : ∀ (a : Fin (finrank L (HL T v)) → L) (c : Fin (twoK T) → L),
        ∑ j, a j • hb j + ∑ j, c j • wb j = 0 → a = 0 ∧ c = 0) :
    (Matrix.of fun i j => S3 T v (wb i) (wb j)).det ≠ 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨c, hc0, hc⟩
  set w := ∑ j, c j • wb j
  have hwE : w ∈ EL m₁ m₂ m₃ L := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hwb j)
  have hw : ∀ e ∈ EL m₁ m₂ m₃ L, S3 T v e w = 0 := by
    intro e he
    obtain ⟨a, c', rfl⟩ := hspan e he
    have h2 : ∀ i, ∑ j, c j * S3 T v (wb i) (wb j) = 0 := fun i => by
      have := congrFun hc i
      simpa [mulVec, dotProduct, mul_comm] using this
    simp only [w, map_sum, map_smul, map_add, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, M.rad_zero (hhb _), mul_zero, Finset.sum_const_zero, zero_add]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 : ∑ j, c j * S3 T v (wb i) (wb j) = 0 := h2 i
    calc ∑ x, c x * (c' i * S3 T v (wb i) (wb x)) = c' i * ∑ j, c j * S3 T v (wb i) (wb j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h3, mul_zero]
  have hwH : w ∈ HL T v := mem_HL.mpr ⟨hwE, fun e he => by rw [S_swap23, hw e he, neg_zero]⟩
  obtain ⟨a', ha'⟩ := span_H hhb hind w hwH
  have h4 := hind (-a') c (by rw [show ∑ j, c j • wb j = w from rfl, ha']; simp [neg_smul])
  exact hc0 h4.2

end QA
