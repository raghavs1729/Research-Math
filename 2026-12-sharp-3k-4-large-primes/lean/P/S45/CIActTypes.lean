import P.S45.PtCJoint

/-!
# S45/CIActTypes — `BlockData.types` with one more conclusion (gap_Act, piece A3)

`BlockData.types_cover`: `types` (PtCJoint; proof copied) and, in addition, every block that is nonzero modulo `K`
has the eigenvalue function of one of the functionals (the blocks not met by any functional have dimension zero:
the dimension count of (J⁺) leaves no room).
-/

open Module

set_option linter.deprecated false

noncomputable section

namespace Circle

namespace S45

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

namespace BlockData

variable [FiniteDimensional ℂ E] {H K : Submodule ℂ E} {ι : Type*} {B : ι → Module.End ℂ E} {β : ι → ℂ}
  {X : Type*} {W : X → Submodule ℂ E} {lam : X → ι → ℂ} (BD : BlockData H K B β W lam)

include BD

set_option maxHeartbeats 1000000 in
/-- **the types of the joint spaces of a complete family of distinct functionals**: exactly one contains `K`,
the others meet `K` in `H`, and each is, modulo `K`, a sum of blocks -/
theorem types_cover [Fintype X] {τ : Type*} [Fintype τ] {N : ℕ} (hN : 1 ≤ N) (μ : τ → ι → ℂ)
    (hμ : ∀ t t', (∀ i, μ t i = μ t' i) → t = t') (hlt : finrank ℂ H < finrank ℂ K)
    (hsum : ∑ t, finrank ℂ (jointAt H B N (μ t)) + finrank ℂ H = finrank ℂ E + Fintype.card τ * finrank ℂ H) :
    (∃ t, K ≤ jointAt H B N (μ t)) ∧
    (∀ t t', K ≤ jointAt H B N (μ t) → K ≤ jointAt H B N (μ t') → t = t') ∧
    (∀ t, K ≤ jointAt H B N (μ t) ∨ finrank ℂ ↥(jointAt H B N (μ t) ⊓ K) = finrank ℂ H) ∧
    (∀ t, jointAt H B N (μ t) ⊔ K = K ⊔ ⨆ χ ∈ {χ | ∀ i, lam χ i = μ t i}, W χ) ∧
    ∀ χ, (W χ).map K.mkQ ≠ ⊥ → ∃ t, ∀ i, lam χ i = μ t i := by
  classical
  set M : τ → Submodule ℂ E := fun t => jointAt H B N (μ t) with hM
  have hsum' : ∑ t, finrank ℂ (M t) + finrank ℂ H = finrank ℂ E + Fintype.card τ * finrank ℂ H := hsum
  have hA : ∀ t, (∀ i, μ t i = β i) → K ≤ M t := fun t ht => BD.le_jointAt hN ht
  have hB : ∀ t, (¬∀ i, μ t i = β i) → M t ⊓ K = H := fun t ht => by
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact BD.jointAt_inf hi
  have hA' : ∀ t, K ≤ M t → ∀ i, μ t i = β i := fun t ht => by
    by_contra hcon
    have h1 := hB t hcon
    rw [inf_eq_right.2 ht] at h1
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  have huniq : ∀ t t', K ≤ M t → K ≤ M t' → t = t' := fun t t' ht ht' =>
    hμ t t' fun i => (hA' t ht i).trans (hA' t' ht' i).symm
  -- the quotient
  set Sf : τ → Finset X := fun t => Finset.univ.filter fun χ => ∀ i, lam χ i = μ t i with hSf
  set Vq : X → Submodule ℂ (E ⧸ K) := fun χ => (W χ).map K.mkQ with hVq
  set I : τ → Submodule ℂ (E ⧸ K) := fun t => (M t).map K.mkQ with hI
  set U : τ → Submodule ℂ (E ⧸ K) := fun t => ⨆ χ ∈ Sf t, Vq χ with hU
  have hset : ∀ t, (⨆ χ ∈ {χ | ∀ i, lam χ i = μ t i}, W χ) = ⨆ χ ∈ Sf t, W χ := fun t => by
    simp [hSf]
  have hmapU : ∀ t, (K ⊔ ⨆ χ ∈ Sf t, W χ).map K.mkQ = U t := fun t => by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_iSup]
    simp only [Submodule.map_iSup, hU, hVq]
  have hIU : ∀ t, I t ≤ U t := fun t => by
    rw [← hmapU t, ← hset t]
    exact Submodule.map_mono (BD.jointAt_le N (μ t))
  have hdisj : ∀ t ∈ (Finset.univ : Finset τ), ∀ t' ∈ (Finset.univ : Finset τ), t ≠ t' →
      Disjoint (Sf t) (Sf t') := fun t _ t' _ hne => by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    simp only [hSf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (hμ t t' fun i => (h1 i).symm.trans (h2 i))
  have hUsum : ∑ t, finrank ℂ (U t) ≤ finrank ℂ (E ⧸ K) := by
    calc ∑ t, finrank ℂ (U t) ≤ ∑ t, ∑ χ ∈ Sf t, finrank ℂ (Vq χ) :=
          Finset.sum_le_sum fun t _ => finrank_biSup_le Vq (Sf t)
      _ = ∑ χ ∈ Finset.univ.biUnion Sf, finrank ℂ (Vq χ) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ χ, finrank ℂ (Vq χ) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ finrank ℂ (E ⧸ K) := sum_finrank_le_of_indep BD.ind
  have hq := Submodule.finrank_quotient_add_finrank K
  have hrn : ∀ t, finrank ℂ (I t) + finrank ℂ ↥(M t ⊓ K) = finrank ℂ (M t) := fun t =>
    finrank_map_mkQ_add (M t) K
  have hIle : ∀ t, finrank ℂ (I t) ≤ finrank ℂ (U t) := fun t => Submodule.finrank_mono (hIU t)
  have hinfle : ∀ t, finrank ℂ ↥(M t ⊓ K) ≤ finrank ℂ K := fun t => Submodule.finrank_mono inf_le_right
  have hsplit : ∑ t, finrank ℂ (M t) = ∑ t, finrank ℂ (I t) + ∑ t, finrank ℂ ↥(M t ⊓ K) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => (hrn t).symm
  have hIsum : ∑ t, finrank ℂ (I t) ≤ ∑ t, finrank ℂ (U t) := Finset.sum_le_sum fun t _ => hIle t
  -- existence of the first kind
  have hex : ∃ t, ∀ i, μ t i = β i := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ t, finrank ℂ ↥(M t ⊓ K) = Fintype.card τ * finrank ℂ H := by
      rw [Finset.sum_congr rfl fun t _ => by rw [hB t (by push Not; exact hcon t)], Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨t₀, ht₀⟩ := hex
  have hinf0 : finrank ℂ ↥(M t₀ ⊓ K) = finrank ℂ K := by rw [inf_eq_right.2 (hA t₀ ht₀)]
  have h1 : ∑ t, finrank ℂ ↥(M t ⊓ K) + finrank ℂ H = finrank ℂ K + Fintype.card τ * finrank ℂ H := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀), hinf0,
      Finset.sum_congr rfl fun t ht => by
        rw [hB t fun hc => (Finset.ne_of_mem_erase ht) (hμ t t₀ fun i => (hc i).trans (ht₀ i).symm)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, smul_eq_mul]
    have hc : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.2 ⟨t₀⟩
    have : (Fintype.card τ - 1) * finrank ℂ H + finrank ℂ H = Fintype.card τ * finrank ℂ H := by
      conv_rhs => rw [← Nat.sub_add_cancel hc, Nat.add_mul, one_mul]
    omega
  have hIeq : ∀ t, finrank ℂ (I t) = finrank ℂ (U t) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ := hcon
    have hlt' : ∑ t, finrank ℂ (I t) < ∑ t, finrank ℂ (U t) :=
      Finset.sum_lt_sum (fun t _ => hIle t) ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hIle t) ht⟩
    omega
  -- every nonzero block belongs to some functional
  have hcov : ∀ χ, (W χ).map K.mkQ ≠ ⊥ → ∃ t, ∀ i, lam χ i = μ t i := by
    intro χ hχ
    by_contra hcon
    push Not at hcon
    have hItot : ∑ t, finrank ℂ (I t) = finrank ℂ (E ⧸ K) := by
      have := Submodule.finrank_quotient_add_finrank K
      omega
    have hUtot : ∑ t, finrank ℂ (U t) = finrank ℂ (E ⧸ K) := le_antisymm hUsum (hItot ▸ hIsum)
    have hχnot : χ ∉ Finset.univ.biUnion Sf := by
      intro hm
      obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hm
      simp only [hSf, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨i, hi⟩ := hcon t
      exact hi (ht i)
    have hpos : 0 < finrank ℂ (Vq χ) := Nat.pos_of_ne_zero fun h => hχ (Submodule.finrank_eq_zero.1 h)
    have hsub : Finset.univ.biUnion Sf ⊆ Finset.univ.erase χ := fun χ' hχ' =>
      Finset.mem_erase.2 ⟨fun h => hχnot (h ▸ hχ'), Finset.mem_univ _⟩
    have hle1 : ∑ t, finrank ℂ (U t) ≤ ∑ χ' ∈ Finset.univ.erase χ, finrank ℂ (Vq χ') :=
      calc ∑ t, finrank ℂ (U t) ≤ ∑ t, ∑ χ' ∈ Sf t, finrank ℂ (Vq χ') :=
            Finset.sum_le_sum fun t _ => finrank_biSup_le Vq (Sf t)
        _ = ∑ χ' ∈ Finset.univ.biUnion Sf, finrank ℂ (Vq χ') := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ χ' ∈ Finset.univ.erase χ, finrank ℂ (Vq χ') := Finset.sum_le_sum_of_subset hsub
    have hle2 : ∑ χ', finrank ℂ (Vq χ') ≤ finrank ℂ (E ⧸ K) := sum_finrank_le_of_indep BD.ind
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ χ)] at hle2
    omega
  refine ⟨⟨t₀, hA t₀ ht₀⟩, huniq, fun t => ?_, fun t => ?_, hcov⟩
  · by_cases ht : ∀ i, μ t i = β i
    · exact Or.inl (hA t ht)
    · exact Or.inr (by rw [hB t ht])
  · have e1 : I t = U t := Submodule.eq_of_le_of_finrank_le (hIU t) (hIeq t).ge
    have e2 := congrArg (Submodule.comap K.mkQ) e1
    rw [hI, Submodule.comap_map_mkQ, ← hmapU t, Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at e2
    rw [hset t, sup_comm]; exact e2

end BlockData

end S45

end Circle
