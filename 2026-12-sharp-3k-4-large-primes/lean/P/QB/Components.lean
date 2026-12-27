import P.Statement
import Mathlib.Data.Fintype.Card

/-!
# QB/Components — the given parametrization of an arc union is its arc decomposition (bridge Q40)

In `CirclePlan.QuarterTheoremSmall` the sets are `⋃ i, arc 4 (c i) (ℓ i)` and `IsArcUnion` only says that
the same set is *some* union of `m` pairwise disjoint arcs. Each given arc is connected, hence lies in one
arc of that decomposition; this map `Fin m → Fin m` is onto, hence injective, so the given arcs are
pairwise disjoint. Then the volume is the sum of the lengths.
-/

open MeasureTheory Set

noncomputable section

namespace CirclePlan.QB

variable {N : ℝ}

lemma isClosed_arc (c ℓ : ℝ) : IsClosed (arc N c ℓ) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' N)).isClosed

lemma isPreconnected_arc (c ℓ : ℝ) : IsPreconnected (arc N c ℓ) :=
  isPreconnected_Icc.image _ (AddCircle.continuous_mk' N).continuousOn

lemma start_mem_arc (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) : ((c : ℝ) : AddCircle N) ∈ arc N c ℓ :=
  ⟨c, ⟨le_rfl, by linarith⟩, rfl⟩

/-- a preconnected set inside a finite union of pairwise disjoint closed sets lies in one of them -/
lemma subset_one_of_preconnected {m : ℕ} {S : Set (AddCircle N)} (hS : IsPreconnected S)
    {x : AddCircle N} (hx : x ∈ S) (F : Fin m → Set (AddCircle N)) (hF : ∀ j, IsClosed (F j))
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) (hsub : S ⊆ ⋃ j, F j) :
    ∃ j, S ⊆ F j := by
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨j₀, ?_⟩
  set V := ⋃ j ∈ (Finset.univ.erase j₀ : Finset (Fin m)), F j
  have hV : IsClosed V := isClosed_biUnion_finset fun j _ => hF j
  have hcov : S ⊆ F j₀ ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    by_cases h : j = j₀
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩) hj)
  have hempty : S ∩ (F j₀ ∩ V) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hy1 hy2
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy2
    exact Set.disjoint_left.1 (hdisj (Finset.mem_erase.1 hj).1.symm) hy1 hyj
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hF j₀) hV hcov hempty with h | h
  · exact h
  · exfalso
    have : x ∈ F j₀ ∩ V := ⟨hj₀, h hx⟩
    exact (Set.eq_empty_iff_forall_notMem.1 hempty) x ⟨hx, this⟩

/-- **The given arcs are pairwise disjoint.** -/
theorem given_arcs_disjoint {m : ℕ} (c ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (nd : Bool)
    (h : IsArcUnion N (⋃ i, arc N (c i) (ℓ i)) m nd) :
    Pairwise fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j)) := by
  obtain ⟨c', ℓ', hpos', hdisj', heq⟩ := h
  have hsub : ∀ i, ∃ j, arc N (c i) (ℓ i) ⊆ arc N (c' j) (ℓ' j) := fun i =>
    subset_one_of_preconnected (isPreconnected_arc _ _) (start_mem_arc _ _ (hℓ i)) _
      (fun j => isClosed_arc _ _) hdisj' (heq ▸ subset_iUnion (fun i => arc N (c i) (ℓ i)) i)
  choose σ hσ using hsub
  have hsurj : Function.Surjective σ := by
    intro j
    have hx : ((c' j : ℝ) : AddCircle N) ∈ ⋃ i, arc N (c i) (ℓ i) :=
      heq ▸ mem_iUnion.2 ⟨j, start_mem_arc _ _ (hpos' j).1⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ⟨i, ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hdisj' hne) (hσ i hi) (start_mem_arc _ _ (hpos' j).1)
  have hinj : Function.Injective σ := Finite.injective_iff_surjective.2 hsurj
  intro i j hij
  exact (hdisj' (hinj.ne hij)).mono (hσ i) (hσ j)

/-- an arc of length at least `N` is the whole circle -/
lemma arc_eq_univ [hN : Fact (0 < N)] (c ℓ : ℝ) (hℓ : N ≤ ℓ) : arc N c ℓ = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hm := toIcoMod_mem_Ico hN.out c x
  refine ⟨toIcoMod hN.out c x, ⟨hm.1, by linarith [hm.2]⟩, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul]
  change ((x - toIcoDiv hN.out c x • N : ℝ) : AddCircle N) = (x : AddCircle N)
  rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

/-- **Lengths from the volume.** Pairwise disjoint arcs whose union has volume `V < N`: every
length is below `N` and the lengths sum to `V`. -/
theorem sum_lengths [hN : Fact (0 < N)] {m : ℕ} (c ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hdisj : Pairwise fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j))) {V : ℝ}
    (hV0 : 0 ≤ V) (hVN : V < N) (hvol : volume (⋃ i, arc N (c i) (ℓ i)) = ENNReal.ofReal V) :
    (∀ i, ℓ i < N) ∧ ∑ i, ℓ i = V := by
  have hlt : ∀ i, ℓ i < N := by
    intro i
    by_contra hle
    push Not at hle
    have h1 : volume (univ : Set (AddCircle N)) ≤ volume (⋃ i, arc N (c i) (ℓ i)) :=
      measure_mono (arc_eq_univ (c i) (ℓ i) hle ▸ subset_iUnion (fun i => arc N (c i) (ℓ i)) i)
    rw [AddCircle.measure_univ, hvol, ENNReal.ofReal_le_ofReal_iff hV0] at h1
    linarith
  refine ⟨hlt, ?_⟩
  rw [measure_iUnion hdisj (fun i => (isClosed_arc _ _).measurableSet)] at hvol
  simp only [fun i => volume_arc (N := N) (c i) (ℓ i) (hℓ i) (hlt i)] at hvol
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hℓ i),
    ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => hℓ i) hV0] at hvol
  exact hvol

end CirclePlan.QB
