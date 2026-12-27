import P.Bridge.ContactStatements
import P.Bridge.Contact.Components
import Mathlib.Data.Fin.Tuple.Sort

-- ===== formerly `Contact/Arcs.lean` =====
/-!
# Arc basics on `AddCircle N` used by blocks B7 and B8

Open arcs, interiors and boundaries of finite unions of closed arcs, and the first measure
facts (a finite union of closed arcs and its interior have the same volume; negation preserves
volume).
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- the open arc `(c, c + ℓ)` of `ℝ/Nℤ` -/
def oarc (N c ℓ : ℝ) : Set (AddCircle N) := ((↑) : ℝ → AddCircle N) '' Ioo c (c + ℓ)

lemma isOpen_oarc (c ℓ : ℝ) : IsOpen (oarc N c ℓ) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma oarc_subset_arc (c ℓ : ℝ) : oarc N c ℓ ⊆ arc N c ℓ :=
  image_mono Ioo_subset_Icc_self

lemma isCompact_arc (c ℓ : ℝ) : IsCompact (arc N c ℓ) :=
  isCompact_Icc.image (AddCircle.continuous_mk' N)

lemma isClosed_arc (c ℓ : ℝ) : IsClosed (arc N c ℓ) := (isCompact_arc c ℓ).isClosed

lemma arc_diff_oarc (c ℓ : ℝ) :
    arc N c ℓ \ oarc N c ℓ ⊆ {((c : ℝ) : AddCircle N), ((c + ℓ : ℝ) : AddCircle N)} := by
  rintro _ ⟨⟨x, hx, rfl⟩, hno⟩
  by_cases h1 : x = c
  · simp [h1]
  by_cases h2 : x = c + ℓ
  · simp [h2]
  exact absurd ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩, rfl⟩ hno

/-- A finite union of closed arcs minus its interior is a finite set. -/
lemma iUnion_arc_diff_interior_finite {m : ℕ} (c ℓ : Fin m → ℝ) :
    ((⋃ i, arc N (c i) (ℓ i)) \ interior (⋃ i, arc N (c i) (ℓ i))).Finite := by
  apply Set.Finite.subset (Set.finite_iUnion fun i =>
    (Set.toFinite ({((c i : ℝ) : AddCircle N), ((c i + ℓ i : ℝ) : AddCircle N)})))
  rintro x ⟨hx, hxi⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, arc_diff_oarc (c i) (ℓ i) ⟨hi, fun ho => hxi ?_⟩⟩
  exact interior_maximal (fun y hy => mem_iUnion.2 ⟨i, oarc_subset_arc _ _ hy⟩)
    (isOpen_oarc _ _) ho

section Measure

variable [hN : Fact (0 < N)]

lemma volume_neg (S : Set (AddCircle N)) : volume (-S) = volume S := Measure.measure_neg volume S

/-- A finite union of closed arcs and its interior have the same volume. -/
lemma volume_interior_of_isArcUnion {A : Set (AddCircle N)} {m : ℕ} {b : Bool}
    (h : IsArcUnion N A m b) : volume (interior A) = volume A := by
  obtain ⟨c, ℓ, -, -, rfl⟩ := h
  apply le_antisymm (measure_mono interior_subset)
  have hfin := iUnion_arc_diff_interior_finite (N := N) c ℓ
  calc volume (⋃ i, arc N (c i) (ℓ i))
      ≤ volume (interior (⋃ i, arc N (c i) (ℓ i)) ∪
          ((⋃ i, arc N (c i) (ℓ i)) \ interior (⋃ i, arc N (c i) (ℓ i)))) :=
        measure_mono (fun x hx => by by_cases h : x ∈ interior (⋃ i, arc N (c i) (ℓ i)) <;> simp_all)
    _ ≤ volume (interior (⋃ i, arc N (c i) (ℓ i))) +
          volume ((⋃ i, arc N (c i) (ℓ i)) \ interior (⋃ i, arc N (c i) (ℓ i))) := measure_union_le _ _
    _ = volume (interior (⋃ i, arc N (c i) (ℓ i))) := by rw [hfin.measure_zero, add_zero]

/-- volume of the complement of the reflected interior of a closed set. -/
lemma volume_compl_neg_interior (S : Set (AddCircle N)) :
    volume (-(interior S))ᶜ = ENNReal.ofReal N - volume (interior S) := by
  have hm : MeasurableSet (-(interior S)) := (isOpen_interior.neg).measurableSet
  rw [measure_compl hm (measure_ne_top _ _), AddCircle.measure_univ, volume_neg]

end Measure

end BridgePlan.Contact

-- ===== formerly `Contact/Hyps.lean` =====
/-!
# `circleTheorem_hyps` (6.1, 6.5): the data of a circle model above four

`circleTheorem_hyps'` supplies the hypotheses of the circle theorem.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {F : FailSeq}

lemma N_gt_four (M : CircleModel F) (hα : M.α < 1 / 4) : 4 < M.N := by
  have h1 := M.hNα
  have h2 := M.Npos
  by_contra h
  have h : M.N ≤ 4 := not_lt.mp h
  have : M.N * M.α < M.N * (1 / 4) := mul_lt_mul_of_pos_left hα h2
  nlinarith

lemma N_eq_four (M : CircleModel F) (hα : M.α = 1 / 4) : M.N = 4 := by
  have h1 := M.hNα; rw [hα] at h1; linarith

lemma N_ge_four (M : CircleModel F) : 4 ≤ M.N := by
  rcases M.α_range.2.lt_or_eq with h | h
  · exact (N_gt_four M h).le
  · exact (N_eq_four M h).ge

/-- the closed sum of two cores has volume three -/
lemma volume_sum (M : CircleModel F) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hk : @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A k) = ENNReal.ofReal (M.N - 3)) :
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i + M.A j) = 3 := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  rw [M.sumEq i j k hij hjk hik, volume_compl_neg_interior,
    volume_interior_of_isArcUnion (M.arcs k), hk]
  have h4 := N_ge_four M
  rw [← ENNReal.ofReal_sub _ (by linarith)]
  norm_num

theorem circleTheorem_hyps' (M : CircleModel F) (hα : M.α < 1 / 4) :
    4 < M.N ∧ IsArcUnion M.N (M.A 0) (M.cnt 0) ∧ IsArcUnion M.N (M.A 1) (M.cnt 1) ∧
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A 0 + M.A 1) = 3 := by
  refine ⟨N_gt_four M hα, ?_, ?_, volume_sum M 0 1 2 (by decide) (by decide) (by decide) M.vol.2.2⟩
  · obtain ⟨c, ℓ, h1, h2, h3⟩ := M.arcs 0
    exact ⟨c, ℓ, fun i => ⟨(h1 i).1, fun h => absurd h (by decide)⟩, h2, h3⟩
  · obtain ⟨c, ℓ, h1, h2, h3⟩ := M.arcs 1
    exact ⟨c, ℓ, fun i => ⟨(h1 i).1, fun h => absurd h (by decide)⟩, h2, h3⟩

end BridgePlan.Contact

-- ===== formerly `Contact/Sorted.lean` =====
/-!
# Sorted finite unions of closed arcs

`Sorted N m s e`: the closed arcs `[s k, e k]` (`k < m`) satisfy
`s 0 < e 0 < s 1 < e 1 < … < s (m-1) < e (m-1) < s 0 + N`. For such data we prove: the arcs are
pairwise disjoint; the complement of the union of the open arcs is the union of the gap arcs
`[e k, snext k]` (`snext k = s (k+1)`, `snext (m-1) = s 0 + N`), which are again sorted; the interior
of the union is the union of the open arcs; the union has volume `Σ (e k − s k)` and exactly `m`
connected components.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- sorted closed arcs inside one turn -/
structure Sorted (N : ℝ) (m : ℕ) (s e : ℕ → ℝ) : Prop where
  pos : 0 < m
  lt_se : ∀ k < m, s k < e k
  lt_es : ∀ k, k + 1 < m → e k < s (k + 1)
  wrap : e (m - 1) < s 0 + N

/-- the union of the sorted arcs -/
def sunion (N : ℝ) (m : ℕ) (s e : ℕ → ℝ) : Set (AddCircle N) :=
  ⋃ k : Fin m, arc N (s k) (e k - s k)

/-- the union of the open sorted arcs -/
def sounion (N : ℝ) (m : ℕ) (s e : ℕ → ℝ) : Set (AddCircle N) :=
  ⋃ k : Fin m, oarc N (s k) (e k - s k)

/-- next start, wrapping around -/
noncomputable def snext (N : ℝ) (m : ℕ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k + 1 < m then s (k + 1) else s 0 + N

lemma arc_sub (a b : ℝ) : arc N a (b - a) = ((↑) : ℝ → AddCircle N) '' Icc a b := by
  simp [arc]

lemma oarc_sub (a b : ℝ) : oarc N a (b - a) = ((↑) : ℝ → AddCircle N) '' Ioo a b := by
  simp [oarc]

/-- equal images of two reals at distance less than `N` are equal reals -/
lemma eq_of_coe_eq (hN : 0 < N) {y z : ℝ} (h : (y : AddCircle N) = z) (hyz : |y - z| < N) :
    y = z := by
  have : Fact (0 < N) := ⟨hN⟩
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (p := N) (a := min y z)] at h
  · exact h
  · constructor <;> [exact min_le_left _ _; skip]
    rcases le_total y z with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; rw [abs_lt] at hyz; linarith
  · constructor <;> [exact min_le_right _ _; skip]
    rcases le_total y z with h' | h'
    · rw [min_eq_left h']; rw [abs_lt] at hyz; linarith
    · rw [min_eq_right h']; linarith

lemma isOpen_sounion {m : ℕ} {s e : ℕ → ℝ} : IsOpen (sounion N m s e) :=
  isOpen_iUnion fun _ => isOpen_oarc _ _

lemma sounion_subset {m : ℕ} {s e : ℕ → ℝ} : sounion N m s e ⊆ sunion N m s e :=
  iUnion_mono fun _ => oarc_subset_arc _ _

namespace Sorted

variable {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e)
include h

lemma s_lt_s : ∀ {j k : ℕ}, j < k → k < m → s j < s k := by
  intro j k hjk hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h1 | rfl
    · exact (ih h1 (by omega)).trans ((h.lt_se k (by omega)).trans (h.lt_es k hk))
    · exact (h.lt_se j (by omega)).trans (h.lt_es j hk)

lemma s_le_s {j k : ℕ} (hjk : j ≤ k) (hk : k < m) : s j ≤ s k := by
  rcases hjk.lt_or_eq with h1 | rfl
  · exact (h.s_lt_s h1 hk).le
  · exact le_rfl

lemma e_lt_s {j k : ℕ} (hjk : j < k) (hk : k < m) : e j < s k := by
  have : j + 1 ≤ k := hjk
  exact (h.lt_es j (by omega)).trans_le (h.s_le_s this hk)

lemma e_le_e {j k : ℕ} (hjk : j ≤ k) (hk : k < m) : e j ≤ e k := by
  rcases hjk.lt_or_eq with h1 | rfl
  · exact ((h.e_lt_s h1 hk).trans (h.lt_se k hk)).le
  · exact le_rfl

lemma s0_le {k : ℕ} (hk : k < m) : s 0 ≤ s k := h.s_le_s (Nat.zero_le k) hk

lemma e_lt_wrap {k : ℕ} (hk : k < m) : e k < s 0 + N :=
  (h.e_le_e (by omega : k ≤ m - 1) (by have := h.pos; omega)).trans_lt h.wrap

lemma hN : 0 < N := by
  have h1 := h.lt_se 0 h.pos
  have h2 := h.e_lt_wrap h.pos
  linarith

lemma e_lt_snext {k : ℕ} (hk : k < m) : e k < snext N m s k := by
  unfold snext
  split_ifs with h1
  · exact h.lt_es k h1
  · exact h.e_lt_wrap hk

lemma snext_le {k : ℕ} (hk : k < m) : snext N m s k ≤ s 0 + N := by
  unfold snext
  split_ifs with h1
  · exact (h.e_lt_wrap (k := k + 1) h1).le.trans' (h.lt_se (k + 1) h1).le
  · exact le_rfl

/-- `snext k ≤ s j` for `k < j` -/
lemma snext_le_s {j k : ℕ} (hkj : k < j) (hj : j < m) : snext N m s k ≤ s j := by
  unfold snext
  rw [if_pos (by omega)]
  exact h.s_le_s hkj hj

/-- every point of the turn `[s 0, s 0 + N)` lies in a closed arc or in an open gap -/
lemma locate {y : ℝ} (hy : y ∈ Ico (s 0) (s 0 + N)) :
    (∃ k < m, s k ≤ y ∧ y ≤ e k) ∨ (∃ k < m, e k < y ∧ y < snext N m s k) := by
  classical
  set k := Nat.findGreatest (fun k => s k ≤ y) (m - 1) with hk
  have hkm : k < m := by have := Nat.findGreatest_le (P := fun k => s k ≤ y) (m - 1); have := h.pos; omega
  have hsk : s k ≤ y := Nat.findGreatest_spec (P := fun k => s k ≤ y) (Nat.zero_le _) hy.1
  have hnext : y < snext N m s k := by
    unfold snext
    split_ifs with h1
    · by_contra h2
      have := Nat.findGreatest_is_greatest (P := fun k => s k ≤ y) (n := m - 1) (k := k + 1)
        (by omega) (by omega)
      exact this (not_lt.mp h2)
    · exact hy.2
  by_cases hye : y ≤ e k
  · exact Or.inl ⟨k, hkm, hsk, hye⟩
  · exact Or.inr ⟨k, hkm, not_le.mp hye, hnext⟩

/-- a point of a closed arc and a point of an open gap are different -/
lemma arc_ne_gap {j k : ℕ} (hj : j < m) (hk : k < m) {z w : ℝ} (hz : z ∈ Icc (s j) (e j))
    (hw : w ∈ Ioo (e k) (snext N m s k)) : (z : AddCircle N) ≠ w := by
  intro heq
  have hz0 := h.s0_le hj
  have hz1 := h.e_lt_wrap hj
  have hw0 : s 0 < w := (h.s0_le hk).trans_lt ((h.lt_se k hk).trans hw.1)
  have hw1 : w < s 0 + N := hw.2.trans_le (h.snext_le hk)
  have := eq_of_coe_eq h.hN heq (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  subst this
  rcases le_or_gt j k with hjk | hjk
  · linarith [h.e_le_e hjk hk, hz.2, hw.1]
  · linarith [h.snext_le_s hjk hj, hz.1, hw.2]

/-- a point of an open arc and a point of a closed gap are different -/
lemma oarc_ne_gap {j k : ℕ} (hj : j < m) (hk : k < m) {z w : ℝ} (hz : z ∈ Ioo (s j) (e j))
    (hw : w ∈ Icc (e k) (snext N m s k)) : (z : AddCircle N) ≠ w := by
  intro heq
  have hz0 := h.s0_le hj
  have hz1 := h.e_lt_wrap hj
  have hw0 : s 0 < w := (h.s0_le hk).trans_lt ((h.lt_se k hk).trans_le hw.1)
  have hw1 : w ≤ s 0 + N := hw.2.trans (h.snext_le hk)
  have := eq_of_coe_eq h.hN heq (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  subst this
  rcases le_or_gt j k with hjk | hjk
  · linarith [h.e_le_e hjk hk, hz.2, hw.1]
  · linarith [h.snext_le_s hjk hj, hz.1, hw.2]

lemma disjoint_arcs : Pairwise fun j k : Fin m =>
    Disjoint (arc N (s j) (e j - s j)) (arc N (s k) (e k - s k)) := by
  intro j k hjk
  rw [arc_sub, arc_sub, Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
  have hy0 := h.s0_le j.2
  have hy1 := h.e_lt_wrap j.2
  have hz0 := h.s0_le k.2
  have hz1 := h.e_lt_wrap k.2
  have := eq_of_coe_eq h.hN heq (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2, hy.1, hy.2])
  subst this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h1 | h1
  · linarith [h.e_lt_s h1 k.2, hy.2, hz.1]
  · linarith [h.e_lt_s h1 j.2, hy.1, hz.2]

/-- the complement of the open arcs is the union of the closed gaps -/
lemma compl_sounion : (sounion N m s e)ᶜ = ⋃ k : Fin m, arc N (e k) (snext N m s k - e k) := by
  have hN := h.hN
  ext x
  simp only [mem_compl_iff, sounion, mem_iUnion, not_exists, arc_sub, oarc_sub]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    set y' := toIcoMod hN (s 0) y
    have hy' : ((y' : ℝ) : AddCircle N) = (y : AddCircle N) := by
      refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨-toIcoDiv hN (s 0) y, ?_⟩)
      rw [toIcoMod_sub_self, neg_zsmul]
    change ∃ k : Fin m, ((y : ℝ) : AddCircle N) ∈ _
    rw [← hy']
    rcases h.locate (toIcoMod_mem_Ico hN (s 0) y) with ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩
    · by_cases hyk : y' = e k
      · exact ⟨⟨k, hk⟩, ⟨y', ⟨hyk.ge, hyk.le.trans (h.e_lt_snext hk).le⟩, rfl⟩⟩
      by_cases hys : y' = s k
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · refine ⟨⟨m - 1, by have := h.pos; omega⟩, ⟨s 0 + N, ⟨?_, ?_⟩, ?_⟩⟩
          · exact h.e_lt_wrap (by have := h.pos; omega) |>.le
          · simp [snext, show ¬ (m - 1 + 1 < m) by omega]
          · rw [hys, AddCircle.coe_add_period]
        · refine ⟨⟨k - 1, by omega⟩, ⟨s k, ⟨?_, ?_⟩, by rw [hys]⟩⟩
          · exact (h.lt_es (k - 1) (by omega)).le.trans (by rw [Nat.sub_add_cancel hk0])
          · simp [snext, Nat.sub_add_cancel hk0, hk]
      · exact absurd ⟨y', ⟨lt_of_le_of_ne h1 (Ne.symm hys), lt_of_le_of_ne h2 hyk⟩, hy'⟩
          (hx ⟨k, hk⟩)
    · exact ⟨⟨k, hk⟩, ⟨y', ⟨h1.le, h2.le⟩, rfl⟩⟩
  · rintro ⟨k, w, hw, rfl⟩ j ⟨z, hz, heq⟩
    exact h.oarc_ne_gap j.2 k.2 hz hw heq

/-- the open gaps miss the union of the closed arcs -/
lemma ogap_disjoint {k : ℕ} (hk : k < m) :
    Disjoint (((↑) : ℝ → AddCircle N) '' Ioo (e k) (snext N m s k)) (sunion N m s e) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hx
  simp only [sunion, mem_iUnion, arc_sub] at hx
  obtain ⟨j, z, hz, heq⟩ := hx
  exact h.arc_ne_gap j.2 hk hz hw heq

lemma interior_sunion : interior (sunion N m s e) = sounion N m s e := by
  apply le_antisymm _ (interior_maximal sounion_subset isOpen_sounion)
  intro x hx
  by_contra hno
  have : x ∈ (sounion N m s e)ᶜ := hno
  rw [h.compl_sounion] at this
  simp only [mem_iUnion, arc_sub] at this
  obtain ⟨k, y, hy, rfl⟩ := this
  have hcl : ((y : ℝ) : AddCircle N) ∈ closure (((↑) : ℝ → AddCircle N) ''
      Ioo (e k) (snext N m s k)) := by
    apply image_closure_subset_closure_image (AddCircle.continuous_mk' N)
    exact ⟨y, by rwa [closure_Ioo (h.e_lt_snext k.2).ne], rfl⟩
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ isOpen_interior hx
  exact Set.disjoint_left.1 (h.ogap_disjoint k.2) hz2 (interior_subset hz1)

/-- the gaps are sorted -/
lemma gaps_sorted : Sorted N m e (snext N m s) where
  pos := h.pos
  lt_se k hk := h.e_lt_snext hk
  lt_es k hk := by
    unfold snext; rw [if_pos hk]; exact h.lt_se (k + 1) hk
  wrap := by
    unfold snext
    rw [if_neg (by have := h.pos; omega)]
    have := h.lt_se 0 h.pos
    linarith

lemma card_cc : Nat.card (ConnectedComponents (sunion N m s e)) = m := by
  apply card_cc_of_disjoint
  · intro k
    rw [arc_sub]
    exact isPreconnected_Icc.image _ (AddCircle.continuous_mk' N).continuousOn
  · intro k
    exact ⟨_, s k, ⟨le_rfl, by linarith [h.lt_se k k.2]⟩, rfl⟩
  · intro k; exact isClosed_arc _ _
  · exact h.disjoint_arcs

lemma volume_sunion [Fact (0 < N)] :
    volume (sunion N m s e) = ENNReal.ofReal (∑ k : Fin m, (e k - s k)) := by
  rw [sunion, measure_iUnion (fun j k hjk => h.disjoint_arcs hjk)
    (fun k => (isClosed_arc _ _).measurableSet), tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => by linarith [h.lt_se k k.2])]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply CirclePlan.volume_arc
  · linarith [h.lt_se k k.2]
  · linarith [h.e_lt_wrap k.2, h.s0_le k.2]

end Sorted

end BridgePlan.Contact

-- ===== formerly `Contact/SortArcs.lean` =====
/-!
# Every finite union of disjoint nondegenerate closed arcs is sorted

From `IsArcUnion N A m true` (lengths `< N`, `m ≥ 1`) we get `Sorted N m s e` with `A = sunion N m s e`
and the same total length.
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- arcs with congruent starts are equal -/
lemma arc_eq_of_coe_eq {c c' ℓ : ℝ} (h : (c : AddCircle N) = c') : arc N c ℓ = arc N c' ℓ := by
  have key : ∀ {c c' : ℝ}, (c : AddCircle N) = c' → arc N c ℓ ⊆ arc N c' ℓ := by
    intro c c' h
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y + (c' - c), ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [AddCircle.coe_add, AddCircle.coe_sub, h, sub_self, add_zero]
  exact (key h).antisymm (key h.symm)

lemma coe_toIcoMod (hN : 0 < N) (a y : ℝ) :
    ((toIcoMod hN a y : ℝ) : AddCircle N) = (y : AddCircle N) :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2
    ⟨-toIcoDiv hN a y, by rw [toIcoMod_sub_self, neg_zsmul]⟩)

lemma mem_arc_self (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) : ((c : ℝ) : AddCircle N) ∈ arc N c ℓ :=
  ⟨c, ⟨le_rfl, by linarith⟩, rfl⟩

/-- sorting the arcs of a disjoint family -/
theorem exists_sorted (hN : 0 < N) {m : ℕ} (hm : 0 < m) (c ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (hℓN : ∀ i, ℓ i < N)
    (hdis : Pairwise fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j))) :
    ∃ s e : ℕ → ℝ, Sorted N m s e ∧ (⋃ i, arc N (c i) (ℓ i)) = sunion N m s e ∧
      ∑ k : Fin m, (e k - s k) = ∑ i, ℓ i := by
  classical
  let i0 : Fin m := ⟨0, hm⟩
  let c' : Fin m → ℝ := fun i => toIcoMod hN (c i0) (c i)
  have hc'arc : ∀ i, arc N (c' i) (ℓ i) = arc N (c i) (ℓ i) :=
    fun i => arc_eq_of_coe_eq (coe_toIcoMod hN _ _)
  have hc'mem : ∀ i, c' i ∈ Ico (c i0) (c i0 + N) := fun i => toIcoMod_mem_Ico hN _ _
  have hc'0 : c' i0 = c i0 := toIcoMod_eq_self hN |>.2 ⟨le_rfl, by linarith⟩
  have hinj : Function.Injective c' := by
    intro i j hij
    by_contra hne
    apply Set.disjoint_left.1 (hdis hne) (mem_arc_self (c i) (ℓ i) (hℓ i).le)
    rw [← hc'arc j, ← coe_toIcoMod hN (c i0) (c i)]
    change ((c' i : ℝ) : AddCircle N) ∈ _
    rw [hij]
    exact mem_arc_self _ _ (hℓ j).le
  set σ := Tuple.sort c'
  have hmono : StrictMono (c' ∘ σ) :=
    (Tuple.monotone_sort c').strictMono_of_injective (hinj.comp σ.injective)
  let f : ℕ → Fin m := fun k => if hk : k < m then σ ⟨k, hk⟩ else σ i0
  have hf : ∀ k (hk : k < m), f k = σ ⟨k, hk⟩ := fun k hk => dif_pos hk
  let s : ℕ → ℝ := fun k => c' (f k)
  let e : ℕ → ℝ := fun k => c' (f k) + ℓ (f k)
  have hσ0 : σ i0 = i0 := by
    apply hinj
    apply le_antisymm
    · obtain ⟨j, hj⟩ := σ.surjective i0
      have := (Tuple.monotone_sort c') (show i0 ≤ j from Nat.zero_le _)
      change c' (σ i0) ≤ c' (σ j) at this
      rwa [hj] at this
    · rw [hc'0]; exact (hc'mem _).1
  have hs0 : s 0 = c i0 := by simp only [s, hf 0 hm]; rw [show (⟨0, hm⟩ : Fin m) = i0 from rfl, hσ0, hc'0]
  have hsl : ∀ k (hk : k < m), s k = c' (σ ⟨k, hk⟩) := fun k hk => by simp only [s, hf k hk]
  have hel : ∀ k (hk : k < m), e k = c' (σ ⟨k, hk⟩) + ℓ (σ ⟨k, hk⟩) := fun k hk => by
    simp only [e, hf k hk]
  have hsorted : Sorted N m s e := by
    refine ⟨hm, fun k hk => ?_, fun k hk => ?_, ?_⟩
    · rw [hsl k hk, hel k hk]; linarith [hℓ (σ ⟨k, hk⟩)]
    · rw [hel k (by omega), hsl (k + 1) hk]
      by_contra hle
      have hlt : c' (σ ⟨k, by omega⟩) < c' (σ ⟨k + 1, hk⟩) :=
        hmono (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.2 (by omega))
      have hne : σ ⟨k, by omega⟩ ≠ σ ⟨k + 1, hk⟩ := fun h' =>
        absurd (Fin.mk.inj_iff.1 (σ.injective h')) (by omega)
      have h1 : ((c' (σ ⟨k + 1, hk⟩) : ℝ) : AddCircle N) ∈ arc N (c (σ ⟨k, by omega⟩)) (ℓ (σ ⟨k, by omega⟩)) := by
        rw [← hc'arc]; exact ⟨_, ⟨hlt.le, not_lt.mp hle⟩, rfl⟩
      have h2 : ((c' (σ ⟨k + 1, hk⟩) : ℝ) : AddCircle N) ∈ arc N (c (σ ⟨k + 1, hk⟩)) (ℓ (σ ⟨k + 1, hk⟩)) := by
        rw [← hc'arc]; exact mem_arc_self _ _ (hℓ _).le
      exact Set.disjoint_left.1 (hdis hne) h1 h2
    · rw [hel (m - 1) (by omega), hs0]
      by_contra hle
      rcases Nat.lt_or_ge 1 m with hm1 | hm1
      · have hne : σ ⟨m - 1, by omega⟩ ≠ σ i0 := fun h' => by
          have := congrArg Fin.val (σ.injective h'); simp [i0] at this; omega
        have h1 : ((c i0 + N : ℝ) : AddCircle N) ∈ arc N (c (σ ⟨m - 1, by omega⟩)) (ℓ (σ ⟨m - 1, by omega⟩)) := by
          rw [← hc'arc]
          exact ⟨c i0 + N, ⟨(hc'mem _).2.le, not_lt.mp hle⟩, rfl⟩
        have h2 : ((c i0 + N : ℝ) : AddCircle N) ∈ arc N (c (σ i0)) (ℓ (σ i0)) := by
          rw [hσ0, AddCircle.coe_add_period]; exact mem_arc_self _ _ (hℓ _).le
        exact Set.disjoint_left.1 (hdis hne) h1 h2
      · have hm' : m = 1 := by omega
        have : σ ⟨m - 1, by omega⟩ = i0 := by
          rw [← hσ0]; congr 1; ext; simp [i0, hm']
        rw [this, hc'0] at hle
        linarith [hℓN i0]
  refine ⟨s, e, hsorted, ?_, ?_⟩
  · simp only [sunion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := σ.surjective i
      refine ⟨k, ?_⟩
      rw [hsl k k.2, hel k k.2, add_sub_cancel_left, hc'arc]
      exact hi
    · rintro ⟨k, hk⟩
      rw [hsl k k.2, hel k k.2, add_sub_cancel_left, hc'arc] at hk
      exact ⟨_, hk⟩
  · rw [← Equiv.sum_comp σ ℓ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsl k k.2, hel k k.2]
    ring

end BridgePlan.Contact

-- ===== formerly `Contact/Cores.lean` =====
/-!
# Sorted forms of the cores of a circle model; components of the sums of two cores

For a circle model every core is a sorted union of `cnt i ≥ 1` arcs (`core_sorted`), its interior is
the union of the open arcs, and the sum of two cores has exactly as many components as the third core
has arcs (`card_cc_sum`); in particular `sumCount M = M.cnt 2` (6.1).
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- an arc of length at least `N` is the whole circle -/
lemma arc_eq_univ (hN : 0 < N) {c ℓ : ℝ} (hℓ : N ≤ ℓ) : arc N c ℓ = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hm := toIcoMod_mem_Ico hN c y
  exact ⟨toIcoMod hN c y, ⟨hm.1, by linarith [hm.2]⟩, coe_toIcoMod hN c y⟩

/-- in a union of volume less than `N`, every arc has length less than `N` -/
lemma arc_lt_of_volume [hN : Fact (0 < N)] {m : ℕ} {c ℓ : Fin m → ℝ}
    (hv : volume (⋃ i, arc N (c i) (ℓ i)) < ENNReal.ofReal N) (i : Fin m) : ℓ i < N := by
  by_contra h
  have : volume (⋃ i, arc N (c i) (ℓ i)) = ENNReal.ofReal N := by
    rw [show (⋃ i, arc N (c i) (ℓ i)) = univ from
      eq_univ_of_univ_subset ((arc_eq_univ hN.out (not_lt.mp h)).symm.subset.trans
        (subset_iUnion (fun i => arc N (c i) (ℓ i)) i)), AddCircle.measure_univ]
  exact absurd this hv.ne

/-- a nonempty union of disjoint nondegenerate arcs of volume less than `N` is sorted -/
theorem sorted_of_isArcUnion [hN : Fact (0 < N)] {A : Set (AddCircle N)} {m : ℕ}
    (h : IsArcUnion N A m true) (hv : volume A < ENNReal.ofReal N) (hv0 : volume A ≠ 0) :
    ∃ s e : ℕ → ℝ, Sorted N m s e ∧ A = sunion N m s e := by
  obtain ⟨c, ℓ, hℓ, hdis, rfl⟩ := h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (by simp) hv0
    · exact hm
  obtain ⟨s, e, hs, he, -⟩ := exists_sorted hN.out hm c ℓ (fun i => (hℓ i).2 rfl)
    (arc_lt_of_volume hv) hdis
  exact ⟨s, e, hs, he⟩

variable {F : FailSeq}

lemma core_volume_lt (M : CircleModel F) (i : Fin 3) :
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i) < ENNReal.ofReal M.N ∧
    @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i) ≠ 0 := by
  have h4 := N_ge_four M
  obtain ⟨h0, h1, h2⟩ := M.vol
  have hlt1 : (1 : ENNReal) < ENNReal.ofReal M.N := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hlt2 : ENNReal.ofReal (M.N - 3) < ENNReal.ofReal M.N :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hne2 : ENNReal.ofReal (M.N - 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  match i with
  | 0 => exact ⟨h0 ▸ hlt1, h0 ▸ one_ne_zero⟩
  | 1 => exact ⟨h1 ▸ hlt1, h1 ▸ one_ne_zero⟩
  | 2 => exact ⟨h2 ▸ hlt2, h2 ▸ hne2⟩

/-- every core is a sorted union of `cnt i` arcs -/
theorem core_sorted (M : CircleModel F) (i : Fin 3) :
    ∃ s e : ℕ → ℝ, Sorted M.N (M.cnt i) s e ∧ M.A i = sunion M.N (M.cnt i) s e := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  exact sorted_of_isArcUnion (M.arcs i) (core_volume_lt M i).1 (core_volume_lt M i).2

lemma cnt_pos (M : CircleModel F) (i : Fin 3) : 0 < M.cnt i := by
  obtain ⟨s, e, h, -⟩ := core_sorted M i
  exact h.pos

/-- the negated gaps of a sorted union: their union has `m` components -/
lemma card_cc_neg_compl {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    Nat.card (ConnectedComponents ((-(sounion N m s e))ᶜ : Set (AddCircle N))) = m := by
  have hset : (-(sounion N m s e))ᶜ =
      ⋃ k : Fin m, (fun x : AddCircle N => -x) '' arc N (e k) (snext N m s k - e k) := by
    rw [← Set.compl_neg, h.compl_sounion, Set.iUnion_neg]
    congr 1; ext k
    rw [Set.image_neg_eq_neg]
  rw [hset]
  apply card_cc_of_disjoint
  · intro k
    rw [arc_sub]
    exact (isPreconnected_Icc.image _ (AddCircle.continuous_mk' N).continuousOn).image _
      continuous_neg.continuousOn
  · intro k
    exact Set.Nonempty.image _ ⟨_, e k, ⟨le_rfl, by linarith [h.e_lt_snext k.2]⟩, rfl⟩
  · intro k
    exact ((isCompact_arc _ _).image continuous_neg).isClosed
  · intro j k hjk
    exact (Set.disjoint_image_iff neg_injective).2 (h.gaps_sorted.disjoint_arcs hjk)

/-- the sum of two cores has as many components as the third core has arcs -/
theorem card_cc_sum (M : CircleModel F) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    Nat.card (ConnectedComponents (M.A i + M.A j : Set (AddCircle M.N))) = M.cnt k := by
  obtain ⟨s, e, h, hA⟩ := core_sorted M k
  rw [M.sumEq i j k hij hjk hik, hA, h.interior_sunion]
  exact card_cc_neg_compl h

/-- **6.1**: `sumCount M = cnt 2` -/
theorem sumCount_eq (M : CircleModel F) : sumCount M = M.cnt 2 :=
  card_cc_sum M 0 1 2 (by decide) (by decide) (by decide)

end BridgePlan.Contact

-- ===== formerly `Contact/Motion.lean` =====
/-!
# The motion lemma (6.2; paper w5-contact.tex, Lemma motion)

Three sorted unions of closed arcs whose open runs avoid zero. Moving every right endpoint `e` to
`e + τ v_e`, with `v` having nonpositive sum on every right contact, keeps the open runs sorted and
zero-avoiding for all small `τ > 0` (`motion`). The volumes change by `τ Σ v` and the symmetric
differences have volume at most `τ Σ |v|` (`volume_sounion`, `volume_symmDiff_le`).
-/

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-! ### Eventual strict inequalities -/

lemma ev_lt {a c : ℝ} (b : ℝ) (h : a < c) : ∀ᶠ τ in 𝓝[>] (0:ℝ), a + τ * b < c := by
  apply eventually_nhdsWithin_of_eventually_nhds
  have hc : Continuous fun τ : ℝ => a + τ * b := by fun_prop
  have := hc.continuousAt (x := 0) |>.eventually_lt continuousAt_const (by simpa using h)
  exact this

lemma ev_lt' {a c : ℝ} (b : ℝ) (h : a < c) : ∀ᶠ τ in 𝓝[>] (0:ℝ), a < c + τ * b := by
  apply eventually_nhdsWithin_of_eventually_nhds
  have hc : Continuous fun τ : ℝ => c + τ * b := by fun_prop
  exact continuousAt_const.eventually_lt (hc.continuousAt (x := 0)) (by simpa using h)

lemma ev_pos : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ := self_mem_nhdsWithin

lemma ev_mul_lt {B ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ * B < ρ := by
  filter_upwards [ev_lt B hρ] with τ h
  linarith

/-! ### Avoidance by triples of runs -/

/-- the open runs of three families avoid zero iff no multiple of `N` lies strictly between the
sum of the starts and the sum of the ends of any triple -/
lemma avoid_iff {m : Fin 3 → ℕ} (s e : Fin 3 → ℕ → ℝ) (hse : ∀ i, ∀ k < m i, s i k < e i k) :
    (0 : AddCircle N) ∉ sounion N (m 0) (s 0) (e 0) + sounion N (m 1) (s 1) (e 1) +
        sounion N (m 2) (s 2) (e 2) ↔
      ∀ k : (i : Fin 3) → Fin (m i), ∀ n : ℤ,
        ¬ (∑ i, s i (k i) < n * N ∧ (n : ℝ) * N < ∑ i, e i (k i)) := by
  constructor
  · intro h k n ⟨h1, h2⟩
    apply h
    set S := ∑ i, s i (k i)
    set E := ∑ i, e i (k i)
    have hSE : S < E := h1.trans h2
    set q := ((n : ℝ) * N - S) / (E - S)
    have hq0 : 0 < q := div_pos (by linarith) (by linarith)
    have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
    let z : Fin 3 → ℝ := fun i => s i (k i) + q * (e i (k i) - s i (k i))
    have hz : ∀ i, ((z i : ℝ) : AddCircle N) ∈ sounion N (m i) (s i) (e i) := by
      intro i
      refine mem_iUnion.2 ⟨k i, ?_⟩
      rw [oarc_sub]
      have := hse i (k i) (k i).2
      exact ⟨z i, ⟨by nlinarith, by nlinarith⟩, rfl⟩
    have hsum : z 0 + z 1 + z 2 = n * N := by
      have e1 : z 0 + z 1 + z 2 = S + q * (E - S) := by
        simp only [z, S, E, Fin.sum_univ_three]; ring
      rw [e1, div_mul_cancel₀ _ (by linarith : E - S ≠ 0)]; ring
    have hmem := Set.add_mem_add (Set.add_mem_add (hz 0) (hz 1)) (hz 2)
    convert hmem using 1
    rw [← AddCircle.coe_add, ← AddCircle.coe_add, hsum, eq_comm, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp [zsmul_eq_mul]⟩
  · rintro h ⟨_, ⟨x0, hx0, x1, hx1, rfl⟩, x2, hx2, hsum⟩
    simp only [sounion, mem_iUnion, oarc_sub] at hx0 hx1 hx2
    obtain ⟨k0, y0, hy0, rfl⟩ := hx0
    obtain ⟨k1, y1, hy1, rfl⟩ := hx1
    obtain ⟨k2, y2, hy2, rfl⟩ := hx2
    change ((y0 : AddCircle N) + y1 + y2) = 0 at hsum
    rw [← AddCircle.coe_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at hsum
    obtain ⟨n, hn⟩ := hsum
    let k : (i : Fin 3) → Fin (m i) := fun i =>
      match i with
      | 0 => k0
      | 1 => k1
      | 2 => k2
    apply h k n
    simp only [Fin.sum_univ_three, zsmul_eq_mul] at hn ⊢
    constructor
    · change s 0 k0 + s 1 k1 + s 2 k2 < _
      linarith [hy0.1, hy1.1, hy2.1]
    · change _ < e 0 k0 + e 1 k1 + e 2 k2
      linarith [hy0.2, hy1.2, hy2.2]

/-- one triple of runs under the motion -/
lemma ev_triple {S E D : ℝ} (hN : 0 < N)
    (hav : ∀ n : ℤ, ¬ (S < n * N ∧ (n : ℝ) * N < E))
    (hcon : ((E : ℝ) : AddCircle N) = 0 → D ≤ 0) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ n : ℤ, ¬ (S < n * N ∧ (n : ℝ) * N < E + τ * D) := by
  set n0 : ℤ := ⌈E / N⌉
  have h1 : E ≤ n0 * N := by
    have := Int.le_ceil (E / N); rwa [div_le_iff₀ hN] at this
  have h2 : ((n0 : ℝ) - 1) * N < E := by
    have := Int.ceil_lt_add_one (E / N)
    have : (n0 : ℝ) - 1 < E / N := by linarith
    rwa [lt_div_iff₀ hN] at this
  have h3 : ((n0 : ℝ) - 1) * N ≤ S := by
    by_contra h
    exact hav (n0 - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  have key : ∀ τ, E + τ * D ≤ n0 * N → ∀ n : ℤ, ¬ (S < n * N ∧ (n : ℝ) * N < E + τ * D) := by
    intro τ hτ n ⟨hn1, hn2⟩
    rcases le_or_gt n (n0 - 1) with hn | hn
    · have : (n : ℝ) ≤ n0 - 1 := by exact_mod_cast hn
      nlinarith
    · have : (n0 : ℝ) ≤ n := by exact_mod_cast (show n0 ≤ n by omega)
      nlinarith
  rcases h1.lt_or_eq with h1 | h1
  · filter_upwards [ev_lt D h1] with τ hτ
    exact key τ hτ.le
  · have hD : D ≤ 0 := hcon (by rw [h1, AddCircle.coe_eq_zero_iff]; exact ⟨n0, by simp [zsmul_eq_mul]⟩)
    filter_upwards [ev_pos] with τ hτ
    exact key τ (by nlinarith)

/-- moved sorted data stays sorted -/
lemma ev_sorted {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) (v : ℕ → ℝ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Sorted N m s (fun k => e k + τ * v k) := by
  have A : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range m, s k < e k + τ * v k :=
    (eventually_all_finset _).2 fun k hk => ev_lt' (v k) (h.lt_se k (Finset.mem_range.1 hk))
  have B : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range m, k + 1 < m → e k + τ * v k < s (k + 1) :=
    (eventually_all_finset _).2 fun k _ => by
      by_cases hk : k + 1 < m
      · filter_upwards [ev_lt (v k) (h.lt_es k hk)] with τ hτ _ using hτ
      · exact Eventually.of_forall fun τ h' => absurd h' hk
  have C : ∀ᶠ τ in 𝓝[>] (0:ℝ), e (m - 1) + τ * v (m - 1) < s 0 + N := ev_lt _ h.wrap
  filter_upwards [A, B, C] with τ hA hB hC
  exact ⟨h.pos, fun k hk => hA k (Finset.mem_range.2 hk),
    fun k hk => hB k (Finset.mem_range.2 (by omega)) hk, hC⟩

/-- **The motion lemma.** -/
theorem motion {m : Fin 3 → ℕ} {s e : Fin 3 → ℕ → ℝ} (hs : ∀ i, Sorted N (m i) (s i) (e i))
    (havoid : (0 : AddCircle N) ∉ sounion N (m 0) (s 0) (e 0) + sounion N (m 1) (s 1) (e 1) +
        sounion N (m 2) (s 2) (e 2))
    (v : Fin 3 → ℕ → ℝ)
    (hv : ∀ k : (i : Fin 3) → Fin (m i), ((∑ i, e i (k i) : ℝ) : AddCircle N) = 0 →
      ∑ i, v i (k i) ≤ 0) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), (∀ i, Sorted N (m i) (s i) (fun k => e i k + τ * v i k)) ∧
      (0 : AddCircle N) ∉ sounion N (m 0) (s 0) (fun k => e 0 k + τ * v 0 k) +
        sounion N (m 1) (s 1) (fun k => e 1 k + τ * v 1 k) +
        sounion N (m 2) (s 2) (fun k => e 2 k + τ * v 2 k) := by
  have hN : 0 < N := (hs 0).hN
  have hav := (avoid_iff s e fun i k hk => (hs i).lt_se k hk).1 havoid
  have hsort : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ i, Sorted N (m i) (s i) (fun k => e i k + τ * v i k) :=
    eventually_all.2 fun i => ev_sorted (hs i) (v i)
  have htrip : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k : (i : Fin 3) → Fin (m i), ∀ n : ℤ,
      ¬ (∑ i, s i (k i) < n * N ∧ (n : ℝ) * N < ∑ i, e i (k i) + τ * ∑ i, v i (k i)) := by
    exact eventually_all.2 fun k => ev_triple hN (hav k) (hv k)
  filter_upwards [hsort, htrip] with τ h1 h2
  refine ⟨h1, ?_⟩
  rw [avoid_iff s _ fun i k hk => (h1 i).lt_se k hk]
  intro k n
  convert h2 k n using 3
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Volumes -/

/-- the volume of a closed arc is at most its length -/
lemma volume_arc_le [hN : Fact (0 < N)] (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    volume (arc N c ℓ) ≤ ENNReal.ofReal ℓ := by
  rcases lt_or_ge ℓ N with h | h
  · exact (CirclePlan.volume_arc c ℓ hℓ h).le
  · exact (measure_mono (subset_univ _)).trans (by
      rw [AddCircle.measure_univ]; exact ENNReal.ofReal_le_ofReal h)

lemma volume_eq_of_diff_finite [Fact (0 < N)] {U V : Set (AddCircle N)} (hUV : U ⊆ V)
    (hfin : (V \ U).Finite) : volume U = volume V := by
  apply le_antisymm (measure_mono hUV)
  calc volume V ≤ volume (U ∪ (V \ U)) := measure_mono (fun x hx => by
        by_cases h : x ∈ U <;> simp_all)
    _ ≤ volume U + volume (V \ U) := measure_union_le _ _
    _ = volume U := by rw [hfin.measure_zero, add_zero]

lemma sunion_diff_sounion_finite {m : ℕ} (s e : ℕ → ℝ) :
    (sunion N m s e \ sounion N m s e).Finite := by
  apply Set.Finite.subset (Set.finite_iUnion fun k : Fin m =>
    (Set.toFinite ({((s k : ℝ) : AddCircle N), ((s k + (e k - s k) : ℝ) : AddCircle N)})))
  rintro x ⟨hx, hxo⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨k, arc_diff_oarc _ _ ⟨hk, fun h => hxo (mem_iUnion.2 ⟨k, h⟩)⟩⟩

lemma Sorted.volume_sounion [Fact (0 < N)] {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    volume (sounion N m s e) = ENNReal.ofReal (∑ k : Fin m, (e k - s k)) := by
  rw [volume_eq_of_diff_finite sounion_subset (sunion_diff_sounion_finite s e), h.volume_sunion]

/-- the symmetric difference of the moved open runs and the closed runs -/
lemma symmDiff_subset {m : ℕ} (s e e' : ℕ → ℝ) :
    symmDiff (sounion N m s e') (sunion N m s e) ⊆
      (⋃ k : Fin m, arc N (min (e k) (e' k)) (max (e k) (e' k) - min (e k) (e' k))) ∪
        ⋃ k : Fin m, {((s k : ℝ) : AddCircle N)} := by
  rintro x (⟨hx, hxn⟩ | ⟨hx, hxn⟩)
  · simp only [sounion, mem_iUnion, oarc_sub] at hx
    obtain ⟨k, y, hy, rfl⟩ := hx
    left
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [arc_sub]
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · by_contra hlt
      apply hxn
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [arc_sub]
      exact ⟨y, ⟨hy.1.le, (not_le.mp hlt).le.trans (min_le_left _ _)⟩, rfl⟩
    · exact hy.2.le.trans (le_max_right _ _)
  · simp only [sunion, mem_iUnion, arc_sub] at hx
    obtain ⟨k, y, hy, rfl⟩ := hx
    by_cases hys : y = s k
    · right; exact mem_iUnion.2 ⟨k, by rw [hys]; rfl⟩
    left
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [arc_sub]
    refine ⟨y, ⟨?_, hy.2.trans (le_max_left _ _)⟩, rfl⟩
    by_contra hlt
    apply hxn
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [oarc_sub]
    exact ⟨y, ⟨lt_of_le_of_ne hy.1 (Ne.symm hys), lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)⟩,
      rfl⟩

lemma volume_symmDiff_le [Fact (0 < N)] {m : ℕ} (s e e' : ℕ → ℝ) :
    volume (symmDiff (sounion N m s e') (sunion N m s e)) ≤
      ENNReal.ofReal (∑ k : Fin m, |e' k - e k|) := by
  refine (measure_mono (symmDiff_subset s e e')).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [measure_iUnion_null (fun k => measure_singleton _), add_zero]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [arc_sub]
  calc volume (((↑) : ℝ → AddCircle N) '' Icc (min (e k) (e' k)) (max (e k) (e' k)))
      ≤ volume (Icc (min (e k) (e' k)) (max (e k) (e' k))) := by
        rw [← arc_sub, Real.volume_Icc]
        exact volume_arc_le _ _ (sub_nonneg.2 (min_le_max))
    _ = ENNReal.ofReal |e' k - e k| := by
        rw [Real.volume_Icc, max_sub_min_eq_abs', abs_sub_comm]

end BridgePlan.Contact
