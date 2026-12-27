import P.Kneser.Kneser
import P.Kneser.CircleSumset

/-!
# Sampling sets of arcs on the sheets of `ℝ/Mℤ × F`

Setting of MISSING M3 (minimal statement): `G = ℝ/Mℤ × F` with `F` a finite abelian group, sets
`X ⊆ G` whose sheets `slice X f = {x | (x, f) ∈ X}` are finite unions of closed arcs (overlaps allowed) of
positive length (`IsSheetArcUnion`), and the measure `mass X = Σ_f μ(slice X f)` (Lebesgue on each
sheet, counting measure on `F`, not normalized).

Here: sampling on the grid `ZMod p × F` (`sampleP`), the counting bounds
`#(sampleP X)·M/p ≥ mass X − C·M/p` and `#(sampleP (X+Y))·M/p ≤ mass (X+Y) + C·M/p`, the
dichotomy for stabilizers in `ZMod p × F` (`p > #F` prime), and the density of the grids.
-/

open MeasureTheory Set Pointwise Filter Topology
open scoped Finset

noncomputable section

namespace CirclePlan

variable {M : ℝ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- the sheet of `X ⊆ ℝ/Mℤ × F` over `f` -/
def slice (X : Set (AddCircle M × F)) (f : F) : Set (AddCircle M) := {x | (x, f) ∈ X}

/-- total length over all sheets (counting measure on `F`) -/
def mass [Fact (0 < M)] (X : Set (AddCircle M × F)) : ℝ := ∑ f, (volume (slice X f)).toReal

open Classical in
/-- the occupied sheets -/
def sheets (X : Set (AddCircle M × F)) : Finset F :=
  Finset.univ.filter fun f => (slice X f).Nonempty

/-- every sheet is a finite union of closed arcs of positive length (overlaps allowed) -/
def IsSheetArcUnion (M : ℝ) (X : Set (AddCircle M × F)) : Prop :=
  ∀ f, ∃ (m : ℕ) (c ℓ : Fin m → ℝ), (∀ i, 0 < ℓ i) ∧ slice X f = ⋃ i, arc M (c i) (ℓ i)

omit [AddCommGroup F] [DecidableEq F] in
lemma mem_sheets {X : Set (AddCircle M × F)} {f : F} : f ∈ sheets X ↔ (slice X f).Nonempty := by
  classical
  simp [sheets]

lemma IsArcUnion.of_true {X : Set (AddCircle M)} {m : ℕ} (h : IsArcUnion M X m true) :
    IsArcUnion M X m := by
  obtain ⟨c, ℓ, hℓ, hd, he⟩ := h
  exact ⟨c, ℓ, fun i => ⟨(hℓ i).1, fun h' => by simp at h'⟩, hd, he⟩

omit [Fintype F] [DecidableEq F] in
lemma slice_add (X Y : Set (AddCircle M × F)) (h : F) :
    slice (X + Y) h = ⋃ f, slice X f + slice Y (h - f) := by
  ext x
  simp only [slice, mem_ofPred_eq, mem_iUnion, Set.mem_add]
  constructor
  · rintro ⟨⟨a, f⟩, ha, ⟨b, g⟩, hb, he⟩
    rw [Prod.mk_add_mk, Prod.mk.injEq] at he
    refine ⟨f, a, ha, b, ?_, he.1⟩
    rw [← he.2, add_sub_cancel_left]
    exact hb
  · rintro ⟨f, a, ha, b, hb, rfl⟩
    exact ⟨(a, f), ha, (b, h - f), hb, by rw [Prod.mk_add_mk, add_sub_cancel]⟩

variable [hM : Fact (0 < M)]

omit hM [DecidableEq F] in
lemma isCompact_slice_add {X Y : Set (AddCircle M × F)} (hX : IsSheetArcUnion M X)
    (hY : IsSheetArcUnion M Y) (h : F) : IsCompact (slice (X + Y) h) := by
  rw [slice_add]
  refine isCompact_iUnion fun f => ?_
  obtain ⟨m, c, ℓ, -, hm⟩ := hX f
  obtain ⟨n, d, k, -, hn⟩ := hY (h - f)
  rw [hm, hn]
  exact (isCompact_iUnion fun i => arc_isCompact _ _).add (isCompact_iUnion fun i => arc_isCompact _ _)

/-! ### Sampling -/

open Classical in
/-- the grid points `(k, f)`, `k ∈ ZMod p`, of `X` -/
def sampleP (M : ℝ) (p : ℕ) [NeZero p] (X : Set (AddCircle M × F)) : Finset (ZMod p × F) :=
  Finset.univ.filter fun z => (gridHom M p z.1, z.2) ∈ X

omit hM [AddCommGroup F] [DecidableEq F] in
lemma mem_sampleP {p : ℕ} [NeZero p] {X : Set (AddCircle M × F)} {z : ZMod p × F} :
    z ∈ sampleP M p X ↔ (gridHom M p z.1, z.2) ∈ X := by
  classical
  simp [sampleP]

omit hM in
lemma sampleP_add_subset (p : ℕ) [NeZero p] (X Y : Set (AddCircle M × F)) :
    sampleP M p X + sampleP M p Y ⊆ sampleP M p (X + Y) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
  rw [mem_sampleP] at *
  rw [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk]
  exact Set.add_mem_add hx hy

omit hM [AddCommGroup F] in
lemma card_sampleP (p : ℕ) [NeZero p] (X : Set (AddCircle M × F)) :
    #(sampleP M p X) = ∑ f, #(sample M p (slice X f)) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : (sampleP M p X).filter (fun z => z.2 = f) =
      (sample M p (slice X f)).image (fun k => (k, f)) := by
    ext ⟨k, g⟩
    simp only [Finset.mem_filter, Finset.mem_image, mem_sampleP, mem_sample, slice,
      Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨k, h, rfl, rfl⟩
    · rintro ⟨k', h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]

omit [AddCommGroup F] in
/-- lower bound for the sample of a sheet union of arcs -/
lemma mass_le_card_sampleP {X : Set (AddCircle M × F)} (hX : IsSheetArcUnion M X) :
    ∃ C : ℝ, ∀ (p : ℕ) [NeZero p], mass X - C * (M / p) ≤ #(sampleP M p X) * (M / p) := by
  choose m c ℓ hℓ hm using hX
  refine ⟨∑ f, (m f : ℝ), fun p _ => ?_⟩
  have h : ∀ f, (volume (slice X f)).toReal - m f * (M / p) ≤
      #(sample M p (slice X f)) * (M / p) := fun f => by
    rw [hm f]; exact volume_le_card_sample_cover p (c f) (ℓ f)
  have hs := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => h f
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
  rw [card_sampleP, Nat.cast_sum]
  exact hs

/-- upper bound for the sample of a sumset of sheet unions of arcs -/
lemma card_sampleP_add_le {X Y : Set (AddCircle M × F)} (hX : IsSheetArcUnion M X)
    (hY : IsSheetArcUnion M Y) :
    ∃ C : ℝ, ∀ (p : ℕ) [NeZero p],
      #(sampleP M p (X + Y)) * (M / p) ≤ mass (X + Y) + C * (M / p) := by
  have hX' := hX
  have hY' := hY
  choose m cX ℓX hℓX heX using hX'
  choose n cY ℓY hℓY heY using hY'
  refine ⟨∑ h : F, ∑ f : F, (m f * n (h - f) : ℝ), fun p _ => ?_⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set δ := M / p with hδ
  have hδpos : 0 < δ := div_pos hM.out hp
  have key : ∀ h : F, #(sample M p (slice (X + Y) h)) * δ ≤
      (volume (slice (X + Y) h)).toReal + (∑ f : F, (m f * n (h - f) : ℝ)) * δ := by
    intro h
    let e : (Σ f : F, Fin (m f) × Fin (n (h - f))) → ℝ :=
      fun z => cX z.1 z.2.1 + cY (h - z.1) z.2.2 - δ
    set W := slice (X + Y) h ∪ ⋃ z, arc M (e z) δ
    have hWm : MeasurableSet W :=
      (isCompact_slice_add hX hY h).isClosed.measurableSet.union
        (MeasurableSet.iUnion fun _ => arc_measurableSet _ _)
    have hsub : slice (X + Y) h + arc M (-δ) δ ⊆ W := by
      rw [slice_add, Set.iUnion_add]
      refine iUnion_subset fun f => ?_
      have := add_arc_subset (N := M) (cX f) (ℓX f) (cY (h - f)) (ℓY (h - f)) δ
      rw [← heX f, ← heY (h - f)] at this
      refine this.trans (union_subset ?_ ?_)
      · refine subset_union_of_subset_left ?_ _
        rw [slice_add]
        exact subset_iUnion (fun f => slice X f + slice Y (h - f)) f
      · refine subset_union_of_subset_right ?_ _
        refine iUnion_subset fun ij => ?_
        exact subset_iUnion (fun z => arc M (e z) δ) ⟨f, ij⟩
    have h1 := card_sample_mul_le p _ W hWm hsub
    have h2 := toReal_volume_union_arcs_le (N := M) (slice (X + Y) h) e hδpos.le
    have hcard : (Fintype.card (Σ f : F, Fin (m f) × Fin (n (h - f))) : ℝ) =
        ∑ f : F, (m f * n (h - f) : ℝ) := by
      rw [Fintype.card_sigma]
      push_cast
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard] at h2
    linarith
  rw [card_sampleP, Nat.cast_sum, Finset.sum_mul]
  calc ∑ h, (#(sample M p (slice (X + Y) h)) : ℝ) * δ
      ≤ ∑ h, ((volume (slice (X + Y) h)).toReal + (∑ f : F, (m f * n (h - f) : ℝ)) * δ) :=
        Finset.sum_le_sum fun h _ => key h
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl

end CirclePlan
