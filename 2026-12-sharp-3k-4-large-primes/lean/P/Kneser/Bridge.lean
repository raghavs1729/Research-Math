import P.Kneser.Strip
import P.Kneser.CircleSumset
import P.Circle.B1Statements

/-!
# library hypotheses, proved

`P/Circle/B1Statements.lean` takes the circle sumset inequality (MISSING M1) and the strip theorem
(B1.5) as named hypotheses `Circle.CircleSumsetIneq`, `Circle.StripTheorem`. Both are proved here
from `CirclePlan.volume_add_ge` and `CirclePlan.strip_theorem`:
`Circle.circleSumsetIneq_holds`, `Circle.stripTheorem_holds`.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

open CirclePlan

/-! ### Arc lists as unions of disjoint arcs -/

lemma ArcList.disjoint_arcs {m : ℕ} (X : ArcList m) {i j : Fin m} (hij : i < j) :
    Disjoint (((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) (((↑) : ℝ → 𝕋) '' Icc (X.b j) (X.e j)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 hxy
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 := X.ordered i j hij
  have h2 := X.wrap i j
  have hk1 : (k : ℝ) < 0 := by rw [hk]; linarith [hx.2, hy.1]
  have hk2 : (-1 : ℝ) < k := by rw [hk]; linarith [hx.1, hy.2]
  have : k < (0 : ℤ) := by exact_mod_cast hk1
  have : (-1 : ℤ) < k := by exact_mod_cast hk2
  omega

lemma ArcList.isArcUnion {m : ℕ} (X : ArcList m) : IsArcUnion 1 X.toSet m := by
  refine ⟨X.b, fun i => X.e i - X.b i, fun i => ⟨(X.width_pos i).le, fun h => by simp at h⟩,
    fun i j hij => ?_, ?_⟩
  · simp only [arc, add_sub_cancel]
    rcases lt_or_gt_of_ne hij with h | h
    · exact X.disjoint_arcs h
    · exact (X.disjoint_arcs h).symm
  · simp only [ArcList.toSet, arc, add_sub_cancel]

lemma ArcList.volume_toSet {m : ℕ} (X : ArcList m) : volume X.toSet = ENNReal.ofReal X.mass := by
  have hd : Pairwise (Function.onFun Disjoint fun i => ((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) :=
    fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact X.disjoint_arcs h
      · exact (X.disjoint_arcs h).symm
  have hm : ∀ i, MeasurableSet (((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) := fun i => by
    have := arc_measurableSet (N := 1) (X.b i) (X.e i - X.b i)
    simpa [arc] using this
  rw [ArcList.toSet, measure_iUnion hd hm, tsum_fintype, ArcList.mass,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 (X.pos i).le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := volume_arc (N := 1) (X.b i) (X.e i - X.b i) (X.width_pos i).le
    (by linarith [X.wrap i i])
  simpa [arc] using this

/-- **M1 holds.** -/
theorem circleSumsetIneq_holds : CircleSumsetIneq := by
  intro m n X Y hm hn
  have hX : X.toSet.Nonempty :=
    ⟨_, mem_iUnion.2 ⟨⟨0, hm⟩, X.b _, ⟨le_rfl, (X.pos _).le⟩, rfl⟩⟩
  have hY : Y.toSet.Nonempty :=
    ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, Y.b _, ⟨le_rfl, (Y.pos _).le⟩, rfl⟩⟩
  have := volume_add_ge (N := 1) X.isArcUnion Y.isArcUnion hX hY
  rwa [ENNReal.ofReal_one, X.volume_toSet, Y.volume_toSet] at this

/-! ### Sheet intervals -/

namespace SheetIntervals

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [AddCommGroup F] [Fintype F] in
lemma stripSlice_toSet (A : SheetIntervals F) (e : F) :
    stripSlice A.toSet e = ⋃ p ∈ A.pieces.filter (fun p => p.1 = e), Icc p.2.1 p.2.2 := by
  ext x
  simp only [stripSlice, toSet, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff,
    Finset.mem_filter, exists_prop]
  constructor
  · rintro ⟨p, hp, hx, rfl⟩; exact ⟨p, ⟨hp, rfl⟩, hx⟩
  · rintro ⟨p, ⟨hp, rfl⟩, hx⟩; exact ⟨p, hp, hx, rfl⟩

omit [AddCommGroup F] [Fintype F] in
lemma isStripArcUnion (A : SheetIntervals F) : IsStripArcUnion A.toSet := by
  intro e
  set s := A.pieces.filter (fun p => p.1 = e)
  let eqv := s.equivFin
  refine ⟨s.card, fun k => (eqv.symm k).1.2.1, fun k => (eqv.symm k).1.2.2 - (eqv.symm k).1.2.1,
    fun k => sub_pos.2 (A.pos _ (Finset.mem_filter.1 (eqv.symm k).2).1), ?_⟩
  rw [stripSlice_toSet]
  ext x
  simp only [mem_iUnion, exists_prop, add_sub_cancel]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨eqv ⟨p, hp⟩, by simpa using hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨_, (eqv.symm k).2, hx⟩

omit [AddCommGroup F] [Fintype F] in
lemma sheets_eq (A : SheetIntervals F) : A.sheets = stripSheets A.toSet := by
  ext f
  simp only [sheets, mem_image, Finset.mem_coe, stripSheets, mem_ofPred_eq, stripSlice_toSet]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2.1, mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩, le_rfl, (A.pos p hp).le⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 hx
    exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩

omit [AddCommGroup F] [DecidableEq F] in
lemma massOf_toReal {S : Set (ℝ × F)} (hS : ∀ e, volume (stripSlice S e) ≠ ⊤) :
    (massOf S).toReal = stripMass S := by
  unfold massOf stripMass rawMass
  change ((∑ f, volume (stripSlice S f)) / (Fintype.card F : ENNReal)).toReal = _
  rw [ENNReal.toReal_div, ENNReal.toReal_sum fun e _ => hS e, ENNReal.toReal_natCast]

omit [AddCommGroup F] [Fintype F] [DecidableEq F] in
lemma toSet_nonempty (A : SheetIntervals F) (h : A.pieces.Nonempty) : A.toSet.Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨(p.2.1, p.1), mem_iUnion₂.2 ⟨p, hp, ⟨le_rfl, (A.pos p hp).le⟩, rfl⟩⟩

end SheetIntervals

/-- **The strip theorem holds** (in form). -/
theorem stripTheorem_holds : StripTheorem := by
  intro F _ _ _ A B hA hB hgen
  simp only
  intro hd
  have hAu := A.isStripArcUnion
  have hBu := B.isStripArcUnion
  have hfA : ∀ e, volume (stripSlice A.toSet e) ≠ ⊤ :=
    fun e => (isCompact_stripSlice_of hAu e).measure_lt_top.ne
  have hfB : ∀ e, volume (stripSlice B.toSet e) ≠ ⊤ :=
    fun e => (isCompact_stripSlice_of hBu e).measure_lt_top.ne
  have hfAB : ∀ e, volume (stripSlice (A.toSet + B.toSet) e) ≠ ⊤ :=
    fun e => (isCompact_stripSlice_add hAu hBu e).measure_lt_top.ne
  rw [SheetIntervals.massOf_toReal hfA, SheetIntervals.massOf_toReal hfB,
    SheetIntervals.massOf_toReal hfAB] at hd ⊢
  have hgen' : AddSubgroup.closure ((stripSheets A.toSet - stripSheets A.toSet) ∪
      (stripSheets B.toSet - stripSheets B.toSet)) = ⊤ := by
    rw [← A.sheets_eq, ← B.sheets_eq, ← hgen]
    congr 1
    ext x
    simp only [mem_union, Set.mem_sub, mem_ofPred_eq]
    constructor <;> rintro (⟨f, hf, f', hf', h⟩ | ⟨f, hf, f', hf', h⟩)
    · exact Or.inl ⟨f, hf, f', hf', h.symm⟩
    · exact Or.inr ⟨f, hf, f', hf', h.symm⟩
    · exact Or.inl ⟨f, hf, f', hf', h.symm⟩
    · exact Or.inr ⟨f, hf, f', hf', h.symm⟩
  obtain ⟨h1, h2, c, hc⟩ := strip_theorem hAu hBu (A.toSet_nonempty hA) (B.toSet_nonempty hB)
    hgen' hd
  refine ⟨?_, ?_, c, hc⟩
  · have : A.span = hspan A.toSet := rfl
    linarith
  · have : B.span = hspan B.toSet := rfl
    linarith

end Circle
