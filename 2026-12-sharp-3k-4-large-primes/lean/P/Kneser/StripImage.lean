import P.Kneser.StripQuot
import P.Kneser.SheetSample
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Images under the quotient map of the strip theorem

`stripQuot χ N : ℝ × F →+ ℝ/Lℤ × F/N`, `(x, e) ↦ (x + χ e, e mod N)`.

* `volume_coe_image_le`: the covering map `ℝ → ℝ/Lℤ` does not increase the measure of
  measurable sets (cut `S` along the intervals `(nL, (n+1)L]`; Lusin–Souslin for measurability).
* `slice_image_stripQuot`: the sheets of an image.
* `mass_image_le`: `mass (Φ '' X) ≤ Σ_e μ(X_e)`.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

lemma coe_injOn_Ioc {L : ℝ} (hL : 0 < L) (t : ℝ) :
    InjOn ((↑) : ℝ → AddCircle L) (Ioc t (t + L)) := by
  intro a ha b hb hab
  have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples L)).1 hab
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
  rw [zsmul_eq_mul] at hk
  have h1 : (k : ℝ) * L < L := by linarith [ha.1, ha.2, hb.1, hb.2]
  have h2 : -L < (k : ℝ) * L := by linarith [ha.1, ha.2, hb.1, hb.2]
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  subst this
  simp at hk
  linarith

/-- For a measurable set inside one fundamental interval the covering map preserves measure. -/
lemma volume_coe_image_of_subset_Ioc {L : ℝ} [hL : Fact (0 < L)] {T : Set ℝ} (t : ℝ)
    (hT : MeasurableSet T) (hTI : T ⊆ Ioc t (t + L)) :
    volume ((↑) '' T : Set (AddCircle L)) = volume T := by
  have hinj := (coe_injOn_Ioc hL.out t).mono hTI
  have hm : MeasurableSet ((↑) '' T : Set (AddCircle L)) :=
    hT.image_of_continuousOn_injOn (AddCircle.continuous_mk' L).continuousOn hinj
  rw [AddCircle.add_projection_respects_measure L t hm]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hx⟩
    have : y = x := coe_injOn_Ioc hL.out t (hTI hy) hx hyx
    rwa [← this]
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, hTI hx⟩

/-- The covering map `ℝ → ℝ/Lℤ` does not increase measure. -/
lemma volume_coe_image_le {L : ℝ} [hL : Fact (0 < L)] {S : Set ℝ} (hS : MeasurableSet S) :
    volume ((↑) '' S : Set (AddCircle L)) ≤ volume S := by
  let I : ℤ → Set ℝ := fun n => Ioc (0 + n • L) (0 + (n + 1) • L)
  have hcov : S = ⋃ n, S ∩ I n := by
    rw [← inter_iUnion, iUnion_Ioc_add_zsmul hL.out, inter_univ]
  have hdisj : Pairwise (Function.onFun Disjoint fun n => S ∩ I n) := fun m n hmn =>
    (pairwise_disjoint_Ioc_add_zsmul 0 L hmn).mono inter_subset_right inter_subset_right
  have hpiece : ∀ n, volume ((↑) '' (S ∩ I n) : Set (AddCircle L)) ≤ volume (S ∩ I n) := by
    intro n
    set T := (fun x => x - n • L) '' (S ∩ I n)
    have himg : ((↑) '' (S ∩ I n) : Set (AddCircle L)) = (↑) '' T := by
      ext y
      simp only [mem_image, T]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x - n • L, ⟨x, hx, rfl⟩, ?_⟩
        rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    have hTm : MeasurableSet T := by
      have : T = (fun x => x + n • L) ⁻¹' (S ∩ I n) := by
        ext x
        simp only [T, mem_image, mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨x + n • L, hx, by ring⟩
      rw [this]
      exact (hS.inter measurableSet_Ioc).preimage (measurable_add_const _)
    have hTI : T ⊆ Ioc 0 (0 + L) := by
      rintro _ ⟨x, ⟨-, hx1, hx2⟩, rfl⟩
      simp only [zero_add, add_smul, one_smul] at hx1 hx2
      constructor <;> simp only [zero_add] <;> linarith
    rw [himg, volume_coe_image_of_subset_Ioc 0 hTm hTI]
    have : T = (-(n • L)) +ᵥ (S ∩ I n) := by
      ext x
      simp only [T, mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by ring⟩
    rw [this, measure_vadd]
  calc volume ((↑) '' S : Set (AddCircle L))
      = volume (⋃ n, ((↑) '' (S ∩ I n) : Set (AddCircle L))) := by
        conv_lhs => rw [hcov]
        rw [image_iUnion]
    _ ≤ ∑' n, volume ((↑) '' (S ∩ I n) : Set (AddCircle L)) := measure_iUnion_le _
    _ ≤ ∑' n, volume (S ∩ I n) := tsum_le_tsum hpiece
    _ = volume S := by
        rw [← measure_iUnion hdisj (fun n => hS.inter measurableSet_Ioc), ← hcov]

/-! ### The quotient map -/

section Quot

open scoped Classical

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- `(x, e) ↦ (x + χ e, e mod N)` -/
def stripQuot {L : ℝ} (χ : F →+ AddCircle L) (N : AddSubgroup F) :
    ℝ × F →+ AddCircle L × (F ⧸ N) :=
  ((QuotientAddGroup.mk' (AddSubgroup.zmultiples L)).comp (AddMonoidHom.fst ℝ F) +
    χ.comp (AddMonoidHom.snd ℝ F)).prod ((QuotientAddGroup.mk' N).comp (AddMonoidHom.snd ℝ F))

omit [Fintype F] [DecidableEq F] in
@[simp] lemma stripQuot_apply {L : ℝ} (χ : F →+ AddCircle L) (N : AddSubgroup F) (x : ℝ) (e : F) :
    stripQuot χ N (x, e) = ((x : AddCircle L) + χ e, (e : F ⧸ N)) := rfl

omit [DecidableEq F] in
lemma slice_image_stripQuot {L : ℝ} (χ : F →+ AddCircle L) (N : AddSubgroup F)
    (X : Set (ℝ × F)) (q : F ⧸ N) :
    slice (stripQuot χ N '' X) q =
      ⋃ e ∈ (Finset.univ.filter fun e : F => (e : F ⧸ N) = q), χ e +ᵥ ((↑) '' stripSlice X e) := by
  ext y
  simp only [slice, stripSlice, mem_ofPred_eq, mem_image, mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_vadd_set, exists_prop, Prod.exists, stripQuot_apply,
    Prod.mk.injEq, vadd_eq_add]
  constructor
  · rintro ⟨x, e, hx, h1, rfl⟩
    exact ⟨e, rfl, _, ⟨x, hx, rfl⟩, by rw [← h1, add_comm]⟩
  · rintro ⟨e, rfl, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, e, hx, add_comm _ _, rfl⟩

omit [DecidableEq F] in
/-- `mass (Φ '' X) ≤ Σ_e μ(X_e)` for measurable sheets of finite measure. -/
lemma mass_image_le {L : ℝ} [Fact (0 < L)] (χ : F →+ AddCircle L) (N : AddSubgroup F)
    (X : Set (ℝ × F)) (hXm : ∀ e, MeasurableSet (stripSlice X e))
    (hXf : ∀ e, volume (stripSlice X e) ≠ ⊤) :
    mass (stripQuot χ N '' X) ≤ ∑ e, (volume (stripSlice X e)).toReal := by
  unfold mass
  have hq : ∀ q : F ⧸ N, (volume (slice (stripQuot χ N '' X) q)).toReal ≤
      ∑ e ∈ (Finset.univ.filter fun e : F => (e : F ⧸ N) = q), (volume (stripSlice X e)).toReal := by
    intro q
    rw [← ENNReal.toReal_sum (fun e _ => hXf e)]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun e _ => hXf e) ?_
    rw [slice_image_stripQuot]
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [measure_vadd]
    exact volume_coe_image_le (hXm e)
  calc ∑ q, (volume (slice (stripQuot χ N '' X) q)).toReal
      ≤ ∑ q : F ⧸ N, ∑ e ∈ (Finset.univ.filter fun e : F => (e : F ⧸ N) = q),
          (volume (stripSlice X e)).toReal := Finset.sum_le_sum fun q _ => hq q
    _ = ∑ e, (volume (stripSlice X e)).toReal := Finset.sum_fiberwise _ _ _

/-- On a strip of width `M`, the quotient by `(M, f)` does not lose measure. -/
lemma mass_image_ge {M : ℝ} (hM : 0 < M) (f : F) [Fact (0 < (addOrderOf f : ℝ) * M)]
    (χ : F →+ AddCircle ((addOrderOf f : ℝ) * M)) (hχ : χ f = ((-M : ℝ) : AddCircle _))
    (X : Set (ℝ × F)) (hXm : ∀ e, MeasurableSet (stripSlice X e))
    (hXI : ∀ e, stripSlice X e ⊆ Icc 0 M) :
    ∑ e, (volume (stripSlice X e)).toReal ≤
      mass (stripQuot χ (AddSubgroup.zmultiples f) '' X) := by
  have hr : 0 < addOrderOf f := addOrderOf_pos f
  have hfin : ∀ e, volume (stripSlice X e) ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top (measure_Icc_lt_top (a := (0 : ℝ)) (b := M)).ne (measure_mono (hXI e))
  unfold mass
  rw [← Finset.sum_fiberwise Finset.univ (fun e : F => (e : F ⧸ AddSubgroup.zmultiples f))]
  refine Finset.sum_le_sum fun q _ => ?_
  obtain ⟨e0, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨c0, hc0⟩ := QuotientAddGroup.mk_surjective (χ e0)
  -- the class of `e0` is `e0 + j • f`, `j < r`
  have hclass : (Finset.univ.filter fun e : F =>
      (e : F ⧸ AddSubgroup.zmultiples f) = QuotientAddGroup.mk e0) =
      (Finset.range (addOrderOf f)).image (fun j => e0 + j • f) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro he
      have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples f)).1 he.symm
      rw [mem_zmultiples_iff_mem_range_addOrderOf] at this
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 this
      refine ⟨j, Finset.mem_range.1 hj, ?_⟩
      rw [hje]
      abel
    · rintro ⟨j, -, rfl⟩
      rw [QuotientAddGroup.eq]
      have : -(e0 + j • f) + e0 = -(j • f) := by abel
      rw [this]
      exact AddSubgroup.neg_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples f) j)
  have hinj : Set.InjOn (fun j => e0 + j • f) (Finset.range (addOrderOf f) : Set ℕ) := by
    intro i hi j hj hij
    simp only [add_right_inj] at hij
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hi) (by simpa using hj) hij
  rw [hclass, Finset.sum_image hinj]
  -- lifted pieces
  let T : ℕ → Set ℝ := fun j => (c0 - j * M) +ᵥ (stripSlice X (e0 + j • f) ∩ Ioc 0 M)
  have hTvol : ∀ j, volume (T j) = volume (stripSlice X (e0 + j • f)) := by
    intro j
    rw [measure_vadd]
    refine le_antisymm (measure_mono inter_subset_left) ?_
    refine (measure_le_inter_add_sdiff _ _ (Ioc 0 M)).trans ?_
    have : stripSlice X (e0 + j • f) \ Ioc 0 M ⊆ {0} := by
      intro x hx
      have h1 := hXI _ hx.1
      have h2 := hx.2
      simp only [mem_Ioc, not_and, not_le] at h2
      rw [mem_singleton_iff]
      by_contra h0
      exact absurd h1.2 (not_le.2 (h2 (lt_of_le_of_ne h1.1 (Ne.symm h0))))
    rw [measure_mono_null this (measure_singleton 0), add_zero]
  have hTI : ∀ j, T j ⊆ Ioc (c0 - j * M) (c0 - j * M + M) := by
    rintro j _ ⟨x, ⟨-, hx1, hx2⟩, rfl⟩
    simp only [vadd_eq_add]
    constructor <;> linarith
  have hTm : ∀ j, MeasurableSet (T j) := fun j =>
    ((hXm _).inter measurableSet_Ioc).const_vadd _
  have hTd : Set.PairwiseDisjoint (Finset.range (addOrderOf f) : Set ℕ) T := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine Disjoint.mono (hTI i) (hTI j) ?_
      apply Disjoint.symm
      apply Set.Ioc_disjoint_Ioc_of_le
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
    · refine Disjoint.mono (hTI i) (hTI j) ?_
      apply Set.Ioc_disjoint_Ioc_of_le
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith
  set U := ⋃ j ∈ Finset.range (addOrderOf f), T j
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ => hTm j
  have hUI : U ⊆ Ioc (c0 - ((addOrderOf f : ℝ) - 1) * M) (c0 - ((addOrderOf f : ℝ) - 1) * M + (addOrderOf f : ℝ) * M) := by
    refine iUnion₂_subset fun j hj => (hTI j).trans ?_
    have hj' : (j : ℝ) + 1 ≤ (addOrderOf f : ℝ) := by exact_mod_cast Finset.mem_range.1 hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    apply Set.Ioc_subset_Ioc <;> nlinarith
  have hUsub : ((↑) '' U : Set (AddCircle ((addOrderOf f : ℝ) * M))) ⊆
      slice (stripQuot χ (AddSubgroup.zmultiples f) '' X) (QuotientAddGroup.mk e0) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, -, x, ⟨hx, -⟩, rfl⟩ := mem_iUnion₂.1 hy
    refine ⟨(x, e0 + j • f), hx, ?_⟩
    rw [stripQuot_apply, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · show (x : AddCircle _) + χ (e0 + j • f) = (((c0 - j * M) + x : ℝ) : AddCircle _)
      rw [map_add, map_nsmul, hχ, ← hc0, AddCircle.coe_add, AddCircle.coe_sub,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_neg, AddCircle.coe_neg]
      abel
    · simp
  have hvol : volume U = ∑ j ∈ Finset.range (addOrderOf f), volume (stripSlice X (e0 + j • f)) := by
    rw [measure_biUnion_finset hTd (fun j _ => hTm j)]
    exact Finset.sum_congr rfl fun j _ => hTvol j
  have hcoe := volume_coe_image_of_subset_Ioc (L := (addOrderOf f : ℝ) * M) _ hUm hUI
  rw [← ENNReal.toReal_sum (fun j _ => hfin _), ← hvol, ← hcoe]
  exact ENNReal.toReal_mono (volume_ne_top' _) (measure_mono hUsub)

end Quot

end CirclePlan
