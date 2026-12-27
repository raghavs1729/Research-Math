import P.Circle.B1Statements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Linalg/Deficit — B1.1: a strict trio has nonnegative deficit (trios.md l.9)

From the circle sumset inequality (M1, hypothesis `CircleSumsetIneq`): `A + B` and `−C°` are
disjoint, `μ(A+B) ≥ min(1, a+b)` and `μ(C°) ≥ c > 0`.
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle

theorem ArcList.mass_pos {m : ℕ} (X : ArcList m) (hm : 0 < m) : 0 < X.mass :=
  Finset.sum_pos (fun i _ => X.width_pos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

theorem ArcList.isOpen_interiorSet {m : ℕ} (X : ArcList m) : IsOpen X.interiorSet :=
  isOpen_iUnion fun _ => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem ArcList.le_volume_interiorSet {m : ℕ} (X : ArcList m) (hm : 0 < m) :
    ENNReal.ofReal X.mass ≤ volume X.interiorSet := by
  set t := X.b ⟨0, hm⟩
  have hsub : (⋃ i, Ioo (X.b i) (X.e i)) ⊆
      ((↑) : ℝ → 𝕋) ⁻¹' X.interiorSet ∩ Ioc t (t + 1) := by
    refine iUnion_subset fun i x hx => ⟨mem_iUnion.2 ⟨i, x, hx, rfl⟩, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i.1 with h | h
      · have : i = ⟨0, hm⟩ := Fin.ext h
        rw [this] at hx; exact hx.1
      · have h1 := X.ordered ⟨0, hm⟩ i h
        have h2 := X.pos ⟨0, hm⟩
        exact (h2.trans h1).trans hx.1
    · exact (hx.2.trans (X.wrap ⟨0, hm⟩ i)).le
  have hd : Pairwise (Function.onFun Disjoint fun i => Ioo (X.b i) (X.e i)) := by
    have key : ∀ i j, i < j → Disjoint (Ioo (X.b i) (X.e i)) (Ioo (X.b j) (X.e j)) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hx hy => ?_
      have := X.ordered i j hij
      linarith [hx.2, hy.1]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have h1 : volume (⋃ i, Ioo (X.b i) (X.e i)) = ENNReal.ofReal X.mass := by
    rw [measure_iUnion hd fun _ => measurableSet_Ioo, tsum_fintype, ArcList.mass,
      ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (X.pos i).le]
    exact Finset.sum_congr rfl fun i _ => Real.volume_Ioo
  rw [← h1, AddCircle.add_projection_respects_measure 1 t X.isOpen_interiorSet.measurableSet]
  exact measure_mono hsub

/-- **B1.1** -/
theorem deficit_nonneg_proof (hM1 : CircleSumsetIneq) {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)
    (h1 : 0 < m₁) (h2 : 0 < m₂) (h3 : 0 < m₃) (hT : T.Strict) : 0 ≤ T.deficit := by
  have ha := T.A.mass_pos h1
  have hb := T.B.mass_pos h2
  have hc := T.C.mass_pos h3
  have hdisj : Disjoint (T.A.toSet + T.B.toSet) (-T.C.interiorSet) := by
    refine Set.disjoint_left.2 fun x hx hy => hT.1.1 ?_
    exact ⟨x, hx, -x, hy, add_neg_cancel x⟩
  have hmeas : MeasurableSet (-T.C.interiorSet) := T.C.isOpen_interiorSet.neg.measurableSet
  have hsum : volume (T.A.toSet + T.B.toSet) + volume T.C.interiorSet ≤ 1 := by
    rw [← Measure.measure_neg (volume : Measure 𝕋) T.C.interiorSet, ← measure_union hdisj hmeas]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [AddCircle.measure_univ]; simp
  have hkey : min 1 (ENNReal.ofReal T.A.mass + ENNReal.ofReal T.B.mass) +
      ENNReal.ofReal T.C.mass ≤ 1 :=
    (add_le_add (hM1 T.A T.B h1 h2) (T.C.le_volume_interiorSet h3)).trans hsum
  rw [← ENNReal.ofReal_add ha.le hb.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ← ENNReal.ofReal_add (le_min zero_le_one (by linarith)) hc.le,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hkey
  rcases min_choice (1 : ℝ) (T.A.mass + T.B.mass) with h | h <;> rw [h] at hkey <;>
    unfold Trio.deficit <;> linarith

end Circle
