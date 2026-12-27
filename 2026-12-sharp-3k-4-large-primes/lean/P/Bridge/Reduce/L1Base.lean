import P.Bridge.Interfaces
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.MinMax
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import P.Bridge.ReduceStatements

/-!
# Block `Reduce`, layer `L1Base`

The parts `GridRadius`, `WindingReal`, `WindingSteinhaus`, `Winding`, `LineBM`, `Portmanteau`, `LocalOptAux`, `LocalOpt`, `ClosedSums`, `Transport`, `Scale`, `Assemble`, `Realize`, `CircleTrio`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `GridRadius` -/

section

/-!
# Block `Reduce`, item 5.2: the grid radius from the absence of grid windows

LARGEPRIMES l.815–822; paper part w5-circle.tex, Lemma `lem:gridradius`.

`NoGridWindows hG` is the conclusion of item 5.1 (`no_grid_windows`) as a `Prop`. We prove
`grid_radius_of_noGridWindows : NoGridWindows hG → (conclusion of grid_radius)`:
an admissible trio with smaller excess is solved by minimality (`Extremal.least`), its covers are
covers of the old sides after omitting the symmetric difference, and the cover lengths are
`|X_i| + r + o(p) = (2α + o(1)) p` on constrained sides. The radius is found by contradiction along
the ultrafilter (one minimizing trio per index, no subsequence).
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan

open LowDensity

/-! ### Finite lemmas at a fixed prime -/

section Finite

variable {p : ℕ}

lemma coveredBy_mono {d : ZMod p} {L L' : ℤ} {X Y : Finset (ZMod p)}
    (h : CoveredBy d L X) (hY : Y ⊆ X) (hL : L ≤ L') : CoveredBy d L' Y := by
  obtain ⟨a, n, hn, hX⟩ := h
  exact ⟨a, n, hn.trans hL, hY.trans hX⟩

/-- An admissible trio with smaller excess than an extremal failure is solved. -/
lemma solved_of_lt [Fact p.Prime] {A B C A' B' C' : Finset (ZMod p)} (hE : Extremal A B C)
    (hadm : Admissible A' B' C') (hlt : trioR A' B' C' < trioR A B C) :
    Solved (trioR A' B' C') A' B' C' := by
  by_contra hns
  have := hE.least A' B' C' ⟨hadm, hns⟩
  omega

lemma card_le_card_add_symmDiff (X X' : Finset (ZMod p)) :
    (X.card : ℤ) ≤ X'.card + (symmDiff X' X).card := by
  have h1 : X ⊆ X' ∪ symmDiff X' X := by
    intro x hx
    by_cases h : x ∈ X'
    · exact mem_union_left _ h
    · exact mem_union_right _ (by simp [mem_symmDiff, hx, h])
  have := (card_le_card h1).trans (card_union_le _ _)
  exact_mod_cast this

lemma card_sdiff_inter_le (X X' : Finset (ZMod p)) :
    (X \ (X ∩ X')).card ≤ (symmDiff X' X).card := by
  apply card_le_card
  rw [Finset.sdiff_inter_self_left]
  intro x hx
  rw [mem_symmDiff]
  exact Or.inr (mem_sdiff.1 hx)

end Finite

/-! ### The sequence argument -/

variable {F : FailSeq}

/-- The primality instances of a failure sequence, as local instances. -/
local instance FailSeq.instFactReduce (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

/-- The conclusion of item 5.1 (`no_grid_windows`) as a hypothesis. -/
def NoGridWindows (hG : GoodLimit F) : Prop :=
  ∀ (k : (n : ℕ) → ZMod (F.p n)), (∀ᶠ n in Uf, k n ≠ 0) →
    ¬ ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3, Constrained hG.α i →
      ∃ Y ⊆ F.X i n, ((F.X i n \ Y).card : ℝ) ≤ ε * F.p n ∧
        CoveredBy (k n) ⌊(2 * hG.α + ε) * F.p n⌋ Y

/-- The trios at index `n` that are admissible, have smaller excess, as a finset. -/
noncomputable def badTrios (F : FailSeq) (n : ℕ) :
    Finset (Finset (ZMod (F.p n)) × Finset (ZMod (F.p n)) × Finset (ZMod (F.p n))) :=
  letI := F.fact n
  open Classical in
  (Finset.univ).filter (fun T => Admissible T.1 T.2.1 T.2.2 ∧ trioR T.1 T.2.1 T.2.2 < F.r n)

/-- Distance of a trio to the `n`-th failure: the largest of the three symmetric differences. -/
def trioDist (F : FailSeq) (n : ℕ)
    (T : Finset (ZMod (F.p n)) × Finset (ZMod (F.p n)) × Finset (ZMod (F.p n))) : ℕ :=
  max (symmDiff T.1 (F.A n)).card (max (symmDiff T.2.1 (F.B n)).card (symmDiff T.2.2 (F.C n)).card)

/-- The side `i` of a trio given as a triple. -/
def tside {p : ℕ} (T : Finset (ZMod p) × Finset (ZMod p) × Finset (ZMod p)) : Fin 3 → Finset (ZMod p)
  | 0 => T.1
  | 1 => T.2.1
  | 2 => T.2.2

lemma symmDiff_le_trioDist (n : ℕ) (T) (i : Fin 3) :
    (symmDiff (tside T i) (F.X i n)).card ≤ trioDist F n T := by
  fin_cases i <;> simp [tside, trioDist, FailSeq.X, side]

/-- **5.2 from 5.1.** -/
theorem grid_radius_of_noGridWindows (hG : GoodLimit F) (hW : NoGridWindows hG) :
    ∃ ρ > (0 : ℝ), ∀ᶠ n in Uf, ∀ A' B' C' : Finset (ZMod (F.p n)),
      Admissible A' B' C' →
      ((symmDiff A' (F.A n)).card : ℝ) ≤ ρ * F.p n →
      ((symmDiff B' (F.B n)).card : ℝ) ≤ ρ * F.p n →
      ((symmDiff C' (F.C n)).card : ℝ) ≤ ρ * F.p n →
      F.r n ≤ trioR A' B' C' := by
  by_contra hcon
  push Not at hcon
  -- for every `ρ > 0`, along `Uf` there is a bad trio within `ρ`
  have hbad : ∀ ρ > (0 : ℝ), ∀ᶠ n in Uf, ∃ T ∈ badTrios F n, (trioDist F n T : ℝ) ≤ ρ * F.p n := by
    intro ρ hρ
    filter_upwards [hcon ρ hρ] with n hn
    obtain ⟨A', B', C', hadm, hA, hB, hC, hlt⟩ := hn
    refine ⟨(A', B', C'), ?_, ?_⟩
    · classical
      simp only [badTrios, mem_filter, mem_univ, true_and]
      convert And.intro hadm hlt
    · simp only [trioDist, Nat.cast_max]
      exact max_le hA (max_le hB hC)
  -- choose a nearest bad trio at each index
  have hex : ∀ n, (badTrios F n).Nonempty →
      ∃ T ∈ badTrios F n, ∀ T' ∈ badTrios F n, trioDist F n T ≤ trioDist F n T' :=
    fun n hn => exists_min_image _ _ hn
  classical
  let T : (n : ℕ) → Finset (ZMod (F.p n)) × Finset (ZMod (F.p n)) × Finset (ZMod (F.p n)) :=
    fun n => if h : (badTrios F n).Nonempty then (hex n h).choose else (∅, ∅, ∅)
  have hTmem : ∀ n, (badTrios F n).Nonempty → T n ∈ badTrios F n := by
    intro n h; simp only [T, dite_eq_left_of_eq_true (eq_true h)]; exact (hex n h).choose_spec.1
  have hTmin : ∀ n, (badTrios F n).Nonempty → ∀ T' ∈ badTrios F n, trioDist F n (T n) ≤ trioDist F n T' := by
    intro n h; simp only [T, dite_eq_left_of_eq_true (eq_true h)]; exact (hex n h).choose_spec.2
  -- each chosen trio is solved
  have hsolv : ∀ n, (badTrios F n).Nonempty →
      Solved (trioR (T n).1 (T n).2.1 (T n).2.2)
        (T n).1 (T n).2.1 (T n).2.2 := by
    intro n h
    have hm := hTmem n h
    simp only [badTrios, mem_filter, mem_univ, true_and] at hm
    exact solved_of_lt (F.extremal n) hm.1 hm.2
  let k : (n : ℕ) → ZMod (F.p n) := fun n =>
    if h : (badTrios F n).Nonempty then (hsolv n h).choose else 1
  have hk : ∀ n (h : (badTrios F n).Nonempty), k n ≠ 0 ∧
      ∀ i : Fin 3, CoveredBy (k n)
        ((tside (T n) i).card + trioR (T n).1 (T n).2.1 (T n).2.2 + 1)
        (tside (T n) i) := by
    intro n h
    simp only [k, dite_eq_left_of_eq_true (eq_true h)]
    obtain ⟨h0, hA, hB, hC⟩ := (hsolv n h).choose_spec
    refine ⟨h0, fun i => ?_⟩
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  apply hW k
  · filter_upwards [hbad 1 one_pos] with n ⟨T', hT', _⟩
    exact (hk n ⟨T', hT'⟩).1
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  have hr : ∀ᶠ n in Uf, ((F.r n : ℝ) + 3) / F.p n ≤ hG.α + ε / 8 :=
    hG.ratio.eventually (ge_mem_nhds (by linarith))
  have hA : ∀ᶠ n in Uf, ((F.A n).card : ℝ) / F.p n ≤ hG.α + ε / 8 :=
    hG.sizeA.eventually (ge_mem_nhds (by linarith))
  have hB : ∀ᶠ n in Uf, ((F.B n).card : ℝ) / F.p n ≤ hG.α + ε / 8 :=
    hG.sizeB.eventually (ge_mem_nhds (by linarith))
  have hC : ∀ᶠ n in Uf, ((F.C n).card : ℝ) / F.p n ≤ 1 - 3 * hG.α + ε / 8 :=
    hG.sizeC.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hbad (ε / 8) hε8, hr, hA, hB, hC] with n ⟨T', hT', hT'd⟩ hrn hAn hBn hCn i hi
  have hne : (badTrios F n).Nonempty := ⟨T', hT'⟩
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  have hd : (trioDist F n (T n) : ℝ) ≤ ε / 8 * F.p n :=
    le_trans (by exact_mod_cast hTmin n hne T' hT') hT'd
  have hd' : ∀ j : Fin 3, ((symmDiff (tside (T n) j) (F.X j n)).card : ℝ) ≤ ε / 8 * F.p n :=
    fun j => le_trans (by exact_mod_cast symmDiff_le_trioDist n (T n) j) hd
  refine ⟨F.X i n ∩ tside (T n) i, inter_subset_left, ?_, ?_⟩
  · calc ((F.X i n \ (F.X i n ∩ tside (T n) i)).card : ℝ)
        ≤ (symmDiff (tside (T n) i) (F.X i n)).card := by exact_mod_cast card_sdiff_inter_le _ _
      _ ≤ ε / 8 * F.p n := hd' i
      _ ≤ ε * F.p n := by nlinarith
  · apply coveredBy_mono ((hk n hne).2 i) inter_subset_right
    rw [Int.le_floor]
    -- the length bound: `|X'_i| + r' + 1 ≤ |X_i| + r + 1 + 2 (ε/8) p ≤ (2α + ε) p`
    have hcard : ∀ j : Fin 3, ((F.X j n).card : ℝ) ≤ (tside (T n) j).card + ε / 8 * F.p n := by
      intro j
      have := card_le_card_add_symmDiff (F.X j n) (tside (T n) j)
      have h2 : ((F.X j n).card : ℝ) ≤ (tside (T n) j).card + (symmDiff (tside (T n) j) (F.X j n)).card := by
        exact_mod_cast this
      linarith [hd' j]
    have h0 := hcard 0
    have h1 := hcard 1
    have h2 := hcard 2
    simp only [FailSeq.X, side, tside] at h0 h1 h2
    have hrr : (F.r n : ℝ) = F.p n - (F.A n).card - (F.B n).card - (F.C n).card := by
      simp [FailSeq.r, trioR]
    have hr' : ((trioR (T n).1 (T n).2.1 (T n).2.2 : ℤ) : ℝ) =
        F.p n - (T n).1.card - (T n).2.1.card - (T n).2.2.card := by
      simp [trioR]
    have hrn' : (F.r n : ℝ) + 3 ≤ (hG.α + ε / 8) * F.p n := by
      rwa [div_le_iff₀ hp] at hrn
    have hAn' : ((F.A n).card : ℝ) ≤ (hG.α + ε / 8) * F.p n := by rwa [div_le_iff₀ hp] at hAn
    have hBn' : ((F.B n).card : ℝ) ≤ (hG.α + ε / 8) * F.p n := by rwa [div_le_iff₀ hp] at hBn
    have hCn' : ((F.C n).card : ℝ) ≤ (1 - 3 * hG.α + ε / 8) * F.p n := by rwa [div_le_iff₀ hp] at hCn
    push_cast
    rw [hr']
    fin_cases i
    · simp only [tside]; nlinarith
    · simp only [tside]; nlinarith
    · simp only [tside]
      rcases hi with hi | hi
      · exact absurd rfl hi
      · rw [hi] at hCn' hrn' ⊢; nlinarith

/-- The same grid radius bound with explicit primality instances. -/
theorem grid_radius_of_noGridWindows' (hG : GoodLimit F) (hW : NoGridWindows hG) :
    ∃ ρ > (0 : ℝ), ∀ᶠ n in Uf, ∀ A' B' C' : Finset (ZMod (F.p n)),
      @Admissible (F.p n) (F.fact n) A' B' C' →
      ((symmDiff A' (F.A n)).card : ℝ) ≤ ρ * F.p n →
      ((symmDiff B' (F.B n)).card : ℝ) ≤ ρ * F.p n →
      ((symmDiff C' (F.C n)).card : ℝ) ≤ ρ * F.p n →
      F.r n ≤ trioR A' B' C' :=
  grid_radius_of_noGridWindows hG hW

end BridgePlan

end

/-! ## Part `WindingReal` -/

section

/-!
# Block `Reduce`, item 5.6: the pointwise inequalities

The strict inequalities of local optimality for three gains `a, u, w`
(`S = a + u + w > 0` and `S + y > 0` for each of the three) are called `Good3 a u w`.
If one gain is near the largest value `A` and the triple is not good, then `u` is within
`3η − 3(u + w)` of `{A, −A}`; integrating this in `t` (where `u, w` have mean zero) is the heart of the
three-function lemma (LARGEPRIMES l.930–947; paper w5-circle.tex, Lemma `lem:threefunctions`).
-/

namespace BridgePlan

/-- The strict inequalities `S > 0`, `S + y > 0` (all three) for gains `a, u, w`. -/
def Good3 (a u w : ℝ) : Prop :=
  0 < a + u + w ∧ 0 < a + u + w + a ∧ 0 < a + u + w + u ∧ 0 < a + u + w + w

lemma good3_iff_vec (a u w : ℝ) :
    (let g : Fin 3 → ℝ := ![a, u, w]; 0 < g 0 + g 1 + g 2 ∧ ∀ i, 0 < g 0 + g 1 + g 2 + g i) ↔
      Good3 a u w := by
  simp only [Good3, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma good3_comm12 {a u w : ℝ} : Good3 a u w ↔ Good3 u a w := by
  unfold Good3; constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma good3_comm23 {a u w : ℝ} : Good3 a u w ↔ Good3 a w u := by
  unfold Good3; constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma good3_self {A : ℝ} (hA : 0 < A) : Good3 A A A := by
  unfold Good3; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Distance to the pair `{A, −A}`. -/
noncomputable def dpm (A x : ℝ) : ℝ := min |x - A| |x + A|

lemma dpm_nonneg (A x : ℝ) : 0 ≤ dpm A x := le_min (abs_nonneg _) (abs_nonneg _)

lemma dpm_eq_zero {A x : ℝ} (h : dpm A x = 0) : x = A ∨ x = -A := by
  unfold dpm at h
  rcases min_choice |x - A| |x + A| with h' | h' <;> rw [h'] at h
  · left; linarith [abs_eq_zero.1 h]
  · right; linarith [abs_eq_zero.1 h]

/-- A triple that is not good, with first gain positive, has `a + u + w + min u w ≤ 0`. -/
lemma not_good3_aux {a u w : ℝ} (ha : 0 < a) (h : ¬ Good3 a u w) : a + u + w + min u w ≤ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rcases le_total u w with huw | huw
  · rw [min_eq_left huw] at hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rcases le_total u 0 with hu | hu <;> nlinarith
  · rw [min_eq_right huw] at hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rcases le_total w 0 with hw | hw <;> nlinarith

/-- The pointwise inequality: `dpm A u ≤ 3η − 3(u + w)`. -/
lemma dpm_le_of_not_good3 {A η a u w : ℝ} (hη0 : 0 ≤ η) (hη : η < A) (ha : A - η < a) (hu : u ≤ A) (hw : w ≤ A)
    (h : ¬ Good3 a u w) : dpm A u ≤ 3 * η - 3 * (u + w) := by
  have ha0 : 0 < a := by linarith
  have key := not_good3_aux ha0 h
  unfold dpm
  rcases le_total w u with hwu | huw
  · rw [min_eq_right hwu] at key
    calc min |u - A| |u + A| ≤ |u - A| := min_le_left _ _
      _ = A - u := by rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ 3 * η - 3 * (u + w) := by nlinarith
  · rw [min_eq_left huw] at key
    calc min |u - A| |u + A| ≤ |u + A| := min_le_right _ _
      _ ≤ 3 * η - 3 * (u + w) := by
        rcases le_total 0 (u + A) with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith
        · rw [abs_of_nonpos h0]; nlinarith

/-- The same for the third gain. -/
lemma dpm_le_of_not_good3' {A η a u w : ℝ} (hη0 : 0 ≤ η) (hη : η < A) (ha : A - η < a) (hu : u ≤ A) (hw : w ≤ A)
    (h : ¬ Good3 a u w) : dpm A w ≤ 3 * η - 3 * (u + w) := by
  have := dpm_le_of_not_good3 hη0 hη ha hw hu (fun h' => h (good3_comm23.2 h'))
  linarith

end BridgePlan

end

/-! ## Part `WindingSteinhaus` -/

section

/-!
# Block `Reduce`, item 5.6: three half-measure sets on the circle

`triple_pos`: if `P₀, P₁ ⊆ 𝕋` have measure `1/2` and `P₂` has positive measure, then a positive measure
of pairs `(t₁, t₂)` has `t₁ ∈ P₀`, `t₂ ∈ P₁`, `−t₁ − t₂ ∈ P₂`.

This is the last step of the three-function lemma (LARGEPRIMES l.942–947; paper w5-circle.tex,
Lemma `lem:threefunctions`, last paragraph). The source argues with the continuous convolution
`1_{P₀} * 1_{P₁}`, closed period groups and their finiteness; here the zero set `Z` of the convolution
has positive measure, Steinhaus' theorem (`Measure.sub_mem_nhds_zero_of_addHaar_pos`) puts
`Z − Z` in a neighbourhood of `0`, `Z − Z` consists of periods in measure of a half-measure set, the
period group is then open, hence everything (the circle is connected), and integrating
`μ(Q ∩ (Q + g))` over `g` gives `μ(Q) = μ(Q)²`, impossible at `1/2`.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise ENNReal

namespace BridgePlan

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The periods in measure of a set of the circle. -/
noncomputable def perSet (Q : Set UnitAddCircle) : AddSubgroup UnitAddCircle where
  carrier := {g | (fun t => t - g) ⁻¹' Q =ᵐ[volume] Q}
  zero_mem' := by simp
  add_mem' := by
    intro g h hg hh
    simp only [mem_ofPred_eq] at *
    have e : (fun t => t - (g + h)) ⁻¹' Q = (fun t => t - g) ⁻¹' ((fun t => t - h) ⁻¹' Q) := by
      ext t; simp [sub_add_eq_sub_sub]
    rw [e]
    exact ((measurePreserving_sub_right volume g).quasiMeasurePreserving.preimage_ae_eq hh).trans hg
  neg_mem' := by
    intro g hg
    simp only [mem_ofPred_eq] at *
    have h1 := (measurePreserving_add_right volume g).quasiMeasurePreserving.preimage_ae_eq hg
    have e : (fun t => t + g) ⁻¹' ((fun t => t - g) ⁻¹' Q) = Q := by ext t; simp
    have e2 : (fun t => t - -g) ⁻¹' Q = (fun t => t + g) ⁻¹' Q := by ext t; simp
    rw [e] at h1
    rw [e2]
    exact h1.symm

lemma perSet_eq_top {Q : Set UnitAddCircle} (h : (perSet Q : Set UnitAddCircle) ∈ 𝓝 0) :
    perSet Q = ⊤ := by
  have ho := AddSubgroup.isOpen_of_mem_nhds _ h
  have hc := AddSubgroup.isClosed_of_isOpen _ ho
  rcases isClopen_iff.1 ⟨hc, ho⟩ with h' | h'
  · exact absurd (h'.symm ▸ (perSet Q).zero_mem : (0 : UnitAddCircle) ∈ (∅ : Set UnitAddCircle))
      (notMem_empty 0)
  · exact SetLike.coe_injective (h'.trans AddSubgroup.coe_top.symm)

/-- `∫ μ(Q ∩ (Q + g)) dg = μ(Q)²`. -/
lemma lintegral_measure_inter_translate {Q : Set UnitAddCircle} (hQ : MeasurableSet Q) :
    ∫⁻ g, volume (Q ∩ (fun t => t - g) ⁻¹' Q) = volume Q * volume Q := by
  set W : Set (UnitAddCircle × UnitAddCircle) := {p | p.2 ∈ Q ∧ p.2 - p.1 ∈ Q}
  have hW : MeasurableSet W := (measurable_snd hQ).inter ((measurable_snd.sub measurable_fst) hQ)
  have h1 : (volume.prod volume) W = ∫⁻ g, volume (Q ∩ (fun t => t - g) ⁻¹' Q) := by
    rw [Measure.prod_apply hW]; rfl
  have h2 : (volume.prod volume) W = ∫⁻ t, Q.indicator (fun _ => volume Q) t := by
    rw [Measure.prod_apply_symm hW]
    congr 1; funext t
    by_cases ht : t ∈ Q
    · rw [indicator_of_mem ht]
      have e : (fun x => (x, t)) ⁻¹' W = (fun x => t - x) ⁻¹' Q := by ext x; simp [W, ht]
      rw [e, (Measure.measurePreserving_sub_left volume t).measure_preimage hQ.nullMeasurableSet]
    · rw [indicator_of_notMem ht]
      have e : (fun x => (x, t)) ⁻¹' W = ∅ := by ext x; simp [W, ht]
      rw [e, measure_empty]
  rw [← h1, h2, lintegral_indicator_const hQ, mul_comm]

/-- Two sets of measure `1/2` meeting in a null set are complementary up to null sets. -/
lemma ae_eq_compl_of_half {A B : Set UnitAddCircle} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hvA : volume A = 1 / 2) (hvB : volume B = 1 / 2) (hAB : volume (A ∩ B) = 0) : B =ᵐ[volume] Aᶜ := by
  rw [ae_eq_set]
  constructor
  · rw [sdiff_compl, inter_comm]; exact hAB
  · have hu : volume (A ∪ B) = 1 := by
      have := measure_union_add_inter A hB (μ := volume)
      rw [hAB, add_zero, hvA, hvB] at this
      rw [this, ENNReal.add_halves]
    have : Aᶜ \ B = (A ∪ B)ᶜ := by ext x; simp
    rw [this, measure_compl (hA.union hB) (measure_ne_top _ _), hu, measure_univ, tsub_self]

/-- **Three half-measure sets.** -/
theorem triple_pos {P₀ P₁ P₂ : Set UnitAddCircle} (h₀ : MeasurableSet P₀) (h₁ : MeasurableSet P₁)
    (h₂ : MeasurableSet P₂) (hv₀ : volume P₀ = 1 / 2) (hv₁ : volume P₁ = 1 / 2) (hv₂ : 0 < volume P₂) :
    0 < volume {t : UnitAddCircle × UnitAddCircle | t.1 ∈ P₀ ∧ t.2 ∈ P₁ ∧ -t.1 - t.2 ∈ P₂} := by
  set E := {t : UnitAddCircle × UnitAddCircle | t.1 ∈ P₀ ∧ t.2 ∈ P₁ ∧ -t.1 - t.2 ∈ P₂}
  have hE : MeasurableSet E :=
    (measurable_fst h₀).inter ((measurable_snd h₁).inter ((measurable_fst.neg.sub measurable_snd) h₂))
  by_contra hcon
  have hE0 : volume E = 0 := by simpa using hcon
  -- change variables `(x, t) ↦ (t, x − t)`
  set E' := {p : UnitAddCircle × UnitAddCircle | p.2 ∈ P₀ ∧ p.1 - p.2 ∈ P₁ ∧ -p.1 ∈ P₂}
  have hφ : MeasurePreserving (fun p : UnitAddCircle × UnitAddCircle => (p.2, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_prod_sub (μ := volume) (ν := volume)).comp Measure.measurePreserving_swap
  have hpre : (fun p : UnitAddCircle × UnitAddCircle => (p.2, p.1 - p.2)) ⁻¹' E = E' := by
    ext p; simp only [E, E', mem_preimage, mem_ofPred_eq]
    have : -p.2 - (p.1 - p.2) = -p.1 := by abel
    rw [this]
  have hE'0 : (volume.prod volume) E' = 0 := by
    rw [← hpre, hφ.measure_preimage hE.nullMeasurableSet]; exact hE0
  set S := {p : UnitAddCircle × UnitAddCircle | p.2 ∈ P₀ ∧ p.1 - p.2 ∈ P₁}
  have hS : MeasurableSet S := (measurable_snd h₀).inter ((measurable_fst.sub measurable_snd) h₁)
  have hE' : MeasurableSet E' :=
    (measurable_snd h₀).inter (((measurable_fst.sub measurable_snd) h₁).inter (measurable_fst.neg h₂))
  -- for a.e. `x` with `−x ∈ P₂`, the slice of `S` at `x` is null
  have hslice : ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' E') = 0 := by
    rw [Measure.prod_apply hE'] at hE'0
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hE')).1 hE'0
  set Z := {x : UnitAddCircle | volume (Prod.mk x ⁻¹' S) = 0}
  have hZ : MeasurableSet Z := measurable_measure_prodMk_left hS (measurableSet_singleton 0)
  have hZpos : 0 < volume Z := by
    have hsub : (fun x : UnitAddCircle => -x) ⁻¹' P₂ ≤ᵐ[volume] Z := by
      filter_upwards [hslice] with x hx hx2
      have e : Prod.mk x ⁻¹' E' = Prod.mk x ⁻¹' S := by
        ext t; simp only [E', S, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨a, b, hx2⟩
      show volume (Prod.mk x ⁻¹' S) = 0
      rw [← e]; exact hx
    calc 0 < volume P₂ := hv₂
      _ = volume ((fun x : UnitAddCircle => -x) ⁻¹' P₂) := ((Measure.measurePreserving_neg volume).measure_preimage h₂.nullMeasurableSet).symm
      _ ≤ volume Z := measure_mono_ae hsub
  have hst := Measure.sub_mem_nhds_zero_of_addHaar_pos volume Z hZ hZpos
  -- the base set and its translates
  set Q := (fun t : UnitAddCircle => -t) ⁻¹' P₁
  have hQ : MeasurableSet Q := measurable_neg h₁
  have hvQ : volume Q = 1 / 2 := by rw [(Measure.measurePreserving_neg volume).measure_preimage h₁.nullMeasurableSet]; exact hv₁
  have hT : ∀ x ∈ Z, (fun t => t - x) ⁻¹' Q =ᵐ[volume] P₀ᶜ := by
    intro x hx
    have hTm : MeasurableSet ((fun t => t - x) ⁻¹' Q) := measurable_sub_const x hQ
    apply ae_eq_compl_of_half h₀ hTm hv₀
    · rw [(measurePreserving_sub_right volume x).measure_preimage hQ.nullMeasurableSet]; exact hvQ
    · have e : P₀ ∩ (fun t => t - x) ⁻¹' Q = Prod.mk x ⁻¹' S := by
        ext t; simp [Q, S, neg_sub]
      rw [e]; exact hx
  have hper : Z - Z ⊆ (perSet Q : Set UnitAddCircle) := by
    rintro _ ⟨x, hx, x', hx', rfl⟩
    show (fun t => t - (x - x')) ⁻¹' Q =ᵐ[volume] Q
    have h12 := (hT x hx).trans (hT x' hx').symm
    have h3 := (measurePreserving_add_right volume x').quasiMeasurePreserving.preimage_ae_eq h12
    have e1 : (fun t => t + x') ⁻¹' ((fun t => t - x) ⁻¹' Q) = (fun t => t - (x - x')) ⁻¹' Q := by
      ext t; simp only [mem_preimage, Q]; rw [show t + x' - x = t - (x - x') by abel]
    have e2 : (fun t => t + x') ⁻¹' ((fun t => t - x') ⁻¹' Q) = Q := by ext t; simp
    rw [e1, e2] at h3
    exact h3
  have htop := perSet_eq_top (mem_of_superset hst hper)
  -- integrate `μ(Q ∩ (Q + g))`
  have hall : ∀ g, volume (Q ∩ (fun t => t - g) ⁻¹' Q) = volume Q := by
    intro g
    have hg : g ∈ perSet Q := htop ▸ AddSubgroup.mem_top g
    exact measure_congr ((ae_eq_set_inter .rfl hg).trans (by rw [inter_self]))
  have := lintegral_measure_inter_translate hQ
  simp only [hall, lintegral_const, measure_univ, mul_one, hvQ] at this
  -- `1/2 = 1/4`
  have h4 : (1 / 2 : ℝ≥0∞) * (1 / 2) ≠ 1 / 2 := by
    intro h
    have := congrArg ENNReal.toReal h
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at this
  exact h4 this.symm

end BridgePlan

end

/-! ## Part `Winding` -/

section

/-!
# Block `Reduce`, item 5.6: winding sections (the three-function lemma on the circle)

LARGEPRIMES l.930–947; paper w5-circle.tex, Lemma `lem:threefunctions`. Statement
`BridgePlan.winding_sections'`.

Proof (a variant of the paper's, with no translation continuity and no subsequence). Suppose the set
of good pairs is null. Let `A > 0` be the largest essential supremum, attained by `f k`. For every
`η ∈ (0, A)` there is `s` with `f k s > A − η` such that for almost every `t` the triple
`(f k s, f i t, f j (−s − t))` is not good (Fubini). Pointwise, `dpm A (f i t) ≤ 3η − 3(f i t + f j (−s−t))`
(`WindingReal`), and integrating in `t` (both functions have mean zero) gives `∫ dpm A ∘ f i ≤ 3η`.
So `f i, f j ∈ {±A}` almost everywhere; with mean zero each takes `A` on a set of measure `1/2`. Repeat
with `i` in place of `k`. Finally `triple_pos` (`WindingSteinhaus`) gives a positive measure of pairs
where all three values are `A`, a good triple.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BridgePlan

local notation "𝕋" => UnitAddCircle

lemma continuous_dpm (A : ℝ) : Continuous (dpm A) := by
  unfold dpm; fun_prop

lemma measurableSet_good3 {α : Type*} [MeasurableSpace α] {a u w : α → ℝ}
    (ha : Measurable a) (hu : Measurable u) (hw : Measurable w) :
    MeasurableSet {x | Good3 (a x) (u x) (w x)} := by
  unfold Good3
  simp only [setOf_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)) <;>
    exact measurableSet_lt measurable_const (by fun_prop)

lemma integrable_of_abs_le {f : 𝕋 → ℝ} (hm : Measurable f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    Integrable f volume :=
  Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact hM t)

lemma exists_mem_of_ae {P : 𝕋 → Prop} {S : Set 𝕋} (hS : volume S ≠ 0) (h : ∀ᵐ s, P s) :
    ∃ s ∈ S, P s := by
  by_contra hc
  push Not at hc
  exact hS (measure_mono_null (fun s hs => hc s hs) (ae_iff.1 h))

/-- The core step: the two other functions take only the values `±A`. -/
lemma core_pm {gk gi gj : 𝕋 → ℝ} (hmi : Measurable gi) (hmj : Measurable gj)
    {Mi Mj : ℝ} (hbi : ∀ t, |gi t| ≤ Mi) (hbj : ∀ t, |gj t| ≤ Mj)
    (hzi : ∫ t, gi t = 0) (hzj : ∫ t, gj t = 0) {A : ℝ} (hA : 0 < A)
    (hpos : ∀ η > 0, volume {s | A - η < gk s} ≠ 0)
    (hi : ∀ᵐ t, gi t ≤ A) (hj : ∀ᵐ t, gj t ≤ A)
    (hng : ∀ᵐ s, ∀ᵐ t, ¬ Good3 (gk s) (gi t) (gj (-s - t))) :
    (∀ᵐ t, gi t = A ∨ gi t = -A) ∧ (∀ᵐ t, gj t = A ∨ gj t = -A) := by
  have hIi := integrable_of_abs_le hmi hbi
  have hIj := integrable_of_abs_le hmj hbj
  have hdi : Integrable (fun t => dpm A (gi t)) volume :=
    integrable_of_abs_le ((continuous_dpm A).measurable.comp hmi) (M := Mi + |A|) (fun t => by
      rw [abs_of_nonneg (dpm_nonneg _ _)]
      exact (min_le_right _ _).trans ((abs_add_le _ _).trans (by linarith [hbi t])))
  have hdj : Integrable (fun t => dpm A (gj t)) volume :=
    integrable_of_abs_le ((continuous_dpm A).measurable.comp hmj) (M := Mj + |A|) (fun t => by
      rw [abs_of_nonneg (dpm_nonneg _ _)]
      exact (min_le_right _ _).trans ((abs_add_le _ _).trans (by linarith [hbj t])))
  -- the integral bound for each `η`
  have hbound : ∀ η, 0 < η → η < A →
      ∫ t, dpm A (gi t) ≤ 3 * η ∧ ∫ t, dpm A (gj t) ≤ 3 * η := by
    intro η hη hηA
    obtain ⟨s, hs, hst⟩ := exists_mem_of_ae (hpos η hη) hng
    simp only [mem_setOf_eq] at hs
    have hmp := Measure.measurePreserving_sub_left (volume : Measure 𝕋) (-s)
    have hj' : ∀ᵐ t, gj (-s - t) ≤ A := hmp.quasiMeasurePreserving.ae (p := fun y => gj y ≤ A) hj
    have hIw : Integrable (fun t => gj (-s - t)) volume := hIj.comp_sub_left (-s)
    have hw0 : ∫ t, gj (-s - t) = 0 := by rw [integral_sub_left_eq_self]; exact hzj
    have hR' : Integrable (fun t => 3 * (gi t + gj (-s - t))) volume := (hIi.add hIw).const_mul 3
    have hRint : ∫ t, (3 * η - 3 * (gi t + gj (-s - t))) = 3 * η := by
      rw [integral_sub (integrable_const _) hR', integral_const, integral_const_mul,
        integral_add hIi hIw, hzi, hw0]
      simp
    have hR : Integrable (fun t => 3 * η - 3 * (gi t + gj (-s - t))) volume :=
      (integrable_const _).sub ((hIi.add hIw).const_mul 3)
    constructor
    · rw [← hRint]
      apply integral_mono_ae hdi hR
      filter_upwards [hst, hi, hj'] with t h1 h2 h3
      exact dpm_le_of_not_good3 hη.le hηA hs h2 h3 h1
    · have hdw : ∫ t, dpm A (gj (-s - t)) = ∫ t, dpm A (gj t) :=
        integral_sub_left_eq_self (fun x => dpm A (gj x)) volume (-s)
      rw [← hdw, ← hRint]
      apply integral_mono_ae (hdj.comp_sub_left (-s)) hR
      filter_upwards [hst, hi, hj'] with t h1 h2 h3
      exact dpm_le_of_not_good3' hη.le hηA hs h2 h3 h1
  -- hence both integrals vanish
  have hzero : ∀ {g : 𝕋 → ℝ}, Integrable (fun t => dpm A (g t)) volume →
      (∀ η, 0 < η → η < A → ∫ t, dpm A (g t) ≤ 3 * η) → ∀ᵐ t, g t = A ∨ g t = -A := by
    intro g hg hb
    have h0 : ∫ t, dpm A (g t) = 0 := by
      apply le_antisymm _ (integral_nonneg fun t => dpm_nonneg _ _)
      apply le_of_forall_pos_le_add
      intro ε hε
      have := hb (min (ε / 3) (A / 2)) (lt_min (by linarith) (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))
      have h3 : 3 * min (ε / 3) (A / 2) ≤ ε := by
        have := min_le_left (ε / 3) (A / 2); linarith
      linarith
    have := (integral_eq_zero_iff_of_nonneg (fun t => dpm_nonneg A (g t)) hg).1 h0
    filter_upwards [this] with t ht
    exact dpm_eq_zero ht
  exact ⟨hzero hdi fun η h1 h2 => (hbound η h1 h2).1, hzero hdj fun η h1 h2 => (hbound η h1 h2).2⟩

/-- A mean-zero function with values `±A` takes `A` on a set of measure `1/2`. -/
lemma measure_eq_half_of_pm {g : 𝕋 → ℝ} (hm : Measurable g) {A : ℝ} (hA : 0 < A)
    (hz : ∫ t, g t = 0) (hpm : ∀ᵐ t, g t = A ∨ g t = -A) :
    volume {t | g t = A} = 1 / 2 := by
  set P := {t | g t = A}
  have hP : MeasurableSet P := measurableSet_eq_fun hm measurable_const
  have hI : Integrable g volume := by
    refine Integrable.of_bound hm.aestronglyMeasurable |A| ?_
    filter_upwards [hpm] with t ht
    rcases ht with ht | ht <;> simp [ht]
  have heq : (fun t => g t + A) =ᵐ[volume] P.indicator (fun _ => 2 * A) := by
    filter_upwards [hpm] with t ht
    rcases ht with ht | ht
    · rw [indicator_of_mem (show t ∈ P from ht)]; rw [ht]; ring
    · have : t ∉ P := by
        simp only [P, mem_setOf_eq, ht]; intro h; linarith
      rw [indicator_of_notMem this, ht]; ring
  have h1 : ∫ t, (g t + A) = A := by
    rw [integral_add hI (integrable_const _), hz, integral_const]; simp
  rw [integral_congr_ae heq, integral_indicator_const _ hP, smul_eq_mul] at h1
  have h2 : (volume P).toReal = 1 / 2 := by
    have h1' : (volume P).toReal * (2 * A) = A := h1
    field_simp at h1' ⊢; nlinarith
  have hfin : volume P ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, h2, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

lemma hpos_of_pm {g : 𝕋 → ℝ} (hm : Measurable g) {A : ℝ} (hA : 0 < A)
    (hz : ∫ t, g t = 0) (hpm : ∀ᵐ t, g t = A ∨ g t = -A) :
    ∀ η > 0, volume {s | A - η < g s} ≠ 0 := by
  intro η hη h
  have h1 := measure_eq_half_of_pm hm hA hz hpm
  have : volume {t | g t = A} ≤ volume {s | A - η < g s} :=
    measure_mono fun t (ht : g t = A) => by simp only [mem_setOf_eq, ht]; linarith
  rw [h, h1] at this
  norm_num at this

/-- **5.6, the three-function lemma.** -/
theorem winding_sections' (f : Fin 3 → UnitAddCircle → ℝ) (hmeas : ∀ i, Measurable (f i))
    (hbdd : ∀ i, ∃ M, ∀ t, |f i t| ≤ M) (hmean : ∀ i, ∫ t, f i t = 0)
    (hnz : ∃ i, ¬ (f i =ᵐ[volume] 0)) :
    0 < volume {t : UnitAddCircle × UnitAddCircle |
      let g : Fin 3 → ℝ := ![f 0 t.1, f 1 t.2, f 2 (-t.1 - t.2)]
      0 < g 0 + g 1 + g 2 ∧ ∀ i, 0 < g 0 + g 1 + g 2 + g i} := by
  have hset : {t : UnitAddCircle × UnitAddCircle |
      let g : Fin 3 → ℝ := ![f 0 t.1, f 1 t.2, f 2 (-t.1 - t.2)]
      0 < g 0 + g 1 + g 2 ∧ ∀ i, 0 < g 0 + g 1 + g 2 + g i} =
      {t | Good3 (f 0 t.1) (f 1 t.2) (f 2 (-t.1 - t.2))} := by
    ext t; exact good3_iff_vec _ _ _
  rw [hset]
  choose M hM using hbdd
  have hm := hmeas
  -- measurability of the good set and of its sections
  have hGm : MeasurableSet {t : 𝕋 × 𝕋 | Good3 (f 0 t.1) (f 1 t.2) (f 2 (-t.1 - t.2))} :=
    measurableSet_good3 ((hm 0).comp measurable_fst) ((hm 1).comp measurable_snd)
      ((hm 2).comp (measurable_fst.neg.sub measurable_snd))
  by_contra hcon
  have hG0 : (volume.prod volume) {t : 𝕋 × 𝕋 | Good3 (f 0 t.1) (f 1 t.2) (f 2 (-t.1 - t.2))} = 0 :=
    le_antisymm (not_lt.1 hcon) (by simp)
  have hae : ∀ᵐ p ∂(volume.prod volume), ¬ Good3 (f 0 (p : 𝕋 × 𝕋).1) (f 1 p.2) (f 2 (-p.1 - p.2)) := by
    rw [ae_iff]; simpa using hG0
  -- the three rotations
  have R0 : ∀ᵐ s, ∀ᵐ t, ¬ Good3 (f 0 s) (f 1 t) (f 2 (-s - t)) := Measure.ae_ae_of_ae_prod hae
  have R1 : ∀ᵐ s, ∀ᵐ t, ¬ Good3 (f 1 s) (f 0 t) (f 2 (-s - t)) := by
    have hmeasR : MeasurableSet {x : 𝕋 × 𝕋 | ¬ Good3 (f 0 x.1) (f 1 x.2) (f 2 (-x.1 - x.2))} := hGm.compl
    have := (Measure.ae_ae_comm hmeasR).1 R0
    filter_upwards [this] with s hs
    filter_upwards [hs] with t ht
    rw [good3_comm12]; rwa [show -s - t = -t - s by abel]
  have R2 : ∀ᵐ s, ∀ᵐ t, ¬ Good3 (f 2 s) (f 0 t) (f 1 (-s - t)) := by
    have h1 : ∀ᵐ t, ∀ᵐ s, ¬ Good3 (f 0 t) (f 1 (-s - t)) (f 2 s) := by
      filter_upwards [R0] with t ht
      have := (Measure.measurePreserving_sub_left (volume : Measure 𝕋) (-t)).quasiMeasurePreserving.ae
        (p := fun t2 => ¬ Good3 (f 0 t) (f 1 t2) (f 2 (-t - t2))) ht
      filter_upwards [this] with s hs
      rwa [show -t - (-t - s) = s by abel, show -t - s = -s - t by abel] at hs
    have hmeasR : MeasurableSet {x : 𝕋 × 𝕋 | ¬ Good3 (f 0 x.1) (f 1 (-x.2 - x.1)) (f 2 x.2)} :=
      (measurableSet_good3 ((hm 0).comp measurable_fst)
        ((hm 1).comp (measurable_snd.neg.sub measurable_fst)) ((hm 2).comp measurable_snd)).compl
    have := (Measure.ae_ae_comm hmeasR).1 h1
    filter_upwards [this] with s hs
    filter_upwards [hs] with t ht
    intro hg
    exact ht (good3_comm23.1 (good3_comm12.1 hg))
  -- the largest essential supremum
  have hbu : ∀ i, IsBoundedUnder (· ≤ ·) (ae (volume : Measure 𝕋)) (f i) := fun i =>
    ⟨M i, eventually_map.2 (Eventually.of_forall fun t => (le_abs_self _).trans (hM i t))⟩
  have hcb : ∀ i, IsCoboundedUnder (· ≤ ·) (ae (volume : Measure 𝕋)) (f i) := fun i =>
    isCoboundedUnder_le_of_le _ (x := -M i) fun t => by have := hM i t; rw [abs_le] at this; linarith
  set e : Fin 3 → ℝ := fun i => essSup (f i) volume
  have hle : ∀ i, ∀ᵐ t, f i t ≤ e i := fun i => ae_le_essSup (hbu i)
  have hepos : ∀ i, ¬ (f i =ᵐ[volume] 0) → 0 < e i := by
    intro i hi
    by_contra hneg
    push Not at hneg
    apply hi
    have hnp : f i ≤ᵐ[volume] 0 := by
      filter_upwards [hle i] with t ht; exact ht.trans hneg
    have hnn : 0 ≤ᵐ[volume] fun t => -f i t := by
      filter_upwards [hnp] with t ht; simp only [Pi.zero_apply] at ht ⊢; linarith
    have h0 : ∫ t, -f i t = 0 := by rw [integral_neg, hmean i, neg_zero]
    have := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_of_abs_le (hm i) (hM i)).neg).1 h0
    filter_upwards [this] with t ht
    simp only [Pi.zero_apply] at ht ⊢; linarith
  set A := max (e 0) (max (e 1) (e 2))
  have hfA : ∀ i, ∀ᵐ t, f i t ≤ A := by
    intro i
    filter_upwards [hle i] with t ht
    refine ht.trans ?_
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hA : 0 < A := by
    obtain ⟨i, hi⟩ := hnz
    have := hepos i hi
    fin_cases i
    · exact this.trans_le (le_max_left _ _)
    · exact this.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    · exact this.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hposk : ∀ k, e k = A → ∀ η > 0, volume {s | A - η < f k s} ≠ 0 := by
    intro k hk η hη h0
    have hae' : f k ≤ᵐ[volume] fun _ => A - η := by
      rw [EventuallyLE, ae_iff]
      simpa [not_le] using h0
    have := essSup_le_of_ae_le (A - η) hae' (hcb k)
    simp only [e] at hk
    linarith
  -- all three functions take only the values `±A`
  have hall : ∀ i, ∀ᵐ t, f i t = A ∨ f i t = -A := by
    have hk : e 0 = A ∨ e 1 = A ∨ e 2 = A := by
      simp only [A]
      rcases le_total (e 1) (e 2) with h12 | h12
      · rw [max_eq_right h12]
        rcases le_total (e 0) (e 2) with h | h
        · right; right; rw [max_eq_right h]
        · left; rw [max_eq_left h]
      · rw [max_eq_left h12]
        rcases le_total (e 0) (e 1) with h | h
        · right; left; rw [max_eq_right h]
        · left; rw [max_eq_left h]
    have core := fun {gk gi gj : 𝕋 → ℝ} (mi : Measurable gi) (mj : Measurable gj) Mi Mj
      (bi : ∀ t, |gi t| ≤ Mi) (bj : ∀ t, |gj t| ≤ Mj) zi zj hpos hi hj hng =>
      core_pm (gk := gk) mi mj bi bj zi zj hA hpos hi hj hng
    rcases hk with hk | hk | hk
    · obtain ⟨h1, h2⟩ := core (hm 1) (hm 2) _ _ (hM 1) (hM 2) (hmean 1) (hmean 2)
        (hposk 0 hk) (hfA 1) (hfA 2) R0
      obtain ⟨h0, -⟩ := core (hm 0) (hm 2) _ _ (hM 0) (hM 2) (hmean 0) (hmean 2)
        (hpos_of_pm (hm 1) hA (hmean 1) h1) (hfA 0) (hfA 2) R1
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · obtain ⟨h0, h2⟩ := core (hm 0) (hm 2) _ _ (hM 0) (hM 2) (hmean 0) (hmean 2)
        (hposk 1 hk) (hfA 0) (hfA 2) R1
      obtain ⟨h1, -⟩ := core (hm 1) (hm 2) _ _ (hM 1) (hM 2) (hmean 1) (hmean 2)
        (hpos_of_pm (hm 0) hA (hmean 0) h0) (hfA 1) (hfA 2) R0
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · obtain ⟨h0, h1⟩ := core (hm 0) (hm 1) _ _ (hM 0) (hM 1) (hmean 0) (hmean 1)
        (hposk 2 hk) (hfA 0) (hfA 1) R2
      obtain ⟨-, h2⟩ := core (hm 1) (hm 2) _ _ (hM 1) (hM 2) (hmean 1) (hmean 2)
        (hpos_of_pm (hm 0) hA (hmean 0) h0) (hfA 1) (hfA 2) R0
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
  -- the triple `(A, A, A)` occurs on a set of positive measure
  have hP : ∀ i, MeasurableSet {t | f i t = A} := fun i => measurableSet_eq_fun (hm i) measurable_const
  have hhalf : ∀ i, volume {t | f i t = A} = 1 / 2 := fun i =>
    measure_eq_half_of_pm (hm i) hA (hmean i) (hall i)
  have hpos := triple_pos (hP 0) (hP 1) (hP 2) (hhalf 0) (hhalf 1)
    (by rw [hhalf 2]; norm_num)
  have hsub : {t : 𝕋 × 𝕋 | t.1 ∈ {t | f 0 t = A} ∧ t.2 ∈ {t | f 1 t = A} ∧
      -t.1 - t.2 ∈ {t | f 2 t = A}} ⊆ {t | Good3 (f 0 t.1) (f 1 t.2) (f 2 (-t.1 - t.2))} := by
    rintro t ⟨h0, h1, h2⟩
    simp only [mem_setOf_eq] at h0 h1 h2 ⊢
    rw [h0, h1, h2]; exact good3_self hA
  exact hcon (hpos.trans_le (measure_mono hsub))

end BridgePlan

end

/-! ## Part `LineBM` -/

section

/-!
# Brunn–Minkowski on the line

`volume V + volume W ≤ volume (V + W)` for nonempty measurable `V, W ⊆ ℝ` of finite measure
(LARGEPRIMES l.1049–1051; paper w5-circle.tex, proof of Lemma `lem:transferthr`). Compact case: with
`a = max V`, `b = min W`, the translates `V + b ⊆ (−∞, a+b]` and `a + W ⊆ [a+b, ∞)` lie in `V + W`
and meet in at most one point. General case by inner regularity.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace BridgePlan

lemma volume_add_ge_of_compact {V W : Set ℝ} (hV : IsCompact V) (hW : IsCompact W)
    (hVne : V.Nonempty) (hWne : W.Nonempty) : volume V + volume W ≤ volume (V + W) := by
  obtain ⟨a, haV, ha⟩ := hV.exists_isGreatest hVne
  obtain ⟨b, hbW, hb⟩ := hW.exists_isLeast hWne
  set V' := (fun x => x + b) '' V
  set W' := (fun y => a + y) '' W
  have hV' : volume V' = volume V := by
    simp only [V', image_add_right]; rw [measure_preimage_add_right]
  have hW' : volume W' = volume W := by
    simp only [W', image_add_left]; rw [measure_preimage_add]
  have hsub : V' ∪ W' ⊆ V + W := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact add_mem_add hx hbW
    · exact add_mem_add haV hy
  have hinter : V' ∩ W' ⊆ {a + b} := by
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 : x ≤ a := ha hx
    have h2 : b ≤ y := hb hy
    simp only [mem_singleton_iff]
    simp only at hxy
    linarith
  have hWm : MeasurableSet W' := (hW.image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hnull : volume (V' ∩ W') = 0 := measure_mono_null hinter (Real.volume_singleton)
  calc volume V + volume W = volume V' + volume W' := by rw [hV', hW']
    _ = volume (V' ∪ W') + volume (V' ∩ W') := (measure_union_add_inter V' hWm).symm
    _ = volume (V' ∪ W') := by rw [hnull, add_zero]
    _ ≤ volume (V + W) := measure_mono hsub

/-- **Line Brunn–Minkowski** (G14). -/
theorem volume_add_ge {V W : Set ℝ} (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hVne : V.Nonempty) (hWne : W.Nonempty) (hVf : volume V ≠ ∞) (hWf : volume W ≠ ∞) :
    volume V + volume W ≤ volume (V + W) := by
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨w, hw⟩ := hWne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : ((ε / 2 : NNReal) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨K, hKV, hK, hKlt⟩ := hV.exists_isCompact_lt_add hVf hε2
  obtain ⟨L, hLW, hL, hLlt⟩ := hW.exists_isCompact_lt_add hWf hε2
  have hK' : IsCompact (insert v K) := hK.insert v
  have hL' : IsCompact (insert w L) := hL.insert w
  have h := volume_add_ge_of_compact hK' hL' (insert_nonempty _ _) (insert_nonempty _ _)
  have hsub : insert v K + insert w L ⊆ V + W :=
    add_subset_add (insert_subset hv hKV) (insert_subset hw hLW)
  calc volume V + volume W ≤ (volume K + (ε / 2 : NNReal)) + (volume L + (ε / 2 : NNReal)) :=
        add_le_add hKlt.le hLlt.le
    _ ≤ (volume (insert v K) + volume (insert w L)) + ε := by
        have h1 : volume K ≤ volume (insert v K) := measure_mono (subset_insert _ _)
        have h2 : volume L ≤ volume (insert w L) := measure_mono (subset_insert _ _)
        have h3 : ((ε / 2 : NNReal) : ℝ≥0∞) + (ε / 2 : NNReal) = ε := by
          rw [← ENNReal.coe_add, add_halves]
        calc (volume K + (ε / 2 : NNReal)) + (volume L + (ε / 2 : NNReal))
            = (volume K + volume L) + (((ε / 2 : NNReal) : ℝ≥0∞) + (ε / 2 : NNReal)) := by ring
          _ ≤ (volume (insert v K) + volume (insert w L)) + ε := by rw [h3]; gcongr
    _ ≤ volume (V + W) + ε := by gcongr; exact h.trans (measure_mono hsub)

end BridgePlan

end

/-! ## Part `Portmanteau` -/

section

/-!
# Block `Reduce`: grid counts of closed and open sets (portmanteau along `Uf`)

From convergence of grid averages of continuous test functions (`LimitGroup.equidist`,
`LimitCores.weak`) to counts of grid points in closed sets (upper bound) and open sets (lower bound),
along any filter. Used in 5.3 (paper w5-circle.tex, proof of Prop. `prop:localopt`: "the grid
preimages have proportions tending to the edited masses and symmetric differences tending to the Haar
differences, by weak convergence on these continuity sets").
-/

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace BridgePlan

variable {p : ℕ}

/-- Number of points of `S` whose image lies in `U`. -/
noncomputable def gcount (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) (U : Set Amb) : ℕ :=
  open Classical in (S.filter (fun x => φ x ∈ U)).card

lemma gridAvg_one_card (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) :
    gridAvg φ S (ContinuousMap.const Amb (1 : ℝ)) = (p : ℝ)⁻¹ * S.card := by
  simp [gridAvg]

lemma gcount_add_compl (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) (U : Set Amb) :
    gcount φ S U + gcount φ S Uᶜ = S.card := by
  classical
  unfold gcount
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x => φ x ∈ U)
  simpa only [Set.mem_compl_iff] using this

lemma gcount_le_gridAvg (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) (U : Set Amb) (f : C(Amb, ℝ))
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x ∈ U, 1 ≤ f x) :
    (p : ℝ)⁻¹ * gcount φ S U ≤ gridAvg φ S f := by
  classical
  unfold gridAvg gcount
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · simpa using hf1 _ h
  · exact hf0 _

variable {ι : Type*} {l : Filter ι} {P : ι → ℕ}

/-- **Closed sets.** -/
theorem gcount_closed_le {φ : (n : ι) → ZMod (P n) →+ Amb} {S : (n : ι) → Finset (ZMod (P n))}
    {ν : Measure Amb} [IsFiniteMeasure ν]
    (hconv : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (φ n) (S n) f) l (𝓝 (∫ x, f x ∂ν)))
    {F : Set Amb} (hF : IsClosed F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ((P n : ℝ))⁻¹ * gcount (φ n) (S n) F ≤ (ν F).toReal + ε := by
  -- an outer continuous approximation with integral close to `ν F`
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν
  have hlt : ν F < ν F + ENNReal.ofReal (ε / 2) := by
    apply ENNReal.lt_add_right (measure_ne_top _ _); simpa using hε
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  let f : C(Amb, ℝ) := ⟨fun x => ((hF.apprSeq k x : ℝ≥0) : ℝ),
    NNReal.continuous_coe.comp (hF.apprSeq k).continuous⟩
  have hfint : ∫ x, f x ∂ν ≤ (ν F).toReal + ε / 2 := by
    have h1 : ∫ x, f x ∂ν = (∫⁻ x, ((hF.apprSeq k x : ℝ≥0) : ℝ≥0∞) ∂ν).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => f x)
        (Eventually.of_forall fun x => NNReal.coe_nonneg _) f.continuous.aestronglyMeasurable]
      congr 1
      apply lintegral_congr; intro x; simp [f]
    rw [h1]
    have hfin : ν F + ENNReal.ofReal (ε / 2) ≠ ∞ := by finiteness
    calc (∫⁻ x, ((hF.apprSeq k x : ℝ≥0) : ℝ≥0∞) ∂ν).toReal
        ≤ (ν F + ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono hfin hk.le
      _ = (ν F).toReal + ε / 2 := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by linarith)]
  have hev := (hconv f).eventually (ge_mem_nhds (show ∫ x, f x ∂ν < ∫ x, f x ∂ν + ε / 2 by linarith))
  filter_upwards [hev] with n hn
  have h2 := gcount_le_gridAvg (φ n) (S n) F f (fun x => NNReal.coe_nonneg _) (fun x hx => by
    have := HasOuterApproxClosed.indicator_le_apprSeq hF k x
    simp only [Set.indicator_of_mem hx] at this
    exact_mod_cast this)
  linarith

/-- **Open sets.** -/
theorem gcount_open_ge {φ : (n : ι) → ZMod (P n) →+ Amb} {S : (n : ι) → Finset (ZMod (P n))}
    {ν : Measure Amb} [IsFiniteMeasure ν]
    (hconv : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (φ n) (S n) f) l (𝓝 (∫ x, f x ∂ν)))
    {U : Set Amb} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, (ν U).toReal - ε ≤ ((P n : ℝ))⁻¹ * gcount (φ n) (S n) U := by
  have hc := gcount_closed_le hconv hU.isClosed_compl (half_pos hε)
  have h1 := hconv (ContinuousMap.const Amb (1 : ℝ))
  have h1' : Tendsto (fun n => ((P n : ℝ))⁻¹ * (S n).card) l (𝓝 (ν Set.univ).toReal) := by
    simp only [gridAvg_one_card] at h1
    simpa [integral_const, smul_eq_mul, Measure.real] using h1
  have hev := h1'.eventually (lt_mem_nhds (show (ν Set.univ).toReal - ε / 2 < (ν Set.univ).toReal by
    linarith))
  filter_upwards [hc, hev] with n hn hn'
  have hsum := gcount_add_compl (φ n) (S n) U
  have hcompl : (ν U).toReal + (ν Uᶜ).toReal = (ν Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hU.measurableSet]
  have : ((P n : ℝ))⁻¹ * (S n).card =
      ((P n : ℝ))⁻¹ * gcount (φ n) (S n) U + ((P n : ℝ))⁻¹ * gcount (φ n) (S n) Uᶜ := by
    rw [← mul_add]; congr 1; exact_mod_cast hsum.symm
  linarith

/-- Total count converges. -/
theorem card_tendsto {φ : (n : ι) → ZMod (P n) →+ Amb} {S : (n : ι) → Finset (ZMod (P n))}
    {ν : Measure Amb} [IsFiniteMeasure ν]
    (hconv : ∀ f : C(Amb, ℝ), Tendsto (fun n => gridAvg (φ n) (S n) f) l (𝓝 (∫ x, f x ∂ν))) :
    Tendsto (fun n => ((P n : ℝ))⁻¹ * (S n).card) l (𝓝 (ν Set.univ).toReal) := by
  have h1 := hconv (ContinuousMap.const Amb (1 : ℝ))
  simp only [gridAvg_one_card] at h1
  simpa [integral_const, smul_eq_mul, Measure.real] using h1

end BridgePlan

end

/-! ## Part `LocalOptAux` -/

section

/-!
# Block `Reduce`, 5.3: auxiliary facts

* `thickening_avoid`: thickenings of three compact sets whose sum misses `0` still miss `0`
  (for a metric on `Amb` compatible with its topology, `ambMetric`).
* masses of the cores: `μ(X_i) = α, α, 1 − 3α`.
* grid counts of open sets with null frontier converge to their measure; symmetric differences with the
  sides are eventually bounded by the Haar symmetric difference.
-/

open Finset Filter Topology MeasureTheory Metric
open scoped Pointwise ENNReal

namespace BridgePlan

open LowDensity

/-- A pseudometric on `Amb` inducing its topology (used only for thickenings). -/
@[reducible] noncomputable def ambMetric : PseudoMetricSpace Amb :=
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric Amb

section Thick

attribute [local instance] ambMetric

lemma thickening_avoid {C : Fin 3 → Set Amb} (hC : ∀ i, IsCompact (C i))
    (h0 : (0 : Amb) ∉ C 0 + C 1 + C 2) :
    ∃ δ > 0, ∀ r : Fin 3 → ℝ, (∀ i, r i ≤ δ) →
      (0 : Amb) ∉ thickening (r 0) (C 0) + thickening (r 1) (C 1) + thickening (r 2) (C 2) := by
  set K : Set (Amb × Amb × Amb) := C 0 ×ˢ C 1 ×ˢ C 2
  have hK : IsCompact K := (hC 0).prod ((hC 1).prod (hC 2))
  set V : Set (Amb × Amb × Amb) := {q | q.1 + q.2.1 + q.2.2 ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun (by fun_prop) continuous_const
  have hKV : K ⊆ V := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩ hs
    exact h0 (hs ▸ Set.add_mem_add (Set.add_mem_add hx hy) hz)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨δ, hδ, fun r hr hmem => ?_⟩
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, hsum⟩ := hmem
  obtain ⟨c0, hc0, hd0⟩ := mem_thickening_iff.1 hx
  obtain ⟨c1, hc1, hd1⟩ := mem_thickening_iff.1 hy
  obtain ⟨c2, hc2, hd2⟩ := mem_thickening_iff.1 hz
  have hq : ((x, y, z) : Amb × Amb × Amb) ∈ thickening δ K := by
    refine mem_thickening_iff.2 ⟨(c0, c1, c2), ⟨hc0, hc1, hc2⟩, ?_⟩
    simp only [Prod.dist_eq]
    refine max_lt (hd0.trans_le (hr 0)) (max_lt (hd1.trans_le (hr 1)) (hd2.trans_le (hr 2)))
  exact hsub hq hsum

end Thick

/-! ### Measure helpers -/

lemma abs_toReal_sub_le_symmDiff {μ : Measure Amb} [IsFiniteMeasure μ] (s t : Set Amb) :
    |(μ s).toReal - (μ t).toReal| ≤ (μ (symmDiff s t)).toReal := by
  have h1 : μ s ≤ μ t + μ (symmDiff s t) :=
    (measure_mono (fun x hx => by
      by_cases ht : x ∈ t
      · exact Or.inl ht
      · exact Or.inr (Or.inl ⟨hx, ht⟩))).trans (measure_union_le t _)
  have h2 : μ t ≤ μ s + μ (symmDiff s t) :=
    (measure_mono (fun x hx => by
      by_cases hs : x ∈ s
      · exact Or.inl hs
      · exact Or.inr (Or.inr ⟨hx, hs⟩))).trans (measure_union_le s _)
  have f1 := ENNReal.toReal_mono (by finiteness) h1
  have f2 := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at f1 f2
  rw [abs_le]; constructor <;> linarith

lemma symmDiff_toReal_eq {μ : Measure Amb} [IsFiniteMeasure μ] {N D : Set Amb}
    (hN : MeasurableSet N) (hD : MeasurableSet D) :
    (μ (symmDiff N D)).toReal = (μ N).toReal + (μ D).toReal - 2 * (μ (N ∩ D)).toReal := by
  have e1 : μ (symmDiff N D) = μ (N \ D) + μ (D \ N) :=
    measure_union disjoint_sdiff_sdiff (hD.diff hN)
  have e2 : μ N = μ (N ∩ D) + μ (N \ D) := (measure_inter_add_sdiff N hD).symm
  have e3 : μ D = μ (N ∩ D) + μ (D \ N) := by
    rw [Set.inter_comm]; exact (measure_inter_add_sdiff D hN).symm
  rw [e1, e2, e3]
  simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

lemma card_symmDiff_eq {p : ℕ} (Y X : Finset (ZMod p)) :
    ((symmDiff Y X).card : ℝ) = Y.card + X.card - 2 * (Y ∩ X).card := by
  have h1 : (symmDiff Y X).card = (Y \ X).card + (X \ Y).card :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  have h2 := card_sdiff_add_card_inter Y X
  have h3 := card_sdiff_add_card_inter X Y
  rw [inter_comm] at h3
  have : ((symmDiff Y X).card : ℝ) = (Y \ X).card + (X \ Y).card := by exact_mod_cast h1
  rw [this]
  have h2' : ((Y \ X).card : ℝ) + (Y ∩ X).card = Y.card := by exact_mod_cast h2
  have h3' : ((X \ Y).card : ℝ) + (Y ∩ X).card = X.card := by exact_mod_cast h3
  linarith

/-! ### Facts about a good limit -/

variable {F : FailSeq}

/-- The primality instances of a failure sequence, as local instances. -/
local instance FailSeq.instFactAux (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

lemma tendsto_p_atTop (F : FailSeq) : Tendsto (fun n => (F.p n : ℝ)) Uf atTop := by
  have h : Tendsto F.p atTop atTop := F.mono.tendsto_atTop
  have h2 : Tendsto F.p Uf atTop :=
    h.mono_left (le_trans (hyperfilter_le_cofinite) Nat.cofinite_eq_atTop.le)
  exact tendsto_natCast_atTop_atTop.comp h2

lemma tendsto_inv_p (F : FailSeq) (c : ℝ) : Tendsto (fun n => c / (F.p n : ℝ)) Uf (𝓝 0) :=
  (tendsto_p_atTop F).const_div_atTop c

lemma tendsto_r_div (hG : GoodLimit F) : Tendsto (fun n => (F.r n : ℝ) / F.p n) Uf (𝓝 hG.α) := by
  have h := hG.ratio.sub (tendsto_inv_p F 3)
  simp only [sub_zero] at h
  refine h.congr fun n => ?_
  rw [add_div, add_sub_cancel_right]

/-- Normalized side sizes converge to the masses of the density sets. -/
lemma tendsto_side_card (hG : GoodLimit F) (i : Fin 3) :
    Tendsto (fun n => ((F.p n : ℝ))⁻¹ * (F.X i n).card) Uf
      (𝓝 ((hG.L.μ : Measure Amb) (hG.Cr.D i)).toReal) := by
  have := card_tendsto (ν := (hG.L.μ : Measure Amb).restrict (hG.Cr.D i)) (hG.Cr.weak i)
  simpa [Measure.restrict_apply_univ] using this

lemma measure_core_eq_D (hG : GoodLimit F) (i : Fin 3) :
    (hG.L.μ : Measure Amb) (hG.Cr.core i) = (hG.L.μ : Measure Amb) (hG.Cr.D i) :=
  measure_congr (hG.aeD i).symm

/-- `μ(X_i) = α, α, 1 − 3α`. -/
lemma mass_core (hG : GoodLimit F) :
    ((hG.L.μ : Measure Amb) (hG.Cr.core 0)).toReal = hG.α ∧
    ((hG.L.μ : Measure Amb) (hG.Cr.core 1)).toReal = hG.α ∧
    ((hG.L.μ : Measure Amb) (hG.Cr.core 2)).toReal = 1 - 3 * hG.α := by
  simp only [measure_core_eq_D]
  have conv : ∀ {f : ℕ → ℝ} {a : ℝ}, Tendsto (fun n => f n / F.p n) Uf (𝓝 a) →
      Tendsto (fun n => ((F.p n : ℝ))⁻¹ * f n) Uf (𝓝 a) := fun h =>
    h.congr fun n => by rw [div_eq_inv_mul]
  refine ⟨tendsto_nhds_unique (tendsto_side_card hG 0) (conv hG.sizeA),
    tendsto_nhds_unique (tendsto_side_card hG 1) (conv hG.sizeB),
    tendsto_nhds_unique (tendsto_side_card hG 2) (conv hG.sizeC)⟩

/-! ### Grid preimages of open sets with null frontier -/

/-- The grid preimage of a set. -/
noncomputable def gpre (F : FailSeq) (L : LimitGroup F) (N : Set Amb) (n : ℕ) : Finset (ZMod (F.p n)) :=
  open Classical in (Finset.univ : Finset (ZMod (F.p n))).filter (fun x => L.φ n x ∈ N)

lemma gpre_card (L : LimitGroup F) (N : Set Amb) (n : ℕ) :
    (gpre F L N n).card = gcount (L.φ n) Finset.univ N := by
  classical
  unfold gpre gcount; congr

lemma gpre_inter (L : LimitGroup F) (N : Set Amb) (n : ℕ) (X : Finset (ZMod (F.p n))) :
    (gpre F L N n ∩ X).card = gcount (L.φ n) X N := by
  classical
  unfold gpre gcount
  congr 1; ext x; simp [and_comm]

lemma gcount_mono {p : ℕ} (φ : ZMod p →+ Amb) (S : Finset (ZMod p)) {U V : Set Amb} (h : U ⊆ V) :
    gcount φ S U ≤ gcount φ S V := by
  classical
  unfold gcount
  exact card_le_card (fun x hx => by
    simp only [mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)

/-- `|φ_n⁻¹ N| / p → μ(N)` for open `N` with null frontier. -/
lemma tendsto_gpre (hG : GoodLimit F) {N : Set Amb} (hN : IsOpen N)
    (hfr : (hG.L.μ : Measure Amb) (frontier N) = 0) :
    Tendsto (fun n => ((F.p n : ℝ))⁻¹ * (gpre F hG.L N n).card) Uf
      (𝓝 ((hG.L.μ : Measure Amb) N).toReal) := by
  set μ := (hG.L.μ : Measure Amb)
  have hcl : μ (closure N) = μ N := by
    apply le_antisymm _ (measure_mono subset_closure)
    calc μ (closure N) ≤ μ (N ∪ frontier N) := by
          apply measure_mono; intro x hx
          by_cases h : x ∈ N
          · exact Or.inl h
          · exact Or.inr ⟨hx, by rwa [hN.interior_eq]⟩
      _ ≤ μ N + μ (frontier N) := measure_union_le _ _
      _ = μ N := by rw [hfr, add_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := gcount_open_ge (ν := μ) hG.L.equidist hN (half_pos hε)
  have h2 := gcount_closed_le (ν := μ) hG.L.equidist (isClosed_closure (s := N)) (half_pos hε)
  filter_upwards [h1, h2] with n hn1 hn2
  rw [gpre_card, Real.dist_eq, abs_lt]
  have hmono : (gcount (hG.L.φ n) Finset.univ N : ℝ) ≤ gcount (hG.L.φ n) Finset.univ (closure N) := by
    exact_mod_cast gcount_mono _ _ subset_closure
  have hinv : (0 : ℝ) ≤ ((F.p n : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left hmono hinv
  rw [hcl] at hn2
  constructor <;> linarith

/-- Eventually `|φ_n⁻¹ N Δ X_i| ≤ (μ(N Δ X_i) + ε) p`. -/
lemma symmDiff_gpre_le (hG : GoodLimit F) {N : Set Amb} (hN : IsOpen N)
    (hfr : (hG.L.μ : Measure Amb) (frontier N) = 0) (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Uf, ((F.p n : ℝ))⁻¹ * (symmDiff (gpre F hG.L N n) (F.X i n)).card ≤
      ((hG.L.μ : Measure Amb) (symmDiff N (hG.Cr.core i))).toReal + ε := by
  set μ := (hG.L.μ : Measure Amb)
  have hY := (tendsto_gpre hG hN hfr).eventually
    (gt_mem_nhds (show (μ N).toReal < (μ N).toReal + ε / 4 by linarith))
  have hX := (tendsto_side_card hG i).eventually
    (gt_mem_nhds (show (μ (hG.Cr.D i)).toReal < (μ (hG.Cr.D i)).toReal + ε / 4 by linarith))
  have hI := gcount_open_ge (ν := μ.restrict (hG.Cr.D i)) (hG.Cr.weak i) hN (show 0 < ε / 4 by linarith)
  filter_upwards [hY, hX, hI] with n hn1 hn2 hn3
  rw [Measure.restrict_apply hN.measurableSet] at hn3
  have hsd : (μ (symmDiff N (hG.Cr.core i))).toReal = (μ (symmDiff N (hG.Cr.D i))).toReal := by
    congr 1; exact measure_congr (ae_eq_set_symmDiff .rfl (hG.aeD i).symm)
  rw [hsd, symmDiff_toReal_eq hN.measurableSet (hG.Cr.measD i), card_symmDiff_eq, gpre_inter]
  rw [mul_sub, mul_add]
  have : ((F.p n : ℝ))⁻¹ * (2 * (gcount (hG.L.φ n) (F.X i n) N : ℝ)) =
      2 * (((F.p n : ℝ))⁻¹ * gcount (hG.L.φ n) (F.X i n) N) := by ring
  rw [this]
  linarith

end BridgePlan

end

/-! ## Part `LocalOpt` -/

section

/-!
# Block `Reduce`, item 5.3–5.4: local optimality in measure (corrected statement)

LARGEPRIMES l.824–853, 856–870; paper w5-circle.tex, Prop. `prop:localopt`.

An edit `V i` open in `Amb` and contained in `G` would be empty.
The statement `LocalOptimal hG ρ` quantifies over all
measurable `E i ⊆ Amb` (Borel edits, as in the paper; no `E i ⊆ G` is needed since `μ` is carried by
`G`). It is proved from the conclusion of 5.2 (`GridRadius hG`): compact inner approximations,
thickenings with null frontier that still avoid zero, grid preimages (which avoid zero since the grid
maps are homomorphisms), the portmanteau bounds of `Portmanteau.lean`, and admissibility with smaller
excess eventually, contradicting the grid radius.
-/

open Finset Filter Topology MeasureTheory Metric
open scoped Pointwise ENNReal

namespace BridgePlan

open LowDensity

variable {F : FailSeq}

/-- The primality instances of a failure sequence, as local instances. -/
local instance FailSeq.instFactLO (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

/-- The grid radius bound of 5.2 as a `Prop`. -/
def GridRadius (hG : GoodLimit F) : Prop :=
  ∃ ρ > (0 : ℝ), ∀ᶠ n in Uf, ∀ A' B' C' : Finset (ZMod (F.p n)),
    @Admissible (F.p n) (F.fact n) A' B' C' →
    ((symmDiff A' (F.A n)).card : ℝ) ≤ ρ * F.p n →
    ((symmDiff B' (F.B n)).card : ℝ) ≤ ρ * F.p n →
    ((symmDiff C' (F.C n)).card : ℝ) ≤ ρ * F.p n →
    F.r n ≤ trioR A' B' C'

lemma gridRadius_of_noGridWindows (hG : GoodLimit F) (hW : NoGridWindows hG) : GridRadius hG :=
  grid_radius_of_noGridWindows' hG hW

/-- **Local optimality** (corrected 5.3–5.4): no measurable edit within `ρ` of the cores avoids zero
with `S > 0` and `S + g_i > 0` on the constrained sides. -/
def LocalOptimal (hG : GoodLimit F) (ρ : ℝ) : Prop :=
  ∀ E : Fin 3 → Set Amb, (∀ i, MeasurableSet (E i)) → (0 : Amb) ∉ E 0 + E 1 + E 2 →
    (∀ i, ((hG.L.μ : Measure Amb) (symmDiff (E i) (hG.Cr.core i))).toReal < ρ) →
    let g : Fin 3 → ℝ := fun i =>
      ((hG.L.μ : Measure Amb) (E i)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal
    ¬ (0 < g 0 + g 1 + g 2 ∧ ∀ i, Constrained hG.α i → 0 < g 0 + g 1 + g 2 + g i)

lemma delta_le_one {p : ℕ} [Fact p.Prime] (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

lemma exists_compact_close {μ : Measure Amb} [IsFiniteMeasure μ] {E : Set Amb} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C ⊆ E, IsCompact C ∧ (μ (E \ C)).toReal < δ := by
  obtain ⟨K, hKE, hK, hlt⟩ := hE.exists_isClosed_lt_add (μ := μ) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hδ).ne'
  refine ⟨K, hKE, hK.isCompact, ?_⟩
  have h1 : μ (E \ K) = μ E - μ K := measure_diff hKE hK.measurableSet.nullMeasurableSet (by finiteness)
  have h2 : μ (E \ K) < ENNReal.ofReal δ := by
    rw [h1]; exact ENNReal.sub_lt_of_lt_add (measure_mono hKE) (by rwa [add_comm])
  calc (μ (E \ K)).toReal < (ENNReal.ofReal δ).toReal := ENNReal.toReal_strict_mono (by finiteness) h2
    _ = δ := ENNReal.toReal_ofReal hδ.le

section Main

attribute [local instance] ambMetric

lemma exists_thick_close {μ : Measure Amb} [IsFiniteMeasure μ] {C : Set Amb} (hC : IsCompact C)
    {δ δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁) :
    ∃ r ∈ Set.Ioo (0 : ℝ) δ₁, μ (frontier (thickening r C)) = 0 ∧
      (μ (thickening r C \ C)).toReal < δ := by
  have hlim := tendsto_measure_thickening_of_isClosed (μ := μ) ⟨1, one_pos, measure_ne_top _ _⟩
    hC.isClosed
  have hlt : μ C < μ C + ENNReal.ofReal δ := ENNReal.lt_add_right (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim.eventually (gt_mem_nhds hlt))
  obtain ⟨r, ⟨hr0, hr1⟩, hfr⟩ := exists_null_frontier_thickening μ C (lt_min hu hδ₁)
  refine ⟨r, ⟨hr0, hr1.trans_le (min_le_right _ _)⟩, hfr, ?_⟩
  have hm : μ (thickening r C) < μ C + ENNReal.ofReal δ :=
    hsub ⟨hr0, hr1.trans_le (min_le_left _ _)⟩
  have hCs : C ⊆ thickening r C := self_subset_thickening hr0 C
  have h1 : μ (thickening r C \ C) = μ (thickening r C) - μ C :=
    measure_diff hCs hC.isClosed.measurableSet.nullMeasurableSet (by finiteness)
  have h2 : μ (thickening r C \ C) < ENNReal.ofReal δ := by
    rw [h1]; exact ENNReal.sub_lt_of_lt_add (measure_mono hCs) (by rwa [add_comm])
  calc (μ (thickening r C \ C)).toReal < (ENNReal.ofReal δ).toReal :=
        ENNReal.toReal_strict_mono (by finiteness) h2
    _ = δ := ENNReal.toReal_ofReal hδ.le

/-- **5.3 from 5.2.** -/
theorem localOptimal_of_gridRadius (hG : GoodLimit F) (hR : GridRadius hG) :
    ∃ ρ > (0 : ℝ), LocalOptimal hG ρ := by
  obtain ⟨η, hη, hRη⟩ := hR
  set α := hG.α with hαdef
  have hα := hG.α_range
  obtain ⟨m0, m1, m2⟩ := mass_core hG
  set μ := (hG.L.μ : Measure Amb) with hμ
  -- the radius
  obtain ⟨ρ, hρ, hρη, hρα, hρc⟩ : ∃ ρ > (0 : ℝ), ρ ≤ η / 4 ∧ ρ ≤ α / 8 ∧
      (α < 1 / 4 → 16 * ρ ≤ 1 - 4 * α) := by
    by_cases h : α < 1 / 4
    · refine ⟨min (min (η / 4) (α / 8)) ((1 - 4 * α) / 16), ?_, ?_, ?_, fun _ => ?_⟩
      · exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · have := min_le_right (min (η / 4) (α / 8)) ((1 - 4 * α) / 16); linarith
    · exact ⟨min (η / 4) (α / 8), lt_min (by linarith) (by linarith), min_le_left _ _,
        min_le_right _ _, fun h' => absurd h' h⟩
  refine ⟨ρ, hρ, ?_⟩
  intro E hEm h0 hEρ g ⟨hS, hSi⟩
  set S := g 0 + g 1 + g 2 with hSdef
  have hc0 : 0 < S + g 0 := hSi 0 (Or.inl (by decide))
  have hc1 : 0 < S + g 1 := hSi 1 (Or.inl (by decide))
  -- slack in the strict inequalities and in the radius
  obtain ⟨s0, hs0, hs0S, hs0i⟩ : ∃ s0 > (0 : ℝ), s0 ≤ S ∧ ∀ i, Constrained α i → s0 ≤ S + g i := by
    by_cases h2 : Constrained α 2
    · have hc2 := hSi 2 h2
      refine ⟨min (min S (S + g 2)) (min (S + g 0) (S + g 1)), ?_, ?_, fun i _ => ?_⟩
      · exact lt_min (lt_min hS hc2) (lt_min hc0 hc1)
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · fin_cases i
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
        · exact (min_le_left _ _).trans (min_le_right _ _)
    · refine ⟨min S (min (S + g 0) (S + g 1)), lt_min hS (lt_min hc0 hc1), min_le_left _ _,
        fun i hi => ?_⟩
      fin_cases i
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact absurd hi h2
  set d : Fin 3 → ℝ := fun i => (μ (symmDiff (E i) (hG.Cr.core i))).toReal
  set t0 := Finset.univ.inf' Finset.univ_nonempty (fun i => ρ - d i)
  have ht0 : 0 < t0 := (Finset.lt_inf'_iff _).2 fun i _ => by
    have := hEρ i; simp only [d]; linarith
  have ht0i : ∀ i, d i + t0 ≤ ρ := by
    intro i
    have := Finset.inf'_le (fun i => ρ - d i) (Finset.mem_univ i)
    linarith
  set δ := min (s0 / 16) (t0 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδs : δ ≤ s0 / 16 := min_le_left _ _
  have hδt : δ ≤ t0 / 4 := min_le_right _ _
  -- compact inner approximations
  have hcpt := fun i => exists_compact_close (μ := μ) (hEm i) hδ
  choose C hCE hCc hCδ using hcpt
  have h0C : (0 : Amb) ∉ C 0 + C 1 + C 2 := fun h =>
    h0 (Set.add_subset_add (Set.add_subset_add (hCE 0) (hCE 1)) (hCE 2) h)
  obtain ⟨δ₁, hδ₁, hthick⟩ := thickening_avoid hCc h0C
  -- thickenings with null frontier
  have hth := fun i => exists_thick_close (μ := μ) (hCc i) hδ hδ₁
  choose r hr hrfr hrδ using hth
  set N : Fin 3 → Set Amb := fun i => thickening (r i) (C i) with hNdef
  have hNo : ∀ i, IsOpen (N i) := fun i => isOpen_thickening
  have hCN : ∀ i, C i ⊆ N i := fun i => self_subset_thickening (hr i).1 _
  have h0N : (0 : Amb) ∉ N 0 + N 1 + N 2 := hthick r (fun i => (hr i).2.le)
  -- the new gains
  have hNE : ∀ i, |(μ (N i)).toReal - (μ (E i)).toReal| ≤ δ := by
    intro i
    have hCm := (hCc i).isClosed.measurableSet
    have e1 : (μ (N i)).toReal = (μ (C i)).toReal + (μ (N i \ C i)).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union Set.disjoint_sdiff_right ((hNo i).measurableSet.diff hCm),
        Set.union_diff_cancel (hCN i)]
    have e2 : (μ (E i)).toReal = (μ (C i)).toReal + (μ (E i \ C i)).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union Set.disjoint_sdiff_right ((hEm i).diff hCm),
        Set.union_diff_cancel (hCE i)]
    rw [e1, e2, abs_le]
    have := hCδ i; have := hrδ i
    constructor <;> nlinarith [ENNReal.toReal_nonneg (a := μ (N i \ C i)),
      ENNReal.toReal_nonneg (a := μ (E i \ C i))]
  have hNcore : ∀ i, (μ (symmDiff (N i) (hG.Cr.core i))).toReal ≤ d i + 2 * δ := by
    intro i
    have h1 : μ (symmDiff (N i) (hG.Cr.core i)) ≤
        μ (symmDiff (N i) (E i)) + μ (symmDiff (E i) (hG.Cr.core i)) := measure_symmDiff_le _ _ _
    have h2 : μ (symmDiff (N i) (E i)) ≤ μ (N i \ C i) + μ (E i \ C i) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro x (⟨hxN, hxE⟩ | ⟨hxE, hxN⟩)
      · exact Or.inl ⟨hxN, fun hc => hxE (hCE i hc)⟩
      · exact Or.inr ⟨hxE, fun hc => hxN (hCN i hc)⟩
    have h3 := ENNReal.toReal_mono (by finiteness) (h1.trans (add_le_add h2 le_rfl))
    rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3
    have := hCδ i; have := hrδ i
    simp only [d]; linarith
  set m : Fin 3 → ℝ := fun i => (μ (hG.Cr.core i)).toReal
  set g' : Fin 3 → ℝ := fun i => (μ (N i)).toReal - m i
  have hgg : ∀ i, |g' i - g i| ≤ δ := by
    intro i; have := hNE i; simp only [g', g, m]
    rwa [show (μ (N i)).toReal - (μ (hG.Cr.core i)).toReal -
      ((μ (E i)).toReal - (μ (hG.Cr.core i)).toReal) = (μ (N i)).toReal - (μ (E i)).toReal by ring]
  have hg'abs : ∀ i, |g' i| < ρ := by
    intro i
    have := abs_toReal_sub_le_symmDiff (μ := μ) (N i) (hG.Cr.core i)
    have := hNcore i; have := ht0i i
    simp only [g', m]; linarith
  set S' := g' 0 + g' 1 + g' 2 with hS'def
  have hgb := fun i => abs_le.1 (hgg i)
  have hS' : 0 < S' := by
    obtain ⟨a0, b0⟩ := hgb 0; obtain ⟨a1, b1⟩ := hgb 1; obtain ⟨a2, b2⟩ := hgb 2
    simp only [hS'def]; linarith
  have hS'i : ∀ i, Constrained α i → 0 < S' + g' i := by
    intro i hi
    have := hs0i i hi
    obtain ⟨a0, b0⟩ := hgb 0; obtain ⟨a1, b1⟩ := hgb 1; obtain ⟨a2, b2⟩ := hgb 2
    obtain ⟨ai, bi⟩ := hgb i
    simp only [hS'def]; linarith
  have hS'abs : |S'| < 3 * ρ := by
    have h0' := abs_lt.1 (hg'abs 0); have h1' := abs_lt.1 (hg'abs 1); have h2' := abs_lt.1 (hg'abs 2)
    rw [abs_lt]; constructor <;> linarith
  -- the masses of the new sets
  have hmsum : m 0 + m 1 + m 2 = 1 - α := by simp only [m]; rw [m0, m1, m2]; ring
  have hNm : ∀ i, (μ (N i)).toReal = m i + g' i := fun i => by simp only [g']; ring
  -- grid preimages
  set Y : Fin 3 → (n : ℕ) → Finset (ZMod (F.p n)) := fun i n => gpre F hG.L (N i) n
  have hY : ∀ i, Tendsto (fun n => ((F.p n : ℝ))⁻¹ * (Y i n).card) Uf (𝓝 (μ (N i)).toReal) :=
    fun i => tendsto_gpre hG (hNo i) (hrfr i)
  set r' : (n : ℕ) → ℤ := fun n => trioR (Y 0 n) (Y 1 n) (Y 2 n)
  have hr'eq : ∀ n, ((F.p n : ℝ))⁻¹ * (r' n : ℝ) = 1 - (((F.p n : ℝ))⁻¹ * (Y 0 n).card +
      ((F.p n : ℝ))⁻¹ * (Y 1 n).card + ((F.p n : ℝ))⁻¹ * (Y 2 n).card) := by
    intro n
    have hp : (F.p n : ℝ) ≠ 0 := by exact_mod_cast (F.fact n).out.ne_zero
    simp only [r', trioR]; push_cast; field_simp; ring
  have hr'lim : Tendsto (fun n => ((F.p n : ℝ))⁻¹ * (r' n : ℝ)) Uf (𝓝 (α - S')) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (((hY 0).add (hY 1)).add (hY 2))
    rw [hNm 0, hNm 1, hNm 2] at h
    have e : 1 - (m 0 + g' 0 + (m 1 + g' 1) + (m 2 + g' 2)) = α - S' := by
      simp only [hS'def]; linarith [hmsum]
    rw [e] at h
    exact h.congr fun n => (hr'eq n).symm
  have hrlim : Tendsto (fun n => ((F.p n : ℝ))⁻¹ * (F.r n : ℝ)) Uf (𝓝 α) :=
    (tendsto_r_div hG).congr fun n => by rw [div_eq_inv_mul]
  -- eventual facts
  have E1 : ∀ᶠ n in Uf, ((F.p n : ℝ))⁻¹ * (r' n : ℝ) < ((F.p n : ℝ))⁻¹ * (F.r n : ℝ) :=
    hr'lim.eventually_lt hrlim (by linarith)
  have E3 : ∀ᶠ n in Uf, 0 < ((F.p n : ℝ))⁻¹ * (r' n : ℝ) := by
    have : 0 < α - S' := by have := (abs_lt.1 hS'abs).2; linarith
    exact hr'lim.eventually (lt_mem_nhds this)
  have E2 : ∀ i, ∀ᶠ n in Uf, ((F.p n : ℝ))⁻¹ * (r' n : ℝ) + 4 / F.p n <
      ((F.p n : ℝ))⁻¹ * (Y i n).card := by
    intro i
    have hlt : α - S' + 0 < (μ (N i)).toReal := by
      rw [hNm i, add_zero]
      by_cases hi : Constrained α i
      · have hmi : m i = α := by
          fin_cases i
          · exact m0
          · exact m1
          · rcases hi with hi | hi
            · exact absurd rfl hi
            · show (μ (hG.Cr.core 2)).toReal = α
              rw [m2]; linarith [hi, hαdef]
        have := hS'i i hi; rw [hmi]; linarith
      · have hi2 : i = 2 := by
          fin_cases i
          · exact absurd (Or.inl (by decide)) hi
          · exact absurd (Or.inl (by decide)) hi
          · rfl
        have hα4 : α < 1 / 4 := by
          rcases lt_or_eq_of_le hα.2 with h | h
          · exact h
          · exact absurd (Or.inr h) hi
        subst hi2
        have := hρc hα4
        have := abs_lt.1 (hg'abs 2); have := abs_lt.1 hS'abs
        simp only [m] at *; rw [m2]; linarith
    exact (hr'lim.add (tendsto_inv_p F 4)).eventually_lt (hY i) hlt
  have E4 : ∀ i, ∀ᶠ n in Uf, ((F.p n : ℝ))⁻¹ * (symmDiff (Y i n) (F.X i n)).card ≤ η / 2 := by
    intro i
    filter_upwards [symmDiff_gpre_le hG (hNo i) (hrfr i) i (show 0 < η / 4 by linarith)] with n hn
    have := hNcore i; have := ht0i i
    simp only [d] at *
    linarith
  obtain ⟨n, h1, h3, h20, h21, h22, h40, h41, h42, hRn⟩ :=
    (E1.and (E3.and ((E2 0).and ((E2 1).and ((E2 2).and ((E4 0).and ((E4 1).and
      ((E4 2).and hRη)))))))).exists
  -- the trio at index `n`
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  have hpinv : (0 : ℝ) < ((F.p n : ℝ))⁻¹ := inv_pos.2 hp
  have hr'pos : (0 : ℝ) < r' n := by
    by_contra hc; push Not at hc; nlinarith
  have hsize : ∀ i, (r' n : ℝ) + 4 < (Y i n).card := by
    intro i
    have key : ∀ x : ℝ, ((F.p n : ℝ))⁻¹ * (r' n : ℝ) + 4 / F.p n < ((F.p n : ℝ))⁻¹ * x →
        (r' n : ℝ) + 4 < x := by
      intro x hx
      have : ((F.p n : ℝ))⁻¹ * ((r' n : ℝ) + 4) < ((F.p n : ℝ))⁻¹ * x := by
        have e : ((F.p n : ℝ))⁻¹ * ((r' n : ℝ) + 4) = ((F.p n : ℝ))⁻¹ * (r' n : ℝ) + 4 / F.p n := by
          ring
        rw [e]; exact hx
      exact lt_of_mul_lt_mul_left this hpinv.le
    fin_cases i
    · exact key _ h20
    · exact key _ h21
    · exact key _ h22
  have hsd : ∀ i, ((symmDiff (Y i n) (F.X i n)).card : ℝ) ≤ η * F.p n := by
    intro i
    have key : ∀ x : ℝ, ((F.p n : ℝ))⁻¹ * x ≤ η / 2 → x ≤ η * F.p n := by
      intro x hx
      have := (inv_mul_le_iff₀ hp).1 hx
      have hx0 : 0 ≤ η / 2 * F.p n := by positivity
      nlinarith
    fin_cases i
    · exact key _ h40
    · exact key _ h41
    · exact key _ h42
  have hcardpos : ∀ i, (Y i n).Nonempty := by
    intro i
    rw [← card_pos]
    have := hsize i
    exact_mod_cast (show (0 : ℝ) < (Y i n).card by linarith)
  have hadm : Admissible (Y 0 n) (Y 1 n) (Y 2 n) := by
    refine ⟨hcardpos 0, hcardpos 1, hcardpos 2, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb c hc hsum
      simp only [Y, gpre, mem_filter, mem_univ, true_and] at ha hb hc
      apply h0N
      have : hG.L.φ n a + hG.L.φ n b + hG.L.φ n c = 0 := by
        rw [← map_add, ← map_add, hsum, map_zero]
      exact this ▸ Set.add_mem_add (Set.add_mem_add ha hb) hc
    all_goals
      have hd := delta_le_one (p := F.p n) (r' n)
    · have hs := hsize 0; have hdd := hd (Y 0 n) (Y 1 n) (Y 2 n)
      have h' : ((r' n : ℤ) : ℝ) + 4 < ((Y 0 n).card : ℤ) := by exact_mod_cast hs
      have : (r' n : ℤ) + 4 < (Y 0 n).card := by exact_mod_cast h'
      simp only [r'] at *; omega
    · have hs := hsize 1; have hdd := hd (Y 1 n) (Y 0 n) (Y 2 n)
      have h' : ((r' n : ℤ) : ℝ) + 4 < ((Y 1 n).card : ℤ) := by exact_mod_cast hs
      have : (r' n : ℤ) + 4 < (Y 1 n).card := by exact_mod_cast h'
      simp only [r'] at *; omega
    · have hs := hsize 2; have hdd := hd (Y 2 n) (Y 0 n) (Y 1 n)
      have h' : ((r' n : ℤ) : ℝ) + 4 < ((Y 2 n).card : ℤ) := by exact_mod_cast hs
      have : (r' n : ℤ) + 4 < (Y 2 n).card := by exact_mod_cast h'
      simp only [r'] at *; omega
  have hle := hRn (Y 0 n) (Y 1 n) (Y 2 n) hadm (hsd 0) (hsd 1) (hsd 2)
  have hle' : (F.r n : ℝ) ≤ (r' n : ℝ) := by exact_mod_cast hle
  have := mul_le_mul_of_nonneg_left hle' hpinv.le
  linarith

end Main

end BridgePlan

end

/-! ## Part `ClosedSums` -/

section

/-!
# Block `Reduce`, item 5.3 (second half): closed sums

`X_i + X_j = G ∖ (−O_k)` for every permutation `(i, j, k)`, from local optimality
(LARGEPRIMES l.845–852; paper w5-circle.tex, Cor. `cor:closedsums`). This follows from `LocalOptimal hG ρ` and the
data of `GoodLimit`.

Facts about the limit used on the way: cores lie in `G` and are closed; `O_i ⊆ X_i ⊆ cl O_i`;
`μ(X_i ∖ O_i) = 0`; the open cores avoid zero (from the trace identities); a nonempty relatively open
subset of `G` has positive Haar measure (compactness and invariance); Haar has no atoms on `G`
(`G` is connected and not a point, since the cores have mass strictly between `0` and `1`).
-/

open Finset Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace BridgePlan

open LowDensity

variable {F : FailSeq}

section Facts

variable (hG : GoodLimit F)

local notation "μH" => (hG.L.μ : Measure Amb)
local notation "G" => (hG.L.G : Set Amb)

lemma G_mem_ae : G ∈ ae μH := by
  rw [mem_ae_iff]; exact hG.L.carried

lemma core_subset_G (i : Fin 3) : hG.Cr.core i ⊆ G :=
  Measure.support_subset_of_isClosed hG.L.closed (ae_restrict_of_ae (G_mem_ae hG))

lemma isClosed_core (i : Fin 3) : IsClosed (hG.Cr.core i) := Measure.isClosed_support

lemma isCompact_core (i : Fin 3) : IsCompact (hG.Cr.core i) := (isClosed_core hG i).isCompact

lemma openCore_sub_core (i : Fin 3) : hG.Cr.openCore i ⊆ hG.Cr.core i := by
  rw [← hG.openCore_eq i]
  rintro _ ⟨x, hx, rfl⟩
  exact (interior_subset hx : x ∈ rel hG.L.G (hG.Cr.core i))

lemma openCore_subset_G (i : Fin 3) : hG.Cr.openCore i ⊆ G :=
  (openCore_sub_core hG i).trans (core_subset_G hG i)

/-- `O_i = G ∩ W` with `W` open. -/
lemma openCore_eq_inter (i : Fin 3) :
    ∃ W : Set Amb, IsOpen W ∧ hG.Cr.openCore i = G ∩ W := by
  refine ⟨((hG.L.μ : Measure Amb).restrict ((hG.L.G : Set Amb) \ hG.Cr.D i)).supportᶜ,
    Measure.isOpen_compl_support, ?_⟩
  rfl

lemma measurableSet_openCore (i : Fin 3) : MeasurableSet (hG.Cr.openCore i) := by
  obtain ⟨W, hW, he⟩ := openCore_eq_inter hG i
  rw [he]; exact hG.L.closed.measurableSet.inter hW.measurableSet

lemma core_subset_closure_openCore (i : Fin 3) : hG.Cr.core i ⊆ closure (hG.Cr.openCore i) := by
  intro x hx
  have hxG := core_subset_G hG i hx
  have h1 : (⟨x, hxG⟩ : hG.L.G) ∈ rel hG.L.G (hG.Cr.core i) := hx
  rw [← hG.regular i] at h1
  have h2 := image_closure_subset_closure_image continuous_subtype_val ⟨_, h1, rfl⟩
  rwa [hG.openCore_eq i] at h2

lemma core_diff_openCore_subset (i : Fin 3) :
    hG.Cr.core i \ hG.Cr.openCore i ⊆ Subtype.val '' frontier (rel hG.L.G (hG.Cr.core i)) := by
  rintro x ⟨hx, hxo⟩
  have hxG := core_subset_G hG i hx
  refine ⟨⟨x, hxG⟩, ⟨?_, fun hint => hxo ?_⟩, rfl⟩
  · exact subset_closure hx
  · rw [← hG.openCore_eq i]; exact ⟨_, hint, rfl⟩

lemma measure_core_diff (i : Fin 3) : μH (hG.Cr.core i \ hG.Cr.openCore i) = 0 :=
  measure_mono_null (core_diff_openCore_subset hG i) (hG.nullFrontier i)

lemma measure_openCore (i : Fin 3) : μH (hG.Cr.openCore i) = μH (hG.Cr.core i) := by
  apply le_antisymm (measure_mono (openCore_sub_core hG i))
  calc μH (hG.Cr.core i) ≤ μH (hG.Cr.openCore i ∪ (hG.Cr.core i \ hG.Cr.openCore i)) :=
        measure_mono fun x hx => by
          by_cases h : x ∈ hG.Cr.openCore i
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ μH (hG.Cr.openCore i) + μH (hG.Cr.core i \ hG.Cr.openCore i) := measure_union_le _ _
      _ = μH (hG.Cr.openCore i) := by rw [measure_core_diff, add_zero]

/-- The open cores avoid zero (from the trace identities). -/
lemma openCore_avoid {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {a b c : Amb}
    (ha : a ∈ hG.Cr.openCore i) (hb : b ∈ hG.Cr.openCore j) (hc : c ∈ hG.Cr.openCore k) :
    a + b + c ≠ 0 := by
  intro h
  have hK : a ∈ hG.Cr.K i := hG.coreSubTrace i (openCore_sub_core hG i ha)
  have hmem := hG.traceSub i j k hij hjk hik (Set.add_mem_add hK hb)
  apply hmem.2
  have : a + b = -c := eq_neg_of_add_eq_zero_left h
  rw [this, Set.neg_mem_neg]
  exact openCore_sub_core hG k hc

/-- Haar measure of a translate inside `G`. -/
lemma measure_preimage_add_G {t : Amb} (ht : t ∈ hG.L.G) {S : Set Amb} (hS : MeasurableSet S) :
    μH ((fun y => y + t) ⁻¹' S) = μH S := by
  have := congrArg (fun ν : Measure Amb => ν S) (hG.L.invariant t ht)
  rwa [Measure.map_apply (measurable_add_const t) hS] at this

/-- A nonempty relatively open subset of `G` has positive measure. -/
lemma measure_pos_of_open {U : Set Amb} (hU : IsOpen U) (hne : (U ∩ G).Nonempty) :
    0 < μH (U ∩ G) := by
  obtain ⟨x, hxU, hxG⟩ := hne
  by_contra h0
  have h0' : μH (U ∩ G) = 0 := by simpa using h0
  -- cover `G` by translates `V g = U + (g - x)`
  have hcover : G ⊆ ⋃ g ∈ G, (fun y => y + (x - g)) ⁻¹' U := by
    intro g hg
    exact Set.mem_biUnion hg (by simp [hxU])
  obtain ⟨T₀, hTG₀, hTfin, hT₀⟩ := (hG.L.closed.isCompact).elim_finite_subcover_image
    (fun g _ => (continuous_id.add continuous_const).isOpen_preimage U hU) hcover
  set T := hTfin.toFinset
  have hTG : ∀ g ∈ T, g ∈ hG.L.G := fun g hg => hTG₀ (hTfin.mem_toFinset.1 hg)
  have hT : ∀ y ∈ G, ∃ g ∈ T, y ∈ (fun y => y + (x - g)) ⁻¹' U := by
    intro y hy
    obtain ⟨g, hg, hyg⟩ := Set.mem_iUnion₂.1 (hT₀ hy)
    exact ⟨g, hTfin.mem_toFinset.2 hg, hyg⟩
  have hnull : ∀ g ∈ T, μH ((fun y => y + (x - g)) ⁻¹' U ∩ G) = 0 := by
    intro g hg
    have hxg : x - g ∈ hG.L.G := hG.L.G.sub_mem hxG (hTG g hg)
    have e : (fun y => y + (x - g)) ⁻¹' U ∩ G = (fun y => y + (x - g)) ⁻¹' (U ∩ G) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hG.L.G.add_mem h2 hxg⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := hG.L.G.sub_mem h2 hxg
        simpa using this
    rw [e, measure_preimage_add_G hG hxg (hU.measurableSet.inter hG.L.closed.measurableSet), h0']
  have hG1 : μH G = 1 := by
    rw [measure_congr (ae_eq_univ.2 hG.L.carried), measure_univ]
  have hle : μH G ≤ ∑ g ∈ T, μH ((fun y => y + (x - g)) ⁻¹' U ∩ G) := by
    calc μH G ≤ μH (⋃ g ∈ T, ((fun y => y + (x - g)) ⁻¹' U ∩ G)) := by
          apply measure_mono
          intro y hy
          obtain ⟨g, hg, hyg⟩ := hT y hy
          exact Set.mem_iUnion₂.2 ⟨g, hg, hyg, hy⟩
      _ ≤ ∑ g ∈ T, μH ((fun y => y + (x - g)) ⁻¹' U ∩ G) := measure_biUnion_finset_le _ _
  rw [Finset.sum_eq_zero hnull, hG1] at hle
  exact one_ne_zero (le_antisymm hle (by simp))

/-- Haar measure on `G` has no atoms. -/
lemma measure_singleton_eq_zero (x : Amb) : μH {x} = 0 := by
  by_cases hxG : x ∈ hG.L.G
  swap
  · exact measure_mono_null (Set.singleton_subset_iff.2 hxG) hG.L.carried
  by_contra hc
  set c := μH {x}
  have hcpos : 0 < c := pos_iff_ne_zero.2 hc
  have hall : ∀ y ∈ hG.L.G, μH {y} = c := by
    intro y hy
    have hxy : x - y ∈ hG.L.G := hG.L.G.sub_mem hxG hy
    have e : (fun z => z + (x - y)) ⁻¹' {x} = {y} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
      · rintro rfl; abel
    rw [← e, measure_preimage_add_G hG hxy (measurableSet_singleton x)]
  -- `G` is finite
  have hfin : (hG.L.G : Set Amb).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 hc)
    obtain ⟨s, hsG, hs⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have hμs : μH (s : Set Amb) = n * c := by
      rw [← MeasureTheory.sum_measure_singleton (μ := μH) (s := s), Finset.sum_congr rfl
        (fun y hy => hall y (hsG hy)), Finset.sum_const, hs, nsmul_eq_mul]
    have hle : μH (s : Set Amb) ≤ 1 := prob_le_one
    rw [hμs] at hle
    have : (n : ℝ≥0∞) ≤ c⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le]; exact hle
    exact absurd hn (not_lt.2 this)
  -- a finite connected subset of a T1 space is a point
  have hsub : (hG.L.G : Set Amb).Subsingleton := by
    have : Finite hG.L.G := hfin.to_subtype
    have : ConnectedSpace hG.L.G := isConnected_iff_connectedSpace.1 hG.L.connected
    intro a ha b hb
    have := (isPreconnected_univ (α := hG.L.G)).subsingleton (Set.mem_univ ⟨a, ha⟩) (Set.mem_univ ⟨b, hb⟩)
    exact congrArg Subtype.val this
  have hG0 : (hG.L.G : Set Amb) = {0} := hsub.eq_singleton_of_mem hG.L.G.zero_mem
  -- then the mass of the first core is `0` or `1`
  have hα := hG.α_range
  have hm0 := (mass_core hG).1
  have hsub0 : hG.Cr.core 0 ⊆ {0} := hG0 ▸ core_subset_G hG 0
  rcases Set.subset_singleton_iff_eq.1 hsub0 with h | h
  · rw [h, measure_empty, ENNReal.toReal_zero] at hm0; linarith
  · have h1 : μH {0} = 1 := by
      rw [← hG0, measure_congr (ae_eq_univ.2 hG.L.carried), measure_univ]
    rw [h, h1, ENNReal.toReal_one] at hm0; linarith

/-- Small open neighbourhoods. -/
lemma exists_open_small (x : Amb) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ V, IsOpen V ∧ x ∈ V ∧ μH V < ε := by
  obtain ⟨V, hxV, hV, hμV⟩ := Set.exists_isOpen_lt_of_lt (μ := μH) {x} ε
    (by rw [measure_singleton_eq_zero hG]; exact hε)
  exact ⟨V, hV, hxV rfl, hμV⟩

end Facts

/-! ### The closed sums -/

lemma avoid_union {P Q R B : Set Amb} (h : (0 : Amb) ∉ P + Q + R) (hB : Disjoint B (-(Q + R))) :
    (0 : Amb) ∉ (P ∪ B) + Q + R := by
  rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, hsum⟩
  rcases ha with ha | ha
  · exact h ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, hsum⟩
  · apply Set.disjoint_left.1 hB ha
    have hsum' : a + b + c = 0 := hsum
    have : a = -(b + c) := by rw [← sub_eq_zero, ← hsum']; abel
    rw [this, Set.neg_mem_neg]; exact Set.add_mem_add hb hc

/-- **Closed sums, the easy inclusion.** -/
lemma core_add_core_subset (hG : GoodLimit F) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    hG.Cr.core i + hG.Cr.core j ⊆ (hG.L.G : Set Amb) \ (-(hG.Cr.openCore k)) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine ⟨hG.L.G.add_mem (core_subset_G hG i hx) (core_subset_G hG j hy), fun hneg => ?_⟩
  obtain ⟨W, hW, hWe⟩ := openCore_eq_inter hG k
  have hneg' : -(x + y) ∈ hG.Cr.openCore k := by simpa using hneg
  rw [hWe] at hneg'
  have hopen : IsOpen ((fun q : Amb × Amb => -(q.1 + q.2)) ⁻¹' W) :=
    (by fun_prop : Continuous fun q : Amb × Amb => -(q.1 + q.2)).isOpen_preimage W hW
  have hcl : ((x, y) : Amb × Amb) ∈ closure (hG.Cr.openCore i ×ˢ hG.Cr.openCore j) := by
    rw [closure_prod_eq]
    exact ⟨core_subset_closure_openCore hG i hx, core_subset_closure_openCore hG j hy⟩
  obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := mem_closure_iff.1 hcl _ hopen hneg'.2
  have hc : -(a + b) ∈ hG.Cr.openCore k := by
    rw [hWe]
    exact ⟨hG.L.G.neg_mem (hG.L.G.add_mem (openCore_subset_G hG i ha) (openCore_subset_G hG j hb)),
      hab⟩
  exact openCore_avoid hG hij hjk hik ha hb hc (by abel)

lemma sum_perm3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> abel

/-- **Closed sums** (5.3, second conjunct of `local_optimality`), from local optimality. -/
theorem closed_sums (hG : GoodLimit F) {ρ : ℝ} (hρ : 0 < ρ) (hLO : LocalOptimal hG ρ)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    hG.Cr.core i + hG.Cr.core j = (hG.L.G : Set Amb) \ (-(hG.Cr.openCore k)) := by
  apply le_antisymm (core_add_core_subset hG hij hjk hik)
  set μ := (hG.L.μ : Measure Amb) with hμ
  set G := (hG.L.G : Set Amb)
  set T := hG.Cr.core i + hG.Cr.core j with hTdef
  have hTc : IsClosed (-T) := ((isCompact_core hG i).add (isCompact_core hG j)).isClosed.neg
  -- Step A: `G ∖ X_k ⊆ −T`
  have stepA : G \ hG.Cr.core k ⊆ -T := by
    rintro w ⟨hwG, hwk⟩
    by_contra hwT
    set U := (hG.Cr.core k ∪ -T)ᶜ
    have hU : IsOpen U := ((isClosed_core hG k).union hTc).isOpen_compl
    obtain ⟨V, hV, hwV, hμV⟩ := exists_open_small hG w (ENNReal.ofReal_pos.2 hρ)
    set B := (U ∩ V) ∩ G
    have hBm : MeasurableSet B := (hU.inter hV).measurableSet.inter hG.L.closed.measurableSet
    have hBpos : 0 < μ B :=
      measure_pos_of_open hG (hU.inter hV) ⟨w, ⟨by simp [U, hwk, hwT], hwV⟩, hwG⟩
    have hBlt : μ B < ENNReal.ofReal ρ :=
      (measure_mono (Set.inter_subset_left.trans Set.inter_subset_right)).trans_lt hμV
    have hBk : Disjoint B (hG.Cr.core k) := by
      rw [Set.disjoint_left]; intro x hx hxk; exact hx.1.1 (Or.inl hxk)
    have hBT : Disjoint B (-T) := by
      rw [Set.disjoint_left]; intro x hx hxT; exact hx.1.1 (Or.inr hxT)
    classical
    set E : Fin 3 → Set Amb := fun l => if l = k then hG.Cr.openCore k ∪ B else hG.Cr.openCore l
    have hEk : E k = hG.Cr.openCore k ∪ B := by simp [E]
    have hEl : ∀ l, l ≠ k → E l = hG.Cr.openCore l := fun l hl => by simp [E, hl]
    have hEm : ∀ l, MeasurableSet (E l) := by
      intro l; by_cases hl : l = k
      · subst hl; rw [hEk]; exact (measurableSet_openCore hG l).union hBm
      · rw [hEl l hl]; exact measurableSet_openCore hG l
    -- avoidance
    have havoid : ∀ a : Fin 3 → Amb, (∀ l, a l ∈ E l) → a 0 + a 1 + a 2 ≠ 0 := by
      intro a ha hsum
      rw [sum_perm3 a hij hjk hik] at hsum
      have hai : a i ∈ hG.Cr.openCore i := by rw [← hEl i hik]; exact ha i
      have haj : a j ∈ hG.Cr.openCore j := by rw [← hEl j hjk]; exact ha j
      have hak := ha k
      rw [hEk] at hak
      rcases hak with hak | hak
      · exact openCore_avoid hG hij hjk hik hai haj hak hsum
      · apply Set.disjoint_left.1 hBT hak
        have : a k = -(a i + a j) := by rw [← sub_eq_zero, ← hsum]; abel
        rw [this, Set.neg_mem_neg]
        exact Set.add_mem_add (openCore_sub_core hG i hai) (openCore_sub_core hG j haj)
    have h0 : (0 : Amb) ∉ E 0 + E 1 + E 2 := by
      rintro ⟨_, ⟨a0, h0', a1, h1', rfl⟩, a2, h2', hs⟩
      exact havoid ![a0, a1, a2] (fun l => by fin_cases l <;> assumption) hs
    -- distances
    have hdist : ∀ l, (μ (symmDiff (E l) (hG.Cr.core l))).toReal < ρ := by
      intro l
      have hle : μ (symmDiff (E l) (hG.Cr.core l)) ≤ μ B := by
        calc μ (symmDiff (E l) (hG.Cr.core l))
            ≤ μ ((hG.Cr.core l \ hG.Cr.openCore l) ∪ B) := by
              apply measure_mono
              by_cases hl : l = k
              · subst hl; rw [hEk]
                rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
                · rcases hx1 with hx1 | hx1
                  · exact absurd (openCore_sub_core hG l hx1) hx2
                  · exact Or.inr hx1
                · exact Or.inl ⟨hx1, fun h => hx2 (Or.inl h)⟩
              · rw [hEl l hl]
                rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
                · exact absurd (openCore_sub_core hG l hx1) hx2
                · exact Or.inl ⟨hx1, hx2⟩
          _ ≤ μ (hG.Cr.core l \ hG.Cr.openCore l) + μ B := measure_union_le _ _
          _ = μ B := by rw [measure_core_diff hG l, zero_add]
      have := (hle.trans_lt hBlt)
      calc (μ (symmDiff (E l) (hG.Cr.core l))).toReal < (ENNReal.ofReal ρ).toReal :=
            ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top this
        _ = ρ := ENNReal.toReal_ofReal hρ.le
    -- gains
    have hgl : ∀ l, l ≠ k → (μ (E l)).toReal - (μ (hG.Cr.core l)).toReal = 0 := by
      intro l hl; rw [hEl l hl, measure_openCore hG l, sub_self]
    have hgk : (μ (E k)).toReal - (μ (hG.Cr.core k)).toReal = (μ B).toReal := by
      rw [hEk, measure_union (Set.disjoint_of_subset_left (openCore_sub_core hG k)
        hBk.symm) hBm, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_openCore hG k]
      ring
    have hBr : 0 < (μ B).toReal := ENNReal.toReal_pos hBpos.ne' (measure_ne_top _ _)
    apply hLO E hEm h0 hdist
    set g : Fin 3 → ℝ := fun l => (μ (E l)).toReal - (μ (hG.Cr.core l)).toReal
    have hS : g 0 + g 1 + g 2 = (μ B).toReal := by
      rw [sum_perm3 g hij hjk hik]
      simp only [g]; rw [hgl i hik, hgl j hjk, hgk]; ring
    have hgnn : ∀ l, 0 ≤ g l := by
      intro l; by_cases hl : l = k
      · subst hl; simp only [g]; rw [hgk]; exact hBr.le
      · simp only [g]; rw [hgl l hl]
    refine ⟨?_, fun l _ => ?_⟩
    · show 0 < g 0 + g 1 + g 2
      rw [hS]; exact hBr
    · show 0 < g 0 + g 1 + g 2 + g l
      rw [hS]; linarith [hgnn l]
  -- Step B: `G ∖ O_k ⊆ −T`
  have stepB : G \ hG.Cr.openCore k ⊆ -T := by
    rintro y ⟨hyG, hyo⟩
    by_cases hyk : y ∈ hG.Cr.core k
    swap
    · exact stepA ⟨hyG, hyk⟩
    have hnint : (⟨y, hyG⟩ : hG.L.G) ∉ interior (rel hG.L.G (hG.Cr.core k)) := by
      intro h; apply hyo; rw [← hG.openCore_eq k]; exact ⟨_, h, rfl⟩
    have hcl : (⟨y, hyG⟩ : hG.L.G) ∈ closure (rel hG.L.G (hG.Cr.core k))ᶜ := by
      rw [closure_compl]; exact hnint
    have h2 := image_closure_subset_closure_image continuous_subtype_val ⟨_, hcl, rfl⟩
    have hsub : Subtype.val '' (rel hG.L.G (hG.Cr.core k))ᶜ ⊆ -T := by
      rintro _ ⟨z, hz, rfl⟩; exact stepA ⟨z.2, hz⟩
    exact closure_minimal hsub hTc h2
  -- conclusion
  rintro w ⟨hwG, hwo⟩
  have : -w ∈ -T := stepB ⟨hG.L.G.neg_mem hwG, fun h => hwo (by simpa using h)⟩
  simpa using this

end BridgePlan

end

/-! ## Part `Transport` -/

section

/-!
# Block `Reduce`, 5.9: transport of the limit to the circle

Given a continuous character `χ : Amb → 𝕋` that is bijective from `G` onto `𝕋` (the output of
5.7–5.8, `limit_is_circle`): `χ` restricted to `G` is a homeomorphism (`χhomeo`), it carries `μ` to
Lebesgue measure (`map_chi_eq_volume`, by uniqueness of Haar measure on the compact group `𝕋`), and
it carries interiors, complements and sums of subsets of `G` to those of their images.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise ENNReal

namespace BridgePlan

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb UnitAddCircle}
  (hχ : BijOn χ hG.L.G univ)

include hχ

instance : CompactSpace hG.L.G := isCompact_iff_compactSpace.1 hG.L.closed.isCompact

/-- `χ` restricted to `G`, as a homeomorphism onto the circle. -/
noncomputable def χhomeo : hG.L.G ≃ₜ UnitAddCircle :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (fun x : hG.L.G => χ x)
      ⟨fun a b h => Subtype.ext (hχ.injOn a.2 b.2 h),
       fun y => by obtain ⟨x, hx, hxy⟩ := hχ.surjOn (mem_univ y); exact ⟨⟨x, hx⟩, hxy⟩⟩)
    (χ.continuous.comp continuous_subtype_val)

lemma χhomeo_apply (x : hG.L.G) : χhomeo hG hχ x = χ x := rfl

/-- Images of subsets of `G` under `χ`, through the homeomorphism. -/
lemma image_eq_homeo_image {S : Set Amb} (hS : S ⊆ hG.L.G) :
    χ '' S = χhomeo hG hχ '' rel hG.L.G S := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

lemma image_interior_core (i : Fin 3) :
    interior (χ '' hG.Cr.core i) = χ '' hG.Cr.openCore i := by
  rw [image_eq_homeo_image hG hχ (core_subset_G hG i), ← (χhomeo hG hχ).image_interior,
    ← hG.openCore_eq i]
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

lemma image_compl_G {S : Set Amb} (hS : S ⊆ hG.L.G) :
    χ '' ((hG.L.G : Set Amb) \ S) = (χ '' S)ᶜ := by
  ext y; constructor
  · rintro ⟨x, ⟨hxG, hxS⟩, rfl⟩ ⟨x', hx'S, hx'⟩
    exact hxS (hχ.injOn (hS hx'S) hxG hx' ▸ hx'S)
  · intro hy
    obtain ⟨x, hxG, rfl⟩ := hχ.surjOn (mem_univ y)
    exact ⟨x, ⟨hxG, fun hxS => hy ⟨x, hxS, rfl⟩⟩, rfl⟩

omit hχ in
lemma image_neg (S : Set Amb) : χ '' (-S) = -(χ '' S) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, by simpa using hx, by simp⟩
  · rintro ⟨x, hx, hxy⟩; exact ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩

omit hχ in
lemma image_add (S T : Set Amb) : χ '' (S + T) = χ '' S + χ '' T := Set.image_add χ

/-! ### Haar measure -/

lemma map_chi_isAddLeftInvariant : ((hG.L.μ : Measure Amb).map χ).IsAddLeftInvariant := by
  constructor
  intro t
  obtain ⟨g, hgG, rfl⟩ := hχ.surjOn (mem_univ t)
  rw [Measure.map_map (measurable_const_add _) (map_continuous χ).measurable]
  have e : (fun x => χ g + x) ∘ χ = χ ∘ (fun x => x + g) := by
    funext x; simp [add_comm]
  rw [e, ← Measure.map_map (map_continuous χ).measurable (measurable_add_const g), hG.L.invariant g hgG]

/-- `χ` carries Haar measure on `G` to Lebesgue measure. -/
theorem map_chi_eq_volume : (hG.L.μ : Measure Amb).map χ = volume := by
  have := map_chi_isAddLeftInvariant hG hχ
  have : IsFiniteMeasure ((hG.L.μ : Measure Amb).map χ) := inferInstance
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ((hG.L.μ : Measure Amb).map χ)
    (volume : Measure UnitAddCircle)
  have h1 : ((hG.L.μ : Measure Amb).map χ) univ = 1 := by
    rw [Measure.map_apply (map_continuous χ).measurable MeasurableSet.univ, preimage_univ, measure_univ]
  rw [h] at h1 ⊢
  rw [Measure.smul_apply, measure_univ] at h1
  have hc : ((hG.L.μ : Measure Amb).map χ).addHaarScalarFactor volume = 1 := by
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h1; exact_mod_cast h1
  rw [hc, one_smul]

/-- `volume (χ '' S) = μ S` for measurable `S ⊆ G`. -/
theorem volume_image {S : Set Amb} (hSm : MeasurableSet S) (hS : S ⊆ hG.L.G) :
    volume (χ '' S) = (hG.L.μ : Measure Amb) S := by
  have hmeas : MeasurableSet (χ '' S) := by
    rw [image_eq_homeo_image hG hχ hS]
    exact (χhomeo hG hχ).toMeasurableEquiv.measurableSet_image.2
      (measurable_subtype_coe hSm)
  rw [← map_chi_eq_volume hG hχ, Measure.map_apply (map_continuous χ).measurable hmeas]
  apply measure_congr
  have hpre : χ ⁻¹' (χ '' S) ∩ hG.L.G = S := by
    ext x; constructor
    · rintro ⟨⟨x', hx'S, hx'⟩, hxG⟩; exact hχ.injOn (hS hx'S) hxG hx' ▸ hx'S
    · intro hx; exact ⟨⟨x, hx, rfl⟩, hS hx⟩
  calc χ ⁻¹' (χ '' S) =ᵐ[(hG.L.μ : Measure Amb)] χ ⁻¹' (χ '' S) ∩ hG.L.G :=
        (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hG.L.carried)).symm
    _ = S := hpre

end BridgePlan

end

/-! ## Part `Scale` -/

section

/-!
# Block `Reduce`: rescaling `ℝ/ℤ → ℝ/Nℤ`

`scaleTo N` (from `Interfaces.lean`) is a homeomorphism, multiplies Lebesgue measure by `N`
(`volume_scale_image`, by uniqueness of Haar measure), and maps closed arcs to closed arcs
(`scale_image_arc`), hence finite unions of arcs to finite unions of arcs (`isArcUnion_scale`).
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace BridgePlan

variable {N : ℝ} (hN : 0 < N)

/-- `scaleTo` as a homeomorphism. -/
noncomputable def scaleHomeo : UnitAddCircle ≃ₜ AddCircle N :=
  AddCircle.homeomorphAddCircle 1 N one_ne_zero hN.ne'

lemma scaleHomeo_eq : ⇑(scaleHomeo hN) = ⇑(scaleTo N hN.ne') := rfl

lemma scaleTo_mk (x : ℝ) : scaleTo N hN.ne' (x : UnitAddCircle) = ((x * N : ℝ) : AddCircle N) := by
  simp [scaleTo, AddCircle.equivAddCircle_apply_mk]

lemma interior_scale_image (S : Set UnitAddCircle) :
    interior (scaleTo N hN.ne' '' S) = scaleTo N hN.ne' '' interior S := by
  rw [← scaleHomeo_eq hN, (scaleHomeo hN).image_interior]

lemma scale_image_compl (S : Set UnitAddCircle) :
    scaleTo N hN.ne' '' Sᶜ = (scaleTo N hN.ne' '' S)ᶜ :=
  (scaleTo N hN.ne').toEquiv.image_compl S

lemma scale_image_neg (S : Set UnitAddCircle) :
    scaleTo N hN.ne' '' (-S) = -(scaleTo N hN.ne' '' S) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, by simpa using hx, by simp⟩
  · rintro ⟨x, hx, hxy⟩; exact ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩

lemma scale_image_add (S T : Set UnitAddCircle) :
    scaleTo N hN.ne' '' (S + T) = scaleTo N hN.ne' '' S + scaleTo N hN.ne' '' T :=
  Set.image_add (scaleTo N hN.ne')

lemma measurableSet_scale_image {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    MeasurableSet (scaleTo N hN.ne' '' S) := by
  rw [← scaleHomeo_eq hN]
  exact (scaleHomeo hN).toMeasurableEquiv.measurableSet_image.2 hS

/-- Lebesgue measure on `ℝ/Nℤ` is `N` times the image of Lebesgue measure on `ℝ/ℤ`. -/
theorem volume_scale_image (S : Set UnitAddCircle) :
    @volume _ (@AddCircle.measureSpace N ⟨hN⟩) (scaleTo N hN.ne' '' S) = ENNReal.ofReal N * volume S := by
  have : Fact (0 < N) := ⟨hN⟩
  set ν := (volume : Measure UnitAddCircle).map (scaleTo N hN.ne')
  have hsm : Measurable (scaleTo N hN.ne') := by
    rw [← scaleHomeo_eq hN]; exact (scaleHomeo hN).continuous.measurable
  haveI : ν.IsAddLeftInvariant := by
    constructor; intro t
    obtain ⟨s, rfl⟩ := (scaleTo N hN.ne').surjective t
    rw [Measure.map_map (measurable_const_add _) hsm]
    have e : (fun x => scaleTo N hN.ne' s + x) ∘ scaleTo N hN.ne' =
        scaleTo N hN.ne' ∘ (fun x => s + x) := by funext x; simp
    rw [e, ← Measure.map_map hsm (measurable_const_add s), map_add_left_eq_self]
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ν (volume : Measure (AddCircle N))
  set c := ν.addHaarScalarFactor (volume : Measure (AddCircle N))
  have hν1 : ν univ = 1 := by rw [Measure.map_apply hsm MeasurableSet.univ, preimage_univ, measure_univ]
  have htot : (volume : Measure (AddCircle N)) univ = ENNReal.ofReal N := AddCircle.measure_univ N
  have hc : (c : ℝ≥0∞) * ENNReal.ofReal N = 1 := by
    have := congrArg (fun m : Measure (AddCircle N) => m univ) h
    simp only [Measure.smul_apply, hν1, htot, ENNReal.smul_def, smul_eq_mul] at this
    exact this.symm
  have hpre : scaleTo N hN.ne' ⁻¹' (scaleTo N hN.ne' '' S) = S :=
    (scaleTo N hN.ne').injective.preimage_image S
  have hνS : ν (scaleTo N hN.ne' '' S) = volume S := by
    have hν : ν = (volume : Measure UnitAddCircle).map (scaleHomeo hN).toMeasurableEquiv := rfl
    rw [hν, MeasurableEquiv.map_apply]
    show volume (scaleTo N hN.ne' ⁻¹' (scaleTo N hN.ne' '' S)) = volume S
    rw [hpre]
  have hT : ν (scaleTo N hN.ne' '' S) = (c : ℝ≥0∞) * volume (scaleTo N hN.ne' '' S) := by
    conv_lhs => rw [h]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc volume (scaleTo N hN.ne' '' S)
      = ((c : ℝ≥0∞) * ENNReal.ofReal N) * volume (scaleTo N hN.ne' '' S) := by rw [hc, one_mul]
    _ = ENNReal.ofReal N * ((c : ℝ≥0∞) * volume (scaleTo N hN.ne' '' S)) := by ring
    _ = ENNReal.ofReal N * volume S := by rw [← hT, hνS]

/-! ### Arcs -/

lemma scale_image_arc (c ℓ : ℝ) :
    scaleTo N hN.ne' '' CirclePlan.arc 1 c ℓ = CirclePlan.arc N (c * N) (ℓ * N) := by
  unfold CirclePlan.arc
  rw [← Set.image_comp]
  have e : (scaleTo N hN.ne' ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =
      ((↑) : ℝ → AddCircle N) ∘ (fun x => x * N) := by
    funext x; exact scaleTo_mk hN x
  rw [e, Set.image_comp, Set.image_mul_right_Icc' c (c + ℓ) hN]
  congr 2; ring

lemma isArcUnion_scale {A : Set UnitAddCircle} {m : ℕ} (h : CirclePlan.IsArcUnion 1 A m true) :
    CirclePlan.IsArcUnion N (scaleTo N hN.ne' '' A) m true := by
  obtain ⟨c, ℓ, hpos, hdisj, rfl⟩ := h
  refine ⟨fun i => c i * N, fun i => ℓ i * N, fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hpos i
    exact ⟨mul_nonneg h0 hN.le, fun ht => mul_pos (h1 ht) hN⟩
  · show Disjoint (CirclePlan.arc N (c i * N) (ℓ i * N)) (CirclePlan.arc N (c j * N) (ℓ j * N))
    rw [← scale_image_arc hN, ← scale_image_arc hN]
    exact (Set.disjoint_image_iff (scaleTo N hN.ne').injective).2 (hdisj hij)
  · rw [Set.image_iUnion]
    congr 1; funext i; exact scale_image_arc hN _ _

end BridgePlan

end

/-! ## Part `Assemble` -/

section

/-!
# Block `Reduce`, §5 output: the circle model

`circleModel_of`: from the grid radius (5.2), a character `χ` bijective from `G` onto `𝕋`
(the conclusion of 5.7–5.8, `limit_is_circle`), grid frequencies realizing `χ` (5.9, `Realizes`) and
finitely many arcs in the circle picture (5.10, `FiniteArcs`), a `CircleModel` extending the given
`GoodLimit` exists. Local optimality (5.3, `localOptimal_of_gridRadius`) and the closed sums
(`closed_sums`) are proved; everything is transported through `χ` (`Transport.lean`) and the
rescaling to circumference `N = 1/α` (`Scale.lean`).
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise ENNReal

namespace BridgePlan

variable {F : FailSeq}

/-- The conclusion of 5.7–5.8 (`limit_is_circle`). -/
def IsCircle (hG : GoodLimit F) : Prop :=
  ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle, BijOn χ hG.L.G univ

/-- 5.9: grid frequencies realizing a character on the grids. -/
def Realizes (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb UnitAddCircle) : Prop :=
  ∃ k : (n : ℕ) → ZMod (F.p n), (∀ᶠ n in Uf, k n ≠ 0) ∧
    ∀ᶠ n in Uf, ∀ x : ZMod (F.p n), χ (hG.L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (k n * x))

/-- 5.10 in the circle picture: each core is a finite union of nondegenerate disjoint closed arcs. -/
def FiniteArcs (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb UnitAddCircle) : Prop :=
  ∀ i, ∃ m : ℕ, CirclePlan.IsArcUnion 1 (χ '' hG.Cr.core i) m true

section Lemmas

variable (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb UnitAddCircle}
  (hχ : BijOn χ hG.L.G univ)

include hχ

lemma image_symmDiff_G {S T : Set Amb} (hS : S ⊆ hG.L.G) (hT : T ⊆ hG.L.G) :
    χ '' symmDiff S T = symmDiff (χ '' S) (χ '' T) := by
  have hST : symmDiff S T ⊆ hG.L.G := fun x hx => by
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hS h
    · exact hT h
  rw [image_eq_homeo_image hG hχ hST, image_eq_homeo_image hG hχ hS,
    image_eq_homeo_image hG hχ hT, ← image_symmDiff (χhomeo hG hχ).injective]
  rfl

lemma chi_eq_zero_iff {x : Amb} (hx : x ∈ hG.L.G) : χ x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact hχ.injOn hx hG.L.G.zero_mem (by rw [h, map_zero])
  · rintro rfl; exact map_zero χ

/-- A set-level period of a core, inside `G`, vanishes. -/
lemma period_core_eq_zero {g : Amb} (hg : g ∈ hG.L.G) (i : Fin 3)
    (h : g +ᵥ hG.Cr.core i = hG.Cr.core i) : g = 0 := by
  apply hG.aperiodic i g hg
  have h1 : ∀ᵐ x ∂(hG.L.μ : Measure Amb), x ∈ hG.Cr.D i ↔ x ∈ hG.Cr.core i := by
    filter_upwards [hG.aeD i] with x hx; exact hx
  have hmp : MeasurePreserving (fun x => x + g) (hG.L.μ : Measure Amb) (hG.L.μ : Measure Amb) :=
    ⟨measurable_add_const g, hG.L.invariant g hg⟩
  have h2 : ∀ᵐ x ∂(hG.L.μ : Measure Amb), x + g ∈ hG.Cr.D i ↔ x + g ∈ hG.Cr.core i :=
    hmp.quasiMeasurePreserving.ae (p := fun y => y ∈ hG.Cr.D i ↔ y ∈ hG.Cr.core i) h1
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  constructor
  · intro hx; rw [← h]; exact ⟨x, hx, by simp [add_comm]⟩
  · intro hx
    rw [← h] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := by simpa [add_comm] using hyx
    rwa [← this]

end Lemmas

/-- **§5 output from 5.2, 5.7–5.8, 5.9, 5.10.** -/
theorem circleModel_of (hG : GoodLimit F) (hR : GridRadius hG)
    (χ : ContinuousAddMonoidHom Amb UnitAddCircle) (hχ : BijOn χ hG.L.G univ)
    (hreal : Realizes hG χ) (harcs : FiniteArcs hG χ) :
    ∃ M : CircleModel F, M.toGoodLimit = hG := by
  obtain ⟨ρ, hρ, hLO⟩ := localOptimal_of_gridRadius hG hR
  have hα := hG.α_range
  have hα0 : 0 < hG.α := by linarith [hα.1]
  set N : ℝ := 1 / hG.α with hNdef
  have Npos : 0 < N := by positivity
  have hNα : N * hG.α = 1 := by rw [hNdef]; field_simp
  haveI : Fact (0 < N) := ⟨Npos⟩
  set sc := scaleTo N Npos.ne'
  set A : Fin 3 → Set (AddCircle N) := fun i => sc '' (χ '' hG.Cr.core i)
  set K : Fin 3 → Set (AddCircle N) := fun i => sc '' (χ '' hG.Cr.K i)
  obtain ⟨m0, m1, m2⟩ := mass_core hG
  -- interiors
  have hint : ∀ i, interior (A i) = sc '' (χ '' hG.Cr.openCore i) := by
    intro i; simp only [A, sc]
    rw [interior_scale_image Npos, image_interior_core hG hχ]
  -- measures
  have hvolA : ∀ i, volume (A i) = ENNReal.ofReal (N * ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal) := by
    intro i
    simp only [A, sc]
    rw [volume_scale_image Npos, volume_image hG hχ (isClosed_core hG i).measurableSet
      (core_subset_G hG i), ENNReal.ofReal_mul Npos.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- the complement of a reflected open core
  have hcompl : ∀ k, sc '' (χ '' ((hG.L.G : Set Amb) \ -hG.Cr.openCore k)) = (-interior (A k))ᶜ := by
    intro k
    have hsub : -hG.Cr.openCore k ⊆ hG.L.G := fun x hx =>
      by simpa using hG.L.G.neg_mem (openCore_subset_G hG k hx)
    rw [image_compl_G hG hχ hsub, scale_image_compl Npos, image_neg, scale_image_neg Npos, hint k]
  -- local optimality on the circle of circumference `N`
  have hLON : ∃ ρ' > 0, ∀ V : Fin 3 → Set (AddCircle N), (∀ i, IsOpen (V i)) →
      (0 : AddCircle N) ∉ V 0 + V 1 + V 2 →
      (∀ i, @volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (symmDiff (V i) (A i)) < ENNReal.ofReal ρ') →
      let g : Fin 3 → ℝ := fun i =>
        (@volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (V i)).toReal -
        (@volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (A i)).toReal
      ¬ (0 < g 0 + g 1 + g 2 ∧ ∀ i, Constrained hG.α i → 0 < g 0 + g 1 + g 2 + g i) := by
    refine ⟨N * ρ, mul_pos Npos hρ, fun V hV h0 hd => ?_⟩
    have hscm : Continuous sc := (scaleHomeo Npos).continuous
    set E : Fin 3 → Set Amb := fun i => (hG.L.G : Set Amb) ∩ χ ⁻¹' (sc ⁻¹' V i)
    have hEG : ∀ i, E i ⊆ hG.L.G := fun i => inter_subset_left
    have hEm : ∀ i, MeasurableSet (E i) := fun i =>
      hG.L.closed.measurableSet.inter (((hV i).preimage hscm).preimage (map_continuous χ)).measurableSet
    have hEimg : ∀ i, sc '' (χ '' E i) = V i := by
      intro i; ext y; constructor
      · rintro ⟨_, ⟨x, ⟨_, hx⟩, rfl⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨z, rfl⟩ := sc.surjective y
        obtain ⟨x, hxG, rfl⟩ := hχ.surjOn (mem_univ z)
        exact ⟨χ x, ⟨x, ⟨hxG, hy⟩, rfl⟩, rfl⟩
    have hvolE : ∀ i, volume (V i) = ENNReal.ofReal N * (hG.L.μ : Measure Amb) (E i) := by
      intro i; rw [← hEimg i, volume_scale_image Npos, volume_image hG hχ (hEm i) (hEG i)]
    have hvolEd : ∀ i, volume (symmDiff (V i) (A i)) =
        ENNReal.ofReal N * (hG.L.μ : Measure Amb) (symmDiff (E i) (hG.Cr.core i)) := by
      intro i
      have e : symmDiff (V i) (A i) = sc '' (χ '' symmDiff (E i) (hG.Cr.core i)) := by
        rw [image_symmDiff_G hG hχ (hEG i) (core_subset_G hG i), image_symmDiff sc.injective, hEimg i]
      rw [e, volume_scale_image Npos, volume_image hG hχ ((hEm i).symmDiff
        (isClosed_core hG i).measurableSet) (fun x hx => by
          rcases hx with ⟨h, _⟩ | ⟨h, _⟩
          · exact hEG i h
          · exact core_subset_G hG i h)]
    have hE0 : (0 : Amb) ∉ E 0 + E 1 + E 2 := by
      rintro ⟨_, ⟨a, ⟨haG, ha⟩, b, ⟨hbG, hb⟩, rfl⟩, c, ⟨hcG, hc⟩, hsum⟩
      apply h0
      refine ⟨sc (χ a) + sc (χ b), ⟨sc (χ a), ha, sc (χ b), hb, rfl⟩, sc (χ c), hc, ?_⟩
      have hs : a + b + c = 0 := hsum
      show sc (χ a) + sc (χ b) + sc (χ c) = 0
      rw [← map_add, ← map_add, ← map_add, ← map_add, hs, map_zero, map_zero]
    have hEd : ∀ i, ((hG.L.μ : Measure Amb) (symmDiff (E i) (hG.Cr.core i))).toReal < ρ := by
      intro i
      have h1 := hd i
      rw [hvolEd i, ENNReal.ofReal_mul Npos.le] at h1
      have h2 : ENNReal.ofReal N * (hG.L.μ : Measure Amb) (symmDiff (E i) (hG.Cr.core i)) <
          ENNReal.ofReal N * ENNReal.ofReal ρ := by
        convert h1 using 1
      have h3 : (hG.L.μ : Measure Amb) (symmDiff (E i) (hG.Cr.core i)) < ENNReal.ofReal ρ :=
        lt_of_not_ge fun hle => absurd h2 (not_lt.2 (by gcongr))
      calc ((hG.L.μ : Measure Amb) (symmDiff (E i) (hG.Cr.core i))).toReal
          < (ENNReal.ofReal ρ).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h3
        _ = ρ := ENNReal.toReal_ofReal hρ.le
    have hLOE := hLO E hEm hE0 hEd
    intro g hgpos
    apply hLOE
    have hgg : ∀ i, g i = N * (((hG.L.μ : Measure Amb) (E i)).toReal -
        ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal) := by
      intro i
      show (volume (V i)).toReal - (volume (A i)).toReal = _
      rw [hvolE i, hvolA i, ENNReal.toReal_mul, ENNReal.toReal_ofReal Npos.le,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    obtain ⟨h1, h2⟩ := hgpos
    rw [hgg 0, hgg 1, hgg 2] at h1
    refine ⟨?_, fun i hi => ?_⟩
    · have : 0 < N * ((((hG.L.μ : Measure Amb) (E 0)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core 0)).toReal) +
          (((hG.L.μ : Measure Amb) (E 1)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core 1)).toReal) +
          (((hG.L.μ : Measure Amb) (E 2)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core 2)).toReal)) := by
        linarith
      exact pos_of_mul_pos_right this Npos.le
    · have h2i := h2 i hi
      rw [hgg 0, hgg 1, hgg 2, hgg i] at h2i
      have : 0 < N * ((((hG.L.μ : Measure Amb) (E 0)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core 0)).toReal) +
          (((hG.L.μ : Measure Amb) (E 1)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core 1)).toReal) +
          (((hG.L.μ : Measure Amb) (E 2)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core 2)).toReal) +
          (((hG.L.μ : Measure Amb) (E i)).toReal - ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal)) := by
        linarith
      exact pos_of_mul_pos_right this Npos.le
  -- arcs
  have harcsN : ∀ i, ∃ m, CirclePlan.IsArcUnion N (A i) m true := by
    intro i; obtain ⟨m, hm⟩ := harcs i; exact ⟨m, isArcUnion_scale Npos hm⟩
  choose cnt hcnt using harcsN
  obtain ⟨k, hk0, hkr⟩ := hreal
  refine ⟨{ toGoodLimit := hG
            χ := χ
            bij := hχ
            N := N
            hNα := hNα
            Npos := Npos
            A := A
            hA := fun i => rfl
            K := K
            hK := fun i => rfl
            cnt := cnt
            arcs := hcnt
            vol := ?_
            avoid := ?_
            sumEq := ?_
            traceEq' := ?_
            aperiodicA := ?_
            locallyOptimal := hLON
            kfreq := k
            kfreq_ne := hk0
            realize := hkr }, rfl⟩
  · -- volumes
    refine ⟨?_, ?_, ?_⟩
    · rw [hvolA 0, m0, hNα, ENNReal.ofReal_one]
    · rw [hvolA 1, m1, hNα, ENNReal.ofReal_one]
    · rw [hvolA 2, m2]; congr 1; rw [mul_sub, mul_one, mul_comm 3, ← mul_assoc, hNα]; ring
  · -- avoidance
    rw [hint 0, hint 1, hint 2]
    rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, hsum⟩
    have hs : sc (χ (a + b + c)) = 0 := by simpa only [map_add] using hsum
    have hs' : χ (a + b + c) = 0 := by
      rw [← map_zero sc] at hs; exact sc.injective hs
    have hG3 : a + b + c ∈ hG.L.G := hG.L.G.add_mem (hG.L.G.add_mem (openCore_subset_G hG 0 ha)
      (openCore_subset_G hG 1 hb)) (openCore_subset_G hG 2 hc)
    exact openCore_avoid hG (by decide) (by decide) (by decide) ha hb hc
      ((chi_eq_zero_iff hG hχ hG3).1 hs')
  · -- closed sums
    intro i j k hij hjk hik
    simp only [A]
    rw [← scale_image_add Npos, ← image_add, closed_sums hG hρ hLO hij hjk hik, hcompl k]
  · -- trace identities
    intro i j k hij hjk hik
    simp only [A, K]
    rw [← scale_image_add Npos, ← image_add, hG.traceEq i j k hij hjk hik, hcompl k]
  · -- aperiodicity
    intro i t ht
    obtain ⟨z, rfl⟩ := sc.surjective t
    obtain ⟨g, hgG, rfl⟩ := hχ.surjOn (mem_univ z)
    have e : sc (χ g) +ᵥ A i = sc '' (χ '' (g +ᵥ hG.Cr.core i)) := by
      simp only [A]
      rw [← Set.image_vadd, ← Set.image_vadd, ← image_comp, ← image_comp, ← image_comp, ← image_comp]
      congr 1; funext x; simp [map_add]
    rw [e] at ht
    have h1 : χ '' (g +ᵥ hG.Cr.core i) = χ '' hG.Cr.core i := sc.injective.image_injective ht
    have hsubG : g +ᵥ hG.Cr.core i ⊆ hG.L.G := by
      rintro _ ⟨x, hx, rfl⟩; exact hG.L.G.add_mem hgG (core_subset_G hG i hx)
    have h2 := (hχ.injOn.image_eq_image_iff hsubG (core_subset_G hG i)).1 h1
    rw [period_core_eq_zero hG hχ hgG i h2, map_zero, map_zero]

/-- **`circleModel_exists` with its unproved inputs named.** `h51` is item 5.1 (`no_grid_windows`,
whose conclusion is `NoGridWindows hG`); `hcirc` bundles the conclusions of 5.7–5.8
(`limit_is_circle`), 5.9 (`Realizes`) and 5.10 (`FiniteArcs`) for one character. Everything else
(5.2, 5.3, closed sums, transport, rescaling) is proved. -/
theorem circleModel_exists_of (hG : GoodLimit F) (hW : NoCoreWindows hG)
    (h51 : NoCoreWindows hG → NoGridWindows hG)
    (hcirc : ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle,
      BijOn χ hG.L.G univ ∧ Realizes hG χ ∧ FiniteArcs hG χ) :
    ∃ M : CircleModel F, M.toGoodLimit = hG := by
  obtain ⟨χ, hχ, hr, ha⟩ := hcirc
  exact circleModel_of hG (gridRadius_of_noGridWindows hG (h51 hW)) χ hχ hr ha

end BridgePlan

end

/-! ## Part `Realize` -/

section

/-!
# Block `Reduce`, item 5.9: the circle coordinate on the grids

LARGEPRIMES l.1007–1015; paper w5-circle.tex, after Prop. `prop:circle`.

`realizes_of_bij`: a character `χ` bijective from `G` onto `𝕋` is realized on the grids by
frequencies `k_n ≠ 0` (along `Uf`). The source writes `χ` as a finite integer combination of the
coordinates and uses equidistribution; here no factorization is needed: every homomorphism
`ZMod p → 𝕋` is `x ↦ k x / p` (`hom_zmod_eq`, the image is `p`-torsion), and `k_n = 0` along `Uf` would
make `χ ∘ φ_n = 0`, so by equidistribution `χ₊μ` would be the point mass at `0`, whereas it is
Lebesgue measure (`map_chi_eq_volume`).
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace BridgePlan

/-- Every homomorphism `ZMod p → 𝕋` is `x ↦ k x / p`. -/
lemma hom_zmod_eq {p : ℕ} [NeZero p] (ψ : ZMod p →+ UnitAddCircle) :
    ∃ k : ZMod p, ∀ x, ψ x = ZMod.toAddCircle (k * x) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have htor : p • ψ 1 = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
  obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff hp).1 htor
  refine ⟨(m : ZMod p), fun x => ?_⟩
  have h1 : ψ 1 = ZMod.toAddCircle (m : ZMod p) := by
    rw [← hm, ZMod.toAddCircle_natCast, mul_one]
  have hx : x = x.val • (1 : ZMod p) := by simp
  conv_lhs => rw [hx, map_nsmul, h1, ← map_nsmul]
  congr 1
  rw [nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]

variable {F : FailSeq}

/-- The primality instances of a failure sequence, as local instances. -/
local instance FailSeq.instFactRz (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

lemma integral_norm_pos : 0 < ∫ t : UnitAddCircle, ‖t‖ := by
  have hcont : Continuous fun t : UnitAddCircle => ‖t‖ := continuous_norm
  rw [integral_pos_iff_support_of_nonneg (fun t => norm_nonneg t)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have : Function.support (fun t : UnitAddCircle => ‖t‖) = {0}ᶜ := by
    ext t; simp
  rw [this, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
  have h0 : (volume : Measure UnitAddCircle) {0} = 0 := by
    apply le_antisymm _ (by simp)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h1 : (volume : Measure UnitAddCircle) {0} ≤ volume (Metric.closedBall (0 : UnitAddCircle) (ε / 2)) :=
      measure_mono (by simp; positivity)
    rw [AddCircle.volume_closedBall] at h1
    refine h1.trans ?_
    rw [zero_add]
    calc ENNReal.ofReal (min 1 (2 * (ε / 2 : ℝ))) ≤ ENNReal.ofReal (2 * (ε / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ε := by rw [show (2 * (ε / 2 : ℝ)) = ε by ring]; simp
  rw [h0, tsub_zero]; exact one_pos

/-- **5.9.** -/
theorem realizes_of_bij (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb UnitAddCircle}
    (hχ : BijOn χ hG.L.G univ) : Realizes hG χ := by
  have hk := fun n => hom_zmod_eq ((χ : Amb →+ UnitAddCircle).comp (hG.L.φ n))
  choose k hk using hk
  refine ⟨k, ?_, Eventually.of_forall fun n x => hk n x⟩
  by_contra hne
  have hzero : ∀ᶠ n in Uf, k n = 0 := by
    have := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hne
    filter_upwards [this] with n hn; simpa using hn
  -- test function `‖χ x‖`
  let f : C(Amb, ℝ) := ⟨fun x => ‖χ x‖, continuous_norm.comp (map_continuous χ)⟩
  have hlim := hG.L.equidist f
  have hev : ∀ᶠ n in Uf, gridAvg (hG.L.φ n) Finset.univ f = 0 := by
    filter_upwards [hzero] with n hn
    unfold gridAvg
    have : ∀ x : ZMod (F.p n), f (hG.L.φ n x) = 0 := by
      intro x
      have := hk n x
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, hn, zero_mul, map_zero] at this
      simp only [f, ContinuousMap.coe_mk]
      rw [show χ (hG.L.φ n x) = 0 from this, norm_zero]
    simp [this]
  have h0 : ∫ x, f x ∂(hG.L.μ : Measure Amb) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm))
  have h1 : ∫ x, f x ∂(hG.L.μ : Measure Amb) = ∫ t : UnitAddCircle, ‖t‖ := by
    rw [← map_chi_eq_volume hG hχ, integral_map (map_continuous χ).aemeasurable
      continuous_norm.aestronglyMeasurable]
    rfl
  have := integral_norm_pos
  linarith

/-- **§5 output with three named inputs**: 5.1, 5.7–5.8 (`limit_is_circle`) and 5.10. -/
theorem circleModel_exists_of' (hG : GoodLimit F) (hW : NoCoreWindows hG)
    (h51 : NoCoreWindows hG → NoGridWindows hG)
    (hcirc : ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle,
      BijOn χ hG.L.G univ ∧ FiniteArcs hG χ) :
    ∃ M : CircleModel F, M.toGoodLimit = hG := by
  obtain ⟨χ, hχ, ha⟩ := hcirc
  exact circleModel_exists_of hG hW h51 ⟨χ, hχ, realizes_of_bij hG hχ, ha⟩

end BridgePlan

end

/-! ## Part `CircleTrio` -/

section

/-!
# Block `Reduce`, item 5.10: the statement on the circle, and the reduction to it

`CircleTrio`: three regular open subsets of `𝕋` with null frontier, nonempty, avoiding zero in their
triple sum, locally optimal for Borel edits with all three margins (paper w5-circle.tex, start of
§`sec:C5arcs`). `FiniteArcsThm`: the closure of each set of a circle trio is a finite union of
disjoint nondegenerate closed arcs (Prop. `prop:finitearcs`).

`circleTrio_of`: the images under `χ` of the open cores of a good limit form a circle trio (using
5.3, proved from 5.2). Hence `finiteArcs_of_thm : FiniteArcsThm → FiniteArcs hG χ`.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise ENNReal

namespace BridgePlan

/-- The inputs of 5.10 on the circle. -/
structure CircleTrio where
  O : Fin 3 → Set UnitAddCircle
  isOpen : ∀ i, IsOpen (O i)
  regular : ∀ i, interior (closure (O i)) = O i
  nullFrontier : ∀ i, volume (frontier (O i)) = 0
  nonempty : ∀ i, (O i).Nonempty
  avoid : (0 : UnitAddCircle) ∉ O 0 + O 1 + O 2
  locOpt : ∃ η > (0 : ℝ), ∀ E : Fin 3 → Set UnitAddCircle, (∀ i, MeasurableSet (E i)) →
    (0 : UnitAddCircle) ∉ E 0 + E 1 + E 2 →
    (∀ i, (volume (symmDiff (E i) (O i))).toReal < η) →
    let g : Fin 3 → ℝ := fun i => (volume (E i)).toReal - (volume (O i)).toReal
    ¬ (0 < g 0 + g 1 + g 2 ∧ ∀ i, 0 < g 0 + g 1 + g 2 + g i)

/-- **5.10 on the circle** (FINITEARCS). -/
def FiniteArcsThm : Prop :=
  ∀ T : CircleTrio, ∀ i, ∃ m : ℕ, CirclePlan.IsArcUnion 1 (closure (T.O i)) m true

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb UnitAddCircle}
  (hχ : BijOn χ hG.L.G univ)

include hχ

lemma closure_image_openCore (i : Fin 3) :
    closure (χ '' hG.Cr.openCore i) = χ '' hG.Cr.core i := by
  rw [image_eq_homeo_image hG hχ (openCore_subset_G hG i),
    image_eq_homeo_image hG hχ (core_subset_G hG i), ← (χhomeo hG hχ).image_closure]
  congr 1
  have h1 : rel hG.L.G (hG.Cr.openCore i) = interior (rel hG.L.G (hG.Cr.core i)) := by
    ext x; constructor
    · intro hx
      rw [← hG.openCore_eq i] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← Subtype.ext hyx]
    · intro hx; show (x : Amb) ∈ hG.Cr.openCore i
      rw [← hG.openCore_eq i]; exact ⟨x, hx, rfl⟩
  rw [h1, hG.regular i]

lemma volume_image_openCore (i : Fin 3) :
    volume (χ '' hG.Cr.openCore i) = (hG.L.μ : Measure Amb) (hG.Cr.core i) := by
  rw [volume_image hG hχ (measurableSet_openCore hG i) (openCore_subset_G hG i), measure_openCore]

/-- The transported open cores form a circle trio. -/
theorem circleTrio_of (hR : GridRadius hG) :
    ∃ T : CircleTrio, ∀ i, T.O i = χ '' hG.Cr.openCore i := by
  obtain ⟨ρ, hρ, hLO⟩ := localOptimal_of_gridRadius hG hR
  have hα := hG.α_range
  obtain ⟨m0, m1, m2⟩ := mass_core hG
  set O : Fin 3 → Set UnitAddCircle := fun i => χ '' hG.Cr.openCore i
  have hOeq : ∀ i, O i = interior (χ '' hG.Cr.core i) := fun i => (image_interior_core hG hχ i).symm
  have hcl : ∀ i, closure (O i) = χ '' hG.Cr.core i := closure_image_openCore hG hχ
  refine ⟨{ O := O
            isOpen := fun i => by rw [hOeq i]; exact isOpen_interior
            regular := fun i => by rw [hcl i, hOeq i]
            nullFrontier := ?_
            nonempty := ?_
            avoid := ?_
            locOpt := ?_ }, fun i => rfl⟩
  · -- null frontier
    intro i
    have hfr : frontier (O i) ⊆ χ '' (hG.Cr.core i \ hG.Cr.openCore i) := by
      intro y hy
      have hOo : IsOpen (O i) := by rw [hOeq i]; exact isOpen_interior
      rw [frontier, hcl i, hOo.interior_eq] at hy
      obtain ⟨⟨x, hx, rfl⟩, hxo⟩ := hy
      exact ⟨x, ⟨hx, fun h => hxo ⟨x, h, rfl⟩⟩, rfl⟩
    refine measure_mono_null hfr ?_
    rw [volume_image hG hχ ((isClosed_core hG i).measurableSet.diff (measurableSet_openCore hG i))
      (sdiff_subset.trans (core_subset_G hG i))]
    exact measure_core_diff hG i
  · -- nonempty
    intro i
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := volume_image_openCore hG hχ i
    simp only [O] at h
    rw [h, measure_empty] at this
    have h0 : ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal = 0 := by rw [← this]; rfl
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · rw [m0] at h0; linarith
    · rw [m1] at h0; linarith
    · rw [m2] at h0; linarith
  · -- avoidance
    rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, rfl⟩, hsum⟩
    have hs : χ (a + b + c) = 0 := by
      rw [map_add, map_add]; exact hsum
    have hG3 : a + b + c ∈ hG.L.G := hG.L.G.add_mem (hG.L.G.add_mem (openCore_subset_G hG 0 ha)
      (openCore_subset_G hG 1 hb)) (openCore_subset_G hG 2 hc)
    exact openCore_avoid hG (by decide) (by decide) (by decide) ha hb hc
      ((chi_eq_zero_iff hG hχ hG3).1 hs)
  · -- local optimality
    refine ⟨ρ, hρ, fun E hEm h0 hd => ?_⟩
    set E' : Fin 3 → Set Amb := fun i => (hG.L.G : Set Amb) ∩ χ ⁻¹' E i
    have hEG : ∀ i, E' i ⊆ hG.L.G := fun i => inter_subset_left
    have hEm' : ∀ i, MeasurableSet (E' i) := fun i =>
      hG.L.closed.measurableSet.inter ((map_continuous χ).measurable (hEm i))
    have hEimg : ∀ i, χ '' E' i = E i := by
      intro i; ext y; constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hxG, rfl⟩ := hχ.surjOn (mem_univ y)
        exact ⟨x, ⟨hxG, hy⟩, rfl⟩
    have hvolE : ∀ i, volume (E i) = (hG.L.μ : Measure Amb) (E' i) := by
      intro i; rw [← hEimg i, volume_image hG hχ (hEm' i) (hEG i)]
    have hvolO : ∀ i, volume (O i) = (hG.L.μ : Measure Amb) (hG.Cr.core i) :=
      volume_image_openCore hG hχ
    have hvold : ∀ i, volume (symmDiff (E i) (O i)) =
        (hG.L.μ : Measure Amb) (symmDiff (E' i) (hG.Cr.core i)) := by
      intro i
      have hsd : symmDiff (E' i) (hG.Cr.core i) ⊆ hG.L.G := fun x hx => by
        rcases hx with ⟨h, _⟩ | ⟨h, _⟩
        · exact hEG i h
        · exact core_subset_G hG i h
      rw [← volume_image hG hχ ((hEm' i).symmDiff (isClosed_core hG i).measurableSet) hsd,
        image_symmDiff_G hG hχ (hEG i) (core_subset_G hG i), hEimg i]
      -- `O i` and `χ '' core i` differ by a null set
      apply measure_congr
      apply ae_eq_set_symmDiff .rfl
      rw [ae_eq_set]
      constructor
      · rw [diff_eq_empty.2 (image_mono (openCore_sub_core hG i))]; exact measure_empty
      · refine measure_mono_null (t := χ '' (hG.Cr.core i \ hG.Cr.openCore i)) ?_ ?_
        · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
          exact ⟨x, ⟨hx, fun h => hy ⟨x, h, rfl⟩⟩, rfl⟩
        · rw [volume_image hG hχ ((isClosed_core hG i).measurableSet.diff
            (measurableSet_openCore hG i)) (sdiff_subset.trans (core_subset_G hG i))]
          exact measure_core_diff hG i
    have hE0 : (0 : Amb) ∉ E' 0 + E' 1 + E' 2 := by
      rintro ⟨_, ⟨a, ⟨haG, ha⟩, b, ⟨hbG, hb⟩, rfl⟩, c, ⟨hcG, hc⟩, hsum⟩
      apply h0
      refine ⟨χ a + χ b, ⟨χ a, ha, χ b, hb, rfl⟩, χ c, hc, ?_⟩
      have hs : a + b + c = 0 := hsum
      show χ a + χ b + χ c = 0
      rw [← map_add, ← map_add, hs, map_zero]
    have hEd : ∀ i, ((hG.L.μ : Measure Amb) (symmDiff (E' i) (hG.Cr.core i))).toReal < ρ := by
      intro i; rw [← hvold i]; exact hd i
    have hLOE := hLO E' hEm' hE0 hEd
    intro g hg
    apply hLOE
    have hgg : ∀ i, g i = ((hG.L.μ : Measure Amb) (E' i)).toReal -
        ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal := by
      intro i; show (volume (E i)).toReal - (volume (O i)).toReal = _
      rw [hvolE i, hvolO i]
    obtain ⟨h1, h2⟩ := hg
    refine ⟨?_, fun i _ => ?_⟩
    · have := h1; rw [hgg 0, hgg 1, hgg 2] at this; exact this
    · have := h2 i; rw [hgg 0, hgg 1, hgg 2, hgg i] at this; exact this

/-- **5.10 for a good limit, from 5.10 on the circle.** -/
theorem finiteArcs_of_thm (hR : GridRadius hG) (hT : FiniteArcsThm) : FiniteArcs hG χ := by
  obtain ⟨T, hTO⟩ := circleTrio_of hG hχ hR
  intro i
  obtain ⟨m, hm⟩ := hT T i
  refine ⟨m, ?_⟩
  rwa [hTO i, closure_image_openCore hG hχ] at hm

omit hχ in
/-- **§5 output, final form**: `circleModel_exists` from 5.1 (`no_grid_windows`), the conclusion of
5.7–5.8 (`limit_is_circle`) and 5.10 on the circle (`FiniteArcsThm`). -/
theorem circleModel_exists_of'' (hW : NoCoreWindows hG)
    (h51 : NoCoreWindows hG → NoGridWindows hG)
    (hcirc : ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle, BijOn χ hG.L.G univ)
    (hT : FiniteArcsThm) :
    ∃ M : CircleModel F, M.toGoodLimit = hG := by
  obtain ⟨χ, hχ⟩ := hcirc
  exact circleModel_exists_of' hG hW h51
    ⟨χ, hχ, finiteArcs_of_thm hG hχ (gridRadius_of_noGridWindows hG (h51 hW)) hT⟩

end BridgePlan

end
