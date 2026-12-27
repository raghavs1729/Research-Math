import P.Circle.B1Statements
import P.Circle.Line

/-!
# Circle/Assemble/Normalize — a matched minimum with nonnegative lifted starts

The section 5 results take `hpos : ∀ a, 0 ≤ MM.T.startOf a` (finding 3 of that argument: `ArcList` has no
sign condition on the lifts, while the digit families cut off negative exponents). Adding one natural number to
all lifts changes no subset of the circle, no mass, and all carries by the same integer, so every field of
`MatchedMinimum` is preserved: `exists_nonneg`.
-/

open Set Pointwise

noncomputable section

namespace CirclePlan.Assemble

open Circle

variable {m m₁ m₂ m₃ : ℕ}

/-- all lifts moved by the integer `N` -/
def shiftList (X : ArcList m) (N : ℤ) : ArcList m where
  b i := X.b i + N
  e i := X.e i + N
  pos i := by have := X.pos i; linarith
  ordered i j h := by have := X.ordered i j h; linarith
  wrap i j := by have := X.wrap i j; linarith

theorem coe_add_int (x : ℝ) (N : ℤ) : ((x + N : ℝ) : 𝕋) = (x : 𝕋) :=
  QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-N, by simp⟩)

theorem image_shift (S S' : Set ℝ) (N : ℤ) (h : ∀ x, x ∈ S' ↔ x - N ∈ S) :
    ((↑) : ℝ → 𝕋) '' S' = ((↑) : ℝ → 𝕋) '' S := by
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - N, (h x).1 hx, by rw [← coe_add_int (x - N) N, sub_add_cancel]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + N, (h _).2 (by rwa [add_sub_cancel_right]), coe_add_int x N⟩

theorem toSet_shift (X : ArcList m) (N : ℤ) : (shiftList X N).toSet = X.toSet := by
  unfold ArcList.toSet
  refine iUnion_congr fun i => image_shift _ _ N fun x => ?_
  simp only [shiftList, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem interiorSet_shift (X : ArcList m) (N : ℤ) : (shiftList X N).interiorSet = X.interiorSet := by
  unfold ArcList.interiorSet
  refine iUnion_congr fun i => image_shift _ _ N fun x => ?_
  simp only [shiftList, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mass_shift (X : ArcList m) (N : ℤ) : (shiftList X N).mass = X.mass := by
  unfold ArcList.mass
  exact Finset.sum_congr rfl fun i _ => by simp only [shiftList]; ring

/-- all three lists moved by the same integer -/
def shiftTrio (T : Trio m₁ m₂ m₃) (N : ℤ) : Trio m₁ m₂ m₃ :=
  ⟨shiftList T.A N, shiftList T.B N, shiftList T.C N⟩

variable (T : Trio m₁ m₂ m₃) (N : ℤ)

theorem K_shift (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : (shiftTrio T N).K i j k = T.K i j k + 3 * N := by
  unfold Trio.K
  rw [show (shiftTrio T N).A.b i + (shiftTrio T N).B.b j + (shiftTrio T N).C.b k =
    T.A.b i + T.B.b j + T.C.b k + ((3 * N : ℤ) : ℝ) by
      simp only [shiftTrio, shiftList]; push_cast; ring, Int.floor_add_intCast]

theorem strict_shift : (shiftTrio T N).Strict ↔ T.Strict := by
  simp only [Trio.Strict, Trio.Avoid, Trio.deficit, shiftTrio, toSet_shift, interiorSet_shift, mass_shift]

theorem good_shift : (shiftTrio T N).Good ↔ T.Good := by
  simp only [Trio.Good, Trio.deficit, shiftTrio, toSet_shift, mass_shift]

theorem minimal_shift (h : MinimalBad T) : MinimalBad (shiftTrio T N) := by
  obtain ⟨h1, h2, h3, hs, hg, hmin⟩ := h
  exact ⟨h1, h2, h3, (strict_shift T N).2 hs, fun h => hg ((good_shift T N).1 h), hmin⟩

theorem liftAvoid_shift (h : T.LiftAvoid) : (shiftTrio T N).LiftAvoid := by
  intro i j k x₁ h₁ x₂ h₂ x₃ h₃ n hn
  simp only [shiftTrio, shiftList, mem_Ioo] at h₁ h₂ h₃
  refine h i j k (x₁ - N) ⟨by linarith [h₁.1], by linarith [h₁.2]⟩ (x₂ - N)
    ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ (x₃ - N) ⟨by linarith [h₃.1], by linarith [h₃.2]⟩ (n - 3 * N) ?_
  push_cast; linarith

theorem rational_shift (h : T.Rational) : (shiftTrio T N).Rational := by
  obtain ⟨hA, hB, hC⟩ := h
  have key : ∀ x : ℝ, (∃ q : ℚ, x = q) → ∃ q : ℚ, x + (N : ℝ) = q := by
    rintro x ⟨q, rfl⟩; exact ⟨q + N, by push_cast; ring⟩
  exact ⟨fun i => ⟨key _ (hA i).1, key _ (hA i).2⟩, fun i => ⟨key _ (hB i).1, key _ (hB i).2⟩,
    fun i => ⟨key _ (hC i).1, key _ (hC i).2⟩⟩

theorem leftContact_shift : (shiftTrio T N).LeftContact = T.LeftContact := by
  funext i j k
  simp only [Trio.LeftContact, K_shift, eq_iff_iff]
  simp only [shiftTrio, shiftList]
  push_cast
  constructor <;> intro h <;> linarith

theorem rightContact_shift : (shiftTrio T N).RightContact = T.RightContact := by
  funext i j k
  simp only [Trio.RightContact, K_shift, eq_iff_iff]
  simp only [shiftTrio, shiftList]
  push_cast
  constructor <;> intro h <;> linarith

/-- the matched minimum with all lifts moved by `N` -/
def shiftMM (MM : MatchedMinimum m₁ m₂ m₃) (N : ℤ) : MatchedMinimum m₁ m₂ m₃ where
  T := shiftTrio MM.T N
  minimal := minimal_shift MM.T N MM.minimal
  balanced := by
    have h := MM.balanced
    simpa only [Trio.Balanced, shiftTrio, mass_shift] using h
  quarter_lt := by have h := MM.quarter_lt; simpa only [shiftTrio, mass_shift] using h
  le_third := by have h := MM.le_third; simpa only [shiftTrio, mass_shift] using h
  counts := MM.counts
  ratio := MM.ratio
  liftAvoid := liftAvoid_shift MM.T N MM.liftAvoid
  rational := rational_shift MM.T N MM.rational
  leftRank := by rw [leftContact_shift]; exact MM.leftRank
  rightRank := by rw [rightContact_shift]; exact MM.rightRank
  leftMatch := by rw [leftContact_shift]; exact MM.leftMatch
  rightMatch := by rw [rightContact_shift]; exact MM.rightMatch

/-- **normalization**: a matched minimum gives one, with the same counts, whose lifted starts are nonnegative -/
theorem exists_nonneg (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ MM' : MatchedMinimum m₁ m₂ m₃, ∀ a, 0 ≤ MM'.T.startOf a := by
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ a, |MM.T.startOf a|)
  refine ⟨shiftMM MM N, fun a => ?_⟩
  have h1 : |MM.T.startOf a| ≤ ∑ a, |MM.T.startOf a| :=
    Finset.single_le_sum (f := fun a => |MM.T.startOf a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (shiftMM MM N).T.startOf a = MM.T.startOf a + N := by
    rcases a with i | j | k <;> simp [shiftMM, shiftTrio, shiftList, Trio.startOf]
  rw [h2]
  have := neg_abs_le (MM.T.startOf a)
  linarith

end CirclePlan.Assemble
