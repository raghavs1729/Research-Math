import P.Kneser.StripMult
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The smaller span (finite/strip.md l.94–101)

`CirclePlan.smaller_span`: if `B ⊆ [0, N] × F` has points over `0` and `N`, `A ⊆ [0, M] × F` with
`N ≤ M` and `|F|·M < μA + μB` (raw units), then `|F|·N ≤ μ(A + B) − μA`.

Quotient by the extrema of `B`: the image of `A` (restricted to `[0, N]`) and of `B` have total mass
above that of the quotient, so their sum is everything (`add_eq_univ_of_mass`), and the
multiplicity inequality with the roles exchanged gives the claim.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Classical Finset

/-- Two sets of `ℝ/Lℤ × Q` whose masses exceed the total add up to everything. -/
lemma add_eq_univ_of_mass {L : ℝ} [hL : Fact (0 < L)] {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {X Y : Set (AddCircle L × Q)} (hXm : ∀ q, MeasurableSet (slice X q))
    (h : L * Fintype.card Q < mass X + mass Y) : X + Y = univ := by
  refine eq_univ_of_forall fun ⟨z, q⟩ => ?_
  by_contra hz
  have hq : ∀ q₁, (volume (slice X q₁)).toReal + (volume (slice Y (q - q₁))).toReal ≤ L := by
    intro q₁
    set S₂ := z +ᵥ -(slice Y (q - q₁))
    have hdisj : Disjoint (slice X q₁) S₂ := by
      refine Set.disjoint_left.2 fun w hw hw2 => hz ?_
      obtain ⟨y, hy, rfl⟩ := hw2
      refine ⟨(z +ᵥ y, q₁), hw, (-y, q - q₁), hy, ?_⟩
      show (z +ᵥ y, q₁) + (-y, q - q₁) = (z, q)
      rw [Prod.mk_add_mk, vadd_eq_add, add_neg_cancel_right, add_sub_cancel]
    have hS₂ : volume S₂ = volume (slice Y (q - q₁)) := by
      rw [measure_vadd, Measure.measure_neg]
    rw [← hS₂, ← ENNReal.toReal_add (volume_ne_top' _) (volume_ne_top' _),
      ← measure_union' hdisj (hXm q₁)]
    have := ENNReal.toReal_mono (volume_ne_top' (univ : Set (AddCircle L)))
      (measure_mono (subset_univ (slice X q₁ ∪ S₂)))
    rwa [AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le] at this
  have hsum := Finset.sum_le_sum fun q₁ (_ : q₁ ∈ Finset.univ) => hq q₁
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hY : ∑ q₁, (volume (slice Y (q - q₁))).toReal = mass Y :=
    Fintype.sum_equiv (Equiv.subLeft q) _ _ (fun _ => rfl)
  rw [hY] at hsum
  unfold mass at h hsum
  linarith [mul_comm L (Fintype.card Q : ℝ)]

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- **The smaller span**, raw units. -/
theorem smaller_span {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    {M N : ℝ} (hN : 0 < N) (hNM : N ≤ M) {g₀ g₁ : F} (h0 : ((0 : ℝ), g₀) ∈ B) (h1 : (N, g₁) ∈ B)
    (hAI : ∀ e, stripSlice A e ⊆ Icc 0 M) (hBI : ∀ e, stripSlice B e ⊆ Icc 0 N)
    (hM : (Fintype.card F : ℝ) * M < rawMass A + rawMass B) :
    (Fintype.card F : ℝ) * N ≤ rawMass (A + B) - rawMass A := by
  set g := g₁ - g₀
  set K := AddSubgroup.zmultiples g
  have hr : 0 < addOrderOf g := addOrderOf_pos g
  have hL : 0 < (addOrderOf g : ℝ) * N := mul_pos (by exact_mod_cast hr) hN
  have : Fact (0 < (addOrderOf g : ℝ) * N) := ⟨hL⟩
  obtain ⟨χ, hχ⟩ := exists_chi N g
  set Φ := stripQuot χ K
  have hlam : Φ (N, g) = 0 := by
    rw [stripQuot_apply, hχ, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero]
    simp [K]
  have hmult := multiplicity_ineq (A := B) (B := A) (isCompact_stripSlice_add hB hA) hN h0 h1 χ K
    hlam
  rw [Set.image_add Φ, add_comm B A] at hmult
  -- the part of `A` over `[0, N]`
  set A' := {p ∈ A | p.1 ≤ N}
  have hA'e : ∀ e, stripSlice A' e = stripSlice A e ∩ Iic N := fun e => rfl
  have hAm : ∀ e, MeasurableSet (stripSlice A e) :=
    fun e => (isCompact_stripSlice_of hA e).isClosed.measurableSet
  have hBm : ∀ e, MeasurableSet (stripSlice B e) :=
    fun e => (isCompact_stripSlice_of hB e).isClosed.measurableSet
  have hA'm : ∀ e, MeasurableSet (stripSlice A' e) := fun e => (hAm e).inter measurableSet_Iic
  have hA'I : ∀ e, stripSlice A' e ⊆ Icc 0 N := fun e x hx => ⟨(hAI e hx.1).1, hx.2⟩
  have hA'ge : ∀ e, (volume (stripSlice A e)).toReal - (M - N) ≤ (volume (stripSlice A' e)).toReal := by
    intro e
    have h1 : volume (stripSlice A e) ≤ volume (stripSlice A' e) + volume (Ioc N M) := by
      refine (measure_le_inter_add_sdiff _ _ (Iic N)).trans (add_le_add le_rfl (measure_mono ?_))
      intro x hx
      exact ⟨not_le.1 hx.2, (hAI e hx.1).2⟩
    rw [Real.volume_Ioc] at h1
    have hfin : volume (stripSlice A' e) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_stripSlice_of hA e).measure_lt_top.ne
        (measure_mono fun x hx => hx.1)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)] at h2
    linarith
  have hXA' := mass_image_ge hN g χ hχ A' hA'm hA'I
  have hXB := mass_image_ge hN g χ hχ B hBm hBI
  have hmono : mass (Φ '' A') ≤ mass (Φ '' A) := by
    unfold mass
    exact Finset.sum_le_sum fun q _ => ENNReal.toReal_mono (volume_ne_top' _)
      (measure_mono fun y hy => image_mono (sep_subset A _) hy)
  have hraw : rawMass A - Fintype.card F * (M - N) ≤ ∑ e, (volume (stripSlice A' e)).toReal := by
    have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hA'ge e
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  -- the cardinality of the quotient
  have hcard : (Fintype.card (F ⧸ K) : ℝ) * (addOrderOf g) = Fintype.card F := by
    have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    rw [Nat.card_zmultiples, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact_mod_cast this.symm
  have hfill : Φ '' B + Φ '' A = univ := by
    refine add_eq_univ_of_mass (fun q => ?_) ?_
    · rw [slice_image_stripQuot]
      refine Finset.measurableSet_biUnion _ fun e _ => MeasurableSet.const_vadd ?_ _
      exact (isCompact_stripSlice_of hB e |>.image (AddCircle.continuous_mk' _)).isClosed
        |>.measurableSet
    · have hXB' : rawMass B ≤ mass (Φ '' B) := hXB
      have e1 : (addOrderOf g : ℝ) * N * Fintype.card (F ⧸ K) = Fintype.card F * N := by
        rw [← hcard]; ring
      rw [e1]
      linarith
  have hmassU : mass (Φ '' B + Φ '' A) = Fintype.card F * N := by
    rw [hfill]
    unfold mass
    have : ∀ q : F ⧸ K, (volume (slice (univ : Set (AddCircle ((addOrderOf g : ℝ) * N) × (F ⧸ K))) q)).toReal
        = (addOrderOf g : ℝ) * N := by
      intro q
      rw [show slice (univ : Set (AddCircle ((addOrderOf g : ℝ) * N) × (F ⧸ K))) q = univ from rfl,
        AddCircle.measure_univ, ENNReal.toReal_ofReal hL.le]
    rw [Finset.sum_congr rfl fun q _ => this q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hcard]
    ring
  rw [hmassU] at hmult
  linarith

end CirclePlan
