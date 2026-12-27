import P.Kneser.StripImage

/-!
# The multiplicity inequality of the strip theorem (finite/strip.md (1), UNCLEAR U6)

If `(0, f₀), (M, f₁) ∈ A`, `λ = (M, f₁ − f₀)` and `Φ` kills `λ`, then
`Σ_e μ(B_e) + mass (Φ '' (A + B)) ≤ Σ_e μ((A + B)_e)`.

Proof (replacing the text's fiberwise count): `B' = (0, f₀) + B` and `B' + λ = (M, f₁) + B` lie in
`T = A + B`; the set `D = {t ∈ T | t + λ ∉ T}` is disjoint from `B'`, and every point of `T` has a
translate `t + kλ ∈ D` (`T` is bounded), so `Φ '' D = Φ '' T` and
`mass (Φ '' T) ≤ Σ μ(D_e) ≤ Σ μ(T_e) − Σ μ(B_e)`.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Classical

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma stripSlice_add (X Y : Set (ℝ × F)) (h : F) :
    stripSlice (X + Y) h = ⋃ e, stripSlice X e + stripSlice Y (h - e) := by
  ext x
  simp only [stripSlice, mem_ofPred_eq, mem_iUnion, Set.mem_add]
  constructor
  · rintro ⟨⟨a, e⟩, ha, ⟨b, g⟩, hb, he⟩
    rw [Prod.mk_add_mk, Prod.mk.injEq] at he
    refine ⟨e, a, ha, b, ?_, he.1⟩
    rw [← he.2, add_sub_cancel_left]
    exact hb
  · rintro ⟨e, a, ha, b, hb, rfl⟩
    exact ⟨(a, e), ha, (b, h - e), hb, by rw [Prod.mk_add_mk, add_sub_cancel]⟩

omit [AddCommGroup F] [Fintype F] [DecidableEq F] in
lemma isCompact_stripSlice_of {X : Set (ℝ × F)} (hX : IsStripArcUnion X) (e : F) :
    IsCompact (stripSlice X e) := by
  obtain ⟨m, c, ℓ, -, he⟩ := hX e
  rw [he]
  exact isCompact_iUnion fun i => isCompact_Icc

omit [DecidableEq F] in
lemma isCompact_stripSlice_add {X Y : Set (ℝ × F)} (hX : IsStripArcUnion X)
    (hY : IsStripArcUnion Y) (h : F) : IsCompact (stripSlice (X + Y) h) := by
  rw [stripSlice_add]
  exact isCompact_iUnion fun e => (isCompact_stripSlice_of hX e).add (isCompact_stripSlice_of hY _)

omit [DecidableEq F] in
/-- **Multiplicity inequality** (1) of finite/strip.md. -/
theorem multiplicity_ineq {A B : Set (ℝ × F)} (hTs : ∀ e, IsCompact (stripSlice (A + B) e))
    {M : ℝ} (hM : 0 < M) {f₀ f₁ : F}
    (h0 : ((0 : ℝ), f₀) ∈ A) (h1 : (M, f₁) ∈ A) {L : ℝ} [Fact (0 < L)]
    (χ : F →+ AddCircle L) (N : AddSubgroup F)
    (hlam : stripQuot χ N (M, f₁ - f₀) = 0) :
    rawMass B + mass (stripQuot χ N '' (A + B)) ≤ rawMass (A + B) := by
  set T := A + B
  set lam : ℝ × F := (M, f₁ - f₀)
  set D := {t ∈ T | t + lam ∉ T}
  have hTm : ∀ e, MeasurableSet (stripSlice T e) := fun e => (hTs e).isClosed.measurableSet
  have hTf : ∀ e, volume (stripSlice T e) ≠ ⊤ := fun e => (hTs e).measure_lt_top.ne
  -- sheets of `D`
  have hDe : ∀ e, stripSlice D e = stripSlice T e \ ((-M) +ᵥ stripSlice T (e + (f₁ - f₀))) := by
    intro e
    ext x
    simp only [stripSlice, D, lam, mem_ofPred_eq, mem_sdiff, Set.mem_vadd_set, vadd_eq_add,
      Prod.mk_add_mk, not_exists, not_and]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, fun y hy hyx => hx' ?_⟩
      rw [← hyx, show -M + y + M = y by ring]
      exact hy
    · rintro ⟨hx, hx'⟩
      exact ⟨hx, fun h => hx' (x + M) h (by ring)⟩
  have hDm : ∀ e, MeasurableSet (stripSlice D e) := fun e => by
    rw [hDe]
    exact (hTm e).diff ((hTm _).const_vadd _)
  have hDf : ∀ e, volume (stripSlice D e) ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top (hTf e) (measure_mono fun x hx => hx.1)
  -- `Φ '' D = Φ '' T`
  choose bnd hbnd using fun e => (hTs e).bddAbove
  set hi := Finset.univ.sup' Finset.univ_nonempty bnd
  have hhi : ∀ t ∈ T, t.1 ≤ hi := fun t ht =>
    (hbnd t.2 (show t.1 ∈ stripSlice T t.2 from ht)).trans (Finset.le_sup' bnd (Finset.mem_univ _))
  have himg : stripQuot χ N '' T ⊆ stripQuot χ N '' D := by
    rintro _ ⟨t, ht, rfl⟩
    have hex : ∃ k : ℕ, t + (k + 1) • lam ∉ T := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((hi - t.1) / M)
      refine ⟨k, fun hmem => ?_⟩
      have := hhi _ hmem
      simp only [lam, Prod.fst_add, Prod.smul_fst, nsmul_eq_mul] at this
      push_cast at this
      rw [div_lt_iff₀ hM] at hk
      nlinarith
    let k := Nat.find hex
    have hk1 : t + (k + 1) • lam ∉ T := Nat.find_spec hex
    have hk0 : t + k • lam ∈ T := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk, zero_smul, add_zero]; exact ht
      · have := Nat.find_min hex (Nat.sub_lt hk one_pos)
        have e1 : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hk
        rw [not_not, e1] at this
        exact this
    refine ⟨t + k • lam, ⟨hk0, ?_⟩, ?_⟩
    · rwa [add_assoc, ← succ_nsmul]
    · rw [map_add, map_nsmul, hlam, smul_zero, add_zero]
  have hDT : D ⊆ T := fun t ht => ht.1
  have hΦ : stripQuot χ N '' T = stripQuot χ N '' D :=
    subset_antisymm himg (image_mono hDT)
  -- `B' = (0, f₀) + B` is disjoint from `D`
  have hB'e : ∀ e, stripSlice B (e - f₀) ⊆ stripSlice T e := by
    intro e x hx
    show (x, e) ∈ A + B
    have := Set.add_mem_add h0 hx
    simpa using this
  have hB'D : ∀ e, Disjoint (stripSlice B (e - f₀)) (stripSlice D e) := by
    intro e
    refine Set.disjoint_left.2 fun x hx hxD => hxD.2 ?_
    show (x, e) + lam ∈ A + B
    have e1 : ((x, e) + lam : ℝ × F) = (M, f₁) + (x, e - f₀) := by
      simp only [lam, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> abel
    rw [e1]
    exact Set.add_mem_add h1 hx
  have hsheet : ∀ e, (volume (stripSlice B (e - f₀))).toReal + (volume (stripSlice D e)).toReal ≤
      (volume (stripSlice T e)).toReal := by
    intro e
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top (hTf e) (measure_mono (hB'e e))) (hDf e),
      ← measure_union (hB'D e) (hDm e)]
    exact ENNReal.toReal_mono (hTf e) (measure_mono (union_subset (hB'e e) fun x hx => hx.1))
  have hB : rawMass B = ∑ e, (volume (stripSlice B (e - f₀))).toReal :=
    (Fintype.sum_equiv (Equiv.subRight f₀) _ _ (fun e => rfl)).symm
  have hle := mass_image_le χ N D hDm hDf
  rw [← hΦ] at hle
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hsheet e
  rw [Finset.sum_add_distrib] at hsum
  unfold rawMass at hB ⊢
  linarith

end CirclePlan
