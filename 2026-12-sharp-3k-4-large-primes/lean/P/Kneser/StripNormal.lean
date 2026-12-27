import P.Kneser.StripInterval
import P.Kneser.StripLarge
import P.Kneser.StripSmall

/-!
# Normalizing the position for the strip theorem

Horizontal translations `(τ, 0) +ᵥ X` preserve sheet structure, masses and sheet labels; they move
the projections of `A, B` to `[0, M]`, `[0, N]` with points over the extremes. `strip_core`
proves the strip theorem when the span of `B` is at most that of `A`.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma stripSlice_shift (τ : ℝ) (X : Set (ℝ × F)) (e : F) :
    stripSlice (((τ, (0 : F)) : ℝ × F) +ᵥ X) e = τ +ᵥ stripSlice X e := by
  ext x
  simp only [stripSlice, mem_setOf_eq, Set.mem_vadd_set, vadd_eq_add, Prod.exists, Prod.mk_add_mk,
    Prod.mk.injEq, zero_add]
  constructor
  · rintro ⟨y, g, hy, h1, rfl⟩; exact ⟨y, hy, h1⟩
  · rintro ⟨y, hy, h1⟩; exact ⟨y, e, hy, h1, rfl⟩

omit [DecidableEq F] in
lemma rawMass_shift (τ : ℝ) (X : Set (ℝ × F)) :
    rawMass (((τ, (0 : F)) : ℝ × F) +ᵥ X) = rawMass X := by
  unfold rawMass
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [stripSlice_shift, measure_vadd]

omit [Fintype F] [DecidableEq F] in
lemma isStripArcUnion_shift (τ : ℝ) {X : Set (ℝ × F)} (hX : IsStripArcUnion X) :
    IsStripArcUnion (((τ, (0 : F)) : ℝ × F) +ᵥ X) := by
  intro e
  obtain ⟨m, c, ℓ, hℓ, he⟩ := hX e
  refine ⟨m, fun i => c i + τ, ℓ, hℓ, ?_⟩
  rw [stripSlice_shift, he, Set.vadd_set_iUnion]
  refine iUnion_congr fun i => ?_
  ext x
  simp only [Set.mem_vadd_set, vadd_eq_add, mem_Icc]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; exact ⟨x - τ, ⟨by linarith, by linarith⟩, by ring⟩

omit [Fintype F] [DecidableEq F] in
lemma stripSheets_shift (τ : ℝ) (X : Set (ℝ × F)) :
    stripSheets (((τ, (0 : F)) : ℝ × F) +ᵥ X) = stripSheets X := by
  ext e
  simp only [stripSheets, mem_setOf_eq, stripSlice_shift, Set.vadd_set_nonempty]

omit [Fintype F] [DecidableEq F] in
lemma shift_add_shift (a b : ℝ) (X Y : Set (ℝ × F)) :
    (((a, (0 : F)) : ℝ × F) +ᵥ X) + (((b, (0 : F)) : ℝ × F) +ᵥ Y) =
      (((a + b, (0 : F)) : ℝ × F) +ᵥ (X + Y)) := by
  ext p
  simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    ext <;> simp <;> ring
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
    ext <;> simp <;> ring

omit [Fintype F] [DecidableEq F] in
lemma fst_image_eq (X : Set (ℝ × F)) : Prod.fst '' X = ⋃ e, stripSlice X e := by
  ext x
  simp only [mem_image, mem_iUnion, stripSlice, mem_setOf_eq, Prod.exists, exists_and_right,
    exists_eq_right]

omit [DecidableEq F] in
lemma isCompact_fst_image {X : Set (ℝ × F)} (hX : IsStripArcUnion X) :
    IsCompact (Prod.fst '' X) := by
  rw [fst_image_eq]
  exact isCompact_iUnion fun e => isCompact_stripSlice_of hX e

omit [DecidableEq F] in
lemma hspan_pos {X : Set (ℝ × F)} (hX : IsStripArcUnion X) (hne : X.Nonempty) : 0 < hspan X := by
  obtain ⟨⟨x, e⟩, hx⟩ := hne
  obtain ⟨m, c, ℓ, hℓ, he⟩ := hX e
  have : x ∈ stripSlice X e := hx
  rw [he, mem_iUnion] at this
  obtain ⟨i, -⟩ := this
  have hc := isCompact_fst_image hX
  have h1 : c i ∈ Prod.fst '' X := ⟨(c i, e), by
    show c i ∈ stripSlice X e; rw [he]; exact mem_iUnion.2 ⟨i, le_rfl, by linarith [hℓ i]⟩, rfl⟩
  have h2 : c i + ℓ i ∈ Prod.fst '' X := ⟨(c i + ℓ i, e), by
    show c i + ℓ i ∈ stripSlice X e; rw [he]; exact mem_iUnion.2 ⟨i, by linarith [hℓ i], le_rfl⟩,
    rfl⟩
  have := le_csSup hc.bddAbove h2
  have := csInf_le hc.bddBelow h1
  unfold hspan
  linarith [hℓ i]

/-- The strip theorem in raw units, when the span of `B` is at most that of `A`. -/
theorem strip_core {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hgen : AddSubgroup.closure ((stripSheets A - stripSheets A) ∪ (stripSheets B - stripSheets B))
      = ⊤)
    (hd : rawMass (A + B) - rawMass A - rawMass B < min (rawMass A) (rawMass B))
    (hNM : hspan B ≤ hspan A) :
    (Fintype.card F : ℝ) * hspan A ≤ rawMass (A + B) - rawMass B ∧
      (Fintype.card F : ℝ) * hspan B ≤ rawMass (A + B) - rawMass A ∧
      ∃ x : ℝ, Icc x (x + (rawMass A + rawMass B) / Fintype.card F) ×ˢ (univ : Set F) ⊆ A + B := by
  have hcA := isCompact_fst_image hA
  have hcB := isCompact_fst_image hB
  have hPA : (Prod.fst '' A).Nonempty := hAne.image _
  have hPB : (Prod.fst '' B).Nonempty := hBne.image _
  set α₀ := sInf (Prod.fst '' A)
  set α₁ := sSup (Prod.fst '' A)
  set β₀ := sInf (Prod.fst '' B)
  set β₁ := sSup (Prod.fst '' B)
  obtain ⟨⟨a0, f₀⟩, hf₀, ha0⟩ := hcA.sInf_mem hPA
  obtain ⟨⟨a1, f₁⟩, hf₁, ha1⟩ := hcA.sSup_mem hPA
  obtain ⟨⟨b0, g₀⟩, hg₀, hb0⟩ := hcB.sInf_mem hPB
  obtain ⟨⟨b1, g₁⟩, hg₁, hb1⟩ := hcB.sSup_mem hPB
  simp only at ha0 ha1 hb0 hb1
  subst ha0 ha1 hb0 hb1
  have hM : hspan A = α₁ - α₀ := rfl
  have hN : hspan B = β₁ - β₀ := rfl
  have hNpos := hspan_pos hB hBne
  set A' := (((-α₀, (0 : F)) : ℝ × F) +ᵥ A)
  set B' := (((-β₀, (0 : F)) : ℝ × F) +ᵥ B)
  have hA' : IsStripArcUnion A' := isStripArcUnion_shift _ hA
  have hB' : IsStripArcUnion B' := isStripArcUnion_shift _ hB
  have hrA : rawMass A' = rawMass A := rawMass_shift _ _
  have hrB : rawMass B' = rawMass B := rawMass_shift _ _
  have hAB' : A' + B' = (((-α₀ + -β₀, (0 : F)) : ℝ × F) +ᵥ (A + B)) := shift_add_shift _ _ _ _
  have hrAB : rawMass (A' + B') = rawMass (A + B) := by rw [hAB', rawMass_shift]
  have hgen' : AddSubgroup.closure ((stripSheets A' - stripSheets A') ∪
      (stripSheets B' - stripSheets B')) = ⊤ := by
    rw [stripSheets_shift, stripSheets_shift]; exact hgen
  have hAI : ∀ e, stripSlice A' e ⊆ Icc 0 (hspan A) := by
    intro e
    rw [stripSlice_shift]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Prod.fst '' A := ⟨(y, e), hy, rfl⟩
    have h1 := csInf_le hcA.bddBelow hy'
    have h2 := le_csSup hcA.bddAbove hy'
    simp only [vadd_eq_add, mem_Icc, hM]
    constructor <;> linarith
  have hBI : ∀ e, stripSlice B' e ⊆ Icc 0 (hspan B) := by
    intro e
    rw [stripSlice_shift]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Prod.fst '' B := ⟨(y, e), hy, rfl⟩
    have h1 := csInf_le hcB.bddBelow hy'
    have h2 := le_csSup hcB.bddAbove hy'
    simp only [vadd_eq_add, mem_Icc, hN]
    constructor <;> linarith
  have hBI' : ∀ e, stripSlice B' e ⊆ Icc 0 (hspan A) :=
    fun e => (hBI e).trans (Icc_subset_Icc le_rfl hNM)
  have hmem : ∀ (τ : ℝ) (X : Set (ℝ × F)) (x : ℝ) (e : F), (x, e) ∈ X →
      (τ + x, e) ∈ (((τ, (0 : F)) : ℝ × F) +ᵥ X) := fun τ X x e h =>
    ⟨(x, e), h, by simp⟩
  have h0 : ((0 : ℝ), f₀) ∈ A' := by
    have := hmem (-α₀) A α₀ f₀ hf₀; rwa [neg_add_cancel] at this
  have h1 : (hspan A, f₁) ∈ A' := by
    have := hmem (-α₀) A α₁ f₁ hf₁; rwa [show -α₀ + α₁ = hspan A by rw [hM]; ring] at this
  have g0 : ((0 : ℝ), g₀) ∈ B' := by
    have := hmem (-β₀) B β₀ g₀ hg₀; rwa [neg_add_cancel] at this
  have g1 : (hspan B, g₁) ∈ B' := by
    have := hmem (-β₀) B β₁ g₁ hg₁; rwa [show -β₀ + β₁ = hspan B by rw [hN]; ring] at this
  have hB'ne : B'.Nonempty := ⟨_, g0⟩
  have hd' : rawMass (A' + B') - rawMass A' - rawMass B' < min (rawMass A') (rawMass B') := by
    rw [hrA, hrB, hrAB]; exact hd
  have hLS := larger_span hA' hB' hB'ne hgen' (hNpos.trans_le hNM) h0 h1 hAI hBI' hd'
  rw [hrAB, hrB] at hLS
  have hmin := min_le_right (rawMass A) (rawMass B)
  have hMlt : (Fintype.card F : ℝ) * hspan A < rawMass A' + rawMass B' := by
    rw [hrA, hrB]; linarith
  have hSS := smaller_span hA' hB' hNpos hNM g0 g1 hAI hBI hMlt
  rw [hrAB, hrA] at hSS
  have hIV := interval_all_sheets hA' hB' hNpos.le hNM h0 h1 hAI hBI
    (by rw [hrAB, hrB]; exact hLS) (by rw [hrAB, hrA, hrB]; linarith)
  obtain ⟨x, hx⟩ := hIV
  refine ⟨hLS, hSS, x + α₀ + β₀, ?_⟩
  rintro ⟨z, e⟩ ⟨hz, -⟩
  have hz' : (z - α₀ - β₀, e) ∈ A' + B' := by
    refine hx ⟨⟨by linarith [hz.1], ?_⟩, mem_univ e⟩
    rw [hrA, hrB]
    linarith [hz.2]
  rw [hAB'] at hz'
  obtain ⟨p, hp, hpe⟩ := hz'
  have : p = (z, e) := by
    have hpe' : ((-α₀ + -β₀, (0 : F)) : ℝ × F) + p = (z - α₀ - β₀, e) := hpe
    rw [Prod.ext_iff] at hpe'
    simp only [Prod.fst_add, Prod.snd_add, zero_add] at hpe'
    have hpe := hpe'
    ext
    · linarith [hpe.1]
    · exact hpe.2
  rw [← this]
  exact hp

end CirclePlan
