import P.Grid.OffsetCount

/-!
# Grid/StripModel — the strip model of B2.12 (minimuminputs.md l.141–152)

For a finite abelian group `F`, injective sheet labels `fA : Fin m₁ → F`, `fB : Fin m₂ → F` and
positive widths `p`, `q`, the sheet intervals `A' = {[0, p_i] × {fA i}}`, `B' = {[0, q_j] × {fB j}}`.
* `mass_model`: `massOf A' = (Σ p) / |F|`;
* `mass_sum_model`: `massOf (A' + B') = (Σ_g L_g) / |F|`, `L_g` the largest `p_i + q_j` with
  `fA i + fB j = g` (all these intervals start at `0`);
* `le_span_model`: `p_i ≤ span A'`.
-/

open Finset MeasureTheory Pointwise

noncomputable section

namespace Circle.Grid

variable {F : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]

theorem volume_iUnion_Icc_zero {ι : Type*} (s : Finset ι) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) :
    volume (⋃ i ∈ s, Set.Icc (0 : ℝ) (ℓ i)) =
      ENNReal.ofReal (if h : s.Nonempty then s.sup' h ℓ else 0) := by
  split_ifs with h
  · have : (⋃ i ∈ s, Set.Icc (0 : ℝ) (ℓ i)) = Set.Icc 0 (s.sup' h ℓ) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
      constructor
      · rintro ⟨i, hi, h0, ht⟩; exact ⟨h0, ht.trans (le_sup' ℓ hi)⟩
      · rintro ⟨h0, ht⟩
        obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' h ℓ
        exact ⟨i, hi, h0, he ▸ ht⟩
    rw [this, Real.volume_Icc, sub_zero]
  · rw [not_nonempty_iff_eq_empty] at h
    subst h; simp

variable {m₁ m₂ : ℕ}

/-- the model of one list -/
def model {m : ℕ} (f : Fin m → F) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i) : SheetIntervals F where
  pieces := univ.image fun i => (f i, (0 : ℝ), p i)
  pos := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hp i

theorem mem_model_toSet {m : ℕ} (f : Fin m → F) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i) (t : ℝ)
    (g : F) : (t, g) ∈ (model f p hp).toSet ↔ ∃ i, f i = g ∧ t ∈ Set.Icc 0 (p i) := by
  simp only [SheetIntervals.toSet, model]
  constructor
  · intro h
    simp only [Set.mem_iUnion] at h
    obtain ⟨x, hx, hmem⟩ := h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨ht, hg⟩ := Set.mem_prod.1 hmem
    exact ⟨i, (Set.mem_singleton_iff.1 hg).symm, ht⟩
  · rintro ⟨i, rfl, ht⟩
    simp only [Set.mem_iUnion]
    exact ⟨_, Finset.mem_image.2 ⟨i, mem_univ _, rfl⟩, Set.mem_prod.2 ⟨ht, rfl⟩⟩

theorem sheet_model {m : ℕ} (f : Fin m → F) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i) (g : F) :
    {t : ℝ | (t, g) ∈ (model f p hp).toSet} =
      ⋃ i ∈ univ.filter (fun i => f i = g), Set.Icc (0 : ℝ) (p i) := by
  ext t
  simp only [Set.mem_setOf_eq, mem_model_toSet, Set.mem_iUnion, Finset.mem_filter, mem_univ,
    true_and, exists_prop]

theorem mass_model {m : ℕ} (f : Fin m → F) (hf : Function.Injective f) (p : Fin m → ℝ)
    (hp : ∀ i, 0 < p i) :
    (SheetIntervals.massOf (model f p hp).toSet).toReal = (∑ i, p i) / Fintype.card F := by
  have hs : ∀ g, volume {t : ℝ | (t, g) ∈ (model f p hp).toSet} =
      ENNReal.ofReal (∑ i ∈ univ.filter (fun i => f i = g), p i) := by
    intro g
    rw [sheet_model, volume_iUnion_Icc_zero _ _ fun i => (hp i).le]
    congr 1
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      have hsingle : univ.filter (fun i' => f i' = g) = {i} := by
        have hig : f i = g := by simpa using hi
        ext i'; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h'; exact hf (h'.trans hig.symm)
        · rintro rfl; exact hig
      simp [hsingle]
    · rw [not_nonempty_iff_eq_empty] at h; rw [h]; simp
  simp only [SheetIntervals.massOf, hs]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => Finset.sum_nonneg fun i _ => (hp i).le,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (Finset.sum_nonneg fun g _ =>
      Finset.sum_nonneg fun i _ => (hp i).le), ENNReal.toReal_natCast]
  congr 1
  rw [Finset.sum_fiberwise]

/-- pairs on the sheet `g` of the sum -/
def pairsOn {m₁ m₂ : ℕ} (fA : Fin m₁ → F) (fB : Fin m₂ → F) (g : F) : Finset (Fin m₁ × Fin m₂) :=
  univ.filter fun r => fA r.1 + fB r.2 = g

theorem sheet_sum_model (fA : Fin m₁ → F) (fB : Fin m₂ → F) (p : Fin m₁ → ℝ) (q : Fin m₂ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (g : F) :
    {t : ℝ | (t, g) ∈ (model fA p hp).toSet + (model fB q hq).toSet} =
      ⋃ r ∈ pairsOn fA fB g, Set.Icc (0 : ℝ) (p r.1 + q r.2) := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, pairsOn, Finset.mem_filter, mem_univ,
    true_and]
  constructor
  · intro h
    obtain ⟨⟨t1, g1⟩, h1, ⟨t2, g2⟩, h2, he⟩ := Set.mem_add.1 h
    obtain ⟨i, rfl, hi⟩ := (mem_model_toSet fA p hp t1 g1).1 h1
    obtain ⟨j, rfl, hj⟩ := (mem_model_toSet fB q hq t2 g2).1 h2
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(i, j), rfl, by constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]⟩
  · rintro ⟨⟨i, j⟩, rfl, ht⟩
    refine Set.mem_add.2 ⟨(min t (p i), fA i), (mem_model_toSet fA p hp _ _).2 ⟨i, rfl, ?_⟩,
      (t - min t (p i), fB j), (mem_model_toSet fB q hq _ _).2 ⟨j, rfl, ?_⟩, ?_⟩
    · exact ⟨le_min ht.1 (hp i).le, min_le_right _ _⟩
    · constructor
      · linarith [min_le_left t (p i)]
      · rcases le_total t (p i) with h | h
        · rw [min_eq_left h]; linarith [hq j]
        · rw [min_eq_right h]; linarith [ht.2]
    · simp

/-- the length of the sheet `g` of the sum -/
def sheetLen (fA : Fin m₁ → F) (fB : Fin m₂ → F) (p : Fin m₁ → ℝ) (q : Fin m₂ → ℝ) (g : F) : ℝ :=
  if h : (pairsOn fA fB g).Nonempty then (pairsOn fA fB g).sup' h (fun r => p r.1 + q r.2) else 0

theorem sheetLen_nonneg (fA : Fin m₁ → F) (fB : Fin m₂ → F) (p : Fin m₁ → ℝ) (q : Fin m₂ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (g : F) : 0 ≤ sheetLen fA fB p q g := by
  unfold sheetLen
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    exact (add_pos (hp r.1) (hq r.2)).le.trans (le_sup' (fun r => p r.1 + q r.2) hr)
  · exact le_refl _

theorem mass_sum_model (fA : Fin m₁ → F) (fB : Fin m₂ → F) (p : Fin m₁ → ℝ) (q : Fin m₂ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    (SheetIntervals.massOf ((model fA p hp).toSet + (model fB q hq).toSet)).toReal =
      (∑ g, sheetLen fA fB p q g) / Fintype.card F := by
  have hs : ∀ g, volume {t : ℝ | (t, g) ∈ (model fA p hp).toSet + (model fB q hq).toSet} =
      ENNReal.ofReal (sheetLen fA fB p q g) := by
    intro g
    rw [sheet_sum_model, volume_iUnion_Icc_zero (pairsOn fA fB g) (fun r => p r.1 + q r.2)
      (fun r => (add_pos (hp r.1) (hq r.2)).le)]
    rfl
  simp only [SheetIntervals.massOf, hs]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => sheetLen_nonneg fA fB p q hp hq g,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (Finset.sum_nonneg fun g _ =>
      sheetLen_nonneg fA fB p q hp hq g), ENNReal.toReal_natCast]

theorem le_span_model {m : ℕ} (f : Fin m → F) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i) (i : Fin m) :
    p i ≤ (model f p hp).span := by
  set S := Prod.fst '' (model f p hp).toSet
  have hmem : ∀ t g, (t, g) ∈ (model f p hp).toSet → t ∈ S := fun t g h => ⟨(t, g), h, rfl⟩
  have hpi : p i ∈ S := hmem _ (f i) ((mem_model_toSet f p hp _ _).2 ⟨i, rfl, (hp i).le, le_refl _⟩)
  have h0 : (0 : ℝ) ∈ S := hmem _ (f i) ((mem_model_toSet f p hp _ _).2 ⟨i, rfl, le_refl _, (hp i).le⟩)
  have hbdd : S ⊆ Set.Icc 0 (∑ i, p i) := by
    rintro _ ⟨⟨t, g⟩, h, rfl⟩
    obtain ⟨i', -, ht⟩ := (mem_model_toSet f p hp t g).1 h
    exact ⟨ht.1, ht.2.trans (Finset.single_le_sum (fun i _ => (hp i).le) (mem_univ i'))⟩
  have h1 : p i ≤ sSup S := le_csSup ⟨_, fun x hx => (hbdd hx).2⟩ hpi
  have h2 : sInf S ≤ 0 := csInf_le ⟨0, fun x hx => (hbdd hx).1⟩ h0
  show p i ≤ sSup S - sInf S
  linarith

end Circle.Grid
