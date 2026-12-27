import P.Bridge.Contact
import P.Bridge.Windows.Symm
import P.Bridge.Extremal.Covers
import P.Bridge.Assemble.LowDensityHyps
import P.Bridge.HalfB.Facts

/-!
# Blocks B7, B8 (contact, Steps C6, C7) for the assembly: the trace pair bound

Step 6.4 is `Contact.ratio_strict_above_four'` (and 6.5 as `Contact.above_four''`)
with two inputs: (W) above four, which the chain has (field
`no_windows_above_four`), and `Contact.TracePairBound M`. Here `TracePairBound M` is derived for every
circle model from `Prop211`: `diam_pair'` gives the two-diameter bound for every
pair of sides (`Windows.pairDiam_of_diamPair`), and
`Windows.no_pair_trace_windows` (w5 Lemma fourinputs (a)) turns it into the absence
of two trace windows of total length `< 1` for the character `k • χ` (`Contact.mulChar`), which
`Contact.window_of_inArc` relates to arcs of `ℝ/Nℤ`. The same bound with `k = 1` and any pair of
distinct cores is contact's `PairOne M i j`, the input of 7.1–7.3 (`Contact.cnt_ne_two''`).
-/

open Set MeasureTheory

namespace BridgePlan.Assemble

open LowDensity

theorem diamPairW_A (L : LowDensityHyps) : Windows.DiamPairStmt :=
  fun p _ A B C h d hd n m hB hC => diam_pair' (L.prop211 p) A B C h d hd n m hB hC

/-- Every core of a circle model is nonempty (volumes `1, 1, N − 3`, and `N ≥ 4`). -/
theorem circleModel_A_nonempty {F : FailSeq} (M : CircleModel F) (i : Fin 3) : (M.A i).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  have hN : 4 ≤ M.N := by
    have h1 := M.hNα
    have h2 := M.α_range.2
    have h3 := M.Npos
    nlinarith
  have hpos : @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A i) ≠ 0 := by
    fin_cases i
    · show @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A 0) ≠ 0
      rw [M.vol.1]; exact one_ne_zero
    · show @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A 1) ≠ 0
      rw [M.vol.2.1]; exact one_ne_zero
    · show @volume _ (@AddCircle.measureSpace M.N ⟨M.Npos⟩) (M.A 2) ≠ 0
      rw [M.vol.2.2]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  exact hpos (by rw [he, measure_empty])

theorem circleModel_K_nonempty {F : FailSeq} (M : CircleModel F) (i : Fin 3) : (M.K i).Nonempty := by
  obtain ⟨x, hx⟩ := circleModel_A_nonempty M i
  rw [M.hA i] at hx
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
  exact ⟨_, by rw [M.hK i]; exact ⟨_, ⟨z, M.coreSubTrace i hz, rfl⟩, rfl⟩⟩

/-- **The trace pair bound** for every circle model, every pair of distinct cores and every
multiplier `k > 0`, from `Prop211`. -/
theorem pairBound_A (L : LowDensityHyps) {F : FailSeq} (M : CircleModel F) (i j : Fin 3)
    (hij : i ≠ j) (k : ℕ) (hk : 0 < k) (σ τ ℓ₁ ℓ₂ : ℝ) (hlt : ℓ₁ + ℓ₂ < M.N)
    (h0 : ∀ x ∈ M.K i, k • x ∈ CirclePlan.arc M.N σ ℓ₁)
    (h1 : ∀ y ∈ M.K j, k • y ∈ CirclePlan.arc M.N τ ℓ₂) : False := by
  have hnn : ∀ (i : Fin 3) (σ ℓ : ℝ),
      (∀ x ∈ M.K i, k • x ∈ CirclePlan.arc M.N σ ℓ) → 0 ≤ ℓ := by
    intro i σ ℓ h
    obtain ⟨x, hx⟩ := circleModel_K_nonempty M i
    obtain ⟨z, hz, -⟩ := h x hx
    linarith [hz.1, hz.2]
  have l1 := hnn i σ ℓ₁ h0
  have l2 := hnn j τ ℓ₂ h1
  obtain ⟨c₁, hc₁⟩ := Contact.window_of_inArc M k hk (M.Cr.K i) ℓ₁ ⟨σ, by
    rintro _ ⟨y, hy, rfl⟩; rw [← M.hK i] at hy; exact h0 y hy⟩
  obtain ⟨c₂, hc₂⟩ := Contact.window_of_inArc M k hk (M.Cr.K j) ℓ₂ ⟨τ, by
    rintro _ ⟨y, hy, rfl⟩; rw [← M.hK j] at hy; exact h1 y hy⟩
  exact Windows.no_pair_trace_windows M.toGoodLimit (Windows.pairDiam_of_diamPair (diamPairW_A L) F)
    (Contact.mulChar M k hk) i j hij c₁ c₂ (ℓ₁ / M.N) (ℓ₂ / M.N)
    (div_nonneg l1 M.Npos.le) (div_nonneg l2 M.Npos.le)
    (by rw [← add_div, div_lt_one M.Npos]; exact hlt) hc₁ hc₂

/-- Contact's `TracePairBound M` (6.4). -/
theorem tracePairBound_A (L : LowDensityHyps) {F : FailSeq} (M : CircleModel F) :
    Contact.TracePairBound M :=
  fun k hk σ τ ℓ₁ ℓ₂ hlt ⟨h0, h1⟩ => pairBound_A L M 0 1 (by decide) k hk σ τ ℓ₁ ℓ₂ hlt h0 h1

/-- Contact's `PairOne M i j` (7.1–7.3), every pair of distinct cores. -/
theorem pairOne_A (L : LowDensityHyps) {F : FailSeq} (M : CircleModel F) (i j : Fin 3) (hij : i ≠ j) :
    Contact.PairOne M i j :=
  fun σ τ ℓ₁ ℓ₂ hlt ⟨h0, h1⟩ => pairBound_A L M i j hij 1 one_pos σ τ ℓ₁ ℓ₂ hlt
    (fun x hx => by rw [one_nsmul]; exact h0 hx) (fun y hy => by rw [one_nsmul]; exact h1 hy)

/-- Contact's `TrioSat` (input of §8, `Contact.not_three_translates'`): every side of an extremal
failure is saturated, from `HalfB.extremal_saturated_side` (lowdensity's
`Extremal.saturated`, re-proved). -/
theorem trioSat_A (F : FailSeq) (n : ℕ) : @Contact.TrioSat (F.p n) (F.fact n) (F.A n) (F.B n) (F.C n) := by
  have := F.fact n
  have h := F.extremal n
  refine ⟨fun x hx => HalfB.extremal_saturated_side h 0 x hx, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, a, ha, e⟩ := HalfB.extremal_saturated_side h 1 x hx
    exact ⟨a, ha, c, hc, by linear_combination e⟩
  · obtain ⟨a, ha, b, hb, e⟩ := HalfB.extremal_saturated_side h 2 x hx
    exact ⟨a, ha, b, hb, by linear_combination e⟩

end BridgePlan.Assemble
