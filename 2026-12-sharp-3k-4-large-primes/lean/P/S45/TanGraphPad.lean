import P.S45.TanGraphFinal

/-!
# S45/TanGraphPad — the inputs for eigen-data with all `d ≥ 1`, and the padded field

`restrictPos ED`: the eigen-data `ED` with the indices of `d = 0` removed (an `EigenData`: `distinct`, `at_x`,
`sum_d`, `factor` survive, as the removed factors are `λ^0 = 1`). `posDelta ED Δ`: `Δ` in the new indexing.
* `gsp_restrict`: `Gsp` is unchanged (for `Δ ⊆ {d ≥ 1}`), hence `Tangent` and `TangentGraphInput` are unchanged;
* `positive_restrict`: `IsPositiveActive` passes to the restriction;
* `tangentGraph_of_pos`: `TangentGraphInput` at every positive active orbit of every eigen-data follows from the
  case of eigen-data with all `d ≥ 1` (the padding test, proved).
* `GraphEigenInputD`: the named input `GraphEigenAll` restricted to eigen-data with all `d ≥ 1` (the hypotheses of
  `GraphPtInput`); `tangentGraphInput_all_D`: the consumers' form from `ChartBaseInput` and
  `GraphEigenInputD`.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-! ## the restriction to `d ≥ 1` -/

/-- the indices with `d ≥ 1`, enumerated -/
def posIdx (ED : EigenData T) : Fin (Fintype.card {s // 1 ≤ ED.d s}) → Fin ED.n :=
  fun i => ((Fintype.equivFin {s // 1 ≤ ED.d s}).symm i).1

theorem posIdx_inj (ED : EigenData T) : Function.Injective (posIdx ED) := fun i j h =>
  (Fintype.equivFin _).symm.injective (Subtype.ext h)

theorem posIdx_d (ED : EigenData T) (i : Fin (Fintype.card {s // 1 ≤ ED.d s})) : 1 ≤ ED.d (posIdx ED i) :=
  ((Fintype.equivFin _).symm i).2

theorem mem_range_posIdx (ED : EigenData T) {s : Fin ED.n} (hs : 1 ≤ ED.d s) : ∃ i, posIdx ED i = s :=
  ⟨Fintype.equivFin _ ⟨s, hs⟩, by simp [posIdx]⟩

theorem sum_posIdx {M : Type*} [AddCommMonoid M] (ED : EigenData T) (f : Fin ED.n → M)
    (hf : ∀ s, ED.d s = 0 → f s = 0) : ∑ i, f (posIdx ED i) = ∑ s, f s := by
  rw [show (∑ i, f (posIdx ED i)) = ∑ x : {s // 1 ≤ ED.d s}, f x.1 from
    (Fintype.equivFin _).symm.sum_comp (fun x : {s // 1 ≤ ED.d s} => f x.1)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun s => 1 ≤ ED.d s) (by simp) (fun s => f s)]
  refine Finset.sum_filter_of_ne fun s _ hne => ?_
  by_contra h
  exact hne (hf s (by omega))

theorem prod_posIdx {M : Type*} [CommMonoid M] (ED : EigenData T) (f : Fin ED.n → M)
    (hf : ∀ s, ED.d s = 0 → f s = 1) : ∏ i, f (posIdx ED i) = ∏ s, f s := by
  rw [show (∏ i, f (posIdx ED i)) = ∏ x : {s // 1 ≤ ED.d s}, f x.1 from
    (Fintype.equivFin _).symm.prod_comp (fun x : {s // 1 ≤ ED.d s} => f x.1)]
  rw [← Finset.prod_subtype (Finset.univ.filter fun s => 1 ≤ ED.d s) (by simp) (fun s => f s)]
  refine Finset.prod_filter_of_ne fun s _ hne => ?_
  by_contra h
  exact hne (hf s (by omega))

/-- **the eigen-data without the indices of `d = 0`** -/
abbrev restrictPos (ED : EigenData T) : EigenData T where
  n := Fintype.card {s // 1 ≤ ED.d s}
  lam i := ED.lam (posIdx ED i)
  d i := ED.d (posIdx ED i)
  distinct i j hij := ED.distinct _ _ fun h => hij (posIdx_inj ED h)
  at_x i := ED.at_x _
  sum_d := by
    rw [sum_posIdx ED (fun s => 2 * ED.d s) (fun s h => by simp [h])]
    exact ED.sum_d
  factor J hJ h hh := by
    rw [ED.factor J hJ h hh]
    congr 1
    exact (prod_posIdx ED (fun s => ED.lam s (toBar h) ^ (2 * ED.d s)) (fun s hs => by simp [hs])).symm

theorem restrictPos_d (ED : EigenData T) : ∀ s, 1 ≤ (restrictPos ED).d s := fun i => posIdx_d ED i

/-- `Δ` in the indexing of `restrictPos ED` -/
def posDelta (ED : EigenData T) (Δ : Finset (Fin ED.n)) : Finset (Fin (restrictPos ED).n) :=
  Finset.univ.filter fun i => posIdx ED i ∈ Δ

theorem mem_posDelta (ED : EigenData T) (Δ : Finset (Fin ED.n)) (i : Fin (restrictPos ED).n) :
    i ∈ posDelta ED Δ ↔ posIdx ED i ∈ Δ := by simp [posDelta]

theorem sum_posDelta {M : Type*} [AddCommMonoid M] (ED : EigenData T) {Δ : Finset (Fin ED.n)}
    (hΔ : ∀ s ∈ Δ, 1 ≤ ED.d s) (f : Fin ED.n → M) :
    ∑ i ∈ posDelta ED Δ, f (posIdx ED i) = ∑ s ∈ Δ, f s := by
  have hmap : (posDelta ED Δ).map ⟨posIdx ED, posIdx_inj ED⟩ = Δ := by
    ext s
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_posDelta]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_posDelta ED Δ i).1 hi
    · intro hs
      obtain ⟨i, rfl⟩ := mem_range_posIdx ED (hΔ s hs)
      exact ⟨i, (mem_posDelta ED Δ i).2 hs, rfl⟩
  conv_rhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

/-- `Gsp` does not see the removed indices -/
theorem gsp_restrict (ED : EigenData T) {Δ : Finset (Fin ED.n)} (hΔ : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    Gsp (restrictPos ED) (posDelta ED Δ) = Gsp ED Δ := by
  unfold Gsp
  apply le_antisymm
  · exact iSup₂_le fun i hi => le_iSup₂_of_le (posIdx ED i) ((mem_posDelta ED Δ i).1 hi) le_rfl
  · refine iSup₂_le fun s hs => ?_
    obtain ⟨i, rfl⟩ := mem_range_posIdx ED (hΔ s hs)
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ posDelta ED Δ) =>
      jointSpace (Kbar m₁ m₂ m₃) T ((restrictPos ED).lam i)) i ((mem_posDelta ED Δ i).2 hs) le_rfl

theorem tangent_restrict (ED : EigenData T) {Δ : Finset (Fin ED.n)} (hΔ : ∀ s ∈ Δ, 1 ≤ ED.d s)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Tangent (restrictPos ED) (posDelta ED Δ) D ↔ Tangent ED Δ D := by
  unfold Tangent
  rw [gsp_restrict ED hΔ]

/-- `IsPositiveActive` passes to the restriction -/
theorem positive_restrict {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ) :
    IsPositiveActive MM S3 (restrictPos ED) (posDelta ED Δ) := by
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq, horb, hd, hQ⟩ := hΔ
  have hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s := fun s hs => by rw [hd s hs]
  have hmem := mem_posDelta ED Δ
  refine ⟨dF, L, q₀, Q₀, η, hη, hq, ⟨?_, fun i hi j hj => horb.2 _ ((hmem i).1 hi) _ ((hmem j).1 hj)⟩,
    fun i hi => hd _ ((hmem i).1 hi), fun Q _ h1 h2 => ?_⟩
  · obtain ⟨s, hs⟩ := horb.1
    obtain ⟨i, rfl⟩ := mem_range_posIdx ED (hΔd s hs)
    exact ⟨i, (hmem i).2 hs⟩
  · obtain ⟨k, hk, h⟩ := hQ Q h1 h2
    refine ⟨k, hk, ?_⟩
    dsimp only at h ⊢
    obtain ⟨hG, hne, hle, hact, htr⟩ := h
    refine ⟨hG, hne, hle, ?_, fun Y hY hYU l => ?_⟩
    · ext i
      change posIdx ED i ∈ ED.active _ ↔ i ∈ (posDelta ED Δ : Set _)
      rw [hact, Finset.mem_coe, Finset.mem_coe, hmem]
    · rw [htr Y hY hYU l]
      congr 1
      exact (sum_posDelta ED hΔd (fun s => ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))).symm

/-- **the padded field from the case `d ≥ 1`** -/
theorem tangentGraph_of_pos {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    (h : ∀ (ED : EigenData MM.T) (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) →
      IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (ED : EigenData MM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ) :
    TangentGraphInput MM S3 ED Δ := by
  have hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s := by
    obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := hΔ
    exact fun s hs => by rw [hd s hs]
  intro D hD hp hx ht
  exact h _ _ (restrictPos_d ED) (positive_restrict hΔ) D hD hp hx ((tangent_restrict ED hΔd D).2 ht)

/-! ## the inputs for `d ≥ 1` -/

/-- `TangentGraphInput` from the chart data at one orbit (the proof of `tangentGraphInput_of`) -/
theorem tangentGraph_of_data {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hCD : ChartGData MM S3 ED Δ) (hΔ : IsPositiveActive MM S3 ED Δ) :
    TangentGraphInput MM S3 ED Δ := by
  intro D hD _hDp hDx htan
  by_contra hcon
  push_neg at hcon
  obtain ⟨S, E, hDE, hSc, hGS, hbound⟩ := tangent_bridge (galClosed_of_positive hΔ) hD hDx htan
  obtain ⟨p, B, r, X, W, F, hBo, hBne, hr, hXc, hWc, hXg, hopen, hF0, hFG⟩ := hCD
  refine chart_core zeroSetDense hD hDE hSc hGS hbound hBo hBne hr hXc hWc hopen hF0 hFG fun b hb => ?_
  obtain ⟨pt, hpt, hX⟩ := hXg b hb
  rw [hX, ← evalZX_eq]
  exact hcon pt hpt

/-- **named input (B3.16 at points), for eigen-data with all `d ≥ 1`** (the hypotheses of `GraphPtInput`) -/
def GraphEigenInputD : Prop :=
  UnitaryRankBound → StripTheorem → ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (ED : EigenData MM.T) (Δ : Finset (Fin ED.n)), bDs MM.T = bEs MM.T → (∀ s, 1 ≤ ED.d s) →
    IsPositiveActive MM S3 ED Δ → GraphEigenAll MM S3 ED Δ

/-- **`TangentGraphInput`, the consumers' form (every eigen-data), from `ChartBaseInput` and `GraphEigenInputD`** -/
theorem tangentGraphInput_all_D (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (hB : ChartBaseInput) (hE : GraphEigenInputD)
    (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  refine tangentGraph_of_pos (fun ED' Δ' hd hΔ' => ?_) ED Δ hΔ
  exact tangentGraph_of_data
    (chartGData_of (hB hU hstrip MM S3 (hb4 MM)) (hE hU hstrip MM S3 ED' Δ' (hb4 MM) hd hΔ') hΔ') hΔ'

end TG

end S45

end Circle
