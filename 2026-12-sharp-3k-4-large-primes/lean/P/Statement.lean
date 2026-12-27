import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Circle theorems for circumferences above four and at four

The statements use these conventions.
* Theorem A allows degenerate arcs (singletons). Theorems B and B′ require positive lengths.
* The measure is Mathlib's `volume` on `AddCircle N`, of total mass `N`.
* The component count of `A + B` is `Nat.card (ConnectedComponents (A + B))`.
* Containment in a closed arc of length at most two uses the image of `Icc c (c+2)`.
The lemma `volume_arc` verifies the measure convention for lengths in `[0,N)`.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

variable {N : ℝ}

/-- the closed arc of `ℝ/Nℤ` starting at `c` of length `ℓ` -/
def arc (N c ℓ : ℝ) : Set (AddCircle N) := ((↑) : ℝ → AddCircle N) '' Icc c (c + ℓ)

/-- `A` is a union of `m` pairwise disjoint closed arcs (lengths `≥ 0`, so singletons allowed);
`nondeg` asks all lengths to be positive. -/
def IsArcUnion (N : ℝ) (A : Set (AddCircle N)) (m : ℕ) (nondeg : Bool := false) : Prop :=
  ∃ (c ℓ : Fin m → ℝ), (∀ i, 0 ≤ ℓ i ∧ (nondeg = true → 0 < ℓ i)) ∧
    Pairwise (fun i j => Disjoint (arc N (c i) (ℓ i)) (arc N (c j) (ℓ j))) ∧
    A = ⋃ i, arc N (c i) (ℓ i)

/-- `X` lies in some closed arc of length `ℓ` -/
def InArc (N : ℝ) (X : Set (AddCircle N)) (ℓ : ℝ) : Prop := ∃ c, X ⊆ arc N c ℓ

/-- dilation by a natural number -/
def dil (h : ℕ) (X : Set (AddCircle N)) : Set (AddCircle N) := (fun x => h • x) '' X

/-- Theorem A at a fixed circumference `N`. -/
def CircleTheoremAt (N : ℝ) [Fact (0 < N)] : Prop :=
  ∀ (A B : Set (AddCircle N)) (m n l : ℕ),
    IsArcUnion N A m → IsArcUnion N B n →
    volume A = 1 → volume B = 1 → volume (A + B) = 3 →
    Nat.card (ConnectedComponents (A + B : Set (AddCircle N))) = l →
    (l : ℝ) / m + (l : ℝ) / n < 3 →
    ∃ h : ℕ, 0 < h ∧ InArc N (dil h A) 2 ∧ InArc N (dil h B) 2

/-- **Theorem A**: for every real `N > 4`. -/
def CircleTheorem : Prop :=
  ∀ (N : ℝ) (hN : 4 < N), @CircleTheoremAt N ⟨by linarith⟩

/-- interior of the union of the arcs, taken arc by arc (open arcs) -/
def openArcs (N : ℝ) (c ℓ : Fin m → ℝ) : Set (AddCircle N) :=
  ⋃ i, ((↑) : ℝ → AddCircle N) '' Ioo (c i) (c i + ℓ i)

/-- **Theorem B.** Lists are given by their arcs `(c, ℓ)`; "all endpoints are rational after translations of the sets
by shifts summing to zero" is `∃ s₁ s₂ s₃, s₁+s₂+s₃ = 0 ∧` every shifted start and length rational. -/
def QuarterTheorem : Prop :=
  ∀ (m n l : ℕ) (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ),
    let A := ⋃ i, arc (4:ℝ) (cA i) (ℓA i)
    let B := ⋃ i, arc (4:ℝ) (cB i) (ℓB i)
    let C := ⋃ i, arc (4:ℝ) (cC i) (ℓC i)
    IsArcUnion (4:ℝ) A m true → IsArcUnion (4:ℝ) B n true → IsArcUnion (4:ℝ) C l true →
    -- the given parametrizations are the arc decompositions
    (∀ i, 0 < ℓA i) → (∀ i, 0 < ℓB i) → (∀ i, 0 < ℓC i) →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) A = 1 →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) B = 1 →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) C = 1 →
    (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) cA ℓA + openArcs (4:ℝ) cB ℓB + openArcs (4:ℝ) cC ℓC →
    m ≤ n → n ≤ l → (l : ℝ) / m + (l : ℝ) / n < 3 →
    (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) →
    (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) →
    (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) →
    (∃ s₁ s₂ s₃ : ℝ, s₁ + s₂ + s₃ = 0 ∧
      (∀ i, (∃ q : ℚ, cA i + s₁ = q) ∧ ∃ q : ℚ, ℓA i = q) ∧
      (∀ i, (∃ q : ℚ, cB i + s₂ = q) ∧ ∃ q : ℚ, ℓB i = q) ∧
      (∀ i, (∃ q : ℚ, cC i + s₃ = q) ∧ ∃ q : ℚ, ℓC i = q)) →
    5 ≤ m → 17 ≤ m + n + l →
    ∃ d : ℕ, 0 < d ∧ InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2

/-- **Theorem B′ with rational endpoints after shifts summing to zero.**
Each list has at least three components, with no ratio or count-sum hypothesis.
If all three counts are three, the lists cannot all be translates of one another.
The bridge uses the same proposition under the name `BridgePlan.QuarterTheoremSmall`. -/
def QuarterTheoremSmall : Prop :=
  ∀ (m n l : ℕ) (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ),
    let A := ⋃ i, arc (4:ℝ) (cA i) (ℓA i)
    let B := ⋃ i, arc (4:ℝ) (cB i) (ℓB i)
    let C := ⋃ i, arc (4:ℝ) (cC i) (ℓC i)
    IsArcUnion (4:ℝ) A m true → IsArcUnion (4:ℝ) B n true → IsArcUnion (4:ℝ) C l true →
    (∀ i, 0 < ℓA i) → (∀ i, 0 < ℓB i) → (∀ i, 0 < ℓC i) →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) A = 1 →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) B = 1 →
    @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩) C = 1 →
    (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) cA ℓA + openArcs (4:ℝ) cB ℓB + openArcs (4:ℝ) cC ℓC →
    m ≤ n → n ≤ l →
    (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) →
    (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) →
    (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) →
    (∃ s₁ s₂ s₃ : ℝ, s₁ + s₂ + s₃ = 0 ∧
      (∀ i, (∃ q : ℚ, cA i + s₁ = q) ∧ ∃ q : ℚ, ℓA i = q) ∧
      (∀ i, (∃ q : ℚ, cB i + s₂ = q) ∧ ∃ q : ℚ, ℓB i = q) ∧
      (∀ i, (∃ q : ℚ, cC i + s₃ = q) ∧ ∃ q : ℚ, ℓC i = q)) →
    3 ≤ m →
    -- not three mutual translates when all counts are three
    (m = 3 → l = 3 → ¬ ((∃ t : AddCircle (4:ℝ), B = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), C = t +ᵥ A)) →
    ∃ d : ℕ, 0 < d ∧ InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2

/-- the new target implies the old one (`m ≥ 5` excludes the translate clause) -/
theorem quarterSmall_imp : QuarterTheoremSmall → QuarterTheorem := by
  intro h m n l cA ℓA cB ℓB cC ℓC _ _ _ hA hB hC hA' hB' hC' vA vB vC h0 hmn hnl _ pA pB pC hq h5 _
  exact h m n l cA ℓA cB ℓB cC ℓC hA hB hC hA' hB' hC' vA vB vC h0 hmn hnl pA pB pC hq
    (by omega) (fun h3 => absurd h3 (by omega))

/-- Sanity check of the conventions: a closed arc of length `0 ≤ ℓ < N` has volume `ℓ`. -/
theorem volume_arc [hN : Fact (0 < N)] (c ℓ : ℝ) (h0 : 0 ≤ ℓ) (hℓ : ℓ < N) :
    volume (arc N c ℓ) = ENNReal.ofReal ℓ := by
  have hmeas : MeasurableSet (arc N c ℓ) :=
    ((isCompact_Icc.image (AddCircle.continuous_mk' N)).isClosed).measurableSet
  have hNpos := hN.out
  set t := c - (N - ℓ) / 2
  rw [AddCircle.add_projection_respects_measure N t hmeas]
  -- the preimage meets `Ioc t (t+N)` exactly in `Icc c (c+ℓ)`
  have hset : QuotientAddGroup.mk ⁻¹' arc N c ℓ ∩ Ioc t (t + N) = Icc c (c + ℓ) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx1, hx2⟩
      obtain ⟨k, hk⟩ : ∃ k : ℤ, x = y + k * N := by
        have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples N)).1 hxy.symm
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
        exact ⟨-k, by simp [zsmul_eq_mul] at hk; push_cast; linarith⟩
      have hk0 : k = 0 := by
        have h1' : (-1 : ℝ) < k := by
          by_contra h
          have : (k : ℝ) * N ≤ -N := by nlinarith
          simp only [t] at hx1; linarith [hy.2]
        have h2' : (k : ℝ) < 1 := by
          by_contra h
          have : (k : ℝ) * N ≥ N := by nlinarith
          simp only [t] at hx2; linarith [hy.1]
        have : -1 < k := by exact_mod_cast h1'
        have : k < 1 := by exact_mod_cast h2'
        omega
      subst hk0
      simp at hk
      rw [hk]; exact hy
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, ?_, ?_⟩ <;> simp only [t] <;> linarith
  rw [hset, Real.volume_Icc]
  congr 1; ring

end CirclePlan
