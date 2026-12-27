import P.QB.Scale
import P.Circle.QStatements

/-!
# QB/Bridge — standing data and the bridge Q40: `QuarterTheoremSmall` from the model assembly

`quarterTheoremSmall_of_assembly`: if every `QuarterModel` (SD1–SD4, counts `≥ 3`, `notTriple`) has one
multiplier `d > 0` putting its three lists in closed arcs of length `1/2` of `𝕋` (the statement of
`quarter_assembly`), then `CirclePlan.QuarterTheoremSmall` holds.

No rational approximation is needed here: `QuarterTheoremSmall` already assumes rational endpoints after
shifts `s₁ + s₂ + s₃ = 0` (LARGEPRIMES §9 l.1516–1543 produces that hypothesis from a counterexample; it is
part of the statement, not of this bridge). The steps (QUARTER.md l.23–27, 216–218):
1. the given parametrizations are pairwise disjoint (`given_arcs_disjoint`) and have lengths summing to the
   volume `1` (`sum_lengths`);
2. translate list `i` by `s_i` and divide by four (`gmap`), sort the arcs (`exists_arcList`): an `ArcList`
   of mass `1/4` with rational lifts;
3. avoidance on lifts from `0 ∉ int A + int B + int C` and `s₁ + s₂ + s₃ = 0`; aperiodicity and "not three
   translates" transport along the injective `gmap`;
4. a common multiplier for the model gives one for the original sets (`inArc_of_image`, `dil_image`).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Circle.QB

/-- **One list**: translated by `s` and divided by four, it is an `ArcList` with these lifts. -/
theorem one_list {m : ℕ} (c ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (hU : CirclePlan.IsArcUnion (4 : ℝ) (⋃ i, CirclePlan.arc 4 (c i) (ℓ i)) m true)
    (hv : @volume _ (@AddCircle.measureSpace (4:ℝ) ⟨by norm_num⟩)
      (⋃ i, CirclePlan.arc 4 (c i) (ℓ i)) = 1) (s : ℝ) :
    ∃ (X : ArcList m) (σ : Equiv.Perm (Fin m)) (k : Fin m → ℤ),
      (∀ i, X.b i = (c (σ i) + s) / 4 + k i) ∧ (∀ i, X.e i = (c (σ i) + s) / 4 + ℓ (σ i) / 4 + k i) ∧
      X.toSet = gmap s '' (⋃ i, CirclePlan.arc 4 (c i) (ℓ i)) ∧ X.mass = 1 / 4 := by
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  have hd := CirclePlan.QB.given_arcs_disjoint c ℓ (fun i => (hℓ i).le) true hU
  have hsum := CirclePlan.QB.sum_lengths (N := 4) c ℓ (fun i => (hℓ i).le) hd zero_le_one
    (by norm_num) (by rw [ENNReal.ofReal_one]; exact hv)
  set c' : Fin m → ℝ := fun i => (c i + s) / 4
  set ℓ' : Fin m → ℝ := fun i => ℓ i / 4
  have himg : ∀ i, tarc (c' i) (ℓ' i) = gmap s '' CirclePlan.arc 4 (c i) (ℓ i) :=
    fun i => (image_arc s (c i) (ℓ i)).symm
  have hd' : Pairwise fun i j => Disjoint (tarc (c' i) (ℓ' i)) (tarc (c' j) (ℓ' j)) := by
    intro i j hij
    rw [himg, himg]
    exact (Set.disjoint_image_iff (gmap_injective s)).2 (hd hij)
  have hle1 : ∀ i, ℓ i ≤ 1 := fun i => by
    rw [← hsum.2]
    exact Finset.single_le_sum (fun j _ => (hℓ j).le) (Finset.mem_univ i)
  obtain ⟨X, σ, k, hb, he, -⟩ := exists_arcList c' ℓ' (fun i => by simp [ℓ', hℓ i])
    (fun i => by simp only [ℓ']; linarith [hle1 i]) hd'
  refine ⟨X, σ, k, hb, he, ?_, ?_⟩
  · rw [toSet_eq_of X σ k hb he, Set.image_iUnion]
    exact iUnion_congr himg
  · rw [mass_eq_of X σ k hb he]
    simp only [ℓ', ← Finset.sum_div, hsum.2]

/-- the open arcs of a list, translated by `s` and divided by four -/
lemma openArcs_image {m : ℕ} (c ℓ : Fin m → ℝ) (s : ℝ) (x : ℝ) (i : Fin m)
    (hx : x ∈ Ioo ((c i + s) / 4) ((c i + s) / 4 + ℓ i / 4)) :
    ((4 * x - s : ℝ) : AddCircle (4 : ℝ)) ∈ CirclePlan.openArcs 4 c ℓ :=
  mem_iUnion.2 ⟨i, 4 * x - s, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩

/-- **Avoidance on lifts** from avoidance of the given open arcs (shifts summing to zero). -/
theorem liftAvoid_of {m₁ m₂ m₃ : ℕ} (cA ℓA : Fin m₁ → ℝ) (cB ℓB : Fin m₂ → ℝ) (cC ℓC : Fin m₃ → ℝ)
    (s₁ s₂ s₃ : ℝ) (hs : s₁ + s₂ + s₃ = 0)
    (h0 : (0 : AddCircle (4:ℝ)) ∉ CirclePlan.openArcs 4 cA ℓA + CirclePlan.openArcs 4 cB ℓB +
      CirclePlan.openArcs 4 cC ℓC)
    (T : Trio m₁ m₂ m₃) (σ₁ : Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin m₂))
    (σ₃ : Equiv.Perm (Fin m₃)) (k₁ : Fin m₁ → ℤ) (k₂ : Fin m₂ → ℤ) (k₃ : Fin m₃ → ℤ)
    (hb₁ : ∀ i, T.A.b i = (cA (σ₁ i) + s₁) / 4 + k₁ i)
    (he₁ : ∀ i, T.A.e i = (cA (σ₁ i) + s₁) / 4 + ℓA (σ₁ i) / 4 + k₁ i)
    (hb₂ : ∀ i, T.B.b i = (cB (σ₂ i) + s₂) / 4 + k₂ i)
    (he₂ : ∀ i, T.B.e i = (cB (σ₂ i) + s₂) / 4 + ℓB (σ₂ i) / 4 + k₂ i)
    (hb₃ : ∀ i, T.C.b i = (cC (σ₃ i) + s₃) / 4 + k₃ i)
    (he₃ : ∀ i, T.C.e i = (cC (σ₃ i) + s₃) / 4 + ℓC (σ₃ i) / 4 + k₃ i) :
    T.LiftAvoid := by
  intro i j k x₁ hx₁ x₂ hx₂ x₃ hx₃ n hn
  rw [hb₁, he₁] at hx₁; rw [hb₂, he₂] at hx₂; rw [hb₃, he₃] at hx₃
  have h1 := openArcs_image cA ℓA s₁ (x₁ - k₁ i) (σ₁ i)
    ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have h2 := openArcs_image cB ℓB s₂ (x₂ - k₂ j) (σ₂ j)
    ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have h3 := openArcs_image cC ℓC s₃ (x₃ - k₃ k) (σ₃ k)
    ⟨by linarith [hx₃.1], by linarith [hx₃.2]⟩
  apply h0
  have hsum := Set.add_mem_add (Set.add_mem_add h1 h2) h3
  rw [← AddCircle.coe_add, ← AddCircle.coe_add] at hsum
  convert hsum using 1
  symm
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n - k₁ i - k₂ j - k₃ k, ?_⟩
  rw [zsmul_eq_mul]; push_cast
  linear_combination (-4 : ℝ) * hn + hs

/-- rational lifts -/
lemma rat_lifts {m : ℕ} (c ℓ : Fin m → ℝ) (s : ℝ)
    (hq : ∀ i, (∃ q : ℚ, c i + s = q) ∧ ∃ q : ℚ, ℓ i = q) (X : ArcList m) (σ : Equiv.Perm (Fin m))
    (k : Fin m → ℤ) (hb : ∀ i, X.b i = (c (σ i) + s) / 4 + k i)
    (he : ∀ i, X.e i = (c (σ i) + s) / 4 + ℓ (σ i) / 4 + k i) :
    ∀ i, (∃ q : ℚ, X.b i = q) ∧ ∃ q : ℚ, X.e i = q := by
  intro i
  obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hq (σ i)
  exact ⟨⟨q₁ / 4 + k i, by rw [hb, hq₁]; push_cast; ring⟩,
    ⟨q₁ / 4 + q₂ / 4 + k i, by rw [he, hq₁, hq₂]; push_cast; ring⟩⟩

/-- aperiodicity transports along `gmap` -/
lemma aperiodic_image (s : ℝ) (S : Set (AddCircle (4 : ℝ)))
    (h : ∀ t : AddCircle (4 : ℝ), t +ᵥ S = S → t = 0) :
    ∀ t : 𝕋, t +ᵥ gmap s '' S = gmap s '' S → t = 0 := by
  intro t ht
  rw [vadd_image, (Set.image_injective.2 (gmap_injective s)).eq_iff] at ht
  have := h _ ht
  simpa using congrArg φ this

/-- **Bridge Q40.** The model assembly implies the quarter theorem on `ℝ/4ℤ` (small counts). -/
theorem quarterTheoremSmall_of_assembly
    (H : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃),
      ∃ d : ℕ, 0 < d ∧ ∀ l : Fin 3, InArc (dil d (QM.T.listSet l)) (1 / 2)) :
    CirclePlan.QuarterTheoremSmall := by
  intro m n l cA ℓA cB ℓB cC ℓC
  dsimp only
  intro hA hB hC pA pB pC vA vB vC h0 hmn hnl apA apB apC hq h3 htr
  obtain ⟨s₁, s₂, s₃, hs, qA, qB, qC⟩ := hq
  obtain ⟨XA, σA, kA, hbA, heA, hsA, hmA⟩ := one_list cA ℓA pA hA vA s₁
  obtain ⟨XB, σB, kB, hbB, heB, hsB, hmB⟩ := one_list cB ℓB pB hB vB s₂
  obtain ⟨XC, σC, kC, hbC, heC, hsC, hmC⟩ := one_list cC ℓC pC hC vC s₃
  set A := ⋃ i, CirclePlan.arc 4 (cA i) (ℓA i)
  set B := ⋃ i, CirclePlan.arc 4 (cB i) (ℓB i)
  set C := ⋃ i, CirclePlan.arc 4 (cC i) (ℓC i)
  let T : Trio m n l := ⟨XA, XB, XC⟩
  let QM : QuarterModel m n l :=
    { T := T
      counts := ⟨h3, by omega, by omega⟩
      notTriple := by
        intro hm3 hn3 hl3 ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
        apply htr hm3 hl3
        change XB.toSet = t +ᵥ XA.toSet at ht
        change XC.toSet = t' +ᵥ XA.toSet at ht'
        rw [hsA, hsB, vadd_image, image_change s₁ s₂,
          (Set.image_injective.2 (gmap_injective s₁)).eq_iff] at ht
        rw [hsA, hsC, vadd_image, image_change s₁ s₃,
          (Set.image_injective.2 (gmap_injective s₁)).eq_iff] at ht'
        refine ⟨⟨φ.symm t - ((s₂ - s₁ : ℝ) : AddCircle (4 : ℝ)), ?_⟩,
          ⟨φ.symm t' - ((s₃ - s₁ : ℝ) : AddCircle (4 : ℝ)), ?_⟩⟩
        · rw [sub_eq_neg_add, ← vadd_vadd, ← ht, vadd_vadd, neg_add_cancel, zero_vadd]
        · rw [sub_eq_neg_add, ← vadd_vadd, ← ht', vadd_vadd, neg_add_cancel, zero_vadd]
      massA := hmA
      massB := hmB
      massC := hmC
      liftAvoid := liftAvoid_of cA ℓA cB ℓB cC ℓC s₁ s₂ s₃ hs h0 T σA σB σC kA kB kC
        hbA heA hbB heB hbC heC
      aperiodic := by
        intro i t ht
        fin_cases i
        · change t +ᵥ XA.toSet = XA.toSet at ht
          rw [hsA] at ht; exact aperiodic_image s₁ A apA t ht
        · change t +ᵥ XB.toSet = XB.toSet at ht
          rw [hsB] at ht; exact aperiodic_image s₂ B apB t ht
        · change t +ᵥ XC.toSet = XC.toSet at ht
          rw [hsC] at ht; exact aperiodic_image s₃ C apC t ht
      rational := ⟨rat_lifts cA ℓA s₁ qA XA σA kA hbA heA,
        rat_lifts cB ℓB s₂ qB XB σB kB hbB heB, rat_lifts cC ℓC s₃ qC XC σC kC hbC heC⟩ }
  obtain ⟨d, hd, hin⟩ := H QM
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · have h := hin 0
    change InArc (dil d XA.toSet) (1 / 2) at h
    rw [hsA, dil_image] at h
    have h' := inArc_of_image _ _ _ h
    rwa [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h'
  · have h := hin 1
    change InArc (dil d XB.toSet) (1 / 2) at h
    rw [hsB, dil_image] at h
    have h' := inArc_of_image _ _ _ h
    rwa [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h'
  · have h := hin 2
    change InArc (dil d XC.toSet) (1 / 2) at h
    rw [hsC, dil_image] at h
    have h' := inArc_of_image _ _ _ h
    rwa [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h'

end Circle.QB
