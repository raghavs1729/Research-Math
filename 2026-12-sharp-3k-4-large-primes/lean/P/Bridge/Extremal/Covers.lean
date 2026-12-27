import P.Bridge.Extremal.Port
import P.Bridge.Extremal.Hyps

/-!
# B1 items 1.5(c), 1.5(d), 1.8

* `diam_pair'` bounds the sum of two diameters under `Prop211 p` (lowdensity, proved there).
* `no_earlier_containing_two'` excludes earlier trios containing two sides under
  `Prop211 p`.
* `int_3k4_diam'` gives the diameter bounds under `IntThreeKFour` (lowdensity
  `intThreeKFour`). The hypothesis `diam V ≤ diam U` is not needed: both diameter bounds come out
  of the integer theorem whichever set is larger (by a case split on
  sizes, as planned).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

section Mod

variable {p : ℕ} [Fact p.Prime]

/-- 1.5(c): in a common direction the diameters of `B` and `C` sum to at least `p`. -/
theorem diam_pair' (P : Prop211 p) (A B C : Finset (ZMod p)) (h : Extremal A B C) (d : ZMod p)
    (hd : d ≠ 0) (n m : ℕ) (hB : DiamLE d B n) (hC : DiamLE d C m) : p ≤ n + m := by
  by_contra hlt
  obtain ⟨a, k, hk, hBs⟩ := hB
  obtain ⟨b, l, hl, hCs⟩ := hC
  exact h.bad.2 (P A B C h.bad.1 ⟨d, hd, a, b, k, l, by omega, hBs, hCs⟩)

/-- 1.5(d): an admissible trio of smaller excess cannot contain `B` and `C` in their positions. -/
theorem no_earlier_containing_two' (P : Prop211 p) {A B C A' B' C' : Finset (ZMod p)}
    (h : Extremal A B C) (h' : Admissible A' B' C') (hr : trioR A' B' C' < trioR A B C)
    (hB : B ⊆ B') (hC : C ⊆ C') : False := by
  have hsol : Solved (trioR A' B' C') A' B' C' := by
    by_contra hns
    have := h.least A' B' C' ⟨h', hns⟩
    omega
  obtain ⟨d, hd, -, ⟨a, k, hk, hBs⟩, ⟨b, l, hl, hCs⟩⟩ := hsol
  obtain ⟨-, -, -, -, cA, -, -⟩ := h'
  have d0 := Port.delta_nonneg (trioR A' B' C') A' B' C'
  have hdef : trioR A' B' C' = (p : ℤ) - A'.card - B'.card - C'.card := rfl
  exact h.bad.2 (P A B C h.bad.1 ⟨d, hd, a, b, k, l, by omega, hB.trans hBs, hC.trans hCs⟩)

end Mod

/-- The integer theorem with the larger set first, in the diameter form. -/
theorem int_3k4_diam_aux (hI : IntThreeKFour) (X Y : Finset ℤ) (hX : X.Nonempty)
    (hY : Y.Nonempty) (hle : Y.card ≤ X.card) (hgcd : (X - X + (Y - Y)).gcd id = 1)
    (δ : ℤ) (hδ : (∃ t : ℤ, X = Y.image (· + t)) → δ = 1) (hδ0 : 0 ≤ δ)
    (hs : ((X + Y).card : ℤ) ≤ X.card + Y.card + Y.card - 3 - δ) :
    X.max' hX - X.min' hX ≤ (X + Y).card - Y.card ∧
    Y.max' hY - Y.min' hY ≤ (X + Y).card - X.card ∧
    ∃ a : ℤ, ∀ i : ℕ, i < X.card + Y.card - 1 → a + i ∈ X + Y := by
  classical
  obtain ⟨g, a₀, b₀, c₀, nA, nB, nC, hg, hnA, hnB, hnC, hXs, hYs, hP⟩ :=
    hI X Y hX hY hle (((X + Y).card : ℤ) - X.card - Y.card) (by ring) (by
      split_ifs with ht
      · have := hδ ht; omega
      · omega)
  -- the common difference is `1`
  have hdvd : g ∣ (X - X + (Y - Y)).gcd id := by
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x, hx, x', hx', rfl⟩ := Finset.mem_sub.mp hu
    obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_sub.mp hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hXs hx)
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp (hXs hx')
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hYs hy)
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp (hYs hy')
    exact ⟨(i : ℤ) - i' + (j - j'), by simp only [id]; ring⟩
  rw [hgcd] at hdvd
  have hg1 : g = 1 := Int.eq_one_of_dvd_one hg.le hdvd
  subst hg1
  have diam : ∀ (Z : Finset ℤ) (hZ : Z.Nonempty) (z₀ : ℤ) (n : ℕ),
      Z ⊆ (Finset.range n).image (fun i : ℕ => z₀ + (i : ℤ) * 1) →
      Z.max' hZ - Z.min' hZ ≤ (n : ℤ) - 1 := by
    intro Z hZ z₀ n hZs
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp (hZs (Z.max'_mem hZ))
    obtain ⟨j, -, hje⟩ := Finset.mem_image.mp (hZs (Z.min'_mem hZ))
    have := Finset.mem_range.mp hi
    rw [← hie, ← hje]
    omega
  refine ⟨?_, ?_, c₀, fun i hi => hP (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, by simp⟩)⟩
  · have := diam X hX a₀ nA hXs; omega
  · have := diam Y hY b₀ nB hYs; omega
  · have := hY.card_pos; omega

open Classical in
/-- 1.8 under `IntThreeKFour`. -/
theorem int_3k4_diam' (hI : IntThreeKFour) (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty)
    (hgcd : (U - U + (V - V)).gcd id = 1)
    (_hdiam : V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU)
    (δ : ℕ) (hδ : δ = if (∃ t : ℤ, U.image (· + t) ⊆ V) ∨ (∃ t : ℤ, V.image (· + t) ⊆ U) then 1 else 0)
    (hs : ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - δ) :
    U.max' hU - U.min' hU ≤ (U + V).card - V.card ∧
    V.max' hV - V.min' hV ≤ (U + V).card - U.card ∧
    ∃ a : ℤ, ∀ i : ℕ, i < U.card + V.card - 1 → a + i ∈ U + V := by
  rcases le_total V.card U.card with hle | hle
  · refine int_3k4_diam_aux hI U V hU hV hle hgcd δ ?_ (by positivity) ?_
    · rintro ⟨t, ht⟩
      rw [hδ, ite_eq_left (Or.inr ⟨t, ht.ge⟩)]; rfl
    · rw [min_eq_right hle] at hs; exact hs
  · have hgcd' : (V - V + (U - U)).gcd id = 1 := by rw [add_comm]; exact hgcd
    obtain ⟨h1, h2, a, h3⟩ := int_3k4_diam_aux hI V U hV hU hle hgcd' δ (by
      rintro ⟨t, ht⟩
      rw [hδ, ite_eq_left (Or.inl ⟨t, ht.ge⟩)]; rfl) (by positivity) (by
      rw [min_eq_left hle] at hs; rw [add_comm V U]; linarith)
    rw [add_comm V U] at h1 h2 h3
    exact ⟨h2, h1, a, fun i hi => h3 i (by omega)⟩

end BridgePlan

#print axioms BridgePlan.diam_pair'
#print axioms BridgePlan.no_earlier_containing_two'
#print axioms BridgePlan.int_3k4_diam'
