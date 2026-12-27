import P.Bridge.Extremal.Covers

/-!
# The paper's Lemma integer (w4.tex `lem:integer`), proved from `IntThreeKFour`

Paper (`parts/w4.tex`, Lemma `lem:integer`, "integer `3k − 4`
theorem in the form used"): for finite nonempty `U, V ⊆ ℤ`, `u = |U|`, `v = |V|`, `s = |U + V|`,
`δ = 1` **iff `U` and `V` are translates of each other**: if `s ≤ u + v + min(u, v) − 3 − δ`, then
(ordering so that `diam V ≤ diam U`) `diam U ≤ s − v`, `diam V ≤ s − u`, and `U + V` contains `u + v − 1`
consecutive integers (here normalized to `gcd(U − U + V − V) = 1`, as in block B1's statement; the
paper's general `g` reduces to it by `(U − u₀)/g`, `(V − v₀)/g`).

**Difference from block B1's auxiliary `int_3k4_diam'`** (`Extremal/Covers.lean`): there
`δ = 1` iff a translate of one set is *contained* in the other. The two `δ` agree when `|U| = |V|`
(a translate of `U` inside `V` is then equal to `V`) and when neither set has a translate inside the
other. They differ exactly when `|U| ≠ |V|` and a translate of the smaller set lies in the larger one:
the auxiliary form then has `δ = 1`, i.e. asks `s ≤ u + v + min(u, v) − 4`, the paper only
`s ≤ u + v + min(u, v) − 3`. So the auxiliary statement is weaker (the case `s = u + v + min(u,v) − 3`
with such a containment is not covered); it is not false. Example below (`frozen_misses`):
`U = {0,1,2}`, `V = {0,1}`.

`integerLemma` has, word for word, the body of `BridgePlan.HalfB.IntegerLemma`
(`HalfB/IntegerHyp.lean`), so `Cited.integerLemma hI` closes that
`Prop` by unfolding. Its only input is `IntThreeKFour` (lowdensity `intThreeKFour`, a field of
`LowDensityHyps`); the proof is extremal's `int_3k4_diam_aux` applied with the larger set first.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open Classical in
/-- **Lemma integer** (paper's form: `δ = 1` iff `V` is a translate of `U`), from `IntThreeKFour`. -/
theorem integerLemma (hI : IntThreeKFour) :
    ∀ (U V : Finset ℤ) (hU : U.Nonempty) (hV : V.Nonempty),
      (U - U + (V - V)).gcd id = 1 →
      V.max' hV - V.min' hV ≤ U.max' hU - U.min' hU →
      ∀ δ : ℕ, δ = (if ∃ t : ℤ, V = U.image (· + t) then 1 else 0) →
      ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - δ →
      U.max' hU - U.min' hU ≤ (U + V).card - V.card ∧
      V.max' hV - V.min' hV ≤ (U + V).card - U.card ∧
      ∃ a : ℤ, ∀ i : ℕ, i < U.card + V.card - 1 → a + i ∈ U + V := by
  intro U V hU hV hgcd _hdiam δ hδ hs
  rcases le_total V.card U.card with hle | hle
  · -- `U` is the larger set: `U = V + t` means `V = U + (−t)`
    refine int_3k4_diam_aux hI U V hU hV hle hgcd δ ?_ (by positivity) ?_
    · rintro ⟨t, ht⟩
      have : ∃ t : ℤ, V = U.image (· + t) := ⟨-t, by
        rw [ht, Finset.image_image]
        conv_lhs => rw [← Finset.image_id (s := V)]
        congr 1; funext x; simp⟩
      rw [hδ, ite_eq_left this]; rfl
    · rw [min_eq_right hle] at hs; exact hs
  · -- `V` is the larger set: `V = U + t`
    have hgcd' : (V - V + (U - U)).gcd id = 1 := by rw [add_comm]; exact hgcd
    obtain ⟨h1, h2, a, h3⟩ := int_3k4_diam_aux hI V U hV hU hle hgcd' δ (by
      rintro ⟨t, ht⟩
      rw [hδ, ite_eq_left ⟨t, ht⟩]; rfl) (by positivity) (by
      rw [min_eq_left hle] at hs; rw [add_comm V U]; linarith)
    rw [add_comm V U] at h1 h2 h3
    exact ⟨h2, h1, a, fun i hi => h3 i (by omega)⟩

/-- The paper's form with the sets in either order of diameters (the conclusion is symmetric in the
two diameter bounds, so the ordering hypothesis is not needed). -/
theorem integerLemma_any (hI : IntThreeKFour) (U V : Finset ℤ) (hU : U.Nonempty)
    (hV : V.Nonempty) (hgcd : (U - U + (V - V)).gcd id = 1) (δ : ℕ)
    (hδ : δ = (open Classical in if ∃ t : ℤ, V = U.image (· + t) then 1 else 0))
    (hs : ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - δ) :
    U.max' hU - U.min' hU ≤ (U + V).card - V.card ∧
    V.max' hV - V.min' hV ≤ (U + V).card - U.card ∧
    ∃ a : ℤ, ∀ i : ℕ, i < U.card + V.card - 1 → a + i ∈ U + V := by
  rcases le_total (V.max' hV - V.min' hV) (U.max' hU - U.min' hU) with hd | hd
  · exact integerLemma hI U V hU hV hgcd hd δ hδ hs
  · classical
    have hgcd' : (V - V + (U - U)).gcd id = 1 := by rw [add_comm]; exact hgcd
    have hδ' : δ = (if ∃ t : ℤ, U = V.image (· + t) then 1 else 0) := by
      rw [hδ]
      have : (∃ t : ℤ, V = U.image (· + t)) ↔ ∃ t : ℤ, U = V.image (· + t) := by
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨-t, ?_⟩
          rw [ht, Finset.image_image]
          conv_lhs => rw [← Finset.image_id (s := U)]
          congr 1; funext x; simp
        · rintro ⟨t, ht⟩
          refine ⟨-t, ?_⟩
          rw [ht, Finset.image_image]
          conv_lhs => rw [← Finset.image_id (s := V)]
          congr 1; funext x; simp
      simp only [this]
    obtain ⟨h1, h2, a, h3⟩ := integerLemma hI V U hV hU hgcd' hd δ hδ' (by
      rw [add_comm V U, min_comm]; linarith)
    rw [add_comm V U] at h1 h2 h3
    exact ⟨h2, h1, a, fun i hi => h3 i (by omega)⟩

/-- The case only the paper's form covers: `U = {0,1,2}`, `V = {0,1}`, `s = 4 = u + v + min − 3`.
`V ⊆ U`, so the auxiliary `δ` is `1` and the auxiliary hypothesis `s ≤ u + v + min − 3 − 1` fails, while
`U, V` are not translates, the paper's `δ` is `0` and its hypothesis holds. -/
theorem frozen_misses :
    let U : Finset ℤ := {0, 1, 2}
    let V : Finset ℤ := {0, 1}
    V.image (· + 0) ⊆ U ∧ (¬ ∃ t : ℤ, V = U.image (· + t)) ∧
      ((U + V).card : ℤ) = U.card + V.card + min U.card V.card - 3 ∧
      ¬ ((U + V).card : ℤ) ≤ U.card + V.card + min U.card V.card - 3 - 1 := by
  intro U V
  refine ⟨by decide, ?_, by decide, by decide⟩
  rintro ⟨t, ht⟩
  have := congrArg Finset.card ht
  rw [Finset.card_image_of_injective _ (add_left_injective t)] at this
  exact absurd this (by decide)

end BridgePlan.Cited

#print axioms BridgePlan.Cited.integerLemma
#print axioms BridgePlan.Cited.integerLemma_any
#print axioms BridgePlan.Cited.frozen_misses
