import P.Bridge.Extremal.Covers
import P.Bridge.HalfA.Classes

/-!
# EXCHANGE for the assembly: `HalfA.ExchangeStmt` from `Prop211`

`exchange_A` is the low-density `Extremal.exchange` (`Extremal.lean` l.214, hypotheses of
its structure `Exchange` unfolded), re-proved from `Prop211` with extremal's `no_earlier_containing_two'`.
`exchangeStmt_A` is the run form used by halfa: apply it to `S = X ∩ (X + d)` and `U = Y ∪ (Y − d)`.
-/

open Finset

namespace BridgePlan.Assemble

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- **EXCHANGE (1)**. -/
theorem exchange_A (P : Prop211 p) {X Y Z S U V : Finset (ZMod p)} (h : Extremal X Y Z)
    (hSX : S ⊂ X) (hS : S.Nonempty) (hU : Y ⊆ U) (hV : Z ⊆ V) (hav : Avoids S U V) :
    ((U.card : ℤ) - Y.card) + ((V.card : ℤ) - Z.card) ≤
      (X.card : ℤ) - S.card + max 1 (trioR X Y Z + 3 - S.card) - 1 := by
  by_contra large
  have lt := card_lt_card hSX
  obtain ⟨hX, hY, hZ, -, cX, cY, cZ⟩ := h.bad.1
  have dy0 := Port.delta_nonneg (trioR X Y Z) Y X Z
  have dz0 := Port.delta_nonneg (trioR X Y Z) Z X Y
  have yu := card_le_card hU
  have zv := card_le_card hV
  have hr : trioR S U V = (p : ℤ) - S.card - U.card - V.card := rfl
  have hr0 : trioR X Y Z = (p : ℤ) - X.card - Y.card - Z.card := rfl
  have enough : trioR S U V + 3 ≤ S.card := by omega
  have drop : trioR S U V < trioR X Y Z := by omega
  refine no_earlier_containing_two' P h ⟨hS, hY.mono hU, hZ.mono hV, hav, ?_, ?_, ?_⟩ drop hU hV
  · rcases Port.delta_cases (trioR S U V) S U V with h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
    · rw [h0]; omega
    · have := Port.isTranslate_card_eq t
      have := Port.delta_le_one (trioR S U V) S U V
      omega
    · have := Port.isTranslate_card_eq t
      have := Port.delta_le_one (trioR S U V) S U V
      omega
    · omega
  · have := Port.delta_le_one (trioR S U V) U S V
    omega
  · have := Port.delta_le_one (trioR S U V) V S U
    omega

/-- A nonempty set closed under `x ↦ x − d`, `d ≠ 0`, is everything. -/
theorem all_of_closed {X : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0) (hX : X.Nonempty)
    (h : ∀ x ∈ X, x - d ∈ X) (z : ZMod p) : z ∈ X := by
  obtain ⟨x, hx⟩ := hX
  have key : ∀ n : ℕ, x - (n : ZMod p) * d ∈ X := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have := h _ ih
      rwa [show x - (n : ZMod p) * d - d = x - ((n + 1 : ℕ) : ZMod p) * d by push_cast; ring] at this
  have := key ((x - z) / d).val
  rwa [ZMod.natCast_val, ZMod.cast_id', id, div_mul_cancel₀ _ hd, sub_sub_cancel] at this

/-- EXCHANGE (3) for one extremal trio. -/
theorem exchange_runs (P : Prop211 p) {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) {d : ZMod p}
    (hd : d ≠ 0) (hlt : runs X d < X.card) :
    (runs Y d : ℤ) ≤ runs X d - 1 + max 1 (trioR X Y Z + 3 - X.card + runs X d) := by
  classical
  obtain ⟨hX, ⟨y, hy⟩, ⟨z, hz⟩, hav, -⟩ := h.bad.1
  have hc : (X.filter fun x => x - d ∈ X).card + runs X d = X.card :=
    card_filter_add_card_filter_not (s := X) (fun x => x - d ∈ X)
  have hSX : (X.filter fun x => x - d ∈ X) ⊂ X := by
    refine (filter_subset _ _).ssubset_of_ne fun e => ?_
    have := all_of_closed hd hX (fun x hx => by
      rw [← e] at hx; exact (mem_filter.1 hx).2) (-y - z)
    exact hav _ this y hy z hz (by ring)
  have hYc : ((Y ∪ (Y.filter fun x => x - d ∉ Y).image (fun x => x - d)).card : ℤ) = Y.card + runs Y d := by
    rw [card_union_of_disjoint, card_image_of_injective _ (sub_left_injective)]
    · push_cast; rfl
    · rw [disjoint_right]
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      exact (mem_filter.1 hb).2
  have := exchange_A P (S := X.filter fun x => x - d ∈ X)
    (U := Y ∪ (Y.filter fun x => x - d ∉ Y).image (fun x => x - d)) (V := Z) h hSX
    (card_pos.1 (by omega)) subset_union_left Subset.rfl (by
      intro a ha b hb c hc h0
      obtain ⟨ha, ha'⟩ := mem_filter.1 ha
      rcases mem_union.1 hb with hb | hb
      · exact hav a ha b hb c hc h0
      · obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
        exact hav _ ha' b' (mem_filter.1 hb').1 c hc (by linear_combination h0))
  rw [hYc] at this
  have e : (((X.filter fun x => x - d ∈ X).card : ℕ) : ℤ) = X.card - runs X d := by omega
  rw [e] at this
  rw [show trioR X Y Z + 3 - ((X.card : ℤ) - runs X d) = trioR X Y Z + 3 - X.card + runs X d by ring] at this
  omega

/-- **`HalfA.ExchangeStmt`** (EXCHANGE (3)), from `Prop211`. -/
theorem exchangeStmt_A (P : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) : HalfA.ExchangeStmt := by
  intro p _ A B C h d hd i j hij hlt
  have key : ∀ X Y Z : Finset (ZMod p), Extremal X Y Z → trioR X Y Z = trioR A B C →
      runs X d < X.card →
      (runs Y d : ℤ) ≤ runs X d - 1 + max 1 (trioR A B C + 3 - X.card + runs X d) := by
    intro X Y Z h' e hlt
    rw [← e]; exact exchange_runs (P p) h' hd hlt
  obtain ⟨k, hk⟩ := HalfA.extremal_pair h i j hij
  have hr : trioR (side A B C k) (side A B C i) (side A B C j) = trioR A B C :=
    le_antisymm (hk.least _ _ _ h.bad) (h.least _ _ _ hk.bad)
  refine key _ _ (side A B C k) (HalfA.extremal_rot hk) ?_ hlt
  rw [← hr]; unfold trioR; ring

end BridgePlan.Assemble

#print axioms BridgePlan.Assemble.exchangeStmt_A
