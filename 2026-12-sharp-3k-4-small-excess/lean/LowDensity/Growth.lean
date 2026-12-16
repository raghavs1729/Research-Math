import Mathlib

/-!
# Signed growth for a pair with connected overlap graphs and subset losses

Port of an earlier blueprint file (working note `GROWTH`, sections "The universal pair"
and "A bound for signed sums") to Mathlib: `Finset`s with pointwise operations in an arbitrary
additive commutative group `G`, cardinalities compared in a linearly ordered field `K`
(e.g. `ℚ` or `ℝ`).

Main results, for `S = A + B`, `s = #S`, `a = #A`, `b = #B`:

* `growth`, `growth_sub`: the connected-translate inequality GROWTH (2) for an arbitrary
  nonempty `X` connected for the step set `B - B`.
* `Pair.signed_growth` (and `Pair.card_add_S_le_B` etc.): GROWTH (2) for signed sums.
* `Pair.add_A_le`, `Pair.add_B_le`, `Pair.add_S_le`, `Pair.add_S_le'`: reusable one-step bounds.
* `Pair.word_bound`: iteration for arbitrary sign sequences.
* `Pair.four`: `#(D + (S - S) + (S - S)) ≤ (αβ)^4 (#D + C₀) - C₀`, `D = B - B`.
-/

open scoped Pointwise
open Finset

namespace LowDensity.Growth

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

set_option linter.unusedSectionVars false
variable {X Y A B : Finset G} {α β : K}

/-! ### Connectivity -/

/-- One step of the overlap graph on `X` for the step set `B - B`: both ends lie in `X` and
their difference lies in `B - B` (equivalently the translates `x + B`, `y + B` meet). -/
def Step (X B : Finset G) (x y : G) : Prop := x ∈ X ∧ y ∈ X ∧ y - x ∈ B - B

/-- `X` is connected for the step set `B - B`: any two points of `X` are joined by a path in
`X` all of whose steps lie in `B - B`.

The blueprint's definition is the cut formulation: every predicate `P` that is transported
along edges (`x, y ∈ X`, `b, c ∈ B`, `x + b = y + c`, `P x → P y`) is transported between any
two points of `X`.  The two are equivalent, see `connected_iff`. -/
def Connected (X B : Finset G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (Step X B) x y

theorem step_iff {x y : G} :
    Step X B x y ↔ x ∈ X ∧ y ∈ X ∧ ∃ b ∈ B, ∃ c ∈ B, x + b = y + c := by
  simp only [Step, Finset.mem_sub]
  constructor
  · rintro ⟨hx, hy, b, hb, c, hc, e⟩
    exact ⟨hx, hy, b, hb, c, hc, by rw [add_comm]; exact sub_eq_sub_iff_add_eq_add.mp e⟩
  · rintro ⟨hx, hy, b, hb, c, hc, e⟩
    exact ⟨hx, hy, b, hb, c, hc, sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm]; exact e)⟩

/-- The blueprint's (cut) form of connectivity is equivalent to the path form. -/
theorem connected_iff :
    Connected X B ↔ ∀ P : G → Prop,
      (∀ x ∈ X, ∀ y ∈ X, ∀ b ∈ B, ∀ c ∈ B, x + b = y + c → P x → P y) →
      ∀ x ∈ X, ∀ y ∈ X, P x → P y := by
  constructor
  · intro h P step x hx y hy hp
    have path := h x hx y hy
    clear hy
    induction path with
    | refl => exact hp
    | tail _ st ih =>
      obtain ⟨hu, hv, b, hb, c, hc, e⟩ := step_iff.mp st
      exact step _ hu _ hv b hb c hc e ih
  · intro h x hx y hy
    refine h (Relation.ReflTransGen (Step X B) x) ?_ x hx y hy Relation.ReflTransGen.refl
    intro u hu v hv b hb c hc e p
    exact p.tail (step_iff.mpr ⟨hu, hv, b, hb, c, hc, e⟩)

/-- Rigidity (constancy of additive heights respecting the cross-sum equalities) gives
connectivity. -/
theorem connected_of_rigid
    (rigid : ∀ f g : G → K, (∀ x ∈ X, ∀ y ∈ X, ∀ b ∈ B, ∀ c ∈ B,
      x + b = y + c → f x + g b = f y + g c) → ∀ x ∈ X, ∀ y ∈ X, f x = f y) :
    Connected X B := by
  classical
  rw [connected_iff]
  intro P step x hx y hy hpx
  have e := rigid (fun w => if P w then (1 : K) else 0) (fun _ => 0) (by
    intro u hu v hv b hb c hc eq
    have iff : P u ↔ P v := ⟨step u hu v hv b hb c hc eq, step v hv u hu c hc b hb eq.symm⟩
    simp only [iff]) x hx y hy
  by_contra h
  simp [hpx, h] at e

theorem connected_singleton (x : G) (B : Finset G) : Connected {x} B := by
  intro y hy z hz
  rw [mem_singleton.mp hy, mem_singleton.mp hz]

theorem connected_zero (B : Finset G) : Connected (0 : Finset G) B :=
  connected_singleton 0 B

theorem connected_self (X : Finset G) : Connected X X := by
  rw [connected_iff]
  intro P step x hx y hy
  exact step x hx y hy y hy x hx (add_comm x y)

theorem Connected.add (h : Connected X B) (k : Connected Y B) : Connected (X + Y) B := by
  rw [connected_iff] at h k ⊢
  intro P step p hp q hq hP
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hp
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.mp hq
  have hp' : P (v + y) := by
    refine h (fun t => P (t + y)) ?_ x hx v hv hP
    intro a ha d hd b hb c hc eq
    exact step _ (add_mem_add ha hy) _ (add_mem_add hd hy) b hb c hc (by rw [add_right_comm, eq, add_right_comm])
  refine k (fun t => P (v + t)) ?_ y hy w hw hp'
  intro a ha d hd b hb c hc eq
  exact step _ (add_mem_add hv ha) _ (add_mem_add hv hd) b hb c hc (by rw [add_assoc, eq, add_assoc])

theorem Connected.neg (h : Connected X B) : Connected (-X) B := by
  rw [connected_iff] at h ⊢
  intro P step x hx y hy hp
  have e : P (- -y) := by
    refine h (fun t => P (-t)) ?_ (-x) (mem_neg'.mp hx) (-y) (mem_neg'.mp hy) (by simpa using hp)
    intro u hu v hv b hb c hc eq
    refine step (-u) (neg_mem_neg hu) (-v) (neg_mem_neg hv) c hc b hb ?_
    have : -u + c + (u + b) = -v + b + (v + c) := by abel
    rw [eq] at this
    exact add_right_cancel this
  rwa [neg_neg] at e

/-- A nonempty proper subset of a connected set is left by some edge. -/
theorem Connected.cross (h : Connected X B) (sub : Y ⊆ X) (hy : Y.Nonempty) (ne : Y ≠ X) :
    ∃ x ∈ X, x ∉ Y ∧ ∃ b ∈ B, x + b ∈ Y + B := by
  obtain ⟨y, hy⟩ := hy
  by_contra hfail
  apply ne
  refine Finset.Subset.antisymm sub fun x hx => ?_
  refine connected_iff.mp h (· ∈ Y) ?_ y (sub hy) x hx hy
  intro u _ v hv b hb c hc eq hu
  by_contra hn
  exact hfail ⟨v, hv, hn, c, hc, by rw [← eq]; exact add_mem_add hu hb⟩

/-! ### Subset losses -/

/-- The subset-loss bound GROWTH (1): deleting points of `B` loses at most `α` sums per
deleted point. -/
def Loss (A B : Finset G) (α : K) : Prop :=
  ∀ F ⊆ B, F.Nonempty → (#(A + B) : K) - #(A + F) ≤ α * (#B - #F)

private theorem linearize (b r f s t : K) (hr : 0 ≤ r) (hb : r + 3 ≤ b) (hf : 1 ≤ f)
    (hf' : f ≤ b) (loss : s - t ≤ b - f + max 0 (r + 2 - f)) :
    s - t ≤ (1 + (r + 1) / (b - 1)) * (b - f) := by
  have hp : 0 < b - 1 := by linarith
  have key : max 0 (r + 2 - f) ≤ (r + 1) / (b - 1) * (b - f) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    rcases max_cases 0 (r + 2 - f) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · have := mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ b - f by linarith)
      linarith
    · have := mul_nonneg (show 0 ≤ f - 1 by linarith) (show 0 ≤ b - r - 2 by linarith)
      linarith
  linarith

/-- The exchange inequality with one shrinking side implies the loss slope (1). -/
theorem slope {r : K} (hr : 0 ≤ r) (hb : r + 3 ≤ #B)
    (exchange : ∀ F ⊆ B, F.Nonempty → F ≠ B →
      (#(A + B) : K) - #(A + F) ≤ #B - #F + max 0 (r + 2 - #F)) :
    Loss A B (1 + (r + 1) / ((#B : K) - 1)) := by
  intro F sub hF
  by_cases e : F = B
  · simp [e]
  · exact linearize _ _ _ _ _ hr hb (by exact_mod_cast hF.card_pos)
      (by exact_mod_cast card_le_card sub) (exchange F sub hF e)

/-! ### The connected-translate inequality -/

/-- The points of `T` that `x` sends into `Y + T`. -/
def overlap (x : G) (Y T : Finset G) : Finset G := T.filter fun b => x + b ∈ Y + T

private theorem card_insert_add (x : G) (Y T : Finset G) :
    #(insert x Y + T) + #(overlap x Y T) = #(Y + T) + #T := by
  have e1 : insert x Y + T = (Y + T) ∪ T.image (x + ·) := by
    ext z
    simp only [mem_add, mem_insert, mem_union, mem_image]
    constructor
    · rintro ⟨y, (rfl | hy), t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
      · exact Or.inl ⟨y, hy, t, ht, rfl⟩
    · rintro (⟨y, hy, t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨y, Or.inr hy, t, ht, rfl⟩
      · exact ⟨x, Or.inl rfl, t, ht, rfl⟩
  have e2 : (Y + T) ∩ T.image (x + ·) = (overlap x Y T).image (x + ·) := by
    ext z
    simp only [mem_inter, mem_image, overlap, mem_filter]
    constructor
    · rintro ⟨hz, t, ht, rfl⟩
      exact ⟨t, ⟨ht, hz⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hz⟩, rfl⟩
      exact ⟨hz, t, ht, rfl⟩
  have h := card_union_add_card_inter (Y + T) (T.image (x + ·))
  rw [← e1, e2, card_image_of_injective _ (add_right_injective x),
    card_image_of_injective _ (add_right_injective x)] at h
  exact h

private theorem overlap_grows (x : G) (Y A B : Finset G) :
    A + overlap x Y B ⊆ overlap x Y (A + B) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  obtain ⟨hb, hxb⟩ := mem_filter.mp hb
  obtain ⟨y, hy, c, hc, eq⟩ := mem_add.mp hxb
  refine mem_filter.mpr ⟨add_mem_add ha hb, ?_⟩
  have : x + (a + b) = y + (a + c) := by rw [add_left_comm, ← eq, add_left_comm]
  rw [this]
  exact add_mem_add hy (add_mem_add ha hc)

private theorem grow_by_one (loss : Loss A B α) {x : G} (cross : (overlap x Y B).Nonempty) :
    (#(insert x Y + (A + B)) : K) - #(Y + (A + B)) ≤
      α * (#(insert x Y + B) - #(Y + B)) := by
  have i1 : (#(insert x Y + (A + B)) : K) + #(overlap x Y (A + B)) = #(Y + (A + B)) + #(A + B) := by
    exact_mod_cast card_insert_add x Y (A + B)
  have i2 : (#(insert x Y + B) : K) + #(overlap x Y B) = #(Y + B) + #B := by
    exact_mod_cast card_insert_add x Y B
  have h : (#(A + B) : K) - #(A + overlap x Y B) ≤ α * (#B - #(overlap x Y B)) :=
    loss _ (filter_subset _ _) cross
  have k : (#(A + overlap x Y B) : K) ≤ #(overlap x Y (A + B)) := by
    exact_mod_cast card_le_card (overlap_grows x Y A B)
  have e : (#(insert x Y + B) : K) - #(Y + B) = #B - #(overlap x Y B) := by linarith
  rw [e]
  linarith

/-- **GROWTH (2), positive sign.**  Grow a seed vertex of `X` across cuts; each step charges
only the new points.  No sign condition on `α` is needed. -/
theorem growth (h : Connected X B) (ne : X.Nonempty) (loss : Loss A B α) :
    (#(X + (A + B)) : K) ≤ α * #(X + B) + #(A + B) - α * #B := by
  have grow : ∀ n : ℕ, ∀ Y ⊆ X, Y.Nonempty → #(X \ Y) = n →
      (#(Y + (A + B)) : K) ≤ α * #(Y + B) + #(A + B) - α * #B →
      (#(X + (A + B)) : K) ≤ α * #(X + B) + #(A + B) - α * #B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Y sub has hn g
      by_cases eq : Y = X
      · exact eq ▸ g
      obtain ⟨x, hx, hxY, b, hb, hxb⟩ := h.cross sub has eq
      have lt : #(X \ insert x Y) < n := by
        rw [← hn]
        apply card_lt_card
        rw [ssubset_iff_of_subset (sdiff_subset_sdiff (subset_refl X) (subset_insert x Y))]
        exact ⟨x, by simp [hx, hxY], by simp⟩
      refine ih _ lt (insert x Y) (insert_subset hx sub) (insert_nonempty x Y) rfl ?_
      have used := grow_by_one (K := K) loss (Y := Y) (x := x)
        ⟨b, mem_filter.mpr ⟨hb, hxb⟩⟩
      linarith
  obtain ⟨x, hx⟩ := ne
  refine grow _ {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x) rfl ?_
  rw [singleton_add, singleton_add, card_vadd_finset, card_vadd_finset]
  linarith

private theorem card_neg_add (X T : Finset G) : #(-X + T) = #(X - T) := by
  rw [← Finset.card_neg, neg_add, neg_neg, sub_eq_add_neg]

/-- **GROWTH (2), negative sign**, obtained by negating all sets. -/
theorem growth_sub (h : Connected X B) (ne : X.Nonempty) (loss : Loss A B α) :
    (#(X - (A + B)) : K) ≤ α * #(X - B) + #(A + B) - α * #B := by
  have k := growth (K := K) h.neg ne.neg loss
  rwa [card_neg_add, card_neg_add] at k

/-! ### Signed sums -/

/-- Signed sums of copies of `A` and `B`, including the singleton empty sum `0 = {0}`. -/
inductive Signed (A B : Finset G) : Finset G → Prop
  | zero : Signed A B 0
  | left : Signed A B A
  | right : Signed A B B
  | add {X Y : Finset G} : Signed A B X → Signed A B Y → Signed A B (X + Y)
  | neg {X : Finset G} : Signed A B X → Signed A B (-X)

/-- The hypotheses of GROWTH on a pair `A, B` with `S = A + B`: both sets nonempty, `A`
connected under steps in `B - B` and `B` under steps in `A - A`, and the two loss slopes. -/
structure Pair (A B : Finset G) (α β : K) : Prop where
  neA : A.Nonempty
  neB : B.Nonempty
  connA : Connected A B
  connB : Connected B A
  lossA : ∀ F ⊆ B, F.Nonempty → (#(A + B) : K) - #(A + F) ≤ α * (#B - #F)
  lossB : ∀ F ⊆ A, F.Nonempty → (#(A + B) : K) - #(F + B) ≤ β * (#A - #F)

theorem Pair.lossA' (pair : Pair A B α β) : Loss A B α := pair.lossA

theorem Pair.lossB' (pair : Pair A B α β) : Loss B A β := by
  intro F sub hF
  rw [add_comm B A, add_comm B F]
  exact pair.lossB F sub hF

/-- The pair hypotheses are symmetric. -/
theorem Pair.symm (pair : Pair A B α β) : Pair B A β α where
  neA := pair.neB
  neB := pair.neA
  connA := pair.connB
  connB := pair.connA
  lossA := pair.lossB'
  lossB := by
    intro F sub hF
    rw [add_comm B A, add_comm F A]
    exact pair.lossA F sub hF

theorem Signed.symm (sig : Signed A B X) : Signed B A X := by
  induction sig with
  | zero => exact .zero
  | left => exact .right
  | right => exact .left
  | add _ _ h k => exact .add h k
  | neg _ h => exact .neg h

/-- Every signed sum is nonempty and connected for **each** of the two step sets. -/
theorem Signed.data (pair : Pair A B α β) (sig : Signed A B X) :
    X.Nonempty ∧ Connected X A ∧ Connected X B := by
  induction sig with
  | zero => exact ⟨zero_nonempty, connected_zero _, connected_zero _⟩
  | left => exact ⟨pair.neA, connected_self _, pair.connA⟩
  | right => exact ⟨pair.neB, pair.connB, connected_self _⟩
  | add _ _ h k => exact ⟨h.1.add k.1, h.2.1.add k.2.1, h.2.2.add k.2.2⟩
  | neg _ h => exact ⟨h.1.neg, h.2.1.neg, h.2.2.neg⟩

theorem signed_D (A B : Finset G) : Signed A B (B - B) := by
  rw [sub_eq_add_neg]
  exact .add .right (.neg .right)

theorem signed_S (A B : Finset G) : Signed A B (A + B) := .add .left .right

/-- `sign true X = X`, `sign false X = -X`. -/
def sign (positive : Bool) (X : Finset G) : Finset G := if positive then X else -X

@[simp] theorem sign_true (X : Finset G) : sign true X = X := rfl
@[simp] theorem sign_false (X : Finset G) : sign false X = -X := rfl

theorem sign_add (u : Bool) (X Y : Finset G) : sign u (X + Y) = sign u X + sign u Y := by
  cases u
  · exact neg_add X Y
  · rfl

theorem card_sign (u : Bool) (X : Finset G) : #(sign u X) = #X := by
  cases u
  · exact Finset.card_neg X
  · rfl

theorem Signed.sign (h : Signed A B X) (u : Bool) : Signed A B (sign u X) := by
  cases u
  · exact .neg h
  · exact h

/-- **GROWTH (2) for signed sums**, with the same sign on both sides of each inequality. -/
theorem Pair.signed_growth (pair : Pair A B α β) (sig : Signed A B X) (u : Bool) :
    (#(X + sign u (A + B)) : K) ≤ α * #(X + sign u B) + #(A + B) - α * #B ∧
    (#(X + sign u (A + B)) : K) ≤ β * #(X + sign u A) + #(A + B) - β * #A := by
  obtain ⟨ne, ca, cb⟩ := sig.data pair
  cases u
  · simp only [sign_false, ← sub_eq_add_neg]
    refine ⟨growth_sub cb ne pair.lossA', ?_⟩
    rw [add_comm A B]
    exact growth_sub ca ne pair.lossB'
  · simp only [sign_true]
    refine ⟨growth cb ne pair.lossA', ?_⟩
    rw [add_comm A B]
    exact growth ca ne pair.lossB'

theorem Pair.card_add_S_le_B (pair : Pair A B α β) (sig : Signed A B X) :
    (#(X + (A + B)) : K) ≤ α * #(X + B) + #(A + B) - α * #B :=
  (pair.signed_growth sig true).1

theorem Pair.card_add_S_le_A (pair : Pair A B α β) (sig : Signed A B X) :
    (#(X + (A + B)) : K) ≤ β * #(X + A) + #(A + B) - β * #A :=
  (pair.signed_growth sig true).2

theorem Pair.card_sub_S_le_B (pair : Pair A B α β) (sig : Signed A B X) :
    (#(X - (A + B)) : K) ≤ α * #(X - B) + #(A + B) - α * #B := by
  simpa [sub_eq_add_neg] using (pair.signed_growth sig false).1

theorem Pair.card_sub_S_le_A (pair : Pair A B α β) (sig : Signed A B X) :
    (#(X - (A + B)) : K) ≤ β * #(X - A) + #(A + B) - β * #A := by
  simpa [sub_eq_add_neg] using (pair.signed_growth sig false).2

/-! ### One-step bounds

`T` denotes a signed sum exhibited as `T = X + sign u B` (resp. `X + sign u A`) with `X` signed,
i.e. a signed sum containing a copy of `B` (resp. `A`) of sign `u`.  A signed sum containing
both a `+B` and a `-B` summand can be so exhibited for either `u`. -/

/-- Adding `±A` to a signed sum containing `±B` (same sign) costs at most `n ↦ α n + s - α b`. -/
theorem Pair.add_A_le (pair : Pair A B α β) (sig : Signed A B X) (u : Bool) :
    (#(X + sign u B + sign u A) : K) ≤ α * #(X + sign u B) + #(A + B) - α * #B := by
  have h := (pair.signed_growth sig u).1
  rwa [sign_add, add_comm (sign u A), ← add_assoc] at h

/-- Adding `±B` to a signed sum containing `±A` (same sign) costs at most `n ↦ β n + s - β a`. -/
theorem Pair.add_B_le (pair : Pair A B α β) (sig : Signed A B X) (u : Bool) :
    (#(X + sign u A + sign u B) : K) ≤ β * #(X + sign u A) + #(A + B) - β * #A := by
  have h := (pair.signed_growth sig u).2
  rwa [sign_add, ← add_assoc] at h

/-- The affine cost of one copy of `±S`: `β (s - α b) + s - β a`. -/
def cost (A B : Finset G) (α β : K) : K :=
  β * (#(A + B) - α * #B) + #(A + B) - β * #A

/-- Adding `±S` to a signed sum containing `±B` (same sign) costs at most
`n ↦ α β n + β (s - α b) + s - β a`. -/
theorem Pair.add_S_le (pair : Pair A B α β) (nn : 0 ≤ β) (sig : Signed A B X) (u : Bool) :
    (#(X + sign u B + sign u (A + B)) : K) ≤ α * β * #(X + sign u B) + cost A B α β := by
  have h := pair.add_A_le sig u
  have k := (pair.signed_growth (.add sig (.sign .right u)) u).2
  have m := mul_le_mul_of_nonneg_left h nn
  unfold cost
  linarith

/-- Adding `±S` to a signed sum containing `±A` (same sign) costs at most
`n ↦ α β n + α (s - β a) + s - α b`. -/
theorem Pair.add_S_le' (pair : Pair A B α β) (nn : 0 ≤ α) (sig : Signed A B X) (u : Bool) :
    (#(X + sign u A + sign u (A + B)) : K) ≤ α * β * #(X + sign u A) + cost B A β α := by
  have h := pair.symm.add_S_le nn sig.symm u
  rwa [add_comm B A, mul_comm β α] at h

/-- The blueprint's step: a copy of `±S` added to `D + X`, `D = B - B`, contributes a factor
`αβ` plus the affine correction.  The copy of `B` with the required sign is already in `D`. -/
theorem Pair.step (pair : Pair A B α β) (nn : 0 ≤ β) (sig : Signed A B X) (u : Bool) :
    (#(B - B + X + sign u (A + B)) : K) ≤ α * β * #(B - B + X) + cost A B α β := by
  have h := pair.add_S_le nn (.add sig (.sign .right (!u))) u
  have e : X + sign (!u) B + sign u B = B - B + X := by
    cases u <;>
      simp only [sign_true, sign_false, Bool.not_true, Bool.not_false, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc]
  rwa [e] at h

/-! ### Iteration -/

/-- The signed sum of copies of `S` prescribed by a list of signs. -/
def word (S : Finset G) : List Bool → Finset G
  | [] => 0
  | u :: us => word S us + sign u S

theorem signed_word (A B : Finset G) (us : List Bool) : Signed A B (word (A + B) us) := by
  induction us with
  | nil => exact .zero
  | cons _ _ ih => exact .add ih (.sign (signed_S _ _) _)

/-- `C₀ = (β (s - α b) + s - β a) / (α β - 1)`. -/
def correction (A B : Finset G) (α β : K) : K := cost A B α β / (α * β - 1)

private theorem iterate {x y n q t : K} (hq : 1 < q)
    (prev : x ≤ n * (t + y / (q - 1)) - y / (q - 1))
    {z : K} (next : z ≤ q * x + y) :
    z ≤ n * q * (t + y / (q - 1)) - y / (q - 1) := by
  have e : y = y / (q - 1) * (q - 1) := (div_mul_cancel₀ _ (by linarith : q - 1 ≠ 0)).symm
  generalize y / (q - 1) = c at *
  have le := mul_le_mul_of_nonneg_left prev (show 0 ≤ q by linarith)
  subst e
  linarith

/-- Bound all signed words in `S`, irrespective of their order or sign pattern. -/
theorem Pair.word_bound (pair : Pair A B α β) (nn : 0 ≤ β) (hq : 1 < α * β) (us : List Bool) :
    (#(B - B + word (A + B) us) : K) ≤
      (α * β) ^ us.length * (#(B - B) + correction A B α β) - correction A B α β := by
  induction us with
  | nil => simp [word]
  | cons u us ih =>
    rw [word, ← add_assoc, List.length_cons, pow_succ]
    exact iterate hq ih (pair.step nn (signed_word A B us) u)

/-- **Theorem "four".**  In the notation of GROWTH, with `S = A + B`, `D = B - B`,
`C₀ = correction A B α β` and `J = (αβ)^4`: `|D + 2(S - S)| ≤ H = J (|D| + C₀) - C₀`. -/
theorem Pair.four (pair : Pair A B α β) (nn : 0 ≤ β) (hq : 1 < α * β) :
    (#(B - B + (A + B - (A + B)) + (A + B - (A + B))) : K) ≤
      (α * β) ^ 4 * (#(B - B) + correction A B α β) - correction A B α β := by
  have k := pair.word_bound nn hq [false, true, false, true]
  have e : word (A + B) [false, true, false, true] = (A + B - (A + B)) + (A + B - (A + B)) := by
    simp only [word, sign_true, sign_false, zero_add, sub_eq_add_neg, add_assoc]
  rw [e, ← add_assoc] at k
  exact k

/-- `Pair.four` with the dilate written as `2 • (S - S)`. -/
theorem Pair.four' (pair : Pair A B α β) (nn : 0 ≤ β) (hq : 1 < α * β) :
    (#(B - B + 2 • (A + B - (A + B))) : K) ≤
      (α * β) ^ 4 * (#(B - B) + correction A B α β) - correction A B α β := by
  rw [two_nsmul, ← add_assoc]
  exact pair.four nn hq

end LowDensity.Growth

#print axioms LowDensity.Growth.connected_iff
#print axioms LowDensity.Growth.connected_of_rigid
#print axioms LowDensity.Growth.slope
#print axioms LowDensity.Growth.growth
#print axioms LowDensity.Growth.growth_sub
#print axioms LowDensity.Growth.Pair.signed_growth
#print axioms LowDensity.Growth.Pair.add_S_le
#print axioms LowDensity.Growth.Pair.add_S_le'
#print axioms LowDensity.Growth.Pair.step
#print axioms LowDensity.Growth.Pair.word_bound
#print axioms LowDensity.Growth.Pair.four
#print axioms LowDensity.Growth.Pair.four'
