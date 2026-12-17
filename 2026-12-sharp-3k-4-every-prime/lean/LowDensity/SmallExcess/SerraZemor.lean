/-
Serra–Zémor, "On a generalization of a theorem by Vosper", Integers 0 (2000), #A10, Theorem 6.

If `m ≥ 0`, `2 ≤ |S|`, `|S| < p - C(m+4, 2)` and some `T` with `|T| ≥ 2` has
`|S + T| ≤ min (p - 2) (|S| + |T| + m)`, then `S` is a union of at most `m + 2` progressions with a
common difference `d ≠ 0`, i.e. `runs S d ≤ m + 2`.

Proof (Hamidoune's isoperimetric method, as in the paper, with the corrections listed below).
For a base set `S` write `∂X = |X + S| - |X|`.  `X` is admissible if `|X| ≥ 2` and
`|X + S| ≤ p - 2`; `κ` is the least boundary of an admissible set, fragments attain it, and atoms
are fragments of least size.
* Duality (`dual_bound`): `|A| + |F| + κ ≤ p` for an atom `A` and a fragment `F`, because
  `-(G \ (F + S))` is a fragment.
* Intersection theorem (Theorem 7 for `k = 2`, `atom_subset_of_two_le_inter`), by submodularity.
* An atom meets each of its nonzero translates in at most one point (Prop. 9, `atom_ov_le_one`).
* A set `B` with this property and `|B| ≥ 3` has `|X + B| ≥ |X| + 2|B| - 3` for every admissible
  `X` (Prop. 10, `sidon_kappa`), via the greedy count `greedy_bound` applied to an atom of `B`.
* Hence an atom of `S` with `|A| ≥ 3` has `|A| ≤ m + 3` (Prop. 11, `atom_card_le`).
* With `0 ∈ A` and layers `L_n = S + nA`, every `z ∈ L_{n+1} \ L_n` (`n ≥ 1`) has
  `z - A* ⊆ L_n` (Lemmas 12–14, `surj_one`, `surj_succ`), so by Cauchy–Davenport the layer sizes
  `d_n = |L_{n+1} \ L_n|` drop by at least one from `d_1` on, and by Vosper `d_1 ≤ m + 1` when
  `|A| ≥ 4`.  A potential argument (`count_aux`) bounds `|L_n| ≤ |S| + C(m+4, 2) < p` for all `n`,
  while the layers must grow until they fill `ZMod p` (Theorem 15, `no_large_atom`).
* So the atom is a pair `{x, x + d}` and `|S| + runs S d = |S + {0, d}| ≤ |S| + m + 2`.

No hypothesis is added to the paper's statement (and `0 ∈ S` is not assumed).  Deviations from
the paper's proof:
* Lemma 13 (i) is not needed.  (Its proof claims `|A + S| = |(A' + S) ∪ {z}| = |A' + S| + 1`, which
  is false in general since `A + S = (A' + S) ∪ (z' + S)`; only `|A' + S| ≤ |A + S| - 1` holds,
  and that suffices.)
* Lemma 13 (ii): the displayed chain should read `≤` where it reads `≥`, and the bound
  `|N_1^{≤U}(S)| ≤ |U| - 1` needs `U ≠ ∅`.  We argue directly with one `z ∈ N_2(S)`
  (`surj_one`; no Cauchy–Davenport needed).  Lemma 14 is used only for `h = |A*|`, where it is a
  two-line propagation (`surj_succ`).
* Prop. 10: bound (2) is proved only for `k ≤ |S|` but is applied for `k` up to `2|S| - 3`.  We use
  it for `|A| ≤ |S|`, and for `|A| > |S|` the count of Prop. 8 (the greedy count with the atom of
  the Sidon set as the base); no 2-element set needs to be admissible (`sidon_kappa`).
* Theorem 15: in case 1 "`N_1(S) = |A| + 3`" should read `|N_1(S)| = |A| + m` (here `≤`, as only
  `κ ≤ |S| + m` is used); in case 2 "`|N_{k-1}(S)| = h`" should read `≥ h`.  The counting is
  reorganised: `|N_1| ≤ |A| + m`; if `|A| = 3` then `|N_2| ≤ m + 2`; if `|A| ≥ 4` then
  `|A| ≤ m + 3` (Prop. 11) and Vosper gives `|N_2| ≤ m + 1`; Cauchy–Davenport gives
  `|N_{i+1}| < |N_i|` for `i ≥ 2` (when `N_{i+1} ≠ ∅`); and the potential
  `2 Σ_{j ≤ i} |N_j| + |N_i| (|N_i| - 1)` does not increase for `i ≥ 2`, so
  `Σ_i |N_i| ≤ C(m+4, 2)` in both cases.
-/
import LowDensity.SmallExcess.Defs
import LowDensity.Vosper

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess.SZ

variable {p : ℕ} [Fact p.Prime]

/-! ### Translations -/

theorem card_univ_zmod : (Finset.univ : Finset (ZMod p)).card = p := by
  rw [Finset.card_univ, ZMod.card]

theorem card_image_add_right (X : Finset (ZMod p)) (z : ZMod p) :
    (X.image (· + z)).card = X.card :=
  Finset.card_image_of_injective _ (add_left_injective z)

theorem image_add_add_eq (X S : Finset (ZMod p)) (z : ZMod p) :
    X.image (· + z) + S = (X + S).image (· + z) := by
  ext w
  simp only [Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, s, hs, rfl⟩
    exact ⟨x + s, ⟨x, hx, s, hs, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
    exact ⟨x + z, ⟨x, hx, rfl⟩, s, hs, by ring⟩

theorem card_image_add_add (X S : Finset (ZMod p)) (z : ZMod p) :
    (X.image (· + z) + S).card = (X + S).card := by
  rw [image_add_add_eq, card_image_add_right]

/-! ### Admissible sets, fragments and atoms (for `k = 2`) -/

/-- `X` is admissible for the base set `S`: `|X| ≥ 2` and `|X + S| ≤ p - 2`. -/
def Adm (S X : Finset (ZMod p)) : Prop := 2 ≤ X.card ∧ (X + S).card + 2 ≤ p

/-- `k` is a lower bound for the boundary `|X + S| - |X|` of every admissible `X`. -/
def KappaLB (S : Finset (ZMod p)) (k : ℕ) : Prop := ∀ X, Adm S X → X.card + k ≤ (X + S).card

/-- An admissible set with boundary at most `k`. -/
def IsFrag (S : Finset (ZMod p)) (k : ℕ) (F : Finset (ZMod p)) : Prop :=
  Adm S F ∧ (F + S).card ≤ F.card + k

/-- A fragment of least cardinality. -/
def IsAtom (S : Finset (ZMod p)) (k : ℕ) (A : Finset (ZMod p)) : Prop :=
  IsFrag S k A ∧ ∀ F, IsFrag S k F → A.card ≤ F.card

/-- If some set is admissible, then `κ` and an atom exist. -/
theorem exists_atom {S X : Finset (ZMod p)} (hS : S.Nonempty) (hX : Adm S X) :
    ∃ k A, KappaLB S k ∧ IsAtom S k A ∧ X.card + k ≤ (X + S).card := by
  classical
  have hP : ∃ k, ∃ Y, Adm S Y ∧ (Y + S).card ≤ Y.card + k := ⟨(X + S).card, X, hX, by omega⟩
  have hk : KappaLB S (Nat.find hP) := by
    intro Y hY
    by_contra hlt
    have hYS : Y.card ≤ (Y + S).card := Finset.card_le_card_add_right hS
    exact Nat.find_min hP (m := (Y + S).card - Y.card) (by omega) ⟨Y, hY, by omega⟩
  obtain ⟨Y, hY, hYk⟩ := Nat.find_spec hP
  have hQ : ∃ n, ∃ F, IsFrag S (Nat.find hP) F ∧ F.card = n := ⟨Y.card, Y, ⟨hY, hYk⟩, rfl⟩
  obtain ⟨A, hAf, hAn⟩ := Nat.find_spec hQ
  refine ⟨Nat.find hP, A, hk, ⟨hAf, fun F hF => ?_⟩, hk X hX⟩
  rw [hAn]
  exact Nat.find_min' hQ ⟨F, hF, rfl⟩

theorem IsFrag.image_add {S F : Finset (ZMod p)} {k : ℕ} (hF : IsFrag S k F) (z : ZMod p) :
    IsFrag S k (F.image (· + z)) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e1 := card_image_add_right F z
  have e2 := card_image_add_add F S z
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem IsAtom.image_add {S A : Finset (ZMod p)} {k : ℕ} (hA : IsAtom S k A) (z : ZMod p) :
    IsAtom S k (A.image (· + z)) :=
  ⟨hA.1.image_add z, fun F hF => by rw [card_image_add_right]; exact hA.2 F hF⟩

theorem KappaLB.nonempty {S F : Finset (ZMod p)} {k : ℕ} (hk : KappaLB S k) (hF : IsFrag S k F) :
    S.Nonempty := by
  have h := hk F hF.1
  have h2 := hF.1.1
  have hne : (F + S).Nonempty := Finset.card_pos.mp (by omega)
  exact (Finset.add_nonempty.mp hne).2

/-- Duality: `|A| + |F| + κ ≤ p` for an atom `A` and a fragment `F`. -/
theorem dual_bound {S A F : Finset (ZMod p)} {k : ℕ} (hk : KappaLB S k) (hA : IsAtom S k A)
    (hF : IsFrag S k F) : A.card + F.card + k ≤ p := by
  classical
  have hFS := hk F hF.1
  obtain ⟨⟨hF2, hFp⟩, hFk⟩ := hF
  set C := (F + S)ᶜ with hC
  have hCcard : C.card = p - (F + S).card := by rw [hC, Finset.card_compl, ZMod.card]
  have hsub : -C + S ⊆ -(Fᶜ) := by
    intro w hw
    obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hx
    refine Finset.mem_neg.mpr ⟨y - s, ?_, by ring⟩
    rw [Finset.mem_compl]
    intro hys
    rw [hC, Finset.mem_compl] at hy
    apply hy
    have e : y = (y - s) + s := by ring
    rw [e]
    exact Finset.add_mem_add hys hs
  have hc1 : (-C + S).card ≤ p - F.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_neg, Finset.card_compl, ZMod.card] at this
  have hnC : (-C).card = C.card := Finset.card_neg C
  have hfrag : IsFrag S k (-C) := ⟨⟨by omega, by omega⟩, by omega⟩
  have := hA.2 _ hfrag
  omega

/-- Hamidoune's intersection theorem for `k = 2` (Theorem 7 of the paper). -/
theorem atom_subset_of_two_le_inter {S A F : Finset (ZMod p)} {k : ℕ} (hk : KappaLB S k)
    (hA : IsAtom S k A) (hF : IsFrag S k F) (h2 : 2 ≤ (A ∩ F).card) : A ⊆ F := by
  classical
  by_contra hAF
  have hlt : (A ∩ F).card < A.card := by
    apply Finset.card_lt_card
    exact Finset.inter_subset_left.ssubset_of_ne (fun h => hAF (Finset.inter_eq_left.mp h))
  have hsubA : A ∩ F + S ⊆ A + S := Finset.add_subset_add_right Finset.inter_subset_left
  have hcA := Finset.card_le_card hsubA
  have hAp := hA.1.1.2
  have hIadm : Adm S (A ∩ F) := ⟨h2, by omega⟩
  have hInot : (A ∩ F).card + k + 1 ≤ (A ∩ F + S).card := by
    by_contra hc
    have := hA.2 _ ⟨hIadm, by omega⟩
    omega
  have hc1 := Finset.card_le_card (Finset.inter_add_subset (s₁ := A) (s₂ := F) (t := S))
  have hU : (A ∪ F) + S = (A + S) ∪ (F + S) := Finset.union_add
  have hsm := Finset.card_union_add_card_inter (A + S) (F + S)
  have hsm2 := Finset.card_union_add_card_inter A F
  have hAk := hA.1.2
  have hFk := hF.2
  have hdual := dual_bound hk hA hF
  have hFU := Finset.card_le_card (Finset.subset_union_right (s₁ := A) (s₂ := F))
  have hF2 := hF.1.1
  by_cases hUadm : ((A ∪ F) + S).card + 2 ≤ p
  · have := hk (A ∪ F) ⟨by omega, hUadm⟩
    rw [hU] at this
    omega
  · rw [hU] at hUadm
    omega

/-- An atom meets each nonzero translate of itself in at most one point (Prop. 9). -/
theorem atom_ov_le_one {S A : Finset (ZMod p)} {k : ℕ} (hk : KappaLB S k) (hA : IsAtom S k A)
    {z : ZMod p} (hz : z ≠ 0) : ov A z ≤ 1 := by
  classical
  by_contra hc
  have hc' : 2 ≤ (A ∩ A.image (· + z)).card := by unfold ov at hc; omega
  have hsub := atom_subset_of_two_le_inter hk hA (hA.1.image_add z) hc'
  have heq : A.image (· + z) = A :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [card_image_add_right])).symm
  have hne : A.Nonempty := Finset.card_pos.mp (by have := hA.1.1.1; omega)
  have huniv := LowDensity.eq_univ_of_image_add_eq hz heq hne
  have hS := hk.nonempty hA.1
  have hAp := hA.1.1.2
  have hle : A.card ≤ (A + S).card := Finset.card_le_card_add_right hS
  have hAcard : A.card = p := by rw [huniv, card_univ_zmod]
  omega

/-! ### Sets meeting their translates in at most one point (Props. 8, 10, 11) -/

theorem card_inter_translates (P : Finset (ZMod p)) (x y : ZMod p) :
    (P.image (· + x) ∩ P.image (· + y)).card = ov P (y - x) := by
  classical
  unfold ov
  have e : P.image (· + x) ∩ P.image (· + y) = (P ∩ P.image (· + (y - x))).image (· + x) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      exact ⟨a, ⟨ha, b, hb, by linear_combination hab⟩, rfl⟩
    · rintro ⟨a, ⟨ha, b, hb, hab⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, by linear_combination hab⟩⟩
  rw [e, card_image_add_right]

/-- Greedy count: if `P` meets each nonzero translate in at most one point, then
`|X + P| ≥ |P| + (|P| - 1) + ... + (|P| - |X| + 1)`, in the form
`2|X||P| + |X| ≤ 2|X + P| + |X|²`. -/
theorem greedy_bound {P : Finset (ZMod p)} (hP : ∀ z, z ≠ 0 → ov P z ≤ 1)
    (X : Finset (ZMod p)) :
    2 * X.card * P.card + X.card ≤ 2 * (X + P).card + X.card * X.card := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X hx ih =>
    have hins : insert x X + P = P.image (· + x) ∪ (X + P) := by
      ext w
      simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨y, rfl | hy, q, hq, rfl⟩
        · exact Or.inl ⟨q, hq, add_comm _ _⟩
        · exact Or.inr ⟨y, hy, q, hq, rfl⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨y, hy, q, hq, rfl⟩)
        · exact ⟨x, Or.inl rfl, q, hq, add_comm _ _⟩
        · exact ⟨y, Or.inr hy, q, hq, rfl⟩
    have hinter : (P.image (· + x) ∩ (X + P)).card ≤ X.card := by
      have hsub : P.image (· + x) ∩ (X + P) ⊆
          X.biUnion (fun y => P.image (· + x) ∩ P.image (· + y)) := by
        intro w hw
        rw [Finset.mem_inter] at hw
        obtain ⟨y, hy, q, hq, hyq⟩ := Finset.mem_add.mp hw.2
        rw [Finset.mem_biUnion]
        exact ⟨y, hy, Finset.mem_inter.mpr ⟨hw.1, Finset.mem_image.mpr ⟨q, hq, by
          rw [← hyq, add_comm]⟩⟩⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ X, (P.image (· + x) ∩ P.image (· + y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ X, 1 := by
          apply Finset.sum_le_sum
          intro y hy
          rw [card_inter_translates]
          apply hP
          intro h
          apply hx
          rw [sub_eq_zero] at h
          rw [← h]
          exact hy
        _ = X.card := by simp
    have hu := Finset.card_union_add_card_inter (P.image (· + x)) (X + P)
    rw [card_image_add_right] at hu
    rw [hins, Finset.card_insert_of_notMem hx]
    nlinarith [hu, hinter, ih]

/-- Prop. 10 (corrected): if `B` meets each nonzero translate in at most one point and `|B| ≥ 3`,
then every admissible `X` has `|X + B| ≥ |X| + 2|B| - 3`. -/
theorem sidon_kappa {B X : Finset (ZMod p)} (hB : ∀ z, z ≠ 0 → ov B z ≤ 1) (hB3 : 3 ≤ B.card)
    (hX : Adm B X) : X.card + 2 * B.card ≤ (X + B).card + 3 := by
  classical
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, A, hk, hA, hXk⟩ := exists_atom hBne hX
  suffices h : 2 * B.card ≤ k + 3 by omega
  by_contra hc
  have hAk := hA.1.2
  have hA2 := hA.1.1.1
  have g1 := greedy_bound hB A
  have hAs : ∀ z, z ≠ 0 → ov A z ≤ 1 := fun z hz => atom_ov_le_one hk hA hz
  have g2 := greedy_bound hAs B
  rw [add_comm B A] at g2
  have ha : (2 : ℤ) ≤ A.card := by exact_mod_cast hA2
  have hs : (3 : ℤ) ≤ B.card := by exact_mod_cast hB3
  have hc' : (k : ℤ) + 4 ≤ 2 * B.card := by
    have : k + 4 ≤ 2 * B.card := by omega
    exact_mod_cast this
  have hAk' : ((A + B).card : ℤ) ≤ A.card + k := by exact_mod_cast hAk
  have g1' : 2 * (A.card : ℤ) * B.card + A.card ≤ 2 * (A + B).card + A.card * A.card := by
    exact_mod_cast g1
  have g2' : 2 * (B.card : ℤ) * A.card + B.card ≤ 2 * (A + B).card + B.card * B.card := by
    exact_mod_cast g2
  by_cases h : A.card ≤ B.card
  · have h' : (A.card : ℤ) ≤ B.card := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h'),
      sq_nonneg (2 * (A.card : ℤ) - 5)]
  · have h' : (B.card : ℤ) + 1 ≤ A.card := by
      have : B.card + 1 ≤ A.card := by omega
      exact_mod_cast this
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ A.card - B.card - 1)
      (by linarith : (0 : ℤ) ≤ B.card - 1), sq_nonneg (2 * (B.card : ℤ) - 3)]

/-- Prop. 11: an atom with at least three elements has at most `m + 3` elements, where
`κ ≤ |S| + m`. -/
theorem atom_card_le {S A : Finset (ZMod p)} {k m : ℕ} (hk : KappaLB S k) (hA : IsAtom S k A)
    (hA3 : 3 ≤ A.card) (hS2 : 2 ≤ S.card) (hkm : k ≤ S.card + m) : A.card ≤ m + 3 := by
  have hAs : ∀ z, z ≠ 0 → ov A z ≤ 1 := fun z hz => atom_ov_le_one hk hA hz
  have hadm : Adm A S := ⟨hS2, by rw [add_comm S A]; exact hA.1.1.2⟩
  have h1 := sidon_kappa hAs hA3 hadm
  have h2 := hA.1.2
  rw [add_comm S A] at h1
  omega

/-! ### Layers `S + nA` (Section 3: Lemmas 12–14) -/

/-- `layer S A n = S + n • A`, computed recursively. -/
def layer (S A : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => S
  | n + 1 => layer S A n + A

theorem layer_zero (S A : Finset (ZMod p)) : layer S A 0 = S := rfl

theorem layer_succ (S A : Finset (ZMod p)) (n : ℕ) : layer S A (n + 1) = layer S A n + A := rfl

theorem layer_subset_succ {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) (n : ℕ) :
    layer S A n ⊆ layer S A (n + 1) := by
  intro x hx
  rw [layer_succ]
  simpa using Finset.add_mem_add hx h0

theorem layer_mono {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) {m n : ℕ} (h : m ≤ n) :
    layer S A m ⊆ layer S A n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (layer_subset_succ h0 _)

theorem card_layer_succ {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) (n : ℕ) :
    (layer S A (n + 1)).card = (layer S A n).card + (layer S A (n + 1) \ layer S A n).card := by
  have := Finset.card_sdiff_add_card_eq_card (layer_subset_succ (S := S) h0 n)
  omega

/-- The new part of a layer avoids `S`. -/
theorem card_diff_add_card_le {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) (n : ℕ) :
    (layer S A (n + 1) \ layer S A n).card + S.card ≤ p := by
  have hdisj : Disjoint (layer S A (n + 1) \ layer S A n) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    exact (Finset.mem_sdiff.mp hx).2 (layer_mono h0 (Nat.zero_le n) hxS)
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 := LowDensity.card_le_prime (layer S A (n + 1) \ layer S A n ∪ S)
  omega

/-- Every `z ∈ L_{n+1} \ L_n` has `z - a ∈ L_n` for every nonzero `a ∈ A` (i.e. the pair
`(S + nA, A)` is `|A*|`-surjective in the language of the paper). -/
def Surj (S A : Finset (ZMod p)) (n : ℕ) : Prop :=
  ∀ z ∈ layer S A (n + 1), z ∉ layer S A n → ∀ a ∈ A, a ≠ 0 → z - a ∈ layer S A n

/-- Lemma 13 (ii), with a corrected proof: for an atom `A ∋ 0`, the pair `(S + A, A)` is
`|A*|`-surjective.  If `z ∈ L_2 \ L_1` and `U = {a ∈ A : z - a ∈ L_1}` missed a nonzero element,
then `A \ U` (which has at least two elements) would be a smaller fragment, because
`(A \ U) + S` misses the `|U|` elements `z - U` of `A + S`. -/
theorem surj_one {S A : Finset (ZMod p)} {k : ℕ} (hA : IsAtom S k A)
    (h0 : (0 : ZMod p) ∈ A) : Surj S A 1 := by
  classical
  intro z hz hz1 a₀ ha₀ ha₀0
  by_contra hza
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun a => z - a ∈ layer S A 1)
  have h0A' : (0 : ZMod p) ∈ A.filter (fun a => ¬ z - a ∈ layer S A 1) :=
    Finset.mem_filter.mpr ⟨h0, by simpa using hz1⟩
  have ha₀A' : a₀ ∈ A.filter (fun a => ¬ z - a ∈ layer S A 1) := Finset.mem_filter.mpr ⟨ha₀, hza⟩
  have hA'2 : 2 ≤ (A.filter (fun a => ¬ z - a ∈ layer S A 1)).card := by
    have hsub : ({0, a₀} : Finset (ZMod p)) ⊆ A.filter (fun a => ¬ z - a ∈ layer S A 1) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0A'
      · exact ha₀A'
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm ha₀0)] at this
  have hUne : (A.filter (fun a => z - a ∈ layer S A 1)).Nonempty := by
    rw [layer_succ] at hz
    obtain ⟨w, hw, a, ha, rfl⟩ := Finset.mem_add.mp hz
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by simpa using hw⟩⟩
  have hWcard : ((A.filter (fun a => z - a ∈ layer S A 1)).image (fun u => z - u)).card =
      (A.filter (fun a => z - a ∈ layer S A 1)).card :=
    Finset.card_image_of_injective _ sub_right_injective
  have hWsub : (A.filter (fun a => z - a ∈ layer S A 1)).image (fun u => z - u) ⊆ A + S := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have := (Finset.mem_filter.mp hu).2
    rw [layer_succ, layer_zero, add_comm] at this
    exact this
  have hsub : A.filter (fun a => ¬ z - a ∈ layer S A 1) + S ⊆
      (A + S) \ (A.filter (fun a => z - a ∈ layer S A 1)).image (fun u => z - u) := by
    intro w hw
    obtain ⟨a', ha', s, hs, rfl⟩ := Finset.mem_add.mp hw
    rw [Finset.mem_sdiff]
    refine ⟨Finset.add_mem_add (Finset.mem_filter.mp ha').1 hs, ?_⟩
    intro hwW
    obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp hwW
    apply (Finset.mem_filter.mp ha').2
    have hu' := Finset.mem_filter.mp hu
    have e : z - a' = s + u := by linear_combination hue
    rw [e, layer_succ, layer_zero]
    exact Finset.add_mem_add hs hu'.1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hWsub] at hc
  have hAk := hA.1.2
  have hAp := hA.1.1.2
  have hc2 : (A.filter (fun a => ¬ z - a ∈ layer S A 1) + S).card ≤ (A + S).card :=
    Finset.card_le_card (Finset.add_subset_add_right (Finset.filter_subset _ _))
  have hfrag : IsFrag S k (A.filter (fun a => ¬ z - a ∈ layer S A 1)) :=
    ⟨⟨hA'2, by omega⟩, by omega⟩
  have := hA.2 _ hfrag
  have := hUne.card_pos
  omega

/-- Lemmas 12 and 14: surjectivity propagates from one layer to the next. -/
theorem surj_succ {S A : Finset (ZMod p)} {n : ℕ} (h : Surj S A n) : Surj S A (n + 1) := by
  intro z hz hzn a ha ha0
  rw [layer_succ] at hz
  obtain ⟨w, hw, u, hu, rfl⟩ := Finset.mem_add.mp hz
  have hwn : w ∉ layer S A n := by
    intro hw'
    apply hzn
    rw [layer_succ]
    exact Finset.add_mem_add hw' hu
  have h1 := h w hw hwn a ha ha0
  rw [layer_succ]
  have e : w + u - a = (w - a) + u := by ring
  rw [e]
  exact Finset.add_mem_add h1 hu

theorem surj_all {S A : Finset (ZMod p)} {k : ℕ} (hA : IsAtom S k A)
    (h0 : (0 : ZMod p) ∈ A) (n : ℕ) : Surj S A (n + 1) := by
  induction n with
  | zero => exact surj_one hA h0
  | succ n ih => exact surj_succ ih

/-- `(L_{n+2} \ L_{n+1}) - A* ⊆ L_{n+1} \ L_n`. -/
theorem layer_diff_sub {S A : Finset (ZMod p)} {n : ℕ} (h : Surj S A (n + 1)) :
    (layer S A (n + 2) \ layer S A (n + 1)) + -(A.erase 0) ⊆
      layer S A (n + 1) \ layer S A n := by
  intro w hw
  obtain ⟨z, hz, b, hb, rfl⟩ := Finset.mem_add.mp hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_neg.mp hb
  rw [Finset.mem_erase] at ha
  rw [Finset.mem_sdiff] at hz
  have h1 := h z hz.1 hz.2 a ha.2 ha.1
  rw [Finset.mem_sdiff]
  refine ⟨by rw [← sub_eq_add_neg]; exact h1, fun hn => hz.2 ?_⟩
  rw [layer_succ]
  have e : z = (z + -a) + a := by ring
  rw [e]
  exact Finset.add_mem_add hn ha.2

/-- Cauchy–Davenport step: a nonempty new layer is smaller than the previous one by at least
`|A| - 2`. -/
theorem layer_cd {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) (hS : S.Nonempty)
    (hA2 : 2 ≤ A.card) {n : ℕ} (h : Surj S A (n + 1))
    (hne : 1 ≤ (layer S A (n + 2) \ layer S A (n + 1)).card) :
    (layer S A (n + 2) \ layer S A (n + 1)).card + A.card ≤
      (layer S A (n + 1) \ layer S A n).card + 2 := by
  classical
  have hsub := layer_diff_sub h
  have hB : (-(A.erase 0)).card = A.card - 1 := by
    rw [Finset.card_neg, Finset.card_erase_of_mem h0]
  have hBne : (-(A.erase 0)).Nonempty := Finset.card_pos.mp (by omega)
  have hDne : (layer S A (n + 2) \ layer S A (n + 1)).Nonempty := Finset.card_pos.mp (by omega)
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hDne hBne
  have hc := Finset.card_le_card hsub
  have hEp : (layer S A (n + 1) \ layer S A n).card + S.card ≤ p := card_diff_add_card_le h0 n
  have hSpos := hS.card_pos
  rw [hB] at cd
  rcases min_le_iff.mp cd with h' | h' <;> omega

/-- Vosper step (case `|A| > 3` of Theorem 15): if `A` meets its nonzero translates in at most one
point, the second new layer, when it has at least two elements, is smaller than the first by at
least `|A| - 1`, because `A*` is not a progression. -/
theorem layer_vosper {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) (hS2 : 2 ≤ S.card)
    (hA4 : 4 ≤ A.card) (hAs : ∀ z, z ≠ 0 → ov A z ≤ 1) (h : Surj S A 1)
    (hD : 2 ≤ (layer S A 2 \ layer S A 1).card) :
    (layer S A 2 \ layer S A 1).card + A.card ≤ (layer S A 1 \ layer S A 0).card + 1 := by
  classical
  have hsub : (layer S A 2 \ layer S A 1) + -(A.erase 0) ⊆ layer S A 1 \ layer S A 0 :=
    layer_diff_sub (n := 0) h
  have hB : (-(A.erase 0)).card = A.card - 1 := by
    rw [Finset.card_neg, Finset.card_erase_of_mem h0]
  have hBne : (-(A.erase 0)).Nonempty := Finset.card_pos.mp (by omega)
  have hDne : (layer S A 2 \ layer S A 1).Nonempty := Finset.card_pos.mp (by omega)
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hDne hBne
  have hsc := Finset.card_le_card hsub
  have hEp : (layer S A 1 \ layer S A 0).card + S.card ≤ p := card_diff_add_card_le h0 0
  rw [hB] at cd
  have hge : (layer S A 2 \ layer S A 1).card + (A.card - 1) - 1 ≤
      ((layer S A 2 \ layer S A 1) + -(A.erase 0)).card := by
    rcases min_le_iff.mp cd with h' | h' <;> omega
  by_contra hcon
  have hcrit : ((layer S A 2 \ layer S A 1) + -(A.erase 0)).card + 1 =
      (layer S A 2 \ layer S A 1).card + (-(A.erase 0)).card := by
    rw [hB]; omega
  obtain ⟨d, hd, -, hAP⟩ := LowDensity.vosper _ _ hD (by omega) hcrit (by omega)
  obtain ⟨c, hcAP⟩ := hAP
  have hmem : ∀ i : ℕ, i < 3 → c + (i : ZMod p) * d ∈ -(A.erase 0) := by
    intro i hi
    rw [hcAP]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by rw [hB]; omega), rfl⟩
  have hneg : ∀ i : ℕ, i < 3 → -(c + (i : ZMod p) * d) ∈ A := by
    intro i hi
    obtain ⟨y, hy, hyx⟩ := Finset.mem_neg.mp (hmem i hi)
    have : y = -(c + (i : ZMod p) * d) := by rw [← hyx, neg_neg]
    rw [← this]
    exact Finset.mem_of_mem_erase hy
  have h0' := hneg 0 (by norm_num)
  have h1 := hneg 1 (by norm_num)
  have h2 := hneg 2 (by norm_num)
  have hsub2 : ({-(c + ((1 : ℕ) : ZMod p) * d), -(c + ((2 : ℕ) : ZMod p) * d)} :
      Finset (ZMod p)) ⊆ A ∩ A.image (· + -d) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_inter, Finset.mem_image]
    rcases hx with rfl | rfl
    · exact ⟨h1, _, h0', by push_cast; ring⟩
    · exact ⟨h2, _, h1, by push_cast; ring⟩
  have hne12 : -(c + ((1 : ℕ) : ZMod p) * d) ≠ -(c + ((2 : ℕ) : ZMod p) * d) := by
    intro he
    apply hd
    have he' : c + ((1 : ℕ) : ZMod p) * d = c + ((2 : ℕ) : ZMod p) * d := neg_injective he
    push_cast at he'
    linear_combination -he'
  have hcard := Finset.card_le_card hsub2
  rw [Finset.card_pair hne12] at hcard
  have := hAs (-d) (neg_ne_zero.mpr hd)
  unfold ov at this
  omega

/-! ### Counting (Theorem 15) -/

/-- Potential argument: if the increments drop by at least one from index `1` on, the partial
sums are bounded by those of `d 0, d 1, d 1 - 1, ..., 1`. -/
theorem count_aux (ℓ d : ℕ → ℕ) (C : ℕ) (hℓ : ∀ n, ℓ (n + 1) = ℓ n + d n)
    (hrec : ∀ n, 1 ≤ d (n + 2) → d (n + 2) + 1 ≤ d (n + 1))
    (hbase : 2 * d 0 + d 1 + d 1 * d 1 ≤ C) : ∀ n, 2 * ℓ n ≤ 2 * ℓ 0 + C := by
  have key : ∀ n, 2 * ℓ (n + 2) + d (n + 1) * d (n + 1) ≤ 2 * ℓ 0 + C + d (n + 1) := by
    intro n
    induction n with
    | zero =>
      have e1 := hℓ 0
      have e2 := hℓ 1
      nlinarith
    | succ n ih =>
      have e := hℓ (n + 2)
      by_cases h1 : 1 ≤ d (n + 2)
      · have h2 := hrec n h1
        obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le h2
        rw [hg] at ih
        nlinarith [Nat.zero_le (d (n + 2) * g), Nat.zero_le (g * g)]
      · have h0 : d (n + 2) = 0 := by omega
        rw [h0] at e ⊢
        nlinarith [Nat.le_mul_self (d (n + 1))]
  intro n
  match n with
  | 0 => omega
  | 1 =>
    have := hℓ 0
    nlinarith [Nat.zero_le (d 1 * d 1)]
  | n + 2 =>
    have := key n
    nlinarith [Nat.le_mul_self (d (n + 1))]

/-- The layers keep growing while they are proper. -/
theorem layer_grow {S A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) {a : ZMod p} (ha : a ∈ A)
    (ha0 : a ≠ 0) (hS : S.Nonempty) (n : ℕ) (hn : (layer S A n).card < p) :
    (layer S A n).card < (layer S A (n + 1)).card := by
  classical
  apply Finset.card_lt_card
  refine (layer_subset_succ h0 n).ssubset_of_ne ?_
  intro heq
  have hsub : (layer S A n).image (· + a) ⊆ layer S A n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [heq, layer_succ]
    exact Finset.add_mem_add hy ha
  have himg : (layer S A n).image (· + a) = layer S A n :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_image_add_right])
  have hne : (layer S A n).Nonempty := hS.mono (layer_mono h0 (Nat.zero_le n))
  have huniv := LowDensity.eq_univ_of_image_add_eq ha0 himg hne
  rw [huniv, card_univ_zmod] at hn
  omega

theorem two_mul_choose_two (m : ℕ) : 2 * (m + 4).choose 2 = (m + 4) * (m + 3) := by
  have h := Nat.add_one_mul_choose_eq (m + 3) 1
  rw [Nat.choose_one_right] at h
  have h' : (m + 4) * (m + 3) = (m + 4).choose 2 * 2 := h
  rw [h', mul_comm]

/-- Theorem 15 (for `κ ≤ |S| + m`): an atom with at least three elements forces
`|S| ≥ p - C(m+4, 2)`. -/
theorem no_large_atom {S A : Finset (ZMod p)} {k m : ℕ} (hk : KappaLB S k) (hA : IsAtom S k A)
    (h0 : (0 : ZMod p) ∈ A) (hA3 : 3 ≤ A.card) (hS2 : 2 ≤ S.card) (hkm : k ≤ S.card + m)
    (hSp : S.card + (m + 4).choose 2 < p) : False := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsurj := surj_all hA h0
  have hrec0 : ∀ n, 1 ≤ (layer S A (n + 2) \ layer S A (n + 1)).card →
      (layer S A (n + 2) \ layer S A (n + 1)).card + 1 ≤
        (layer S A (n + 1) \ layer S A n).card := by
    intro n hn
    have := layer_cd h0 hSne (by omega) (hsurj n) hn
    omega
  have hd0 : (layer S A 1 \ layer S A 0).card ≤ m + A.card := by
    have h1 : (layer S A 1).card = (layer S A 0).card + (layer S A 1 \ layer S A 0).card :=
      card_layer_succ h0 0
    have h2 : (layer S A 1).card = (A + S).card := by
      rw [layer_succ, layer_zero, add_comm]
    have h3 := hA.1.2
    have h4 : (layer S A 0).card = S.card := rfl
    omega
  have hC := two_mul_choose_two m
  have hbase : 2 * (layer S A 1 \ layer S A 0).card + (layer S A 2 \ layer S A 1).card +
      (layer S A 2 \ layer S A 1).card * (layer S A 2 \ layer S A 1).card ≤
        (m + 4) * (m + 3) := by
    by_cases h3 : A.card = 3
    · have hd1 : (layer S A 2 \ layer S A 1).card ≤ m + 2 := by
        by_cases h : 1 ≤ (layer S A 2 \ layer S A 1).card
        · have h' : (layer S A 2 \ layer S A 1).card + 1 ≤ (layer S A 1 \ layer S A 0).card :=
            hrec0 0 h
          omega
        · omega
      nlinarith [Nat.mul_le_mul hd1 hd1]
    · have hA4 : 4 ≤ A.card := by omega
      have hAm := atom_card_le hk hA hA3 hS2 hkm
      have hAs : ∀ z, z ≠ 0 → ov A z ≤ 1 := fun z hz => atom_ov_le_one hk hA hz
      have hd1 : (layer S A 2 \ layer S A 1).card ≤ m + 1 := by
        by_cases h : 2 ≤ (layer S A 2 \ layer S A 1).card
        · have := layer_vosper h0 hS2 hA4 hAs (hsurj 0) h
          omega
        · omega
      nlinarith [Nat.mul_le_mul hd1 hd1]
  have hbound := count_aux (fun n => (layer S A n).card)
    (fun n => (layer S A (n + 1) \ layer S A n).card) ((m + 4) * (m + 3))
    (fun n => card_layer_succ h0 n) (fun n hn => hrec0 (n + 1) hn) hbase
  have hlt : ∀ n, (layer S A n).card < p := by
    intro n
    have h1 : 2 * (layer S A n).card ≤ 2 * S.card + (m + 4) * (m + 3) := hbound n
    omega
  obtain ⟨a, ha⟩ : (A.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0]
    omega
  have hgrow : ∀ n, n ≤ (layer S A n).card := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := layer_grow h0 (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) hSne n
        (hlt n)
      omega
  have h1 := hgrow p
  have h2 := hlt p
  omega

end LowDensity.SmallExcess.SZ

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

/-- **Serra–Zémor, Theorem 6.**  Let `m ≥ 0` and `2 ≤ |S|` with `|S| < p - C(m+4, 2)`.  If some
`T` with `|T| ≥ 2` has `|S + T| ≤ p - 2` and `|S + T| ≤ |S| + |T| + m`, then `S` is a union of at
most `m + 2` arithmetic progressions with a common difference `d ≠ 0`. -/
theorem serra_zemor (m : ℕ) (S T : Finset (ZMod p)) (hS : 2 ≤ S.card)
    (hSp : S.card + (m + 4).choose 2 < p) (hT : 2 ≤ T.card)
    (hST : (S + T).card + 2 ≤ p) (hle : (S + T).card ≤ S.card + T.card + m) :
    ∃ d : ZMod p, d ≠ 0 ∧ runs S d ≤ m + 2 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTadm : SZ.Adm S T := ⟨hT, by rw [add_comm T S]; exact hST⟩
  obtain ⟨k, A, hk, hA, hTk⟩ := SZ.exists_atom hSne hTadm
  have hkm : k ≤ S.card + m := by rw [add_comm T S] at hTk; omega
  have hA2 := hA.1.1.1
  by_cases hA3 : 3 ≤ A.card
  · exfalso
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hA' := hA.image_add (-x)
    have h0 : (0 : ZMod p) ∈ A.image (· + -x) := Finset.mem_image.mpr ⟨x, hx, by ring⟩
    exact SZ.no_large_atom hk hA' h0 (by rw [SZ.card_image_add_right]; exact hA3) hS hkm hSp
  · have hA2' : A.card = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hA2'
    refine ⟨y - x, sub_ne_zero.mpr (Ne.symm hxy), ?_⟩
    have hAk := hA.1.2
    have e : ({x, y} : Finset (ZMod p)) + S = (S ∪ S.image (· + (y - x))).image (· + x) := by
      ext w
      simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_union]
      constructor
      · rintro ⟨a, ha | ha, s, hs, rfl⟩
        · exact ⟨s, Or.inl hs, by rw [ha]; ring⟩
        · exact ⟨s + (y - x), Or.inr ⟨s, hs, rfl⟩, by rw [ha]; ring⟩
      · rintro ⟨v, hv | ⟨s, hs, rfl⟩, rfl⟩
        · exact ⟨x, Or.inl rfl, v, hv, by ring⟩
        · exact ⟨y, Or.inr rfl, s, hs, by ring⟩
    have hcard : (({x, y} : Finset (ZMod p)) + S).card = S.card + runs S (y - x) := by
      rw [e, SZ.card_image_add_right]
      have h1 := Finset.card_union_add_card_inter S (S.image (· + (y - x)))
      have h2 := ov_add_runs S (y - x)
      rw [SZ.card_image_add_right] at h1
      unfold ov at h2
      omega
    omega

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.serra_zemor
