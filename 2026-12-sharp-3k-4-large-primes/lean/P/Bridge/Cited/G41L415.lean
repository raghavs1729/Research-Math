import P.Bridge.Cited.G41Basic

/-!
# Theorem 4.1: Lemma 4.15 (arXiv:0710.1041v1, p. 25), finite `G`

`lem415`: `G` finite, `0 ∈ A`, `|A| = 3`, `A` generating (`Gen A`), `B` nonempty, and every `c ∈ A + B` has
two representations `c = a + b` with different `a ∈ A`. Then `2(|G| − |B|) ≤ k(k + 1)` with
`k = |A + B| − |B|`, i.e. `|B| ≥ |G| − C(m + 4, 2)` for `|A + B| = |A| + |B| + m` (the source's statement).

Proof (the source's, with the coset count made explicit). `Bᵢ = B + iA`, `Nᵢ = Bᵢ₊₁ ∖ Bᵢ`. The two-representation
property passes to `(Bᵢ, A)` (Proposition 2.2). An element of `Nᵢ₊₁` has its two representations with the two
nonzero elements of `A`, so `Nᵢ₊₁ − a ⊆ Nᵢ` for both (Proposition 2.3), hence `|Nᵢ₊₁| ≤ |Nᵢ|`; equality would make
`Nᵢ₊₁` periodic under `u − v ≠ 0`, while `Bᵢ₊₂ ⊆ Bᵢ₊₁ + {u, v}` gives `Bᵢ₊₂` and `Bᵢ₊₁` the same image modulo
that period, so `Nᵢ₊₁` would meet `Bᵢ₊₁`. So `|Nᵢ| ≤ k − i`, the chain stops by step `k`, its limit is
`A`-stable, hence all of `G`, and `|G| − |B| = Σ |Nᵢ| ≤ k(k + 1)/2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

set_option linter.unusedSectionVars false

open Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `B + iA`. -/
def Bs (A B : Finset G) : ℕ → Finset G
  | 0 => B
  | i + 1 => Bs A B i + A

theorem Bs_succ (A B : Finset G) (i : ℕ) : Bs A B (i + 1) = Bs A B i + A := rfl

theorem Bs_mono {A B : Finset G} (h0 : (0 : G) ∈ A) (i : ℕ) : Bs A B i ⊆ Bs A B (i + 1) := by
  intro x hx; rw [Bs_succ]; exact mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩

/-- Two representations with different summands from `A`. -/
def TwoRep (X A : Finset G) (c : G) : Prop :=
  ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ c - a1 ∈ X ∧ c - a2 ∈ X

/-- **Proposition 2.2.** -/
theorem tworep_Bs {A B : Finset G} (h2 : ∀ c ∈ B + A, TwoRep B A c) :
    ∀ i, ∀ c ∈ Bs A B (i + 1), TwoRep (Bs A B i) A c := by
  intro i
  induction i with
  | zero => exact h2
  | succ i ih =>
    intro c hc
    rw [Bs_succ, Bs_succ] at hc
    obtain ⟨w, hw, a, ha, rfl⟩ := mem_add.1 hc
    obtain ⟨w', hw', a', ha', rfl⟩ := mem_add.1 hw
    have hu : w' + a ∈ Bs A B (i + 1) := by rw [Bs_succ]; exact add_mem_add hw' ha
    obtain ⟨a1, h1, a2, h2', hne, e1, e2⟩ := ih _ hu
    refine ⟨a1, h1, a2, h2', hne, ?_, ?_⟩
    · rw [show w' + a' + a - a1 = (w' + a - a1) + a' by abel, Bs_succ]; exact add_mem_add e1 ha'
    · rw [show w' + a' + a - a2 = (w' + a - a2) + a' by abel, Bs_succ]; exact add_mem_add e2 ha'

/-- The layers `Nᵢ = Bᵢ₊₁ ∖ Bᵢ`. -/
abbrev Nl (A B : Finset G) (i : ℕ) : Finset G := Bs A B (i + 1) \ Bs A B i

/-- **Proposition 2.3**: `Nᵢ₊₁ − a ⊆ Nᵢ` for `a ∈ A ∖ {0}`. -/
theorem shift_layer {A B : Finset G} (h0 : (0 : G) ∈ A) (hA3 : A.card = 3)
    (h2 : ∀ c ∈ B + A, TwoRep B A c) (i : ℕ) :
    ∀ c ∈ Nl A B (i + 1), ∀ a ∈ A.erase 0, c - a ∈ Nl A B i := by
  intro c hc a ha
  obtain ⟨hc1, hc2⟩ := mem_sdiff.1 hc
  obtain ⟨a1, h1, a2, h2', hne, e1, e2⟩ := tworep_Bs h2 (i + 1) c hc1
  have hn1 : a1 ≠ 0 := fun h => hc2 (by rw [h, sub_zero] at e1; exact e1)
  have hn2 : a2 ≠ 0 := fun h => hc2 (by rw [h, sub_zero] at e2; exact e2)
  have hE : A.erase 0 = {a1, a2} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact mem_erase.2 ⟨hn1, h1⟩
      · rw [mem_singleton] at hz; subst hz; exact mem_erase.2 ⟨hn2, h2'⟩
    · rw [card_erase_of_mem h0, hA3, card_pair hne]
  have hmem : c - a ∈ Bs A B (i + 1) := by
    rw [hE] at ha; rcases mem_insert.1 ha with rfl | ha
    · exact e1
    · rw [mem_singleton] at ha; subst ha; exact e2
  refine mem_sdiff.2 ⟨hmem, fun h => hc2 ?_⟩
  rw [Bs_succ, show c = (c - a) + a by abel]
  exact add_mem_add h (mem_of_mem_erase ha)

theorem layer_strict {A B : Finset G} (h0 : (0 : G) ∈ A) (hA3 : A.card = 3)
    (h2 : ∀ c ∈ B + A, TwoRep B A c) (i : ℕ) (hne : (Nl A B (i + 1)).Nonempty) :
    (Nl A B (i + 1)).card < (Nl A B i).card := by
  classical
  have hE2 : (A.erase 0).card = 2 := by rw [card_erase_of_mem h0, hA3]
  obtain ⟨u, v, huv, hE⟩ := card_eq_two.1 hE2
  have hu : u ∈ A.erase 0 := by rw [hE]; simp
  have hv : v ∈ A.erase 0 := by rw [hE]; simp
  have hsh := shift_layer h0 hA3 h2 i
  set S := Nl A B (i + 1) with hS
  set R := Nl A B i with hR
  have himg : ∀ a ∈ A.erase 0, S.image (· - a) ⊆ R := by
    intro a ha z hz; obtain ⟨c, hc, rfl⟩ := mem_image.1 hz; exact hsh c hc a ha
  have hcu : (S.image (· - u)).card = S.card := card_image_of_injective _ (sub_left_injective)
  have hcv : (S.image (· - v)).card = S.card := card_image_of_injective _ (sub_left_injective)
  by_contra hlt
  push Not at hlt
  have hle := card_le_card (himg u hu)
  have eu : S.image (· - u) = R := eq_of_subset_of_card_le (himg u hu) (by omega)
  have ev : S.image (· - v) = R := eq_of_subset_of_card_le (himg v hv) (by omega)
  -- `S` is periodic under `u − v`
  have hSn : S.Nonempty := hne
  have hδ : u - v ∈ S.addStab := by
    rw [mem_addStab' hSn]
    intro c hc
    have : c - v ∈ S.image (· - u) := by rw [eu, ← ev]; exact mem_image.2 ⟨c, hc, rfl⟩
    obtain ⟨c', hc', e⟩ := mem_image.1 this
    rw [show u - v + c = c' by rw [show c' = c' - u + u by abel, e]; abel]
    exact hc'
  have hδ0 : u - v ≠ 0 := sub_ne_zero.2 huv
  let H := addStabSubgroup S hSn
  have hmemH : ∀ h, h ∈ H ↔ h ∈ S.addStab := fun h => Iff.rfl
  have hper : ∀ s ∈ S, ∀ h ∈ H, s + h ∈ S := by
    intro s hs h hh; rw [add_comm]; exact (mem_addStab' hSn).1 ((hmemH h).1 hh) s hs
  -- images modulo `H`
  let φ : G → G ⧸ H := QuotientAddGroup.mk
  set X := Bs A B (i + 1) with hX
  set Y := Bs A B (i + 2) with hY
  have hXY : X ⊆ Y := Bs_mono h0 (i + 1)
  have hφuv : φ u = φ v := by
    rw [QuotientAddGroup.eq]
    have : -u + v = -(u - v) := by abel
    rw [this]; exact H.neg_mem ((hmemH _).2 hδ)
  have hYsub : Y.image φ ⊆ (X.image φ).image (· + φ u) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨a1, h1, a2, h2', hne', e1, e2⟩ := tworep_Bs h2 (i + 1) y hy
    -- one of `a1, a2` is nonzero, hence `u` or `v`
    obtain ⟨a, ha, ea⟩ : ∃ a ∈ A.erase 0, y - a ∈ X := by
      by_cases h10 : a1 = 0
      · exact ⟨a2, mem_erase.2 ⟨fun h => hne' (h10.trans h.symm), h2'⟩, e2⟩
      · exact ⟨a1, mem_erase.2 ⟨h10, h1⟩, e1⟩
    have hφa : φ a = φ u := by
      rw [hE] at ha; rcases mem_insert.1 ha with rfl | ha
      · rfl
      · rw [mem_singleton] at ha; rw [ha, hφuv]
    refine mem_image.2 ⟨φ (y - a), mem_image.2 ⟨y - a, ea, rfl⟩, ?_⟩
    show φ (y - a) + φ u = φ y
    rw [← hφa, ← QuotientAddGroup.mk_add, sub_add_cancel]
  have hcardY : (Y.image φ).card ≤ (X.image φ).card := by
    have := card_le_card hYsub
    rwa [card_image_of_injective _ (add_left_injective _)] at this
  have heq : X.image φ = Y.image φ :=
    eq_of_subset_of_card_le (image_subset_image hXY) hcardY
  obtain ⟨c, hc⟩ := hSn
  have hcY : c ∈ Y := (mem_sdiff.1 hc).1
  have : φ c ∈ X.image φ := by rw [heq]; exact mem_image.2 ⟨c, hcY, rfl⟩
  obtain ⟨x, hx, ex⟩ := mem_image.1 this
  have hxc : -c + x ∈ H := QuotientAddGroup.eq.1 ex.symm
  have := hper c hc _ hxc
  rw [show c + (-c + x) = x by abel] at this
  exact (mem_sdiff.1 this).2 hx

/-- The sum `Σ_{i < n} (k − i)` (truncated) is at most `k(k + 1)/2`. -/
theorem sum_trunc (k : ℕ) : ∀ n, 2 * ∑ i ∈ range n, (k - i) + (k - n) * (k - n + 1) = k * (k + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.lt_or_ge n k with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, k = n + 1 + j := ⟨k - n - 1, by omega⟩
      rw [show n + 1 + j - n = j + 1 by omega, show n + 1 + j - (n + 1) = j by omega] at *
      nlinarith
    · rw [show k - n = 0 by omega, show k - (n + 1) = 0 by omega] at *
      simpa using ih

/-- **Lemma 4.15** (finite `G`). -/
theorem lem415 {A B : Finset G} (h0 : (0 : G) ∈ A) (hA3 : A.card = 3) (hgen : Gen A)
    (hB : B.Nonempty) (h2 : ∀ c ∈ B + A, TwoRep B A c) :
    2 * (Fintype.card G - B.card) ≤ ((B + A).card - B.card) * ((B + A).card - B.card + 1) := by
  classical
  set k := (B + A).card - B.card with hk
  have hcard : ∀ i, (Nl A B i).card ≤ k - i := by
    intro i
    induction i with
    | zero =>
      show (Bs A B 1 \ Bs A B 0).card ≤ k - 0
      rw [card_sdiff_of_subset (Bs_mono h0 0)]; rfl
    | succ i ih =>
      by_cases hne : (Nl A B (i + 1)).Nonempty
      · have := layer_strict h0 hA3 h2 i hne; omega
      · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]; exact Nat.zero_le _
  have hBs : ∀ n, (Bs A B n).card = B.card + ∑ i ∈ range n, (Nl A B i).card := by
    intro n
    induction n with
    | zero => simp [Bs]
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ← ih, Nl, card_sdiff_of_subset (Bs_mono h0 n)]
      have := card_le_card (Bs_mono h0 (A := A) (B := B) n)
      omega
  -- the chain is stationary from step `k` on
  have hstop : Bs A B (k + 1) = Bs A B k := by
    have := hcard k
    rw [Nat.sub_self] at this
    have he : Nl A B k = ∅ := card_eq_zero.1 (by omega)
    apply Subset.antisymm _ (Bs_mono h0 k)
    intro x hx; by_contra hx'
    have : x ∈ Nl A B k := mem_sdiff.2 ⟨hx, hx'⟩
    rw [he] at this; simp at this
  have hkn : (Bs A B k).Nonempty := by
    obtain ⟨b, hb⟩ := hB
    refine ⟨b, ?_⟩
    have : ∀ n, b ∈ Bs A B n := by
      intro n; induction n with
      | zero => exact hb
      | succ n ih => exact Bs_mono h0 n ih
    exact this k
  have hstab : ∀ a ∈ A, a ∈ (Bs A B k).addStab := by
    intro a ha
    rw [mem_addStab' hkn]
    intro x hx
    rw [← hstop, Bs_succ, add_comm a x]; exact add_mem_add hx ha
  let K := addStabSubgroup (Bs A B k) hkn
  have hK : clo A ≤ K := clo_le (fun a ha a' ha' => K.sub_mem (hstab a' ha') (hstab a ha))
  have hall : ∀ g : G, g ∈ (Bs A B k).addStab := by
    intro g
    have : g ∈ clo A := by rw [hgen]; exact AddSubgroup.mem_top g
    exact hK this
  have huniv : Bs A B k = univ := by
    obtain ⟨x0, hx0⟩ := hkn
    apply eq_univ_of_forall
    intro g
    have := (mem_addStab' ⟨x0, hx0⟩).1 (hall (g - x0)) x0 hx0
    rwa [sub_add_cancel] at this
  have hG : Fintype.card G = B.card + ∑ i ∈ range k, (Nl A B i).card := by
    rw [← card_univ, ← huniv, hBs]
  have hsum : ∑ i ∈ range k, (Nl A B i).card ≤ ∑ i ∈ range k, (k - i) :=
    sum_le_sum fun i _ => hcard i
  have hgauss := sum_trunc k k
  rw [Nat.sub_self, zero_mul, add_zero] at hgauss
  omega

/-- The hypothesis of Lemma 4.15 from the count `|ν_c| ≥ 2` of representations. -/
theorem tworep_of_card {X A : Finset G} {c : G}
    (h : 2 ≤ ((X ×ˢ A).filter (fun z => z.1 + z.2 = c)).card) : TwoRep X A c := by
  obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_card (s := (X ×ˢ A).filter (fun z => z.1 + z.2 = c))).1 (by omega)
  rw [mem_filter, mem_product] at hp hq
  refine ⟨p.2, hp.1.2, q.2, hq.1.2, fun e => hpq ?_, ?_, ?_⟩
  · have : p.1 = q.1 := by have := hp.2.trans hq.2.symm; rw [e] at this; exact add_right_cancel this
    exact Prod.ext this e
  · rw [← hp.2, add_sub_cancel_right]; exact hp.1.1
  · rw [← hq.2, add_sub_cancel_right]; exact hq.1.1

end BridgePlan.Cited.G41
