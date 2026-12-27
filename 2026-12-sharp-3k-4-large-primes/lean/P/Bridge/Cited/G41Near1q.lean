import P.Bridge.Cited.G41Cd
import P.Bridge.Cited.G41Near

/-!
# Grynkiewicz's Theorem 4.1: a one-point periodic completion forces quasi-stability

`near_one_qstab` (the argument of Corollary 4.2 of the source, p. 15): if `|X + Y| = |X| + |Y|`, the sum
is aperiodic, `(X, Y)` is non-extendible and `(X + Y) ∪ {γ}` is periodic with stabilizer `K`, then
`X` and `Y` are full outside one `K`-coset each.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `|X + H| ≥ |X ∖ (a + H)| + |H| + e`, `e = 1` with a hole outside `a + H`. -/
theorem card_one_cos {H : AddSubgroup G} {a : G} {X : Finset G} (ha : a ∈ X) (e : ℕ)
    (he : e = 0 ∨ (e = 1 ∧ ∃ x ∈ X, x - a ∉ H ∧ ∃ h ∈ H, x + h ∉ X)) :
    X.card - (cos H a X).card + (fs H).card + e ≤ (X + fs H).card := by
  set Xr := X.filter (fun x => x - a ∉ H)
  have hsplit : X.card = Xr.card + (cos H a X).card := by
    have := card_filter_add_card_filter_not (s := X) (p := fun x => x - a ∈ H)
    change (cos H a X).card + Xr.card = X.card at this; omega
  have hd : Disjoint Xr (a +ᵥ fs H) := by
    rw [disjoint_left]; intro z hz hz'; exact (mem_filter.1 hz).2 (mem_coset.1 hz')
  have hsub : Xr ∪ (a +ᵥ fs H) ⊆ X + fs H := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · exact subset_add_fs H X (mem_filter.1 hz).1
    · exact mem_add.2 ⟨a, ha, z - a, mem_fs.2 (mem_coset.1 hz), by abel⟩
  rcases he with rfl | ⟨rfl, x, hx, hxa, h, hh, hxh⟩
  · have := card_le_card hsub
    rw [card_union_of_disjoint hd, card_coset] at this; omega
  · have hn : x + h ∉ Xr ∪ (a +ᵥ fs H) := by
      intro hm
      rcases mem_union.1 hm with hm | hm
      · exact hxh (mem_filter.1 hm).1
      · apply hxa; have := H.sub_mem (mem_coset.1 hm) hh
        rwa [show x + h - a - h = x - a by abel] at this
    have := card_le_card (insert_subset (mem_add.2 ⟨x, hx, h, mem_fs.2 hh, rfl⟩) hsub)
    rw [card_insert_of_notMem hn, card_union_of_disjoint hd, card_coset] at this; omega

set_option maxHeartbeats 1600000 in
/-- The second set has no hole outside the coset of `b₀`. -/
theorem hole_free {X Y : Finset G} {γ : G} {K : AddSubgroup G} (hK2 : 2 ≤ (fs K).card)
    (hγ : γ ∉ X + Y) (hTK : ∀ t ∈ X + Y, ∀ k ∈ K, t + k ∈ insert γ (X + Y))
    (hkn : (X + fs K).card + (Y + fs K).card ≤ X.card + Y.card + 1 + (fs K).card)
    {a0 b0 : G} (ha0 : a0 ∈ X) (hb0 : b0 ∈ Y) (hab : γ - (a0 + b0) ∈ K) (hnY : NonExt Y X) :
    ∀ y ∈ Y, y - b0 ∉ K → ∀ k ∈ K, y + k ∈ Y := by
  intro y hy hyb k hk
  by_contra hw
  have pg : (cos K a0 X).card + (cos K b0 Y).card ≤ (fs K).card := by
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := cos K a0 X) (Y := cos K b0 Y) (a := a0) (b := b0) (z := γ)
      (fun u hu => (mem_cos.1 hu).2) (fun v hv => (mem_cos.1 hv).2) hab hlt
    exact hγ (e ▸ add_mem_add (mem_cos.1 hu).1 (mem_cos.1 hv).1)
  have hX0 : X.card - (cos K a0 X).card + (fs K).card + 0 ≤ (X + fs K).card :=
    card_one_cos ha0 0 (Or.inl rfl)
  have hXc : (cos K a0 X).card ≤ X.card := card_le_card cos_subset
  have hY0 : (Y.filter (fun x => x - b0 ∉ K ∧ x - y ∉ K)).card + 2 * (fs K).card + 0 ≤
      (Y + fs K).card := card_two_cos hb0 hy hyb 0 (Or.inl rfl)
  have sp : Y.card = (Y.filter (fun x => x - b0 ∉ K ∧ x - y ∉ K)).card + (cos K b0 Y).card +
      (cos K y Y).card := card_split_two Y hyb
  -- `Y ∩ (y + K)` misses `y + k`
  have hYy : (cos K y Y).card + 1 ≤ (fs K).card := by
    have hsub : insert (y + k) (cos K y Y) ⊆ y +ᵥ fs K := insert_subset
      (mem_coset.2 (by rwa [add_sub_cancel_left])) (fun z hz => mem_coset.2 (mem_cos.1 hz).2)
    have := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hw (mem_cos.1 h).1), card_coset] at this; omega
  -- `X` is full outside `a₀ + K`
  have hXfull : ∀ x ∈ X, x - a0 ∉ K → ∀ h ∈ K, x + h ∈ X := by
    intro x hx hxa h hh; by_contra hn
    have : X.card - (cos K a0 X).card + (fs K).card + 1 ≤ (X + fs K).card :=
      card_one_cos ha0 1 (Or.inr ⟨rfl, x, hx, hxa, h, hh, hn⟩)
    omega
  obtain ⟨x, hx, hwx⟩ := hnY _ hw
  rw [add_comm Y X] at hwx
  have hwxT : y + k + x = γ := by
    have := hTK (x + y) (add_mem_add hx hy) k hk
    rw [show x + y + k = y + k + x by abel] at this
    rcases mem_insert.1 this with h | h
    · exact h
    · exact absurd h hwx
  have hxa : x - a0 ∉ K := by
    intro hxa; apply hyb
    have := K.sub_mem (K.sub_mem hab hxa) hk
    rw [← hwxT] at this
    rwa [show y + k + x - (a0 + b0) - (x - a0) - k = y - b0 by abel] at this
  have hXx : (fs K).card ≤ (cos K x X).card := by
    have hsub : x +ᵥ fs K ⊆ cos K x X := by
      intro z hz
      refine mem_cos.2 ⟨?_, mem_coset.1 hz⟩
      have := hXfull x hx hxa (z - x) (mem_coset.1 hz)
      rwa [show x + (z - x) = z by abel] at this
    have := card_le_card hsub; rwa [card_coset] at this
  obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := cos K x X) (Y := cos K y Y) (a := x) (b := y) (z := γ)
    (fun u hu => (mem_cos.1 hu).2) (fun v hv => (mem_cos.1 hv).2)
    (by rw [← hwxT, show y + k + x - (x + y) = k by abel]; exact hk) (by omega)
  exact hγ (e ▸ add_mem_add (mem_cos.1 hu).1 (mem_cos.1 hv).1)

set_option maxHeartbeats 1600000 in
/-- **One-point periodic completion** (Corollary 4.2's argument): both sides are quasi-stable over the
stabilizer of `(X + Y) ∪ {γ}`. -/
theorem near_one_qstab {X Y : Finset G} {γ : G} (hc : (X + Y).card = X.card + Y.card)
    (hap : Ape (X + Y)) (hnX : NonExt X Y) (hnY : NonExt Y X) (hγ : γ ∉ X + Y)
    (hT : ¬ Ape (insert γ (X + Y))) (hXn : X.Nonempty) (hYn : Y.Nonempty) :
    ∃ K : AddSubgroup G, K ≠ ⊥ ∧ QStab K X ∧ QStab K Y ∧
      ∀ t ∈ insert γ (X + Y), ∀ k ∈ K, t + k ∈ insert γ (X + Y) := by
  set S := X + Y with hS
  set T := insert γ S
  have hTn : T.Nonempty := insert_nonempty _ _
  set K := T.addStabSubgroup hTn
  have hfsK : fs K = T.addStab := by ext g; rw [mem_fs, mem_addStabSubgroup]
  unfold Ape at hT; push Not at hT
  obtain ⟨g, hg, hg0⟩ := hT
  have hK2 : 2 ≤ (fs K).card := by
    rw [hfsK]
    exact one_lt_card.2 ⟨0, zero_mem_addStab hTn, g, hg, fun e => hg0 e.symm⟩
  have hKb : K ≠ ⊥ := by
    intro hb; apply hg0
    have : g ∈ K := (mem_addStabSubgroup hTn).2 hg
    rw [hb] at this; exact this
  have hTK : ∀ t ∈ T, ∀ k ∈ K, t + k ∈ T := fun t ht k hk => by
    rw [add_comm]; exact (mem_addStab' hTn).1 ((mem_addStabSubgroup hTn).1 hk) t ht
  have hSn : S.Nonempty := hXn.add hYn
  -- `S + K = T`
  have hSK : S + fs K = T := by
    apply Subset.antisymm
    · intro z hz; obtain ⟨s, hs, k, hk, rfl⟩ := mem_add.1 hz
      exact hTK s (mem_insert_of_mem hs) k (mem_fs.1 hk)
    · intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · by_contra hn
        apply hg0; apply hap g
        rw [mem_addStab' hSn]; intro s hs
        have h1 := hTK s (mem_insert_of_mem hs) g ((mem_addStabSubgroup hTn).2 hg)
        rcases mem_insert.1 h1 with h | h
        · exact absurd (mem_add.2 ⟨s, hs, g, mem_fs.2 ((mem_addStabSubgroup hTn).2 hg), h⟩) hn
        · rwa [add_comm]
      · exact subset_add_fs K S hz
  -- Kneser for `(X + K, Y)`
  have hkn : (X + fs K).card + (Y + fs K).card ≤ X.card + Y.card + 1 + (fs K).card := by
    have e1 : X + fs K + Y = T := by rw [← hSK, add_right_comm]
    have k := add_kneser (X + fs K) Y
    rw [e1, ← hfsK, add_assoc, show fs K + fs K = fs K by rw [hfsK]; exact addStab_add_addStab hTn] at k
    have : T.card = S.card + 1 := card_insert_of_notMem hγ
    omega
  obtain ⟨z, hz, k0, hk0, e0⟩ := mem_add.1 (show γ ∈ S + fs K by rw [hSK]; exact mem_insert_self _ _)
  obtain ⟨a0, ha0, b0, hb0, rfl⟩ := mem_add.1 hz
  have hab : γ - (a0 + b0) ∈ K := by rw [← e0, add_sub_cancel_left]; exact mem_fs.1 hk0
  have hTK' : ∀ t ∈ X + Y, ∀ k ∈ K, t + k ∈ insert γ (X + Y) := fun t ht k hk => hTK t (mem_insert_of_mem ht) k hk
  refine ⟨K, hKb, ⟨a0, ?_⟩, ⟨b0, hole_free hK2 hγ hTK' hkn ha0 hb0 hab hnY⟩, hTK⟩
  have hγ' : γ ∉ Y + X := by rwa [add_comm]
  have hTK'' : ∀ t ∈ Y + X, ∀ k ∈ K, t + k ∈ insert γ (Y + X) := by
    rw [add_comm Y X]; exact hTK'
  exact hole_free hK2 hγ' hTK'' (by omega) hb0 ha0 (by rwa [add_comm b0 a0]) hnX

end BridgePlan.Cited.G41
