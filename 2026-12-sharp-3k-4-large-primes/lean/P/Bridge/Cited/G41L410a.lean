import P.Bridge.Cited.G41Blocks

/-!
# Lemma 4.10 of the source, part 1: coset counting and the first case

* `card_two_cos`: `|X + H| ≥ |X ∖ (two cosets)| + 2|H|` (`+ 1` with a partial coset outside the two);
* `card_three`: three pairwise disjoint subsets of `S` (`+ 1` with a point outside them);
* `l410_case1`: the configuration of Case 1 of the source's proof is impossible.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Elements of `X` in the coset `c + H`. -/
noncomputable def cos (H : AddSubgroup G) (c : G) (X : Finset G) : Finset G := X.filter (fun x => x - c ∈ H)

theorem mem_cos {H : AddSubgroup G} {c x : G} {X : Finset G} : x ∈ cos H c X ↔ x ∈ X ∧ x - c ∈ H :=
  mem_filter

theorem cos_subset {H : AddSubgroup G} {c : G} {X : Finset G} : cos H c X ⊆ X := filter_subset _ _

theorem per_add {P B : Finset G} {H : AddSubgroup G} (hP : ∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) :
    ∀ z ∈ P + B, ∀ h ∈ H, z + h ∈ P + B := by
  intro z hz h hh
  obtain ⟨p, hp, b, hb, rfl⟩ := mem_add.1 hz
  rw [show p + b + h = (p + h) + b by abel]
  exact add_mem_add (hP p hp h hh) hb

theorem card_coset (H : AddSubgroup G) (c : G) : (c +ᵥ fs H).card = (fs H).card := card_vadd_finset _ _

theorem mem_coset {H : AddSubgroup G} {c z : G} : z ∈ c +ᵥ fs H ↔ z - c ∈ H := by
  rw [mem_vadd_finset]; constructor
  · rintro ⟨g, hg, rfl⟩; rw [vadd_eq_add, add_sub_cancel_left]; exact mem_fs.1 hg
  · intro h; exact ⟨z - c, mem_fs.2 h, by rw [vadd_eq_add]; abel⟩

/-- `|X| = |X outside two cosets| + |X ∩ (y + H)| + |X ∩ (y' + H)|`. -/
theorem card_split_two {H : AddSubgroup G} {y y' : G} (X : Finset G) (hyy : y' - y ∉ H) :
    X.card = (X.filter (fun x => x - y ∉ H ∧ x - y' ∉ H)).card + (cos H y X).card +
      (cos H y' X).card := by
  have h1 := card_filter_add_card_filter_not (s := X) (p := fun x => x - y ∈ H)
  have h2 := card_filter_add_card_filter_not (s := X.filter (fun x => ¬ x - y ∈ H))
    (p := fun x => x - y' ∈ H)
  rw [filter_filter, filter_filter] at h2
  have e1 : X.filter (fun x => ¬ x - y ∈ H ∧ x - y' ∈ H) = cos H y' X := by
    ext x; simp only [cos, mem_filter]; constructor
    · rintro ⟨hx, -, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩; refine ⟨hx, fun h' => hyy ?_, h⟩
      have := H.sub_mem h' h; rwa [show x - y - (x - y') = y' - y by abel] at this
  have e2 : X.filter (fun x => ¬ x - y ∈ H ∧ ¬ x - y' ∈ H) =
      X.filter (fun x => x - y ∉ H ∧ x - y' ∉ H) := rfl
  rw [e1, e2] at h2
  change (cos H y X).card + _ = _ at h1
  omega

/-- `|X + H| ≥ |X outside two cosets| + 2|H| + e`, `e = 1` if some point outside the two cosets has
an `H`-hole. -/
theorem card_two_cos {H : AddSubgroup G} {y y' : G} {X : Finset G} (hy : y ∈ X) (hy' : y' ∈ X)
    (hyy : y' - y ∉ H) (e : ℕ)
    (he : e = 0 ∨ (e = 1 ∧ ∃ x ∈ X, x - y ∉ H ∧ x - y' ∉ H ∧ ∃ h ∈ H, x + h ∉ X)) :
    (X.filter (fun x => x - y ∉ H ∧ x - y' ∉ H)).card + 2 * (fs H).card + e ≤ (X + fs H).card := by
  set Xr := X.filter (fun x => x - y ∉ H ∧ x - y' ∉ H)
  have hd1 : Disjoint Xr (y +ᵥ fs H) := by
    rw [disjoint_left]; intro z hz hz'
    exact (mem_filter.1 hz).2.1 (mem_coset.1 hz')
  have hd2 : Disjoint (Xr ∪ (y +ᵥ fs H)) (y' +ᵥ fs H) := by
    rw [disjoint_left]; intro z hz hz'
    rcases mem_union.1 hz with hz | hz
    · exact (mem_filter.1 hz).2.2 (mem_coset.1 hz')
    · apply hyy
      have := H.sub_mem (mem_coset.1 hz) (mem_coset.1 hz')
      rwa [show z - y - (z - y') = y' - y by abel] at this
  have hsub : Xr ∪ (y +ᵥ fs H) ∪ (y' +ᵥ fs H) ⊆ X + fs H := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · rcases mem_union.1 hz with hz | hz
      · exact subset_add_fs H X (mem_filter.1 hz).1
      · exact mem_add.2 ⟨y, hy, z - y, mem_fs.2 (mem_coset.1 hz), by abel⟩
    · exact mem_add.2 ⟨y', hy', z - y', mem_fs.2 (mem_coset.1 hz), by abel⟩
  rcases he with rfl | ⟨rfl, x, hx, hxy, hxy', h, hh, hxh⟩
  · have := card_le_card hsub
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_coset, card_coset] at this
    omega
  · have hn : x + h ∉ Xr ∪ (y +ᵥ fs H) ∪ (y' +ᵥ fs H) := by
      intro hm
      rcases mem_union.1 hm with hm | hm
      · rcases mem_union.1 hm with hm | hm
        · exact hxh (mem_filter.1 hm).1
        · apply hxy
          have := H.sub_mem (mem_coset.1 hm) hh; rwa [show x + h - y - h = x - y by abel] at this
      · apply hxy'
        have := H.sub_mem (mem_coset.1 hm) hh; rwa [show x + h - y' - h = x - y' by abel] at this
    have hsub' : insert (x + h) (Xr ∪ (y +ᵥ fs H) ∪ (y' +ᵥ fs H)) ⊆ X + fs H :=
      insert_subset (mem_add.2 ⟨x, hx, h, mem_fs.2 hh, rfl⟩) hsub
    have := card_le_card hsub'
    rw [card_insert_of_notMem hn, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      card_coset, card_coset] at this
    omega

/-- Three pairwise disjoint subsets of `S`, and possibly one more point. -/
theorem card_three {S Q C C' : Finset G} (hQ : Q ⊆ S) (hC : C ⊆ S) (hC' : C' ⊆ S)
    (d1 : Disjoint Q C) (d2 : Disjoint Q C') (d3 : Disjoint C C') (e : ℕ)
    (he : e = 0 ∨ (e = 1 ∧ ∃ s ∈ S, s ∉ Q ∧ s ∉ C ∧ s ∉ C')) :
    Q.card + C.card + C'.card + e ≤ S.card := by
  have hd : Disjoint (Q ∪ C) C' := disjoint_union_left.2 ⟨d2, d3⟩
  have hsub : Q ∪ C ∪ C' ⊆ S := union_subset (union_subset hQ hC) hC'
  rcases he with rfl | ⟨rfl, s, hs, h1, h2, h3⟩
  · have := card_le_card hsub
    rw [card_union_of_disjoint hd, card_union_of_disjoint d1] at this; omega
  · have hn : s ∉ Q ∪ C ∪ C' := by simp [h1, h2, h3]
    have := card_le_card (insert_subset hs hsub)
    rw [card_insert_of_notMem hn, card_union_of_disjoint hd, card_union_of_disjoint d1] at this
    omega

/-- A periodic part and a partial coset are disjoint. -/
theorem disj_par {Q S : Finset G} {H : AddSubgroup G} {c : G} (hQS : Q ⊆ S)
    (hQ : ∀ z ∈ Q, ∀ h ∈ H, z + h ∈ Q) (hc : ∃ h ∈ H, c + h ∉ S) : Disjoint Q (cos H c S) := by
  rw [disjoint_left]; intro z hz hz'
  obtain ⟨h, hh, hn⟩ := hc
  apply hn; apply hQS
  have := hQ z hz (c - z + h) (H.add_mem (by
    have := H.neg_mem (mem_cos.1 hz').2; rwa [neg_sub] at this) hh)
  rwa [show z + (c - z + h) = c + h by abel] at this

theorem disj_cos {S S' : Finset G} {H : AddSubgroup G} {c c' : G} (h : c' - c ∉ H) :
    Disjoint (cos H c S) (cos H c' S') := by
  rw [disjoint_left]; intro z hz hz'
  apply h
  have := H.sub_mem (mem_cos.1 hz).2 (mem_cos.1 hz').2
  rwa [show z - c - (z - c') = c' - c by abel] at this

/-- A sum of two sets in cosets lies in the sum coset. -/
theorem add_cos_sub {H : AddSubgroup G} {a y : G} {X Y S : Finset G} (hXY : X + Y ⊆ S) :
    cos H a X + cos H y Y ⊆ cos H (a + y) S := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
  refine mem_cos.2 ⟨hXY (add_mem_add (mem_cos.1 hu).1 (mem_cos.1 hv).1), ?_⟩
  have := H.add_mem (mem_cos.1 hu).2 (mem_cos.1 hv).2
  rwa [show u - a + (v - y) = u + v - (a + y) by abel] at this

theorem cos_nonempty {H : AddSubgroup G} {a : G} {X : Finset G} (ha : a ∈ X) : (cos H a X).Nonempty :=
  ⟨a, mem_cos.2 ⟨ha, by simp⟩⟩

/-- Kneser in a coset, for partial cosets of `S`. -/
theorem kn_cos {H : AddSubgroup G} {a y : G} {X Y S : Finset G} (ha : a ∈ X) (hy : y ∈ Y)
    (hXY : X + Y ⊆ S) (hc : ∃ h ∈ H, a + y + h ∉ S) :
    2 * (cos H a X).card + 2 * (cos H y Y).card ≤ 2 * (cos H a X + cos H y Y).card + (fs H).card := by
  apply kneser_coset (c := a + y) (cos_nonempty ha) (cos_nonempty hy)
  · intro t ht; exact (mem_cos.1 (add_cos_sub hXY ht)).2
  · obtain ⟨h, hh, hn⟩ := hc
    exact ⟨a + y, add_mem_add (mem_cos.2 ⟨ha, by simp⟩) (mem_cos.2 ⟨hy, by simp⟩), h, hh, fun hm => hn (hXY (add_subset_add (filter_subset _ _)
        (filter_subset _ _) hm))⟩

end BridgePlan.Cited.G41
