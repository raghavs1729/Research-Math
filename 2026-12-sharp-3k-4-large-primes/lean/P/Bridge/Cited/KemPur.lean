import P.Bridge.Cited.KemBeat

/-!
# Towards `KemCore`: Mann's theorem and purification (Boothby–DeVos–Montejano, Section 6)

`fs H` is a subgroup as a finite set. With `f(X) = |A + X| − |X|` (so `δ(A, X) = |A| − f(X)`):

* `clo_bound` (BDM Lemma 5.2, second part): `f(⟨B − B⟩) ≤ f(B)` for `(A, B)` critical;
* `f_mono`, `coset_bound` (BDM Lemma 6.2): `f(H) ≤ f(B)` for `B` inside one `H`-coset, `(A, H)` critical;
* `purify`, `purify_iter` (BDM Lemma 6.3): filling up `H`-cosets met by `B` does not increase `f`;
* `mann` (BDM Theorem 6.1).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A subgroup as a finite set. -/
noncomputable def fs (H : AddSubgroup G) : Finset G := by
  classical exact univ.filter (fun x => x ∈ H)

@[simp] theorem mem_fs {H : AddSubgroup G} {x : G} : x ∈ fs H ↔ x ∈ H := by simp [fs]

theorem coe_fs (H : AddSubgroup G) : (fs H : Set G) = H := by ext; simp

theorem fs_pos (H : AddSubgroup G) : 0 < (fs H).card := card_pos.2 ⟨0, mem_fs.2 H.zero_mem⟩

theorem mem_add_fs {H : AddSubgroup G} {X : Finset G} {x : G} :
    x ∈ X + fs H ↔ ∃ y ∈ X, x - y ∈ H := by
  constructor
  · intro h
    obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.1 h
    exact ⟨y, hy, by simpa using hk⟩
  · rintro ⟨y, hy, h⟩
    exact mem_add.2 ⟨y, hy, x - y, mem_fs.2 h, by abel⟩

theorem subset_add_fs (H : AddSubgroup G) (X : Finset G) : X ⊆ X + fs H := fun x hx =>
  mem_add_fs.2 ⟨x, hx, by simp⟩

theorem fs_dvd (H : AddSubgroup G) (X : Finset G) : (fs H).card ∣ (X + fs H).card :=
  card_dvd_card_add H (coe_fs H) X

theorem fs_dvd_fs {K H : AddSubgroup G} (h : K ≤ H) : (fs K).card ∣ (fs H).card := by
  have : fs H + fs K = fs H := by
    ext x; rw [mem_add_fs, mem_fs]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have := H.add_mem (h hxy) (mem_fs.1 hy); simpa using this
    · intro hx; exact ⟨x, mem_fs.2 hx, by simp⟩
  rw [← this]; exact fs_dvd K _

theorem fs_dvd_of_le {K H : AddSubgroup G} (h : K ≤ H) (X : Finset G) :
    (fs K).card ∣ (X + fs H).card := (fs_dvd_fs h).trans (fs_dvd H X)

/-- BDM Lemma 5.2, second part: `f(⟨B − B⟩) ≤ f(B)`. -/
theorem clo_bound {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hcr : (A + B).card < A.card + B.card) :
    (A + fs (clo B)).card + B.card ≤ (A + B).card + (fs (clo B)).card := by
  classical
  set K := clo B with hK
  obtain ⟨b0, hb0⟩ := hB
  have hq := quasi_sum (A := B) (B := A) (H := K) ⟨b0, hb0⟩ (fun a ha a' ha' => sub_mem_clo ha ha')
    (fun K' hK' => clo_le hK') (by rw [add_comm B A]; omega) hb0
  rw [add_comm B A] at hq
  obtain ⟨a1, ha1, hfull⟩ : ∃ a1 ∈ A, ∀ a ∈ A, a - a1 ∉ K → ∀ h ∈ K, b0 + a + h ∈ A + B := by
    by_cases hall : ∀ a ∈ A, ∀ h ∈ K, b0 + a + h ∈ A + B
    · obtain ⟨a, ha⟩ := hA; exact ⟨a, ha, fun b hb _ => hall b hb⟩
    · push Not at hall
      obtain ⟨a1, ha1, h1, hh1, hn1⟩ := hall
      refine ⟨a1, ha1, fun b hb hbne => ?_⟩
      rcases hq a1 ha1 b hb hbne with h | h
      · exact absurd (h h1 hh1) hn1
      · exact h
  have hsub : (b0 +ᵥ ((A + fs K) \ (a1 +ᵥ fs K))) ∪ (a1 +ᵥ B) ⊆ A + B := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨a, ha, hya⟩ := mem_add_fs.1 hy1
      have hne : a - a1 ∉ K := fun h => hy2 (mem_vadd_finset.2 ⟨y - a1, mem_fs.2 (by
        have := K.add_mem hya h; simpa using this), by simp⟩)
      have := hfull a ha hne _ hya
      simp only [vadd_eq_add]
      rwa [show b0 + a + (y - a) = b0 + y by abel] at this
    · obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hx
      exact add_mem_add ha1 hb
  have hdisj : Disjoint (b0 +ᵥ ((A + fs K) \ (a1 +ᵥ fs K))) (a1 +ᵥ B) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx
    obtain ⟨b, hb, e⟩ := mem_vadd_finset.1 hx'
    apply (mem_sdiff.1 hy).2
    refine mem_vadd_finset.2 ⟨y - a1, mem_fs.2 ?_, by simp⟩
    simp only [vadd_eq_add] at e
    rw [show y - a1 = b - b0 by rw [sub_eq_sub_iff_add_eq_add, add_comm y, ← e, add_comm]]
    exact sub_mem_clo hb0 hb
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_vadd_finset, card_vadd_finset] at h1
  have h2 := le_card_sdiff (a1 +ᵥ fs K) (A + fs K)
  rw [card_vadd_finset] at h2
  omega

/-- `f(H) ≤ f(K)` for `K ≤ H`, `(A, H)` critical. -/
theorem f_mono {A : Finset G} {K H : AddSubgroup G} (hKH : K ≤ H)
    (hcr : (A + fs H).card < A.card + (fs H).card) :
    (A + fs H).card + (fs K).card ≤ (A + fs K).card + (fs H).card := by
  have h0 := card_le_card (subset_add_fs K A)
  obtain ⟨p, hp⟩ := fs_dvd_of_le hKH A
  obtain ⟨q, hq⟩ := fs_dvd K A
  obtain ⟨r, hr⟩ := fs_dvd_fs hKH
  have hk := fs_pos K
  rw [hq] at h0
  rw [hp, hr] at hcr
  rw [hp, hq, hr]
  have : p < q + r := by
    have : (fs K).card * p < (fs K).card * (q + r) := by rw [mul_add]; omega
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  calc _ = (fs K).card * (p + 1) := by ring
    _ ≤ (fs K).card * (q + r) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-- BDM Lemma 6.2. -/
theorem coset_bound {A B : Finset G} {H : AddSubgroup G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hcr : (A + fs H).card < A.card + (fs H).card) (hBH : ∀ b ∈ B, ∀ b' ∈ B, b' - b ∈ H) :
    (A + fs H).card + B.card ≤ (A + B).card + (fs H).card := by
  by_cases h : (A + B).card < A.card + B.card
  · have h1 := clo_bound hA hB h
    have h2 := f_mono (clo_le hBH) hcr
    omega
  · omega

/-- BDM Lemma 6.3 (purification), for one coset. -/
theorem purify {A B : Finset G} {H : AddSubgroup G} (hA : A.Nonempty)
    (hcr : (A + fs H).card < A.card + (fs H).card) {b : G} (hb : b ∈ B) :
    (A + (B ∪ (b +ᵥ fs H))).card + B.card ≤ (A + B).card + (B ∪ (b +ᵥ fs H)).card := by
  set R := b +ᵥ fs H with hR
  have hbR : b ∈ R := mem_vadd_finset.2 ⟨0, mem_fs.2 H.zero_mem, by simp⟩
  have hRmem : ∀ x ∈ R, x - b ∈ H := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx; simpa using hy
  have h1 := coset_bound (B := B ∩ R) hA ⟨b, mem_inter.2 ⟨hb, hbR⟩⟩ hcr (by
    intro x hx y hy
    have := H.sub_mem (hRmem y (mem_inter.1 hy).2) (hRmem x (mem_inter.1 hx).2)
    simpa using this)
  have h2 : (A + R).card = (A + fs H).card := by
    have : A + R = b +ᵥ (A + fs H) := by
      rw [hR]; exact add_vadd_finset_eq b A (fs H)
    rw [this, card_vadd_finset]
  have h3 := card_union_add_card_inter (A + B) (A + R)
  have h4 : (A + (B ∩ R)).card ≤ ((A + B) ∩ (A + R)).card := card_le_card add_inter_subset
  have h5 := card_union_add_card_inter B R
  rw [hR, card_vadd_finset, ← hR] at h5
  rw [add_union]
  omega

/-- Purification, iterated over the cosets of a subset `T ⊆ B`. -/
theorem purify_iter {A B : Finset G} {H : AddSubgroup G} (hA : A.Nonempty)
    (hcr : (A + fs H).card < A.card + (fs H).card) {T : Finset G} (hT : T ⊆ B) :
    (A + (B ∪ (T + fs H))).card + B.card ≤ (A + B).card + (B ∪ (T + fs H)).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have ih := ih (fun x hx => hT (mem_insert_of_mem hx))
    have hb : t ∈ B ∪ (T + fs H) := mem_union_left _ (hT (mem_insert_self _ _))
    have h := purify hA hcr hb
    have e : B ∪ (insert t T + fs H) = B ∪ (T + fs H) ∪ (t +ᵥ fs H) := by
      rw [insert_eq, union_add, singleton_add, union_assoc, union_comm (t +ᵥ fs H)]
    rw [e]; omega

theorem purify_all {A B : Finset G} {H : AddSubgroup G} (hA : A.Nonempty)
    (hcr : (A + fs H).card < A.card + (fs H).card) :
    (A + (B + fs H)).card + B.card ≤ (A + B).card + (B + fs H).card := by
  have := purify_iter hA hcr (Subset.refl B)
  rwa [union_eq_right.2 (subset_add_fs H B)] at this

/-- **Mann's theorem** (BDM Theorem 6.1). -/
theorem mann {A D : Finset G} (hA : A.Nonempty) (hD : D.Nonempty) (hne : A + D ≠ univ) :
    ∃ K : AddSubgroup G, K ≠ ⊤ ∧ (A + fs K).card + D.card ≤ (A + D).card + (fs K).card := by
  have hS : (A + D).Nonempty := hA.add hD
  refine ⟨(A + D).addStabSubgroup hS, ?_, ?_⟩
  · intro h
    apply hne
    obtain ⟨s, hs⟩ := hS
    rw [eq_univ_iff_forall]
    intro x
    have : x - s ∈ (A + D).addStab := (mem_addStabSubgroup ⟨s, hs⟩).1 (by rw [h]; trivial)
    have := (mem_addStab' ⟨s, hs⟩).1 this s hs
    simpa using this
  · have e : fs ((A + D).addStabSubgroup hS) = (A + D).addStab := by
      ext x; rw [mem_fs, mem_addStabSubgroup]
    rw [e]
    have h1 := add_kneser A D
    have h2 := card_le_card (subset_add_addStab (X := D) hS)
    omega

end BridgePlan.Cited.Trio
