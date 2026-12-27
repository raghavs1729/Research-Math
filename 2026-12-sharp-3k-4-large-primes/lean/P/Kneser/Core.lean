import P.Kneser.Stab
import Mathlib.Data.Finset.Powerset

/-!
# The main step of DeVos's proof of Kneser's theorem

`Finset.kneser_core`: if `A + B` has trivial stabilizer, `∅ ≠ A ∩ B ≠ A`, and Kneser's inequality
holds for every pair `(A', B')` with `#(A' + B') + #A' < #(A + B) + #A`, then
`#A + #B ≤ #(A + B) + 1`.

Reference: M. DeVos, *A short proof of Kneser's addition theorem for abelian groups* (2013). The
"convergent" sets of the paper are the nonempty `C ⊆ A + B` with
`#(A ∩ B) + #((A ∪ B) + stab C) ≤ #C + #stab C`.
-/

open scoped Pointwise

namespace Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Kneser's inequality for the pair `(s, t)`. -/
def KneserIneq (s t : Finset G) : Prop :=
  #(s + (s + t).addStab) + #(t + (s + t).addStab) ≤ #(s + t) + #(s + t).addStab

lemma add_mem_vadd_addStab {s : Finset G} (hs : s.Nonempty) {u v x y : G}
    (hx : x ∈ u +ᵥ s.addStab) (hy : y ∈ v +ᵥ s.addStab) : x + y ∈ (u + v) +ᵥ s.addStab := by
  rw [mem_vadd_addStab] at *
  have := add_mem_addStab hs hx hy
  rwa [show x - u + (y - v) = x + y - (u + v) by abel] at this

lemma add_mem_vadd_addStab' {s : Finset G} (hs : s.Nonempty) {u g y : G}
    (hg : g ∈ s.addStab) (hy : y ∈ u +ᵥ s.addStab) : g + y ∈ u +ᵥ s.addStab := by
  rw [mem_vadd_addStab] at *
  have := add_mem_addStab hs hg hy
  rwa [show g + (y - u) = g + y - u by abel] at this

lemma subset_add_of_zero_mem {X K : Finset G} (h0 : (0 : G) ∈ K) : X ⊆ X + K :=
  fun x hx => mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩

/-- Counting in one coset `c + H` of `H = stab s`, for `H' ⊆ H` and `c ∈ X`. -/
lemma card_coset_le {s X K : Finset G} {c : G} (hs : s.Nonempty) (hK : K ⊆ s.addStab)
    (hc : c ∈ X) :
    #s.addStab + #(X + K) ≤ #(X + s.addStab) + #((X ∩ (c +ᵥ s.addStab)) + K) := by
  have hQ : c +ᵥ s.addStab ⊆ X + s.addStab := vadd_finset_subset_add hc
  have hXK : X + K ⊆ X + s.addStab := add_subset_add_left hK
  have hint : (c +ᵥ s.addStab) ∩ (X + K) ⊆ (X ∩ (c +ᵥ s.addStab)) + K := by
    intro z hz
    obtain ⟨hzQ, hz'⟩ := mem_inter.1 hz
    obtain ⟨x, hx, h, hh, rfl⟩ := mem_add.1 hz'
    refine mem_add.2 ⟨x, mem_inter.2 ⟨hx, ?_⟩, h, hh, rfl⟩
    rw [mem_vadd_addStab] at hzQ ⊢
    have := sub_mem_addStab hs hzQ (hK hh)
    rwa [show x + h - c - h = x - c by abel] at this
  have h1 := card_union_add_card_inter (c +ᵥ s.addStab) (X + K)
  have h2 : #((c +ᵥ s.addStab) ∪ (X + K)) ≤ #(X + s.addStab) :=
    card_le_card (union_subset hQ hXK)
  have h3 := card_le_card hint
  rw [card_vadd_finset] at h1
  omega

/-- Arithmetic of multiples: `v + w < u`, all multiples of `k`, give `v + w + k ≤ u`. -/
lemma add_add_le_of_dvd {k u v w : ℕ} (hu : k ∣ u) (hv : k ∣ v) (hw : k ∣ w) (h : v + w < u) :
    v + w + k ≤ u := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  obtain ⟨w, rfl⟩ := hw
  have : v + w < u := by
    rw [← mul_add] at h
    exact Nat.lt_of_mul_lt_mul_left h
  calc k * v + k * w + k = k * (v + w + 1) := by rw [mul_add, mul_add, mul_one]
    _ ≤ k * u := Nat.mul_le_mul_left k (Nat.succ_le_of_lt this)

/-- Adding a partial coset `P ⊊ c + stab C` to `C` (which misses that coset). -/
lemma addStab_union_of_subset_coset {C P : Finset G} {c : G} (hC : C.Nonempty) (hP : P.Nonempty)
    (hPQ : P ⊆ c +ᵥ C.addStab) (hCQ : ∀ z ∈ C, z ∉ c +ᵥ C.addStab)
    (hQP : ¬ (c +ᵥ C.addStab ⊆ P)) :
    P.addStab ⊆ C.addStab ∧ P.addStab ≠ C.addStab ∧ (C ∪ P).addStab = P.addStab := by
  obtain ⟨x0, hx0⟩ := hP
  have hP : P.Nonempty := ⟨x0, hx0⟩
  have hsubH : ∀ g x, x ∈ P → g + x ∈ P → g ∈ C.addStab := by
    intro g x hx hgx
    have h1 := mem_vadd_addStab.1 (hPQ hx)
    have h2 := mem_vadd_addStab.1 (hPQ hgx)
    have := sub_mem_addStab hC h2 h1
    rwa [show g + x - c - (x - c) = g by abel] at this
  have hQ0 : x0 +ᵥ C.addStab = c +ᵥ C.addStab := vadd_addStab_eq hC (hPQ hx0)
  have hH'H : P.addStab ⊆ C.addStab :=
    fun g hg => hsubH g x0 hx0 ((mem_addStab' hP).1 hg x0 hx0)
  refine ⟨hH'H, ?_, ?_⟩
  · intro heq
    apply hQP
    rw [← hQ0, ← heq]
    exact vadd_addStab_subset_of_mem (add_addStab P) hx0
  have hCP : (C ∪ P).Nonempty := hC.mono subset_union_left
  ext g
  rw [mem_addStab' hCP, mem_addStab' hP]
  constructor
  · intro hg
    have hgx0 : g + x0 ∈ P := by
      rcases mem_union.1 (hg x0 (mem_union_right _ hx0)) with hgC | hgP
      · exfalso
        apply hQP
        rw [← hQ0]
        intro y hy
        have hyQ : y ∈ c +ᵥ C.addStab := hQ0 ▸ hy
        rw [mem_vadd_addStab] at hy
        have hgy : g + y ∈ C := by
          have := (mem_addStab' hC).1 hy (g + x0) hgC
          rwa [show y - x0 + (g + x0) = g + y by abel] at this
        have hneg := neg_mem_addStab hCP ((mem_addStab' hCP).2 hg)
        have := (mem_addStab' hCP).1 hneg (g + y) (mem_union_left _ hgy)
        rw [show -g + (g + y) = y by abel] at this
        rcases mem_union.1 this with hyC | hyP
        · exact absurd hyQ (hCQ y hyC)
        · exact hyP
      · exact hgP
    have hgH : g ∈ C.addStab := hsubH g x0 hx0 hgx0
    intro y hy
    rcases mem_union.1 (hg y (mem_union_right _ hy)) with hgC | hgP
    · exact absurd (add_mem_vadd_addStab' hC hgH (hPQ hy)) (hCQ _ hgC)
    · exact hgP
  · intro hg y hy
    have hgH : g ∈ C.addStab := hH'H ((mem_addStab' hP).2 hg)
    rcases mem_union.1 hy with hyC | hyP
    · exact mem_union_left _ ((mem_addStab' hC).1 hgH y hyC)
    · exact mem_union_right _ (hg y hyP)

/-- The facts behind inequality (1) of DeVos for one pair `(A', B')` inside the coset `a + b + stab C`. -/
lemma kneser_pair_step {A B C A' B' : Finset G} {a b : G}
    (hIH : ∀ A' B' : Finset G, #(A' + B') + #A' < #(A + B) + #A → KneserIneq A' B')
    (hCne : C.Nonempty) (hCAB : C ⊆ A + B)
    (hmin : ∀ C' : Finset G, C'.Nonempty → C' ⊆ A + B →
      #(A ∩ B) + #((A ∪ B) + C'.addStab) ≤ #C' + #C'.addStab → #C.addStab ≤ #C'.addStab)
    (hab : ¬ ((a + b) +ᵥ C.addStab ⊆ A + B))
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hA'ne : A'.Nonempty) (hB'ne : B'.Nonempty)
    (hQ : A' + B' ⊆ (a + b) +ᵥ C.addStab) :
    (A' + B').addStab ⊆ C.addStab ∧
    #C + #(A' + B') + #(A' + B').addStab < #(A ∩ B) + #((A ∪ B) + (A' + B').addStab) ∧
    #(A' + B') + #C ≤ #(A + B) ∧
    #(A' + (A' + B').addStab) + #(B' + (A' + B').addStab) ≤
      #(A' + B') + #(A' + B').addStab := by
  have hP : (A' + B').Nonempty := hA'ne.add hB'ne
  have hPAB : A' + B' ⊆ A + B := add_subset_add hA' hB'
  have hCQ : ∀ z ∈ C, z ∉ (a + b) +ᵥ C.addStab := by
    intro z hzC hzQ
    apply hab
    rw [← vadd_addStab_eq hCne hzQ]
    exact (vadd_addStab_subset_of_mem (add_addStab C) hzC).trans hCAB
  have hQP : ¬ ((a + b) +ᵥ C.addStab ⊆ A' + B') := fun h => hab (h.trans hPAB)
  obtain ⟨hH'H, hH'ne, hstab⟩ := addStab_union_of_subset_coset hCne hP hQ hCQ hQP
  have hlt : #(A' + B').addStab < #C.addStab :=
    card_lt_card (ssubset_iff_subset_ne.2 ⟨hH'H, hH'ne⟩)
  have hCP : Disjoint C (A' + B') := disjoint_left.2 fun z hzC hzP => hCQ z hzC (hQ hzP)
  have hcard : #(C ∪ (A' + B')) = #C + #(A' + B') := card_union_of_disjoint hCP
  have hsub : #(C ∪ (A' + B')) ≤ #(A + B) := card_le_card (union_subset hCAB hPAB)
  have hnot : #(C ∪ (A' + B')) + #(A' + B').addStab <
      #(A ∩ B) + #((A ∪ B) + (A' + B').addStab) := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have := hmin _ (hCne.mono subset_union_left) (union_subset hCAB hPAB)
      (by rw [hstab]; exact hcon)
    rw [hstab] at this
    omega
  have hCcard : 0 < #C := card_pos.2 hCne
  have hA'le : #A' ≤ #A := card_le_card hA'
  have hIH' := hIH A' B' (by omega)
  unfold KneserIneq at hIH'
  exact ⟨hH'H, by omega, by omega, hIH'⟩

/-- **The main step of DeVos's proof.** -/
theorem kneser_core {A B : Finset G}
    (hIH : ∀ A' B' : Finset G, #(A' + B') + #A' < #(A + B) + #A → KneserIneq A' B')
    (hK : (A + B).addStab = {0}) (hAB : (A ∩ B).Nonempty) (hAB' : A ∩ B ≠ A) :
    #A + #B ≤ #(A + B) + 1 := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hA : A.Nonempty := hAB.mono inter_subset_left
  have hB : B.Nonempty := hAB.mono inter_subset_right
  have hsum : #(A ∪ B) + #(A ∩ B) = #A + #B := card_union_add_card_inter A B
  -- the convergent sets
  let 𝒞 : Finset (Finset G) := (A + B).powerset.filter fun C => C.Nonempty ∧
      #(A ∩ B) + #((A ∪ B) + C.addStab) ≤ #C + #C.addStab
  have hsubC0 : (A ∩ B) + (A ∪ B) ⊆ A + B := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    rcases mem_union.1 hy with hyA | hyB
    · rw [add_comm x y]; exact add_mem_add hyA (mem_inter.1 hx).2
    · exact add_mem_add (mem_inter.1 hx).1 hyB
  have hC0 : (A ∩ B) + (A ∪ B) ∈ 𝒞 := by
    have hne : ((A ∩ B) + (A ∪ B)).Nonempty := hAB.add (hA.mono subset_union_left)
    refine mem_filter.2 ⟨mem_powerset.2 hsubC0, hne, ?_⟩
    have hlt' : #(A ∩ B) < #A := card_lt_card (ssubset_iff_subset_ne.2 ⟨inter_subset_left, hAB'⟩)
    have hle := card_le_card hsubC0
    have := hIH (A ∩ B) (A ∪ B) (by omega)
    have h3 := card_le_card (subset_add_addStab (X := A ∩ B) hne)
    unfold KneserIneq at this
    omega
  obtain ⟨C, hC𝒞, hmin⟩ := exists_min_image 𝒞 (fun C => #C.addStab) ⟨_, hC0⟩
  obtain ⟨hCAB, hCne, hconv⟩ : C ⊆ A + B ∧ C.Nonempty ∧
      #(A ∩ B) + #((A ∪ B) + C.addStab) ≤ #C + #C.addStab := by
    have := mem_filter.1 hC𝒞
    exact ⟨mem_powerset.1 this.1, this.2.1, this.2.2⟩
  have hmin' : ∀ C' : Finset G, C'.Nonempty → C' ⊆ A + B →
      #(A ∩ B) + #((A ∪ B) + C'.addStab) ≤ #C' + #C'.addStab → #C.addStab ≤ #C'.addStab :=
    fun C' h1 h2 h3 => hmin C' (mem_filter.2 ⟨mem_powerset.2 h2, h1, h3⟩)
  -- the stabilizer of `C` is nontrivial
  have hH2 : 1 < #C.addStab := by
    by_contra h2
    have h2 := not_lt.1 h2
    have h4 := card_le_card (subset_add_addStab (X := A ∪ B) hCne)
    have h5 := card_le_card hCAB
    omega
  obtain ⟨h, hhH, hh0⟩ := exists_mem_ne hH2 0
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ A, ∃ b ∈ B, ¬ ((a + b) +ᵥ C.addStab ⊆ A + B) := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    apply hh0
    have : h ∈ (A + B).addStab := by
      rw [mem_addStab' (hA.add hB)]
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      apply hall x hx y hy
      rw [mem_vadd_addStab]
      simpa using hhH
    rw [hK, mem_singleton] at this
    exact this
  -- the four pieces
  obtain ⟨A1, hA1⟩ : ∃ X, X = A ∩ (a +ᵥ C.addStab) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ X, X = A ∩ (b +ᵥ C.addStab) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ X, X = B ∩ (b +ᵥ C.addStab) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ X, X = B ∩ (a +ᵥ C.addStab) := ⟨_, rfl⟩
  have hA1A : A1 ⊆ A := hA1 ▸ inter_subset_left
  have hA2A : A2 ⊆ A := hA2 ▸ inter_subset_left
  have hB1B : B1 ⊆ B := hB1 ▸ inter_subset_left
  have hB2B : B2 ⊆ B := hB2 ▸ inter_subset_left
  have hA1ne : A1.Nonempty := ⟨a, hA1 ▸ mem_inter.2 ⟨ha, self_mem_vadd_addStab hCne⟩⟩
  have hB1ne : B1.Nonempty := ⟨b, hB1 ▸ mem_inter.2 ⟨hb, self_mem_vadd_addStab hCne⟩⟩
  have hQ1 : A1 + B1 ⊆ (a + b) +ᵥ C.addStab := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    rw [hA1] at hx; rw [hB1] at hy
    exact add_mem_vadd_addStab hCne (mem_inter.1 hx).2 (mem_inter.1 hy).2
  have hQ2 : A2 + B2 ⊆ (a + b) +ᵥ C.addStab := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    rw [hA2] at hx; rw [hB2] at hy
    rw [add_comm a b]
    exact add_mem_vadd_addStab hCne (mem_inter.1 hx).2 (mem_inter.1 hy).2
  obtain ⟨hH1, k1a, k1b, k1c⟩ :=
    kneser_pair_step hIH hCne hCAB hmin' hab hA1A hB1B hA1ne hB1ne hQ1
  -- counting in the cosets `a + H` and `b + H`
  have hXa : (A ∪ B) ∩ (a +ᵥ C.addStab) = A1 ∪ B2 := by
    rw [hA1, hB2, union_inter_distrib_right]
  have hXb : (A ∪ B) ∩ (b +ᵥ C.addStab) = A2 ∪ B1 := by
    rw [hA2, hB1, union_inter_distrib_right]
  have ca := card_coset_le hCne hH1 (mem_union_left B ha)
  have cb := card_coset_le hCne hH1 (mem_union_right A hb)
  have ea : (A1 ∪ B2) + (A1 + B1).addStab =
      (A1 + (A1 + B1).addStab) ∪ (B2 + (A1 + B1).addStab) := union_add
  have eb : (A2 ∪ B1) + (A1 + B1).addStab =
      (A2 + (A1 + B1).addStab) ∪ (B1 + (A1 + B1).addStab) := union_add
  rw [hXa, ea] at ca
  rw [hXb, eb] at cb
  have ca' := card_union_le (A1 + (A1 + B1).addStab) (B2 + (A1 + B1).addStab)
  have cb' := card_union_le (A2 + (A1 + B1).addStab) (B1 + (A1 + B1).addStab)
  have hB2ne : B2.Nonempty := by
    have : 0 < #(B2 + (A1 + B1).addStab) := by omega
    exact (card_pos.1 this).of_add_left
  have hA2ne : A2.Nonempty := by
    have : 0 < #(A2 + (A1 + B1).addStab) := by omega
    exact (card_pos.1 this).of_add_left
  have hcos : a +ᵥ C.addStab ≠ b +ᵥ C.addStab := by
    intro heq
    have : A2 = A1 := by rw [hA2, hA1, heq]
    rw [this] at cb cb'
    omega
  have hdisj : Disjoint (a +ᵥ C.addStab) (b +ᵥ C.addStab) :=
    disjoint_left.2 fun z hza hzb =>
      hcos ((vadd_addStab_eq hCne hza).symm.trans (vadd_addStab_eq hCne hzb))
  obtain ⟨hH2', k2a, k2b, k2c⟩ :=
    kneser_pair_step hIH hCne hCAB hmin' hab hA2A hB2B hA2ne hB2ne hQ2
  -- inequality (2) for both pairs
  have two : ∀ A' B' : Finset G, A'.Nonempty → B'.Nonempty → (A' + B').addStab ⊆ C.addStab →
      #((A ∪ B) + C.addStab) + #(A' + (A' + B').addStab) + #(B' + (A' + B').addStab) <
        #C.addStab + #((A ∪ B) + (A' + B').addStab) →
      #A' + #B' + #(A' + B').addStab ≤ #C.addStab := by
    intro A' B' hA' hB' hHH hineq
    have hP : (A' + B').Nonempty := hA'.add hB'
    have hle := card_le_card (add_subset_add_left (s := A ∪ B) hHH)
    have hper : C.addStab + (A' + B').addStab = C.addStab := by
      refine subset_antisymm ?_ (subset_add_of_zero_mem (zero_mem_addStab hP))
      intro z hz
      obtain ⟨x, hx, g, hg, rfl⟩ := mem_add.1 hz
      exact add_mem_addStab hCne hx (hHH hg)
    have hdH := card_addStab_dvd hP C.addStab
    rw [hper] at hdH
    have := add_add_le_of_dvd hdH (card_addStab_dvd hP A') (card_addStab_dvd hP B') (by omega)
    have h1 := card_le_card (subset_add_addStab (X := A') hP)
    have h2 := card_le_card (subset_add_addStab (X := B') hP)
    omega
  have two1 := two A1 B1 hA1ne hB1ne hH1 (by omega)
  have two2 := two A2 B2 hA2ne hB2ne hH2' (by omega)
  -- the sets `S` and `T`
  obtain ⟨S, hS⟩ : ∃ X, X = (a +ᵥ C.addStab) \ (A1 ∪ B2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ X, X = (b +ᵥ C.addStab) \ (A2 ∪ B1) := ⟨_, rfl⟩
  have hSle : #C.addStab ≤ #S + #A1 + #B2 := by
    have := card_le_card_sdiff_add_card (s := a +ᵥ C.addStab) (t := A1 ∪ B2)
    rw [card_vadd_finset, ← hS] at this
    have := card_union_le A1 B2
    omega
  have hTle : #C.addStab ≤ #T + #A2 + #B1 := by
    have := card_le_card_sdiff_add_card (s := b +ᵥ C.addStab) (t := A2 ∪ B1)
    rw [card_vadd_finset, ← hT] at this
    have := card_union_le A2 B1
    omega
  have hXS : Disjoint (A ∪ B) S := by
    rw [hS, ← hXa]
    exact disjoint_left.2 fun z hz hz' =>
      (mem_sdiff.1 hz').2 (mem_inter.2 ⟨hz, (mem_sdiff.1 hz').1⟩)
  have hXT : Disjoint (A ∪ B) T := by
    rw [hT, ← hXb]
    exact disjoint_left.2 fun z hz hz' =>
      (mem_sdiff.1 hz').2 (mem_inter.2 ⟨hz, (mem_sdiff.1 hz').1⟩)
  have hST : Disjoint S T := by
    rw [hS, hT]; exact hdisj.mono sdiff_subset sdiff_subset
  have hXST : #(A ∪ B) + #S + #T ≤ #((A ∪ B) + C.addStab) := by
    have hu : (A ∪ B) ∪ S ∪ T ⊆ (A ∪ B) + C.addStab := by
      refine union_subset (union_subset (subset_add_addStab hCne) ?_) ?_
      · rw [hS]; exact sdiff_subset.trans (vadd_finset_subset_add (mem_union_left B ha))
      · rw [hT]; exact sdiff_subset.trans (vadd_finset_subset_add (mem_union_right A hb))
    have := card_le_card hu
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hXT, hST⟩),
      card_union_of_disjoint hXS] at this
    exact this
  have l1 := card_le_card (subset_add_addStab (X := A1) (hA1ne.add hB1ne))
  have l2 := card_le_card (subset_add_addStab (X := B1) (hA1ne.add hB1ne))
  have l3 := card_le_card (subset_add_addStab (X := A2) (hA2ne.add hB2ne))
  have l4 := card_le_card (subset_add_addStab (X := B2) (hA2ne.add hB2ne))
  omega

end Finset
