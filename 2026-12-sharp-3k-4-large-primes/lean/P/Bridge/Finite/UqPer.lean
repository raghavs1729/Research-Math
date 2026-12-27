import P.Bridge.Finite.UqKneser

/-!
# UNEQUAL: Lemma `lem:uneqper` (`D` is not periodic)

With `H` the stabilizer of `D` (order `h = m/K`, `K` the least period), `U, V` the images modulo `K`,
`S = U + V` aperiodic: Kneser gives `|S| ≥ u + v − 1`; with `i = hu − a`, `j = hv − (b − 1)` the budget
gives `|S| = u + v − 1` and `i + j + β ≤ h` (the case `|S| = u + v` costs a doubled class). Then
`u, v ≥ 3` (quotient lemma (0)), and Kemperman's theorem for `(U, V)`: type (II) gives positions, a
quasi-period gives the quotient-lemma step, and type (IV) is excluded by the count of the paper
(`h = 2`, `i + j = 2`, `β = 0`, and the three cases `j = 2`, `i = 2`, `i = j = 1`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

/-- Integer sums over two fibres. -/
theorem tc_ge {K x y : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hx : x ∈ resid A K) (hy : y ∈ resid B K) :
    ((A.filter (fun z => z % K = x)).card : ℤ) + ((resid B m).filter (fun z => z % K = y)).card - 1 ≤
      (((A + B).filter (fun t => t % K = (x + y) % K)).card : ℤ) := by
  have hQB : ((resid B m).filter (fun z => z % K = y)).card ≤ (B.filter (fun z => z % K = y)).card := by
    refine le_trans (card_le_card (t := (B.filter (fun z => z % K = y)).image (· % m)) ?_) card_image_le
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨z, hz, rfl⟩ := mem_resid.1 hq1
    refine mem_image.2 ⟨z, mem_filter.2 ⟨hz, ?_⟩, rfl⟩
    rw [← hq2, Int.emod_emod_of_dvd _ hKm]
  obtain ⟨x1, hx1, hx1e⟩ := mem_resid.1 hx
  obtain ⟨y1, hy1, hy1e⟩ := mem_resid.1 hy
  have hcd := cd_int (U := A.filter (fun z => z % K = x)) (V := B.filter (fun z => z % K = y))
    ⟨x1, mem_filter.2 ⟨hx1, hx1e⟩⟩ ⟨y1, mem_filter.2 ⟨hy1, hy1e⟩⟩
  have hsub : A.filter (fun z => z % K = x) + B.filter (fun z => z % K = y) ⊆
      (A + B).filter (fun t => t % K = (x + y) % K) := by
    intro t ht
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.1 ht
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨add_mem_add hu1 hw1, by rw [Int.add_emod, hu2, hw2]⟩
  have := card_le_card hsub
  omega

/-- Missing points of `A` in two distinct classes. -/
theorem pair_miss_A {K x x' : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hx : x ∈ resid A K) (hx' : x' ∈ resid A K)
    (hne : x ≠ x') :
    (m / K - (A.filter (fun z => z % K = x)).card) + (m / K - (A.filter (fun z => z % K = x')).card) ≤
      (m / K) * (resid A K).card - A.card := by
  have hm := h.mpos
  have b1 := resid_bd hK hx; have b2 := resid_bd hK hx'
  rw [← card_miss hm hK hKm b1.1 b1.2 h.Ab, ← card_miss hm hK hKm b2.1 b2.2 h.Ab,
    ← miss_union hm hK hKm h.Ab]
  have hd : Disjoint ((Ico 0 m).filter (fun r => r % K = x ∧ r ∉ A))
      ((Ico 0 m).filter (fun r => r % K = x' ∧ r ∉ A)) := by
    rw [disjoint_left]; intro r h1 h2
    exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
  have hs : (Ico 0 m).filter (fun r => r % K = x ∧ r ∉ A) ∪ (Ico 0 m).filter (fun r => r % K = x' ∧ r ∉ A) ⊆
      (Ico 0 m).filter (fun r => r % K ∈ resid A K ∧ r ∉ A) := by
    intro r hr
    rcases mem_union.1 hr with hr | hr <;> obtain ⟨h1, h2, h3⟩ := mem_filter.1 hr <;>
      exact mem_filter.2 ⟨h1, by rw [h2]; assumption, h3⟩
  have := card_le_card hs
  rw [card_union_of_disjoint hd] at this
  exact_mod_cast this

/-- Missing points of `Q` in two distinct classes. -/
theorem pair_miss_Q {K y y' : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hy : y ∈ resid B K) (hy' : y' ∈ resid B K)
    (hne : y ≠ y') :
    (m / K - ((resid B m).filter (fun z => z % K = y)).card) +
        (m / K - ((resid B m).filter (fun z => z % K = y')).card) ≤
      (m / K) * (resid B K).card - (resid B m).card := by
  have hm := h.mpos
  have b1 := resid_bd hK hy; have b2 := resid_bd hK hy'
  rw [← card_miss hm hK hKm b1.1 b1.2 h.Qb, ← card_miss hm hK hKm b2.1 b2.2 h.Qb,
    ← h.resid_Q hKm, ← miss_union hm hK hKm h.Qb]
  have hd : Disjoint ((Ico 0 m).filter (fun r => r % K = y ∧ r ∉ resid B m))
      ((Ico 0 m).filter (fun r => r % K = y' ∧ r ∉ resid B m)) := by
    rw [disjoint_left]; intro r h1 h2
    exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
  have hs : (Ico 0 m).filter (fun r => r % K = y ∧ r ∉ resid B m) ∪
      (Ico 0 m).filter (fun r => r % K = y' ∧ r ∉ resid B m) ⊆
      (Ico 0 m).filter (fun r => r % K ∈ resid (resid B m) K ∧ r ∉ resid B m) := by
    intro r hr
    rw [h.resid_Q hKm]
    rcases mem_union.1 hr with hr | hr <;> obtain ⟨h1, h2, h3⟩ := mem_filter.1 hr <;>
      exact mem_filter.2 ⟨h1, by rw [h2]; assumption, h3⟩
  have := card_le_card hs
  rw [card_union_of_disjoint hd] at this
  exact_mod_cast this

/-- Missing points of `A` in one class. -/
theorem one_miss_A {K x : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hx : x ∈ resid A K) :
    m / K - ((A.filter (fun z => z % K = x)).card : ℤ) ≤ (m / K) * (resid A K).card - A.card :=
  def_le hK hKm h.mpos h.Ab hx

/-- Missing points of `Q` in one class. -/
theorem one_miss_Q {K y : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hy : y ∈ resid B K) :
    m / K - (((resid B m).filter (fun z => z % K = y)).card : ℤ) ≤
      (m / K) * (resid B K).card - (resid B m).card := by
  have := def_le hK hKm h.mpos h.Qb (c := y) (by rw [h.resid_Q hKm]; exact hy)
  rwa [h.resid_Q hKm] at this

/-- Deficient classes of `A` are at most the missing points. -/
theorem defic_A {K : ℤ} (hK : 0 < K) (hKm : K ∣ m) :
    (((resid A K).filter (fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < m / K)).card : ℤ) ≤
      (m / K) * (resid A K).card - A.card := by
  have hm := h.mpos
  rw [← miss_union hm hK hKm h.Ab]
  have hsub : (resid A K).filter (fun x => ((A.filter (fun z => z % K = x)).card : ℤ) < m / K) ⊆
      ((Ico 0 m).filter (fun r => r % K ∈ resid A K ∧ r ∉ A)).image (· % K) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have b := resid_bd hK hx1
    have hc := card_miss hm hK hKm b.1 b.2 h.Ab
    obtain ⟨r, hr⟩ : ((Ico 0 m).filter (fun r => r % K = x ∧ r ∉ A)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨hr1, hr2, hr3⟩ := mem_filter.1 hr
    exact mem_image.2 ⟨r, mem_filter.2 ⟨hr1, by rw [hr2]; exact hx1, hr3⟩, hr2⟩
  have := le_trans (card_le_card hsub) card_image_le
  exact_mod_cast this

/-- Deficient classes of `Q` are at most the missing points. -/
theorem defic_Q {K : ℤ} (hK : 0 < K) (hKm : K ∣ m) :
    (((resid B K).filter
        (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < m / K)).card : ℤ) ≤
      (m / K) * (resid B K).card - (resid B m).card := by
  have hm := h.mpos
  rw [← h.resid_Q hKm, ← miss_union hm hK hKm h.Qb]
  have hsub : (resid (resid B m) K).filter
        (fun y => (((resid B m).filter (fun z => z % K = y)).card : ℤ) < m / K) ⊆
      ((Ico 0 m).filter (fun r => r % K ∈ resid (resid B m) K ∧ r ∉ resid B m)).image (· % K) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    have b := resid_bd hK hy1
    have hc := card_miss hm hK hKm b.1 b.2 h.Qb
    obtain ⟨r, hr⟩ : ((Ico 0 m).filter (fun r => r % K = y ∧ r ∉ resid B m)).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨hr1, hr2, hr3⟩ := mem_filter.1 hr
    exact mem_image.2 ⟨r, mem_filter.2 ⟨hr1, by rw [hr2]; exact hy1, hr3⟩, hr2⟩
  have := le_trans (card_le_card hsub) card_image_le
  exact_mod_cast this

end UD

end Uq

end BridgePlan.Finite
