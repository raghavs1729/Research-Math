import P.Bridge.Finite.MG3

/-!
# The general missing class: outer choices on one side of `q` (`d = 0`)

(w4.tex `thm:minimum`, end of Step 4.) If every choice is outer and `Q ⊆ [0, q)`, then `Q + Q`
modulo `m` omits `[q + 1, m − 1]`; if `Q ∖ 0 ⊆ (q, m)`, it omits `[1, q]`. Three consecutive
omitted residues `F` give `(F − Q) ∩ Q = ∅`, so `|F − Q| ≤ m − |Q| = a`, while adding `{0, 1}` to
a proper nonempty subset of `ℤ/m` increases its size (`grow`), so `|F − Q| ≥ min(m, |Q| + 2) =
b + 1`: impossible when `a ≤ b` (`MG.omit_false`, `MG.onesided_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- One step: `G ∪ (G + 1)` modulo `m`. -/
def step1 (m : ℤ) (G : Finset ℤ) : Finset ℤ := (G ∪ G.image (· + 1)).image (· % m)

theorem step1_bd {m : ℤ} (hm : 0 < m) (G : Finset ℤ) : ∀ x ∈ step1 m G, 0 ≤ x ∧ x < m := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_image.1 hx
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩

/-- **Adding `{0, 1}` to a proper subset of `ℤ/m` increases its size.** -/
theorem grow {m : ℤ} (hm : 0 < m) {G : Finset ℤ} (hG : ∀ x ∈ G, 0 ≤ x ∧ x < m)
    (hne : G.Nonempty) (hlt : (G.card : ℤ) < m) : (G.card : ℤ) + 1 ≤ (step1 m G).card := by
  have hsub : G ⊆ step1 m G := by
    intro x hx
    have := hG x hx
    exact mem_image.2 ⟨x, mem_union_left _ hx, Int.emod_eq_of_lt this.1 this.2⟩
  have hle := card_le_card hsub
  by_contra hc
  have heq : G = step1 m G := eq_of_subset_of_card_le hsub (by omega)
  have hcl : ∀ x ∈ G, (x + 1) % m ∈ G := by
    intro x hx
    rw [heq]; exact mem_image.2 ⟨x + 1, mem_union_right _ (mem_image_of_mem _ hx), rfl⟩
  obtain ⟨x0, hx0⟩ := hne
  have hall : ∀ n : ℕ, (x0 + n) % m ∈ G := by
    intro n
    induction n with
    | zero =>
      have := hG x0 hx0
      simpa [Int.emod_eq_of_lt this.1 this.2] using hx0
    | succ n ih =>
      have := hcl _ ih
      rwa [Int.emod_add_emod, show x0 + (n : ℤ) + 1 = x0 + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
        at this
  have hfull : Ico 0 m ⊆ G := by
    intro s hs
    rw [mem_Ico] at hs
    have h0 : 0 ≤ (s - x0) % m := Int.emod_nonneg _ (by omega)
    have := hall ((s - x0) % m).toNat
    rw [Int.toNat_of_nonneg h0, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod,
      add_sub_cancel, Int.emod_eq_of_lt hs.1 hs.2] at this
    exact this
  have := card_le_card hfull
  rw [Int.card_Ico] at this
  omega

namespace MG

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m a E : ℤ} (h : MG X Y Z A B m a E)
include h

/-- **Three consecutive residues outside `Q + Q` are impossible when `a ≤ b`.** -/
theorem omit_false (hab : a ≤ Y.card) {f : ℤ} (hf0 : 0 ≤ f) (hf2 : f + 2 < m)
    (hom : ∀ j, 0 ≤ j → j ≤ 2 → f + j ∉ resid (resid B m + resid B m) m) : False := by
  have hm := h.mpos
  have hmab := h.hmab
  have hcQ : ((resid B m).card : ℤ) = Y.card - 1 := h.wd.cardQ
  have ha4 := h.wd.ha4
  set Q := resid B m with hQdef
  have hQb : ∀ y ∈ Q, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  set G := Q.image (fun y => (f - y) % m) with hGdef
  have hGb : ∀ x ∈ G, 0 ≤ x ∧ x < m := by
    intro x hx; obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
  have hGc : G.card = Q.card := by
    apply card_image_of_injOn
    intro y hy y' hy' e
    have hyb := hQb y hy; have hyb' := hQb y' hy'
    simp only at e
    have e2 : (f - (f - y) % m) % m = (f - (f - y') % m) % m := by rw [e]
    rwa [Int.sub_emod f ((f - y) % m), Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
      sub_sub_cancel, Int.emod_eq_of_lt hyb.1 hyb.2, Int.sub_emod f ((f - y') % m),
      Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod, sub_sub_cancel,
      Int.emod_eq_of_lt hyb'.1 hyb'.2] at e2
  set G2 := step1 m (step1 m G) with hG2
  -- the elements of `G2`
  have hG2e : ∀ w ∈ G2, ∃ j, 0 ≤ j ∧ j ≤ 2 ∧ ∃ y ∈ Q, w = (f + j - y) % m := by
    have h1 : ∀ w ∈ step1 m G, ∃ j, 0 ≤ j ∧ j ≤ 1 ∧ ∃ y ∈ Q, w = (f + j - y) % m := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
        exact ⟨0, le_rfl, by omega, y, hy, by rw [Int.emod_emod_of_dvd _ (dvd_refl m)]; ring_nf⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
        refine ⟨1, by omega, le_rfl, y, hy, ?_⟩
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod]; ring_nf
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨j, hj0, hj1, y, hy, rfl⟩ := h1 v hv
      exact ⟨j, hj0, by omega, y, hy, by rw [Int.emod_emod_of_dvd _ (dvd_refl m)]⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      obtain ⟨j, hj0, hj1, y, hy, rfl⟩ := h1 u hu
      refine ⟨j + 1, by omega, by omega, y, hy, ?_⟩
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod]; ring_nf
  -- disjoint from `Q`
  have hdisj : Disjoint G2 Q := by
    rw [disjoint_left]
    intro w hw hwQ
    obtain ⟨j, hj0, hj2, y, hy, rfl⟩ := hG2e w hw
    apply hom j hj0 hj2
    refine mem_resid.2 ⟨y + (f + j - y) % m, add_mem_add hy hwQ, ?_⟩
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hG2b : G2 ∪ Q ⊆ Ico 0 m := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact mem_Ico.2 (step1_bd hm _ x hx)
    · exact mem_Ico.2 (hQb x hx)
  have hcu := card_le_card hG2b
  rw [card_union_of_disjoint hdisj, Int.card_Ico] at hcu
  have hcu' : (G2.card : ℤ) + Q.card ≤ m := by
    have : ((m - 0).toNat : ℤ) = m := by rw [sub_zero, Int.toNat_of_nonneg (by omega)]
    omega
  -- growth
  have hGn : G.Nonempty := ⟨(f - 0) % m, mem_image.2 ⟨0, h.wd.zeroQ, rfl⟩⟩
  have hGlt : (G.card : ℤ) < m := by rw [hGc]; omega
  have g1 := grow hm hGb hGn hGlt
  have hS1b := step1_bd hm G
  have hS1n : (step1 m G).Nonempty := by
    rw [← card_pos]; have := card_pos.2 hGn; omega
  by_cases hS1 : ((step1 m G).card : ℤ) < m
  · have g2 : ((step1 m G).card : ℤ) + 1 ≤ G2.card := grow hm hS1b hS1n hS1
    rw [hGc] at g1
    omega
  · have : ((step1 m G).card : ℤ) ≤ G2.card := by
      have hsub : step1 m G ⊆ G2 := by
        intro x hx
        have := hS1b x hx
        exact mem_image.2 ⟨x, mem_union_left _ hx, Int.emod_eq_of_lt this.1 this.2⟩
      exact_mod_cast card_le_card hsub
    have := card_pos.2 ⟨0, h.wd.zeroQ⟩
    omega

/-- **All outer with `Q` on one side of `q` is impossible** (`a ≤ b`, `3 ≤ q ≤ m − 4`). -/
theorem onesided_false (hab : a ≤ Y.card) {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m)
    (hqD : q ∉ resid (A + B) m) (hq3 : 3 ≤ q) (hqm4 : q + 4 ≤ m)
    (hout : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∉ A + B)
    (hside : (∀ y ∈ resid B m, y < q) ∨ (∀ y ∈ resid B m, y ≠ 0 → q < y)) : False := by
  have hm := h.mpos
  have hQb : ∀ y ∈ resid B m, 0 ≤ y ∧ y < m := fun y hy => resid_bd hm hy
  rcases hside with hlo | hhi
  · refine h.omit_false hab (f := q + 1) (by omega) (by omega) (fun j hj0 hj2 hmem => ?_)
    obtain ⟨t, ht, et⟩ := mem_resid.1 hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have hxb := hQb x hx; have hyb := hQb y hy
    have hxq := hlo x hx; have hyq := hlo y hy
    rcases lt_or_ge (x + y) m with hlt | hge
    swap
    · have e1 : (x + y) % m = x + y - m := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
      omega
    rw [Int.emod_eq_of_lt (by omega) hlt] at et
    by_cases hx0 : x = 0
    · omega
    by_cases hy0 : y = 0
    · omega
    have := h.outer_sum hq0 hqm hqD (x := x) (y := y) (by omega) hxb.2 (hout x hx (by omega))
      (h.memB hy (by omega) hyb.2) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    have := hlo _ this
    omega
  · refine h.omit_false hab (f := 1) (by omega) (by omega) (fun j hj0 hj2 hmem => ?_)
    obtain ⟨t, ht, et⟩ := mem_resid.1 hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have hxb := hQb x hx; have hyb := hQb y hy
    by_cases hx0 : x = 0
    · rw [hx0, zero_add, Int.emod_eq_of_lt hyb.1 hyb.2] at et
      have := hhi y hy (by omega); omega
    by_cases hy0 : y = 0
    · rw [hy0, add_zero, Int.emod_eq_of_lt hxb.1 hxb.2] at et
      have := hhi x hx (by omega); omega
    have hxq := hhi x hx hx0; have hyq := hhi y hy hy0
    rcases lt_or_ge (x + y) m with hlt | hge
    · rw [Int.emod_eq_of_lt (by omega) hlt] at et; omega
    have e1 : (x + y) % m = x + y - m := emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩
    rw [e1] at et
    have := h.outer_sum hq0 hqm hqD (x := x) (y := y) (by omega) hxb.2 (hout x hx (by omega))
      (h.memB hy (by omega) hyb.2) (by omega) (by omega)
    rw [e1] at this
    have := hhi _ this (by omega)
    omega

end MG

end BridgePlan.Finite
