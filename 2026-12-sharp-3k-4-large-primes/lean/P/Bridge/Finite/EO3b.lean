import P.Bridge.Finite.EO3a

/-!
# Prop E0 (b), odd case, two missing residues: an end exists; the coprime step

`EO.end_exists`: if `Λ` had no `δ`-end, `Λ` and then `2Λ` would be unions of classes modulo
`g₀ = gcd(δ, m)`, and `2Λ` would miss the whole class of `q`, `m/g₀ ≥ 3` residues. `EO.coprime_false`:
with `gcd(δ, m) = 1`, `Λ` is one progression (`ap_index`) and positions give a height.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

variable {q q' : ℤ} (hqb : 0 ≤ q ∧ q < m) (hq'b : 0 ≤ q' ∧ q' < m) (hqq' : q ≠ q')
  (hq : q ∉ resid ((A ∪ B) + (A ∪ B)) m) (hq' : q' ∉ resid ((A ∪ B) + (A ∪ B)) m)
  (hD2 : ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a - 1)
include hqb hq'b hqq' hq hq' hD2

theorem δpos : 0 < (q' - q) % m := by
  have hm0 := h.mpos
  have h0 := Int.emod_nonneg (q' - q) hm0.ne'
  rcases lt_or_eq_of_le h0 with h' | h'
  · exact h'
  · exfalso
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h'.symm
    rcases lt_trichotomy t 0 with h'' | h'' | h''
    · have : m * t ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm0.le
      omega
    · rw [h'', mul_zero] at ht; exact hqq' (by omega)
    · have : m * 1 ≤ m * t := mul_le_mul_of_nonneg_left (by omega) hm0.le
      omega

/-- An end exists. -/
theorem end_exists : (cends (resid (A ∪ B) m) m ((q' - q) % m)).Nonempty := by
  have hm0 := h.mpos; have hm := h.hm
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set δ := (q' - q) % m with hδ
  have hδ0 : 0 < δ := h.δpos hqb hq'b hqq' hq hq' hD2
  have hδm : δ < m := Int.emod_lt_of_pos _ hm0
  have hcl : ∀ x ∈ resid (A ∪ B) m, (x + δ) % m ∈ resid (A ∪ B) m := by
    intro x hx
    by_contra hc
    have : x ∈ cends (resid (A ∪ B) m) m δ := mem_filter.2 ⟨hx, hc⟩
    rw [hne] at this; exact absurd this (notMem_empty _)
  set g0 : ℤ := (Int.gcd δ m : ℤ) with hg0
  have hg0pos : 0 < g0 := by
    have : Int.gcd δ m ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    omega
  have hg0m : g0 ∣ m := Int.gcd_dvd_right _ _
  have hg0δ : g0 ≤ δ := Int.le_of_dvd hδ0 (Int.gcd_dvd_left _ _)
  have hst : ∀ x ∈ resid (A ∪ B) m, (x + g0) % m ∈ resid (A ∪ B) m := by
    intro x hx
    have := closed_gcd hm0 (fun v hv => resid_bd hm0 hv) hcl 1 x hx
    simpa using this
  have hcl2 := per_of_stable (A := A ∪ B) (B := A ∪ B) hm0 hst
  have hpre := closed_preimage hg0pos hm0 hg0m (fun z hz => resid_bd hm0 hz) hcl2
  -- the class of `q` modulo `g₀` misses `2Λ`
  obtain ⟨k, hk⟩ := hg0m
  have hk0 : 0 < k := by
    rcases lt_trichotomy k 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hk; omega
    · exact h'
  have hk3 : 3 ≤ k := by
    have hk2 : 2 ≤ k := by
      by_contra hc; have : k = 1 := by omega
      rw [this, mul_one] at hk; omega
    by_contra hc; have : k = 2 := by omega
    rw [this] at hk; omega
  have hcl3 := card_class (l := m) hg0pos hk0 hk (Int.emod_nonneg q hg0pos.ne')
    (Int.emod_lt_of_pos q hg0pos)
  have hsub : (Ico 0 m).filter (fun r => r % g0 = q % g0) ⊆
      Ico 0 m \ resid ((A ∪ B) + (A ∪ B)) m := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    refine mem_sdiff.2 ⟨hr1, fun hrD => hq ?_⟩
    exact hpre q hqb.1 hqb.2 (by rw [← hr2]; exact mem_resid.2 ⟨r, hrD, rfl⟩)
  have := card_le_card hsub
  have e1 := card_sdiff_add_card_eq_card (show resid ((A ∪ B) + (A ∪ B)) m ⊆ Ico 0 m from
    fun z hz => mem_Ico.2 (resid_bd hm0 hz))
  rw [Int.card_Ico] at e1
  have e2 : (((Ico 0 m \ resid ((A ∪ B) + (A ∪ B)) m).card : ℕ) : ℤ) +
      (((resid ((A ∪ B) + (A ∪ B)) m).card : ℕ) : ℤ) = (((m - 0).toNat : ℕ) : ℤ) := by
    exact_mod_cast e1
  rw [Int.toNat_of_nonneg (by omega)] at e2
  have : (((Ico 0 m).filter (fun r => r % g0 = q % g0)).card : ℤ) ≤
      (Ico 0 m \ resid ((A ∪ B) + (A ∪ B)) m).card := by exact_mod_cast this
  omega

/-- The single end. -/
theorem one_end : ∃ s, ∀ e ∈ cends (resid (A ∪ B) m) m ((q' - q) % m), e = s := by
  obtain ⟨s, hs⟩ := h.end_exists hqb hq'b hqq' hq hq' hD2
  have hle := h.ends_le hD2 hqb hq'b hq hq'
  obtain ⟨t, ht⟩ := card_eq_one.1 (le_antisymm hle (card_pos.2 ⟨s, hs⟩))
  exact ⟨t, fun e he => by rw [ht] at he; exact mem_singleton.1 he⟩

/-- **The coprime step.** -/
theorem coprime_false (hg : Int.gcd ((q' - q) % m) m = 1) : False := by
  have hm0 := h.mpos; have hm := h.hm; have ha := h.ha
  obtain ⟨s, hs⟩ := h.one_end hqb hq'b hqq' hq hq' hD2
  set δ := (q' - q) % m
  set d' := Int.gcdA δ m
  have hd' : δ * d' ≡ 1 [ZMOD m] := by
    have hb := Int.gcd_eq_gcd_ab δ m
    rw [hg] at hb
    show (δ * d') % m = 1 % m
    rw [show δ * d' = 1 + m * (-(Int.gcdB δ m)) by push_cast at hb; linarith,
      Int.add_mul_emod_self_left]
  have hΛb : ∀ x ∈ resid (A ∪ B) m, 0 ≤ x ∧ x < m := fun x hx => resid_bd hm0 hx
  have hidx : ∀ x ∈ resid (A ∪ B) m, ((s - x) * d') % m < a := by
    intro x hx
    have := ap_index hm0 hΛb hg hd' hs hx
    have hc := h.Λcard; omega
  have hP2 : ∃ x ∈ resid A m, ∃ x' ∈ resid A m, x ≠ x' := by
    have := h.Pcard
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (show 1 < (resid A m).card by omega)
    exact ⟨x, hx, x', hx', hne⟩
  exact h.noRes hm0 (dvd_refl m)
    (pos_height hm0 hd' hΛb hidx (by omega) h.PΛ h.QΛ hP2)

end EO

end BridgePlan.Finite
