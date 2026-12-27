import P.Bridge.Finite.SH3

/-!
# `lem:thshort`, one missing class: common facts

`OM A m a q t`: threshold configuration with `m = 2a − 1`, `D = 2P` missing exactly the class `q`
(`|D| = m − 1`), and `t ∈ [0, m)` with `2t ≡ q`. Then no class outside `P` is doubled in `T = 2A`
(`OM.hdb`), `t ∉ P`, `P` and `q − P` partition the complement of `{t}` (`OM.comp`), and the
*hole rule* (`OM.hole`): a hole `H ∈ [0, 2m] ∖ T`, `y ∈ A` and `t' = q − H + y ∈ [q − m + 1, q]`
give `t' mod m ∈ W = P ∪ {t}`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- One missing class. -/
structure OM (A : Finset ℤ) (m a q t : ℤ) : Prop where
  tc : W.TC m a A
  hm : m = 2 * a - 1
  hq0 : 0 ≤ q
  hqm : q < m
  hqD : q ∉ resid (A + A) m
  hD : ((resid (A + A) m).card : ℤ) = m - 1
  ht0 : 0 ≤ t
  htm : t < m
  h2t : (2 * t) % m = q

namespace OM

variable {A : Finset ℤ} {m a q t : ℤ} (h : OM A m a q t)
include h

theorem mpos : 0 < m := h.tc.mpos

theorem β0 : betaR (A + A) m (resid A m) = 0 := by
  have := h.tc.count; have := betaR_nonneg' (A + A) m (resid A m); have := h.hD; have := h.hm
  omega

/-- No class outside `P` is doubled. -/
theorem hdb {c : ℤ} (hc0 : 0 ≤ c) (hc1 : c < m) (hcP : c ∉ resid A m) :
    ¬ (c ∈ A + A ∧ c + m ∈ A + A) := by
  rintro ⟨h1, h2⟩
  have hm0 := h.mpos
  have S : ({c, c + m} : Finset ℤ) ⊆ A + A := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hout : ∀ z ∈ ({c, c + m} : Finset ℤ), z % m ∉ resid A m := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · rwa [Int.emod_eq_of_lt hc0 hc1]
    · rwa [Int.add_emod_right, Int.emod_eq_of_lt hc0 hc1]
  have hb := beta_ge' S hout
  rw [h.β0, card_pair (by omega)] at hb
  have : (({c, c + m} : Finset ℤ).image (· % m)).card ≤ 1 := by
    have : ({c, c + m} : Finset ℤ).image (· % m) ⊆ {c} := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · rw [mem_singleton, Int.emod_eq_of_lt hc0 hc1]
      · rw [mem_singleton, Int.add_emod_right, Int.emod_eq_of_lt hc0 hc1]
    simpa using card_le_card this
  omega

theorem memPA {s : ℤ} (hs0 : 0 ≤ s) (hs1 : s < m) : s ∈ resid A m ↔ s ∈ A := by
  rw [h.tc.memP]; constructor
  · exact fun h' => h'.1
  · exact fun h' => ⟨h', by omega⟩

/-- Sums of `A` avoid the class `q`. -/
theorem sum_ne {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : (x + y) % m ≠ q := by
  intro e; apply h.hqD; exact mem_resid.2 ⟨x + y, add_mem_add hx hy, e⟩

theorem tP : t ∉ resid A m := by
  intro htP
  apply h.hqD
  rw [← h.tc.sumD]
  exact mem_resid.2 ⟨t + t, add_mem_add htP htP, by rw [← h.h2t]; ring_nf⟩

theorem qt (x : ℤ) : (q - x) % m = (2 * t - x) % m := by
  rw [← h.h2t, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod]

set_option maxHeartbeats 800000 in
/-- **`P` and `q − P` partition the complement of `{t}`.** -/
theorem comp {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < m) (hzP : z ∉ resid A m) (hzt : z ≠ t) :
    (q - z) % m ∈ resid A m := by
  have hm0 := h.mpos
  have hPc := h.tc.Pcard
  have hm := h.hm
  set P := resid A m with hP
  have hPb := h.tc.Pb
  set N := (Ico 0 m) \ (insert t P) with hN
  set I := P.image (fun x => (q - x) % m) with hI
  have hIc : I.card = P.card := by
    apply card_image_of_injOn
    intro y hy y' hy' e
    have hyb := hPb y hy; have hyb' := hPb y' hy'
    simp only at e
    have e2 : (q - (q - y) % m) % m = (q - (q - y') % m) % m := by rw [e]
    rwa [Int.sub_emod q ((q - y) % m), Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
      sub_sub_cancel, Int.emod_eq_of_lt hyb.1 hyb.2, Int.sub_emod q ((q - y') % m),
      Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod, sub_sub_cancel,
      Int.emod_eq_of_lt hyb'.1 hyb'.2] at e2
  have hIN : I ⊆ N := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    refine mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm0⟩, ?_⟩
    rw [mem_insert, not_or]
    refine ⟨fun e => ?_, h.tc.notD h.hq0 h.hqm h.hqD hx⟩
    -- `q − x ≡ t` gives `x ≡ t`
    apply h.tP
    have hxb := hPb x hx
    have e2 : x % m = t % m := by
      have e3 : (q - x) % m = (2 * t - x) % m := h.qt x
      rw [e] at e3
      have : x ≡ 2 * t - t [ZMOD m] := by
        have := Int.ModEq.sub (Int.ModEq.refl (2 * t)) (show 2 * t - x ≡ t [ZMOD m] from
          by show (2 * t - x) % m = t % m; rw [← e3, Int.emod_eq_of_lt h.ht0 h.htm])
        simpa using this
      rw [show 2 * t - t = t by ring] at this
      exact this
    rw [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt h.ht0 h.htm] at e2
    rw [← e2]; exact hx
  have hsubN : insert t P ⊆ Ico 0 m := by
    intro w hw; rcases mem_insert.1 hw with rfl | hw
    · exact mem_Ico.2 ⟨h.ht0, h.htm⟩
    · exact mem_Ico.2 (hPb w hw)
  have hNc : (N.card : ℤ) = P.card := by
    have h1 : N.card + (insert t P).card = (Ico 0 m).card := card_sdiff_add_card_eq_card hsubN
    have h2 : (insert t P).card = P.card + 1 := card_insert_of_notMem h.tP
    have h3 : ((Ico 0 m).card : ℤ) = m := by rw [Int.card_Ico]; omega
    omega
  have heq : I = N := eq_of_subset_of_card_le hIN (by rw [hIc]; omega)
  have hzN : z ∈ N := mem_sdiff.2 ⟨mem_Ico.2 ⟨hz0, hz1⟩, by
    rw [mem_insert, not_or]; exact ⟨hzt, hzP⟩⟩
  rw [← heq] at hzN
  obtain ⟨x, hx, ex⟩ := mem_image.1 hzN
  have hxb := hPb x hx
  rw [← ex, Int.sub_emod q ((q - x) % m), Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
    sub_sub_cancel, Int.emod_eq_of_lt hxb.1 hxb.2]
  exact hx

/-- **The hole rule.** -/
theorem hole {H y : ℤ} (_hH0 : 0 ≤ H) (hHT : H ∉ A + A) (hy : y ∈ A)
    (h1 : q - m + 1 ≤ q - H + y) (h2 : q - H + y ≤ q) :
    (q - H + y) % m ∈ resid A m ∨ (q - H + y) % m = t := by
  have hm0 := h.mpos
  set z := H - y with hz
  have hz0 : 0 ≤ z := by omega
  have hz1 : z < m := by omega
  have hzA : z ∉ A := fun hzA => hHT (by
    have := add_mem_add hzA hy; rwa [show z + y = H by omega] at this)
  have hzP : z ∉ resid A m := fun hP => hzA ((h.memPA hz0 hz1).1 hP)
  have e : q - H + y = q - z := by omega
  rw [e]
  by_cases hzt : z = t
  · right
    rw [hzt, h.qt t, show 2 * t - t = t by ring, Int.emod_eq_of_lt h.ht0 h.htm]
  · left; exact h.comp hz0 hz1 hzP hzt

end OM

end BridgePlan.Finite
