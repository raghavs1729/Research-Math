import P.Bridge.Finite.E1Normalize
import P.Bridge.Finite.W4bStatements

/-!
# Lemma E1 (w4b.tex, `lem:w4b-E1`): proof

From the hypotheses of `LemmaE1`: `A = W ∖ {α}`, `B = W ∖ {β}` (`W = A ∪ B`), the missing residue `q`,
the hole facts, and Step 1 (reflection `q − Λ = Λᶜ ∪ {u}` with `u ∈ {α, β}`, `2u ≡ q`) by counting:
`Λ ∩ (q − Λ)` consists of fixed points (sum rule), there is exactly one fixed point (`m` odd), and
`|Λ| + |q − Λ| = m + 1`. Then `E1P.fewRuns`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem lemmaE1 : LemmaE1 := by
  intro m A B hm hodd hA hB h0A h0B hmA hmB hcA hcB hW h1 hm1 hD hdup
  have hm0 : 0 < m := by omega
  set W := A ∪ B with hWdef
  have hAW : A ⊆ W := subset_union_left
  have hBW : B ⊆ W := subset_union_right
  have hcWA : W.card = A.card + 1 := by omega
  have hcWB : W.card = B.card + 1 := by omega
  have hsub : InIcc W m := by
    intro w hw; rcases mem_union.1 hw with h | h
    · exact hA w h
    · exact hB w h
  -- the removed points
  obtain ⟨α, hα⟩ := card_eq_one.1 (show (W \ A).card = 1 by rw [card_sdiff_of_subset hAW]; omega)
  obtain ⟨β, hβ⟩ := card_eq_one.1 (show (W \ B).card = 1 by rw [card_sdiff_of_subset hBW]; omega)
  have hαm : α ∈ W \ A := by rw [hα]; exact mem_singleton_self _
  have hβm : β ∈ W \ B := by rw [hβ]; exact mem_singleton_self _
  rw [mem_sdiff] at hαm hβm
  have hAe : A = W.erase α := by
    apply eq_of_subset_of_card_le
    · intro a ha; exact mem_erase.2 ⟨fun e => hαm.2 (e ▸ ha), hAW ha⟩
    · rw [card_erase_of_mem hαm.1]; omega
  have hBe : B = W.erase β := by
    apply eq_of_subset_of_card_le
    · intro a ha; exact mem_erase.2 ⟨fun e => hβm.2 (e ▸ ha), hBW ha⟩
    · rw [card_erase_of_mem hβm.1]; omega
  have hαβ : α ≠ β := by
    intro e
    have : A = B := by rw [hAe, hBe, e]
    have : W = A := by rw [hWdef, this, union_self]
    have := congrArg card this; omega
  have hαb := hsub α hαm.1
  have hβb := hsub β hβm.1
  have hα1 : 1 ≤ α := by
    by_contra hc; exact hαm.2 (by rw [show α = 0 by omega]; exact h0A)
  have hα2 : α ≤ m - 1 := by
    by_contra hc; exact hαm.2 (by rw [show α = m by omega]; exact hmA)
  have hβ1 : 1 ≤ β := by
    by_contra hc; exact hβm.2 (by rw [show β = 0 by omega]; exact h0B)
  have hβ2 : β ≤ m - 1 := by
    by_contra hc; exact hβm.2 (by rw [show β = m by omega]; exact hmB)
  have hT : A + B = W.erase α + W.erase β := by rw [hAe, hBe]
  rw [hT] at hD hdup
  rw [hAe, hBe]
  set T := W.erase α + W.erase β with hTdef
  have hTb : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 2 * m := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 ht
    have := hsub a (mem_erase.1 ha).2; have := hsub b (mem_erase.1 hb).2; constructor <;> linarith
  -- the missing residue
  have hres : resid T m ⊆ Icc 0 (m - 1) := by
    intro r hr; obtain ⟨t, -, rfl⟩ := mem_image.1 hr
    exact mem_Icc.2 ⟨Int.emod_nonneg t hm0.ne', by have := Int.emod_lt_of_pos t hm0; omega⟩
  have hIcc : (Icc 0 (m - 1)).card = m.toNat := by rw [Int.card_Icc]; omega
  obtain ⟨q, hqI, hqR⟩ : ∃ q ∈ Icc 0 (m - 1), q ∉ resid T m := by
    by_contra hc; push Not at hc
    have := card_le_card hc; omega
  rw [mem_Icc] at hqI
  have hres' : resid T m = (Icc 0 (m - 1)).erase q := by
    apply eq_of_subset_of_card_le
    · intro r hr; exact mem_erase.2 ⟨fun e => hqR (e ▸ hr), hres hr⟩
    · rw [card_erase_of_mem (mem_Icc.2 hqI)]; omega
  have hmemR : ∀ t ∈ T, t % m ≠ q := fun t ht e => hqR (e ▸ mem_image.2 ⟨t, ht, rfl⟩)
  have h0T : (0 : ℤ) ∈ T := by
    have := sum_mem_erase (W := W) hαβ (hAW h0A) (hAW h0A) (by omega); simpa using this
  have hq1 : 1 ≤ q := by
    by_contra hc; exact hmemR 0 h0T (by simp; omega)
  have hW0 : (0 : ℤ) ∈ W := hAW h0A
  have hWm : m ∈ W := hAW hmA
  -- the sum rule gives Step 1's key fact
  have C1 : ∀ a ∈ W, ∀ b ∈ W, m ∣ a + b - q → a = b ∧ (a = α ∨ a = β) := by
    intro a ha b hb hd
    by_contra hc
    exact hmemR _ (sum_mem_erase hαβ ha hb hc) (emod_eq_of_dvd (by omega) (by omega) hd)
  have fixU : ∀ a b, 0 ≤ a → a < m → 0 ≤ b → b < m → m ∣ 2 * a - q → m ∣ 2 * b - q → a = b := by
    intro a b ha0 ha hb0 hb hda hdb
    apply eq_of_dvd_of_bounds ha0 ha hb0 hb
    apply dvd_of_dvd_two_mul hodd
    have := dvd_sub hda hdb; rwa [show 2 * a - q - (2 * b - q) = 2 * (a - b) by ring] at this
  -- counting
  set L := W.erase m with hL
  have hLb : ∀ v ∈ L, 0 ≤ v ∧ v < m := by
    intro v hv; have := hsub v (mem_erase.1 hv).2; have := (mem_erase.1 hv).1; omega
  have hcL : 2 * (L.card : ℤ) = m + 1 := by
    rw [hL, card_erase_of_mem hWm]; have := card_pos.2 ⟨_, hWm⟩; push_cast [Nat.cast_sub this]
    omega
  set R := L.image (fun v => (q - v) % m) with hR
  have hcR : R.card = L.card := by
    apply card_image_of_injOn
    intro v hv v' hv' e
    simp only at e
    have h1 := hLb v hv; have h2 := hLb v' hv'
    apply eq_of_dvd_of_bounds h1.1 h1.2 h2.1 h2.2
    have d1 := dvd_sub_emod m (q - v); have d2 := dvd_sub_emod m (q - v')
    rw [e] at d1
    have := dvd_sub d2 d1; rwa [show q - v' - (q - v') % m - (q - v - (q - v') % m) = v - v' by ring]
      at this
  have hLR : L ∪ R ⊆ Icc 0 (m - 1) := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · have := hLb w hw; exact mem_Icc.2 ⟨this.1, by omega⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hw
      exact mem_Icc.2 ⟨Int.emod_nonneg _ hm0.ne', by have := Int.emod_lt_of_pos (q - v) hm0; omega⟩
  have hinter_fix : ∀ w ∈ L ∩ R, w ∈ W ∧ (w = α ∨ w = β) ∧ m ∣ 2 * w - q := by
    intro w hw
    rw [mem_inter] at hw
    obtain ⟨v, hv, e⟩ := mem_image.1 hw.2
    have hd : m ∣ w + v - q := by
      have := dvd_sub_emod m (q - v); rw [e] at this
      rw [show w + v - q = -(q - v - w) by ring]; exact dvd_neg.2 this
    have := C1 w (mem_erase.1 hw.1).2 v (mem_erase.1 hv).2 hd
    refine ⟨(mem_erase.1 hw.1).2, this.2, ?_⟩
    rwa [show 2 * w - q = w + v - q by rw [this.1]; ring]
  have hcU := card_union_add_card_inter L R
  have hcU' := card_le_card hLR
  obtain ⟨u, hu⟩ : (L ∩ R).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨huW, huαβ, hufix⟩ := hinter_fix u hu
  have hub := hLb u (mem_inter.1 hu).1
  have hinter1 : (L ∩ R).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    have h1 := hinter_fix a ha; have h2 := hinter_fix b hb
    exact fixU a b (hLb a (mem_inter.1 ha).1).1 (hLb a (mem_inter.1 ha).1).2
      (hLb b (mem_inter.1 hb).1).1 (hLb b (mem_inter.1 hb).1).2 h1.2.2 h2.2.2
  have hLRe : L ∪ R = Icc 0 (m - 1) := by
    apply eq_of_subset_of_card_le hLR; omega
  have hinR : ∀ s, inR W m s ↔ s % m ∈ L := by
    intro s; unfold inR
    rw [hL, mem_erase]
    have := Int.emod_lt_of_pos s hm0
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  -- assemble `E1P`
  have hP : E1P m α β q u W := {
    hm := hm, odd := hodd, sub := hsub, h0 := hW0, h1 := h1, hm1 := hm1, hmm := hWm,
    α1 := hα1, α2 := hα2, αW := hαm.1, β1 := hβ1, β2 := hβ2, βW := hβm.1, αβ := hαβ,
    q1 := hq1, q2 := hqI.2, hu := huαβ, fix := hufix,
    refl := ?_, hole1 := ?_, holeq := ?_, holeq' := ?_ }
  · exact hP.fewRuns
  · intro s hs
    have hs0 := Int.emod_nonneg s hm0.ne'; have hs1 := Int.emod_lt_of_pos s hm0
    rw [hinR, hinR]
    constructor
    · intro h1 h2
      have hd : m ∣ s % m + (q - s) % m - q := by
        have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (q - s)
        have := dvd_add d1 d2
        rw [show s % m + (q - s) % m - q = -(s - s % m + (q - s - (q - s) % m)) by ring]
        exact dvd_neg.2 this
      obtain ⟨e, -⟩ := C1 _ (mem_erase.1 h1).2 _ (mem_erase.1 h2).2 hd
      apply hs
      apply fixU _ _ hs0 hs1 hub.1 hub.2 _ hufix
      rwa [show 2 * (s % m) - q = s % m + (q - s) % m - q by rw [← e]; ring]
    · intro h2
      have hmem : s % m ∈ L ∪ R := by rw [hLRe]; exact mem_Icc.2 ⟨hs0, by omega⟩
      rcases mem_union.1 hmem with h | h
      · exact h
      · exfalso
        obtain ⟨v, hv, e⟩ := mem_image.1 h
        apply h2
        have hvb := hLb v hv
        rw [emod_eq_of_dvd hvb.1 hvb.2 (by
          have d1 := dvd_sub_emod m s; have d2 := dvd_sub_emod m (q - v)
          rw [e] at d2
          have := dvd_sub d2 d1
          rwa [show q - v - s % m - (s - s % m) = q - s - v by ring] at this)]
        exact hv
  · intro s h1 h2 hsW hsq
    have hsR : s ∈ resid T m := by rw [hres']; exact mem_erase.2 ⟨hsq, mem_Icc.2 ⟨by omega, h2⟩⟩
    obtain ⟨t, ht, e⟩ := mem_image.1 hsR
    have htb := hTb t ht
    have hor : s ∈ T ∨ s + m ∈ T := by
      have := Int.mul_ediv_add_emod t m
      rw [e] at this
      have hk : t / m = 0 ∨ t / m = 1 := by
        have h3 : m * (t / m) ≤ 2 * m - 1 := by omega
        have h4 : 0 < m * (t / m + 1) := by nlinarith
        have h5 : t / m < 2 := by
          by_contra hc; push Not at hc; nlinarith
        have h6 : -1 < t / m := by
          by_contra hc; push Not at hc; nlinarith
        omega
      rcases hk with hk | hk
      · left; rw [hk] at this; rwa [show s = t by linarith]
      · right; rw [hk] at this; rwa [show s + m = t by linarith]
    have hnb := hdup s h1 h2 hsW
    tauto
  · intro hq; exact hmemR q hq (Int.emod_eq_of_lt (by omega) (by omega))
  · intro hq
    apply hmemR (q + m) hq
    rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

end BridgePlan.Finite
