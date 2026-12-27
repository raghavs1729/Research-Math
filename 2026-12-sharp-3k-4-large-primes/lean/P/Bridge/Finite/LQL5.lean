import P.Bridge.Finite.LQL4

/-!
# The quotient lemma: the main case of condition (2) and `quotLemma_proof`

Neither shortcut: `U₀ + V₀ = U`. For `|V| ≥ 4` Kneser makes `U` periodic, and then `V₀` stabilizes
`U` (first shortcut). For `|V| = 3`, `V₀ = {0, h}`, `U` is a union of full `h`-cycles and one run
ending at `α`; if `β ∉ ⟨h⟩`, modulo `⟨h⟩` the sum adds only the class of `γ`; if `β ∈ ⟨h⟩` and `U`
meets two classes, coset labels; otherwise `β = 2h` and positions give the height (WRAP).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- `|V| ≤ 2`. -/
theorem ql_small {U V : Finset ℤ} {n : ℤ} (hn : 0 < n) (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n)
    (hV : ∀ y ∈ V, 0 ≤ y ∧ y < n) (hU2 : 2 ≤ U.card) (h0V : (0 : ℤ) ∈ V) (hV2 : V.card ≤ 2)
    (hcrit : ((resid (U + V) n).card : ℤ) + 1 = U.card + V.card) : ResHeight n U V := by
  by_cases hV1 : V.card ≤ 1
  · have : V = {0} := eq_singleton_iff_unique_mem.2 ⟨h0V, fun y hy => card_le_one.1 hV1 y hy 0 h0V⟩
    rw [this]; exact ql_one hU hU2
  · obtain ⟨a, b, hab, hVab⟩ := card_eq_two.1 (show V.card = 2 by omega)
    obtain ⟨h, hh, hV'⟩ : ∃ h, h ≠ 0 ∧ V = {0, h} := by
      have h0 : (0 : ℤ) = a ∨ (0 : ℤ) = b := by rw [hVab] at h0V; simpa using h0V
      rcases h0 with rfl | rfl
      · exact ⟨b, Ne.symm hab, hVab⟩
      · exact ⟨a, hab, by rw [hVab, pair_comm]⟩
    have hhb := hV h (by rw [hV']; simp)
    rw [hV'] at hcrit ⊢
    rw [card_pair (Ne.symm hh)] at hcrit
    exact ql_two hn hU hU2 (by omega) hhb.2 (by push_cast at hcrit; omega)

set_option maxHeartbeats 3200000 in
/-- **Condition (2).** -/
theorem ql_c2 (hK : KneserRes) {U V : Finset ℤ} {n α β : ℤ} (hn : 0 < n)
    (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n) (hV : ∀ y ∈ V, 0 ≤ y ∧ y < n) (hU2 : 2 ≤ U.card)
    (hV3 : 3 ≤ V.card) (h0V : (0 : ℤ) ∈ V)
    (hcrit : ((resid (U + V) n).card : ℤ) + 1 = U.card + V.card) (hα : α ∈ U) (hβ : β ∈ V)
    (huq : UniqRep n U V α β) (hc2 : ∀ x ∈ U, x ≠ α → ∀ y ∈ V, y ≠ β → (x + y) % n ∈ U) :
    ResHeight n U V := by
  by_cases hβ0 : β = 0
  · exact ql_c1 hK hn hU hV hU2 hV3 h0V hcrit hα (fun x hx hxa y hy => by
      by_cases hyb : y = β
      · rw [hyb, hβ0, add_zero, Int.emod_eq_of_lt (hU x hx).1 (hU x hx).2]; exact hx
      · exact hc2 x hx hxa y hy hyb)
  by_cases hA : ∀ x ∈ U, ∀ t ∈ V, t ≠ β → (x + t) % n ∈ U
  · exact shortA hn hU hV (by omega) hβ h0V hβ0 hV3 hcrit hA
  by_cases hB : ∀ x ∈ U.erase α, ∀ t ∈ V.erase β, (x + t) % n ∈ U.erase α
  · exact shortB hn hU hV hU2 hα hβ h0V hβ0 hV3 hcrit huq hB
  -- main case: `U₀ + V₀ = U`
  set U0 := U.erase α
  set V0 := V.erase β
  have hU0b : ∀ x ∈ U0, 0 ≤ x ∧ x < n := fun x hx => hU x (mem_of_mem_erase hx)
  have hV0b : ∀ y ∈ V0, 0 ≤ y ∧ y < n := fun y hy => hV y (mem_of_mem_erase hy)
  have h0V0 : (0 : ℤ) ∈ V0 := mem_erase.2 ⟨Ne.symm hβ0, h0V⟩
  push Not at hB
  obtain ⟨x0, hx0, t0, ht0, hx0t⟩ := hB
  have hmain : resid (U0 + V0) n = U := by
    ext z; simp only [mem_resid, mem_add]
    constructor
    · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact hc2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) y (mem_of_mem_erase hy)
        (ne_of_mem_erase hy)
    · intro hz
      by_cases hza : z = α
      · refine ⟨x0 + t0, ⟨x0, hx0, t0, ht0, rfl⟩, ?_⟩
        have h1 := hc2 x0 (mem_of_mem_erase hx0) (ne_of_mem_erase hx0) t0 (mem_of_mem_erase ht0)
          (ne_of_mem_erase ht0)
        rw [hza]
        by_contra hne
        exact hx0t (mem_erase.2 ⟨hne, h1⟩)
      · exact ⟨z + 0, ⟨z, mem_erase.2 ⟨hza, hz⟩, 0, h0V0, rfl⟩,
          by rw [add_zero, Int.emod_eq_of_lt (hU z hz).1 (hU z hz).2]⟩
  have hU0c : U0.card = U.card - 1 := card_erase_of_mem hα
  have hV0c : V0.card = V.card - 1 := card_erase_of_mem hβ
  by_cases hV4 : 4 ≤ V.card
  · -- Kneser: `U` periodic, then `V₀` stabilizes `U`
    exfalso
    apply hA
    obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK n U0 V0 hn ⟨x0, hx0⟩ ⟨0, h0V0⟩ hU0b hV0b
    change ∀ z ∈ resid (U0 + V0) n, (z + n / hk) % n ∈ resid (U0 + V0) n at hkcl
    change (U0.card : ℤ) + V0.card ≤ (resid (U0 + V0) n).card + hk at hkK
    rw [hmain] at hkcl hkK
    rw [hU0c, hV0c] at hkK
    have hk2 : 2 ≤ hk := by
      push_cast [Nat.cast_sub (show 1 ≤ U.card by omega), Nat.cast_sub (show 1 ≤ V.card by omega)]
        at hkK
      omega
    obtain ⟨K, hKe⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hKe; omega
      · exact h'
    have hnK : n / hk = K := by rw [hKe]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hKn : K < n := by rw [hKe]; nlinarith
    have hneg : ∀ z ∈ U, (z - K) % n ∈ U := by
      intro z hz
      have := closed_iter (fun x hx => hU x hx) hkcl (hk - 1).toNat z hz
      rwa [Int.toNat_of_nonneg (by omega),
        show z + (hk - 1) * K = (z - K) + n * 1 by rw [hKe]; ring, Int.add_mul_emod_self_left] at this
    intro x hx t ht htb
    by_cases hxa : x ≠ α
    · exact hc2 x hx hxa t ht htb
    push Not at hxa
    subst hxa
    have hαK : (x + K) % n ∈ U := hkcl x hx
    have hne : (x + K) % n ≠ x := by
      intro e
      have := Int.ModEq.dvd (show x % n = (x + K) % n by
        rw [Int.emod_eq_of_lt (hU x hx).1 (hU x hx).2]; exact e.symm)
      rw [show x + K - x = K by ring] at this
      have := Int.le_of_dvd hKpos this; omega
    have h1 := hc2 _ hαK hne t ht htb
    have := hneg _ h1
    have e1 : ((x + K) % n + t) % n - K ≡ x + t [ZMOD n] := by
      have a1 : ((x + K) % n + t) % n - K ≡ (x + K) % n + t - K [ZMOD n] :=
        (Int.mod_modEq _ n).sub_right K
      have a2 : (x + K) % n + t - K ≡ x + K + t - K [ZMOD n] :=
        ((Int.mod_modEq _ n).add_right t).sub_right K
      rw [show x + K + t - K = x + t by ring] at a2
      exact a1.trans a2
    rwa [show (((x + K) % n + t) % n - K) % n = (x + t) % n from e1] at this
  -- `|V| = 3`: `V₀ = {0, h}`
  obtain ⟨h0, hh0V0, hh00⟩ : ∃ h0 ∈ V0, h0 ≠ 0 := by
    by_contra hno; push Not at hno
    have := card_le_card (show V0 ⊆ {0} from fun y hy => mem_singleton.2 (hno y hy))
    rw [card_singleton] at this; omega
  have hV0eq : V0 = {0, h0} := by
    symm; apply eq_of_subset_of_card_le
    · intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h0V0
      · exact hh0V0
    · rw [card_pair (Ne.symm hh00)]; omega
  have hh0b := hV0b h0 hh0V0
  have hh0V : h0 ∈ V := mem_of_mem_erase hh0V0
  have hh0β : h0 ≠ β := ne_of_mem_erase hh0V0
  -- `α + h ∉ U` (else the first shortcut)
  have hαh : (α + h0) % n ∉ U := by
    intro h'
    apply hA
    intro x hx t ht htb
    have htV0 : t ∈ V0 := mem_erase.2 ⟨htb, ht⟩
    rw [hV0eq] at htV0
    simp only [mem_insert, mem_singleton] at htV0
    rcases htV0 with rfl | rfl
    · rw [add_zero, Int.emod_eq_of_lt (hU x hx).1 (hU x hx).2]; exact hx
    · by_cases hxa : x = α
      · rw [hxa]; exact h'
      · exact hc2 x hx hxa _ ht htb
  -- the ends
  have hends := card_two_point (h := h0) hn hU0b
  rw [← hV0eq, hmain, hU0c] at hends
  have hE1 : (cends U0 n h0).card = 1 := by
    push_cast [Nat.cast_sub (show 1 ≤ U.card by omega)] at hends; omega
  obtain ⟨e, he⟩ := card_eq_one.1 hE1
  have heE : e ∈ cends U0 n h0 := by rw [he]; exact mem_singleton_self e
  have heU0 := (mem_filter.1 heE).1
  have heα : (e + h0) % n = α := by
    have h1 := hc2 e (mem_of_mem_erase heU0) (ne_of_mem_erase heU0) h0 hh0V hh0β
    by_contra hne
    exact (mem_filter.1 heE).2 (mem_erase.2 ⟨hne, h1⟩)
  have hendU : ∀ x ∈ cends U n h0, x = α := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    by_contra hxa
    apply hx2
    exact hc2 x hx1 hxa h0 hh0V hh0β
  -- the sum is `U ∪ {α + h, γ}`
  set γ := (α + β) % n
  have hγU : γ ∉ U := fun h' => by
    have := huq γ h' 0 h0V (by rw [add_zero, Int.emod_eq_of_lt (hU γ h').1 (hU γ h').2])
    exact hβ0 this.2.symm
  have hγh : γ ≠ (α + h0) % n := fun e' => hh0β (huq α hα h0 hh0V e'.symm).2
  set W := insert γ (insert ((α + h0) % n) U)
  have hWS : W ⊆ resid (U + V) n := by
    intro z hz
    simp only [W, mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact mem_resid.2 ⟨α + β, add_mem_add hα hβ, rfl⟩
    · exact mem_resid.2 ⟨α + h0, add_mem_add hα hh0V, rfl⟩
    · exact mem_resid.2 ⟨z + 0, add_mem_add hz h0V, by
        rw [add_zero, Int.emod_eq_of_lt (hU z hz).1 (hU z hz).2]⟩
  have hWc : W.card = U.card + 2 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hγh, hγU⟩),
      card_insert_of_notMem hαh]
  have hWeq : W = resid (U + V) n := eq_of_subset_of_card_le hWS (by
    have : V.card = 3 := by omega
    push_cast [this] at hcrit; omega)
  have hβsum : ∀ x ∈ U, (x + β) % n ∈ W := fun x hx => by
    rw [hWeq]; exact mem_resid.2 ⟨x + β, add_mem_add hx hβ, rfl⟩
  set g : ℤ := (Int.gcd h0 n : ℤ) with hgdef
  have hgh : g ∣ h0 := Int.gcd_dvd_left h0 n
  have hgn : g ∣ n := Int.gcd_dvd_right h0 n
  have hg0 : 0 < g := by
    have : Int.gcd h0 n ≠ 0 := by intro h'; rw [Int.gcd_eq_zero_iff] at h'; omega
    omega
  have hmodg : ∀ t, t % n % g = t % g := fun t => Int.emod_emod_of_dvd t hgn
  have hh0g : h0 % g = 0 := Int.emod_eq_zero_of_dvd hgh
  have hVmem : ∀ y ∈ V, y = β ∨ y = 0 ∨ y = h0 := by
    intro y hy
    by_cases hyb : y = β
    · exact Or.inl hyb
    · have : y ∈ V0 := mem_erase.2 ⟨hyb, hy⟩
      rw [hV0eq] at this; simp only [mem_insert, mem_singleton] at this
      exact Or.inr this
  have hcls_step : ∀ t (i : ℤ), (t + i * h0) % g = t % g := by
    intro t i; obtain ⟨u, hu⟩ := hgh
    rw [hu, show t + i * (g * u) = t + g * (i * u) by ring, Int.add_mul_emod_self_left]
  have hγg' : γ % g = (α + β) % g := hmodg _
  by_cases hβg : β % g ≠ 0
  · -- `β ∉ ⟨h⟩`: modulo `⟨h⟩`
    have hfull : ∀ x ∈ U, x % g ≠ α % g → ∀ r, 0 ≤ r → r < n → r % g = x % g → r ∈ U := by
      intro x hx hxa r h0' h1' hr
      by_contra hrU
      obtain ⟨j, hj⟩ := orbit_reach (d := h0) (x := x) (y := r) hn (by
        rw [← hgdef]; exact Int.ModEq.dvd hr.symm)
      rw [Int.emod_eq_of_lt h0' h1'] at hj
      obtain ⟨i, -, hi⟩ := orbit_end hn hU j x hx (by rw [hj]; exact hrU)
      have := hendU _ hi
      apply hxa
      rw [← this, hmodg, hcls_step]
    have hV' : resid V g = {0, β % g} := by
      ext y; simp only [mem_resid, mem_insert, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases hVmem t ht with rfl | rfl | rfl
        · right; rfl
        · left; simp
        · left; exact hh0g
      · rintro (rfl | rfl)
        · exact ⟨0, h0V, by simp⟩
        · exact ⟨β, hβ, rfl⟩
    have hγU' : γ % g ∉ resid U g := by
      intro h'
      obtain ⟨x, hx, ex⟩ := mem_resid.1 h'
      by_cases hxa : x % g = α % g
      · apply hβg
        have : (α + β) % g = α % g := by rw [← hγg', ← ex, hxa]
        have := Int.ModEq.dvd this.symm
        rw [show α + β - α = β by ring] at this
        exact Int.emod_eq_zero_of_dvd this
      · exact hγU (hfull x hx hxa γ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) ex.symm)
    have hSg : resid (U + V) g = insert (γ % g) (resid U g) := by
      rw [← resid_resid (U + V) hgn, ← hWeq]
      ext c; simp only [W, mem_resid, mem_insert]
      constructor
      · rintro ⟨w, (rfl | rfl | hw), rfl⟩
        · left; rfl
        · right; exact ⟨α, hα, by rw [hmodg, Int.add_emod, hh0g, add_zero,
            Int.emod_emod_of_dvd _ (dvd_refl g)]⟩
        · right; exact ⟨w, hw, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨γ, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr (Or.inr hx), rfl⟩
    exact quot_two hg0 hgn hV' (lt_of_le_of_ne (Int.emod_nonneg _ hg0.ne') (Ne.symm hβg))
      (Int.emod_lt_of_pos _ hg0) (by rw [hSg, card_insert_of_notMem hγU']; push_cast; ring)
      (card_pos.2 ⟨α % g, mem_resid.2 ⟨α, hα, rfl⟩⟩)
  push Not at hβg
  have hV0g : ∀ y ∈ V, y % g = 0 := by
    intro y hy
    rcases hVmem y hy with rfl | rfl | rfl
    · exact hβg
    · simp
    · exact hh0g
  by_cases hcl : ∀ x ∈ U, x % g = α % g
  · -- one class: `β = 2h`, positions
    have heb := hU0b e heU0
    have he_eq : e % n = (α - h0) % n := by
      have : e + h0 ≡ α [ZMOD n] := by
        show (e + h0) % n = α % n
        rw [heα, Int.emod_eq_of_lt (hU α hα).1 (hU α hα).2]
      have := this.sub_right h0
      rwa [show e + h0 - h0 = e by ring] at this
    have h1 := hβsum e (mem_of_mem_erase heU0)
    have hneγ : (e + β) % n ≠ γ := fun e' =>
      (ne_of_mem_erase heU0) (huq e (mem_of_mem_erase heU0) β hβ e').1
    have hβ2 : β = (2 * h0) % n := by
      have hcase : (e + β) % n = (α + h0) % n := by
        simp only [W, mem_insert] at h1
        rcases h1 with h1 | h1 | h1
        · exact absurd h1 hneγ
        · exact h1
        · exfalso
          by_cases hxa : (e + β) % n = α
          · apply hh0β
            have a1 : e + β ≡ α [ZMOD n] := by
              show (e + β) % n = α % n; rw [hxa, Int.emod_eq_of_lt (hU α hα).1 (hU α hα).2]
            have a2 : e + h0 ≡ α [ZMOD n] := by
              show (e + h0) % n = α % n; rw [heα, Int.emod_eq_of_lt (hU α hα).1 (hU α hα).2]
            have := (a2.trans a1.symm).add_left_cancel' e
            have := this
            rw [Int.ModEq, Int.emod_eq_of_lt hh0b.1 hh0b.2, Int.emod_eq_of_lt (hV β hβ).1
              (hV β hβ).2] at this
            exact this
          · have h2 : ((e + β) % n + h0) % n ∈ U := by
              by_contra hc'
              exact hxa (hendU _ (mem_filter.2 ⟨h1, hc'⟩))
            apply hγU
            have a1 : (e + β) % n + h0 ≡ e + β + h0 [ZMOD n] := (Int.mod_modEq _ n).add_right h0
            have a2 : e + h0 ≡ α [ZMOD n] := by
              show (e + h0) % n = α % n; rw [heα, Int.emod_eq_of_lt (hU α hα).1 (hU α hα).2]
            have a3 : e + β + h0 ≡ α + β [ZMOD n] := by
              rw [show e + β + h0 = (e + h0) + β by ring]; exact a2.add_right β
            rwa [show ((e + β) % n + h0) % n = γ from a1.trans a3] at h2
      have a1 : e + β ≡ α + h0 [ZMOD n] := hcase
      have a2 : e ≡ α - h0 [ZMOD n] := he_eq
      have a3 : β ≡ 2 * h0 [ZMOD n] := by
        have := (a2.add_right β).symm.trans a1
        have := this.sub_right (α - h0)
        rwa [show α - h0 + β - (α - h0) = β by ring, show α + h0 - (α - h0) = 2 * h0 by ring] at this
      rw [← a3, Int.emod_eq_of_lt (hV β hβ).1 (hV β hβ).2]
    have hVend : ∀ y ∈ cends V n h0, y = β := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      rcases hVmem y hy1 with rfl | rfl | rfl
      · rfl
      · exfalso; apply hy2; rw [zero_add, Int.emod_eq_of_lt hh0b.1 hh0b.2]; exact hh0V
      · exfalso; apply hy2; rw [show y + y = 2 * y by ring, ← hβ2]; exact hβ
    set L := n / g
    have hL : n = g * L := (Int.mul_ediv_cancel' hgn).symm
    have hLpos : 0 < L := Int.ediv_pos_of_pos_of_dvd hn hg0.le hgn
    have hcop : Int.gcd (h0 / g) L = 1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (by omega)
    have hd1 : (h0 / g * Int.gcdA (h0 / g) L) % L = 1 % L := inv_mod hcop
    have hVc : ∀ y ∈ V, y % g = β % g := fun y hy => by rw [hV0g y hy, hβg]
    have hWL : (W.card : ℤ) ≤ L := by
      rw [← card_class (l := n) hg0 hLpos hL (Int.emod_nonneg α hg0.ne') (Int.emod_lt_of_pos α hg0)]
      apply Nat.cast_le.2
      apply card_le_card
      intro w hw
      simp only [W, mem_insert] at hw
      refine mem_filter.2 ⟨mem_Ico.2 ?_, ?_⟩
      · rcases hw with rfl | rfl | hw
        · exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
        · exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
        · exact hU w hw
      · rcases hw with rfl | rfl | hw
        · rw [hγg', Int.add_emod, hβg, add_zero, Int.emod_emod_of_dvd _ (dvd_refl g)]
        · rw [hmodg, Int.add_emod, hh0g, add_zero, Int.emod_emod_of_dvd _ (dvd_refl g)]
        · exact hcl w hw
    have hVc3 : V.card = 3 := by omega
    exact pos_res_g hg0 hL hd1 hcl hVc
      (fun x hx => ap_index_g hn hU hg0 hgh hL hd1 hcl hendU hx)
      (fun y hy => ap_index_g hn hV hg0 hgh hL hd1 hVc hVend hy)
      (by push_cast [hVc3]; push_cast [hWc] at hWL; omega) hU2 hU
  · push Not at hcl
    obtain ⟨x, hx, hxa⟩ := hcl
    exact coset_res' hgn hV0g ⟨x, hx, α, hα, hxa⟩

/-- **The quotient lemma** (`QuotLemmaHyp`) from Kneser's theorem. -/
theorem quotLemma_proof (hK : KneserRes) : QuotLemmaHyp := by
  intro n U V hn hU hV hU2 hV1 h0V hcrit hcases
  by_cases hV2 : V.card ≤ 2
  · exact ql_small hn hU hV hU2 h0V hV2 hcrit
  rcases hcases with hv | ⟨α, hα, h1⟩ | ⟨α, hα, β, hβ, huq, h2⟩
  · exact absurd hv hV2
  · exact ql_c1 hK hn hU hV hU2 (by omega) h0V hcrit hα h1
  · exact ql_c2 hK hn hU hV hU2 (by omega) h0V hcrit hα hβ huq h2

end BridgePlan.Finite
