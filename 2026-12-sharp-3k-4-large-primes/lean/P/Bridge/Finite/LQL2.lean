import P.Bridge.Finite.LQL1
import P.Bridge.Finite.LPQ1

/-!
# The quotient lemma: `|V| ≤ 2` and condition (1) (WRAP, "A quotient lemma")

`ql_one`, `ql_two`: a pair with `V = {0}` or `V = {0, h}` growing by one has a height (coset labels
if `U` meets two classes modulo `gcd(h, n)`, positions along the single `h`-run otherwise).
`ql_c1`: condition (1), `(U ∖ α) + V ⊆ U`: either `α` gets its own height, or Kneser makes `U`
periodic and then `V` stabilizes `U`, against the growth.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem inv_mod {a L : ℤ} (h : Int.gcd a L = 1) : (a * Int.gcdA a L) % L = 1 % L := by
  have hb := Int.gcd_eq_gcd_ab a L
  rw [h] at hb
  rw [show a * Int.gcdA a L = 1 + L * (-(Int.gcdB a L)) by push_cast at hb; linarith,
    Int.add_mul_emod_self_left]

theorem ql_one {U : Finset ℤ} {n : ℤ} (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n) (hU2 : 2 ≤ U.card) :
    ResHeight n U {0} :=
  resHeight_swapC (single_res (fun x hx => mem_singleton.1 hx) hU (one_lt_card.1 (by omega)))

/-- **Two points.** -/
theorem ql_two {U : Finset ℤ} {n h : ℤ} (hn : 0 < n) (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n)
    (hU2 : 2 ≤ U.card) (hh0 : 0 < h) (hhn : h < n)
    (hcrit : ((resid (U + {0, h}) n).card : ℤ) = U.card + 1) : ResHeight n U {0, h} := by
  have hends := card_two_point (h := h) hn hU
  have hE1 : (cends U n h).card = 1 := by omega
  obtain ⟨s, hs⟩ := card_eq_one.1 hE1
  have hsU : s ∈ U := (mem_filter.1 (show s ∈ cends U n h by rw [hs]; exact mem_singleton_self s)).1
  have hsE : ∀ e ∈ cends U n h, e = s := fun e he => by rw [hs] at he; exact mem_singleton.1 he
  set g : ℤ := (Int.gcd h n : ℤ) with hgdef
  have hgh : g ∣ h := Int.gcd_dvd_left h n
  have hgn : g ∣ n := Int.gcd_dvd_right h n
  have hg0 : 0 < g := by
    have : Int.gcd h n ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    omega
  have hV0 : ∀ y ∈ ({0, h} : Finset ℤ), y % g = 0 := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp
    · exact Int.emod_eq_zero_of_dvd hgh
  by_cases hcl : ∀ x ∈ U, x % g = s % g
  · -- one class: positions along the run
    set L := n / g
    have hL : n = g * L := (Int.mul_ediv_cancel' hgn).symm
    have hLpos : 0 < L := Int.ediv_pos_of_pos_of_dvd hn hg0.le hgn
    have hcop : Int.gcd (h / g) L = 1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (by omega)
    set d1' := Int.gcdA (h / g) L
    have hd1 : (h / g * d1') % L = 1 % L := inv_mod hcop
    -- `U` is not the whole class
    have hUL : (U.card : ℤ) ≤ L - 1 := by
      have hle : (U.card : ℤ) ≤ L := by
        have := card_class (l := n) hg0 hLpos hL (Int.emod_nonneg s hg0.ne') (Int.emod_lt_of_pos s hg0)
        rw [← this]
        exact_mod_cast card_le_card (fun x hx => mem_filter.2 ⟨mem_Ico.2 (hU x hx), hcl x hx⟩)
      by_contra hc
      have hfull : ∀ r, 0 ≤ r → r < n → r % g = s % g → r ∈ U := by
        intro r h0 h1 hr
        by_contra hrU
        have hsub : U ⊆ ((Ico 0 n).filter (fun r' => r' % g = s % g)).erase r := fun x hx =>
          mem_erase.2 ⟨fun e => hrU (e ▸ hx), mem_filter.2 ⟨mem_Ico.2 (hU x hx), hcl x hx⟩⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hr⟩)] at this
        have hcc := card_class (l := n) hg0 hLpos hL (Int.emod_nonneg s hg0.ne') (Int.emod_lt_of_pos s hg0)
        omega
      apply (mem_filter.1 (show s ∈ cends U n h by rw [hs]; exact mem_singleton_self s)).2
      apply hfull _ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
      rw [Int.emod_emod_of_dvd _ hgn, Int.add_emod, Int.emod_eq_zero_of_dvd hgh, add_zero,
        Int.emod_emod_of_dvd _ (dvd_refl g)]
    have hVb : ∀ y ∈ ({0, h} : Finset ℤ), 0 ≤ y ∧ y < n := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> omega
    have hVE : ∀ e ∈ cends ({0, h} : Finset ℤ) n h, e = h := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      simp only [mem_insert, mem_singleton] at he1
      rcases he1 with rfl | rfl
      · exfalso; apply he2; rw [zero_add, Int.emod_eq_of_lt hh0.le hhn]; simp
      · rfl
    have hVc : ∀ y ∈ ({0, h} : Finset ℤ), y % g = h % g := fun y hy => by
      rw [hV0 y hy, Int.emod_eq_zero_of_dvd hgh]
    have hV2 : ({0, h} : Finset ℤ).card = 2 := card_pair (by omega)
    exact pos_res_g hg0 hL hd1 hcl hVc
      (fun x hx => ap_index_g hn hU hg0 hgh hL hd1 hcl hsE hx)
      (fun y hy => ap_index_g hn hVb hg0 hgh hL hd1 hVc hVE hy)
      (by rw [hV2]; push_cast; omega) hU2 hU
  · -- two classes: coset labels
    push Not at hcl
    obtain ⟨x, hx, hxs⟩ := hcl
    exact coset_res' hgn hV0 ⟨x, hx, s, hsU, hxs⟩

/-- **Condition (1).** -/
theorem ql_c1 (hK : KneserRes) {U V : Finset ℤ} {n α : ℤ} (hn : 0 < n)
    (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n) (hV : ∀ y ∈ V, 0 ≤ y ∧ y < n) (hU2 : 2 ≤ U.card)
    (hV3 : 3 ≤ V.card) (h0V : (0 : ℤ) ∈ V)
    (hcrit : ((resid (U + V) n).card : ℤ) + 1 = U.card + V.card) (hα : α ∈ U)
    (hαc : ∀ x ∈ U, x ≠ α → ∀ y ∈ V, (x + y) % n ∈ U) : ResHeight n U V := by
  by_cases hA : ∀ x ∈ U, x ≠ α → ∀ y ∈ V, (x + y) % n ≠ α
  · -- `α` gets its own height
    apply alpha_res hα hU2
    intro x hx hxa y hy y' hy' e
    -- the sums of `α` are new
    set U0 := U.erase α
    set Aα := V.image (fun z => (α + z) % n)
    have hsub : resid (U + V) n ⊆ U0 ∪ Aα := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hz
      obtain ⟨x1, hx1, y1, hy1, rfl⟩ := mem_add.1 ht
      by_cases hx1a : x1 = α
      · exact mem_union.2 (Or.inr (mem_image.2 ⟨y1, hy1, by rw [hx1a]⟩))
      · exact mem_union.2 (Or.inl (mem_erase.2 ⟨hA x1 hx1 hx1a y1 hy1, hαc x1 hx1 hx1a y1 hy1⟩))
    have hAc : Aα.card = V.card := card_image_of_injOn (fun z hz z' hz' e' => by
      have hb := hV z hz; have hb' := hV z' hz'
      have := Int.ModEq.dvd (show (α + z') % n = (α + z) % n from e'.symm)
      rw [show α + z - (α + z') = z - z' by ring] at this
      exact eq_of_dvd_of_bounds hb.1 hb.2 hb'.1 hb'.2 this)
    have hmem : (α + y) % n ∈ U0 ∩ Aα := mem_inter.2 ⟨by
      rw [e]; exact mem_erase.2 ⟨hA x hx hxa y' hy', hαc x hx hxa y' hy'⟩, mem_image.2 ⟨y, hy, rfl⟩⟩
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter U0 Aα
    have h3 : 1 ≤ (U0 ∩ Aα).card := card_pos.2 ⟨_, hmem⟩
    rw [card_erase_of_mem hα] at h2
    omega
  · -- `U₀ + V = U`: Kneser makes `U` periodic, then `V` stabilizes `U`
    exfalso
    push Not at hA
    obtain ⟨x0, hx0, hx0a, y0, hy0, e0⟩ := hA
    set U0 := U.erase α
    have hU0 : resid (U0 + V) n = U := by
      ext z; simp only [mem_resid, mem_add]
      constructor
      · rintro ⟨t, ⟨x1, hx1, y1, hy1, rfl⟩, rfl⟩
        exact hαc x1 (mem_of_mem_erase hx1) (ne_of_mem_erase hx1) y1 hy1
      · intro hz
        by_cases hza : z = α
        · exact ⟨x0 + y0, ⟨x0, mem_erase.2 ⟨hx0a, hx0⟩, y0, hy0, rfl⟩, by rw [hza, e0]⟩
        · exact ⟨z + 0, ⟨z, mem_erase.2 ⟨hza, hz⟩, 0, h0V, rfl⟩,
            by rw [add_zero, Int.emod_eq_of_lt (hU z hz).1 (hU z hz).2]⟩
    have hU0b : ∀ x ∈ U0, 0 ≤ x ∧ x < n := fun x hx => hU x (mem_of_mem_erase hx)
    obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK n U0 V hn ⟨x0, mem_erase.2 ⟨hx0a, hx0⟩⟩ ⟨0, h0V⟩ hU0b hV
    change ∀ z ∈ resid (U0 + V) n, (z + n / hk) % n ∈ resid (U0 + V) n at hkcl
    change (U0.card : ℤ) + V.card ≤ (resid (U0 + V) n).card + hk at hkK
    rw [hU0] at hkcl hkK
    rw [card_erase_of_mem hα] at hkK
    have hk2 : 2 ≤ hk := by push_cast [Nat.cast_sub (show 1 ≤ U.card by omega)] at hkK; omega
    obtain ⟨K, hKe⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hKe; omega
      · exact h'
    have hnK : n / hk = K := by rw [hKe]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hKn : K < n := by rw [hKe]; nlinarith
    -- closure under `−K`
    have hneg : ∀ z ∈ U, (z - K) % n ∈ U := by
      intro z hz
      have := closed_iter (fun x hx => hU x hx) hkcl (hk - 1).toNat z hz
      rwa [Int.toNat_of_nonneg (by omega),
        show z + (hk - 1) * K = (z - K) + n * 1 by rw [hKe]; ring, Int.add_mul_emod_self_left] at this
    -- `V` stabilizes `U`
    have hstab : ∀ x ∈ U, ∀ t ∈ V, (x + t) % n ∈ U := by
      intro x hx t ht
      by_cases hxa : x ≠ α
      · exact hαc x hx hxa t ht
      push Not at hxa
      subst hxa
      by_contra hz
      have hαK : (x + K) % n ∈ U := hkcl x hx
      have hne : (x + K) % n ≠ x := by
        intro e
        have := Int.ModEq.dvd (show x % n = (x + K) % n by
          rw [Int.emod_eq_of_lt (hU x hx).1 (hU x hx).2]; exact e.symm)
        rw [show x + K - x = K by ring] at this
        have := Int.le_of_dvd hKpos this; omega
      have h1 := hαc _ hαK hne t ht
      apply hz
      have := hneg _ h1
      rwa [show ((x + K) % n + t) % n - K = ((x + K) % n + t) % n - K by rfl,
        Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.sub_emod,
        show (x + K) % n + t - K = (x + t) + ((x + K) % n - (x + K)) by ring,
        Int.add_emod, show (x + K) % n - (x + K) = n * (-((x + K) / n)) by rw [Int.emod_def]; ring,
        Int.mul_emod_right, add_zero, Int.emod_emod_of_dvd _ (dvd_refl n)] at this
    have hsub : resid (U + V) n ⊆ U := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hz
      obtain ⟨x1, hx1, y1, hy1, rfl⟩ := mem_add.1 ht
      exact hstab x1 hx1 y1 hy1
    have := card_le_card hsub
    omega

end BridgePlan.Finite
