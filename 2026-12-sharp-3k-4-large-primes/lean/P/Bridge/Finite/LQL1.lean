import P.Bridge.Finite.LCS1

/-!
# The quotient lemma: progressions inside a cycle

For `g = gcd(d, n)`, `n = g L`, the `d`-cycles of `ℤ/n` are the classes modulo `g`, each of length
`L`. `ap_index_g`: in a set of one class with a unique `d`-end `s`, every point is `s − i d` with
`i < |X|`, where `i = ((s − x)/g) d₁' mod L`, `d₁'` an inverse of `d/g` modulo `L`. `pos_res_g`: two
such progressions (classes of `X` and of `Y` arbitrary) carry position heights when
`|X| + |Y| ≤ L + 1`. `res_pull`: heights modulo `g ∣ n` pull back. `alpha_res`: a point all of whose
sums are new gets its own height.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem exdiv {x s g : ℤ} (hg : 0 < g) (h : x % g = s % g) : ∃ k, s - x = g * k ∧ (s - x) / g = k := by
  have : g ∣ s - x := Int.ModEq.dvd h
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk, by rw [hk]; exact Int.mul_ediv_cancel_left _ hg.ne'⟩

theorem cop_dvd {L d1 d1' u : ℤ} (hd : (d1 * d1') % L = 1 % L) (h : L ∣ u * d1) : L ∣ u := by
  have h1 : L ∣ d1 * d1' - 1 := Int.ModEq.dvd hd.symm
  have h2 : L ∣ u * d1 * d1' := dvd_mul_of_dvd_left h d1'
  have : u = u * d1 * d1' - u * (d1 * d1' - 1) := by ring
  rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_right h1 u)

theorem div_cancel_g {n g L u v : ℤ} (hg : 0 < g) (hL : n = g * L) (h : n ∣ g * u - g * v) :
    L ∣ u - v := by
  rw [hL, show g * u - g * v = g * (u - v) by ring] at h
  exact (mul_dvd_mul_iff_left hg.ne').1 h

/-- Generalized index along a `d`-progression inside one class modulo `g = gcd(d, n)`. -/
theorem ap_index_g {X : Finset ℤ} {n d g L d1' s : ℤ} (hn : 0 < n) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n)
    (hg0 : 0 < g) (hgd : g ∣ d) (hL : n = g * L) (hd1 : (d / g * d1') % L = 1 % L)
    (hcls : ∀ x ∈ X, x % g = s % g) (hs : ∀ e ∈ cends X n d, e = s) {x : ℤ} (hx : x ∈ X) :
    ((s - x) / g * d1') % L < X.card := by
  have hLpos : 0 < L := by
    rcases lt_trichotomy L 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hL; omega
    · exact h'
  obtain ⟨d1, hd1e⟩ := hgd
  have hd1q : d / g = d1 := by rw [hd1e]; exact Int.mul_ediv_cancel_left _ hg0.ne'
  rw [hd1q] at hd1
  obtain ⟨k, hk, hkq⟩ := exdiv hg0 (hcls x hx)
  rw [hkq]
  set i := (k * d1') % L with hi
  have hi0 : 0 ≤ i := Int.emod_nonneg _ hLpos.ne'
  have hin : i < L := Int.emod_lt_of_pos _ hLpos
  -- `L ∣ u·d₁` from `n ∣ u·d`
  have hdivL : ∀ u : ℤ, n ∣ u * d → L ∣ u := by
    intro u hu
    apply cop_dvd hd1
    rw [hd1e, show u * (g * d1) = g * (u * d1) - g * 0 by ring] at hu
    have := div_cancel_g hg0 hL hu
    simpa using this
  -- `x + i d ≡ s`
  have hxs : (x + i * d) % n = s % n := by
    have e1 : i * d1 ≡ k [ZMOD L] := by
      have : i * d1 ≡ k * d1' * d1 [ZMOD L] := (Int.mod_modEq _ L).mul_right d1
      refine this.trans ?_
      have h2 : k * d1' * d1 = k * (d1 * d1') := by ring
      rw [h2]
      have : k * (d1 * d1') ≡ k * 1 [ZMOD L] := Int.ModEq.mul_left k hd1
      simpa using this
    have e2 : n ∣ g * k - g * (i * d1) := by
      have := Int.ModEq.dvd e1
      rw [hL, show g * k - g * (i * d1) = g * (k - i * d1) by ring]
      exact mul_dvd_mul_left g this
    have : x + i * d = s - (g * k - g * (i * d1)) := by rw [hd1e]; linarith
    rw [this]
    exact (Int.emod_emod_of_dvd _ (dvd_refl n)).symm.trans (by
      rw [Int.sub_emod, Int.emod_eq_zero_of_dvd e2, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl n),
        Int.emod_emod_of_dvd _ (dvd_refl n)])
  have hall : ∀ j : ℕ, (j : ℤ) ≤ i → (x + j * d) % n ∈ X := by
    intro j hj
    by_contra hc
    obtain ⟨i0, hi0j, he⟩ := orbit_end hn hX j x hx hc
    have e := hs _ he
    have hs0 := hX _ (mem_filter.1 he).1
    have : n ∣ (i - i0) * d := by
      have h1 : (x + i0 * d) % n = (x + i * d) % n := by
        rw [hxs, e, Int.emod_eq_of_lt (by rw [← e]; exact hs0.1) (by rw [← e]; exact hs0.2)]
      have := Int.ModEq.dvd h1
      rw [show x + i * d - (x + i0 * d) = (i - i0) * d by ring] at this; exact this
    obtain ⟨q, hq⟩ := hdivL _ this
    have hi0' : (i0 : ℤ) < j := by exact_mod_cast hi0j
    have : q = 0 := by
      rcases lt_trichotomy q 0 with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    rw [this, mul_zero] at hq
    omega
  have hsub : (range (i.toNat + 1)).image (fun j : ℕ => (x + j * d) % n) ⊆ X := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
    exact hall j (by rw [mem_range] at hj; omega)
  have hinj : Set.InjOn (fun j : ℕ => (x + j * d) % n) (range (i.toNat + 1) : Set ℕ) := by
    intro j hj j' hj' e
    simp only [coe_range, Set.mem_Iio] at hj hj'
    have := Int.ModEq.dvd (show (x + j' * d) % n = (x + j * d) % n from e.symm)
    rw [show x + j * d - (x + j' * d) = (j - j' : ℤ) * d by ring] at this
    obtain ⟨q, hq⟩ := hdivL _ this
    have hj1 : (j : ℤ) ≤ i := by omega
    have hj2 : (j' : ℤ) ≤ i := by omega
    have hj3 : (0 : ℤ) ≤ j := by positivity
    have hj4 : (0 : ℤ) ≤ j' := by positivity
    have : q = 0 := by
      rcases lt_trichotomy q 0 with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    rw [this, mul_zero, sub_eq_zero] at hq
    exact_mod_cast hq
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

/-- Position heights for two progressions of a common difference inside cycles. -/
theorem pos_res_g {X Y : Finset ℤ} {n g L d1 d1' sX sY : ℤ} (hg0 : 0 < g) (hL : n = g * L)
    (hd1 : (d1 * d1') % L = 1 % L) (hXc : ∀ x ∈ X, x % g = sX % g) (hYc : ∀ y ∈ Y, y % g = sY % g)
    (hXi : ∀ x ∈ X, ((sX - x) / g * d1') % L < X.card)
    (hYi : ∀ y ∈ Y, ((sY - y) / g * d1') % L < Y.card)
    (hc : (X.card : ℤ) + Y.card ≤ L + 1) (hX2 : 2 ≤ X.card) (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) :
    ResHeight n X Y := by
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < X.card by omega)
    have := hXb x hx; omega
  have hLpos : 0 < L := by
    rcases lt_trichotomy L 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hL; omega
    · exact h'
  refine ⟨fun x => ((((sX - x) / g * d1') % L : ℤ) : ℚ), fun y => ((((sY - y) / g * d1') % L : ℤ) : ℚ),
    ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    obtain ⟨a, ha, haq⟩ := exdiv hg0 (hXc x hx)
    obtain ⟨a', ha', haq'⟩ := exdiv hg0 (hXc x' hx')
    obtain ⟨b, hb, hbq⟩ := exdiv hg0 (hYc y hy)
    obtain ⟨b', hb', hbq'⟩ := exdiv hg0 (hYc y' hy')
    have b1 := hXi x hx; have b2 := hYi y hy; have b3 := hXi x' hx'; have b4 := hYi y' hy'
    rw [haq] at b1; rw [hbq] at b2; rw [haq'] at b3; rw [hbq'] at b4
    simp only [haq, haq', hbq, hbq']
    have hdiv : L ∣ (a' + b') - (a + b) := by
      have h0 : n ∣ (x' + y') - (x + y) := Int.ModEq.dvd e
      have : n ∣ g * (a' + b') - g * (a + b) := by
        rw [show g * (a' + b') - g * (a + b) = -((x' + y') - (x + y)) by linarith, dvd_neg]
        exact h0
      exact div_cancel_g hg0 hL this
    have h4 : (a * d1') % L + (b * d1') % L ≡ (a' * d1') % L + (b' * d1') % L [ZMOD L] := by
      have e1 : (a * d1') % L + (b * d1') % L ≡ (a + b) * d1' [ZMOD L] := by
        have := (Int.mod_modEq (a * d1') L).add (Int.mod_modEq (b * d1') L)
        rwa [show a * d1' + b * d1' = (a + b) * d1' by ring] at this
      have e2 : (a' * d1') % L + (b' * d1') % L ≡ (a' + b') * d1' [ZMOD L] := by
        have := (Int.mod_modEq (a' * d1') L).add (Int.mod_modEq (b' * d1') L)
        rwa [show a' * d1' + b' * d1' = (a' + b') * d1' by ring] at this
      have e3 : (a + b) * d1' ≡ (a' + b') * d1' [ZMOD L] :=
        ((Int.modEq_iff_dvd).2 hdiv).mul_right d1'
      exact (e1.trans e3).trans e2.symm
    have p1 := Int.emod_nonneg (a * d1') hLpos.ne'
    have p2 := Int.emod_nonneg (b * d1') hLpos.ne'
    have p3 := Int.emod_nonneg (a' * d1') hLpos.ne'
    have p4 := Int.emod_nonneg (b' * d1') hLpos.ne'
    have := eq_of_dvd_of_bounds (m := L) (by omega) (by omega) (by omega) (by omega)
      (Int.ModEq.dvd h4.symm)
    exact_mod_cast this
  · left
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (show 1 < X.card by omega)
    refine ⟨x, hx, x', hx', fun e => hne ?_⟩
    obtain ⟨a, ha, haq⟩ := exdiv hg0 (hXc x hx)
    obtain ⟨a', ha', haq'⟩ := exdiv hg0 (hXc x' hx')
    simp only [haq, haq'] at e
    have e' : (a * d1') % L = (a' * d1') % L := by exact_mod_cast e
    have h1 : a * d1' * d1 ≡ a' * d1' * d1 [ZMOD L] := Int.ModEq.mul_right d1 e'
    have h2 : a ≡ a' [ZMOD L] := by
      have c1 : a * d1' * d1 ≡ a * 1 [ZMOD L] := by
        rw [show a * d1' * d1 = a * (d1 * d1') by ring]
        exact (show d1 * d1' ≡ 1 [ZMOD L] from hd1).mul_left _
      have c2 : a' * d1' * d1 ≡ a' * 1 [ZMOD L] := by
        rw [show a' * d1' * d1 = a' * (d1 * d1') by ring]
        exact (show d1 * d1' ≡ 1 [ZMOD L] from hd1).mul_left _
      simpa using (c1.symm.trans h1).trans c2
    have := Int.ModEq.dvd h2
    have hn' : n ∣ x - x' := by
      rw [hL, show x - x' = g * (a' - a) by linarith]; exact mul_dvd_mul_left g this
    have hxb := hXb x hx; have hxb' := hXb x' hx'
    exact eq_of_dvd_of_bounds hxb.1 hxb.2 hxb'.1 hxb'.2 hn'

/-- Heights modulo a divisor pull back. -/
theorem res_pull {U V : Finset ℤ} {n g : ℤ} (hgn : g ∣ n) (h : ResHeight g (resid U g) (resid V g)) :
    ResHeight n U V := by
  obtain ⟨f, f', hff, hnc⟩ := h
  refine ⟨fun x => f (x % g), fun y => f' (y % g), fun x hx x' hx' y hy y' hy' e => ?_, ?_⟩
  · apply hff _ (mem_resid.2 ⟨x, hx, rfl⟩) _ (mem_resid.2 ⟨x', hx', rfl⟩) _ (mem_resid.2 ⟨y, hy, rfl⟩) _
      (mem_resid.2 ⟨y', hy', rfl⟩)
    rw [← Int.add_emod, ← Int.add_emod, ← Int.emod_emod_of_dvd (x + y) hgn, e,
      Int.emod_emod_of_dvd _ hgn]
  · rcases hnc with ⟨X, hX, X', hX', hne⟩ | ⟨Y, hY, Y', hY', hne⟩
    · obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
      obtain ⟨x', hx', rfl⟩ := mem_resid.1 hX'
      exact Or.inl ⟨x, hx, x', hx', hne⟩
    · obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
      obtain ⟨y', hy', rfl⟩ := mem_resid.1 hY'
      exact Or.inr ⟨y, hy, y', hy', hne⟩

/-- A point whose sums are all new gets its own height. -/
theorem alpha_res {U V : Finset ℤ} {n α : ℤ} (hα : α ∈ U) (hU2 : 2 ≤ U.card)
    (hnew : ∀ x ∈ U, x ≠ α → ∀ y ∈ V, ∀ y' ∈ V, (α + y) % n ≠ (x + y') % n) : ResHeight n U V := by
  classical
  refine ⟨fun x => if x = α then 1 else 0, fun _ => 0, fun x hx x' hx' y hy y' hy' e => ?_, Or.inl ?_⟩
  · by_cases h1 : x = α <;> by_cases h2 : x' = α
    · simp [h1, h2]
    · exact absurd (by rw [← h1]; exact e) (hnew x' hx' h2 y hy y' hy')
    · exact absurd (by rw [← h2]; exact e.symm) (hnew x hx h1 y' hy' y hy)
    · simp [h1, h2]
  · obtain ⟨x, hx, hxa⟩ := exists_mem_ne (show 1 < U.card by omega) α
    exact ⟨α, hα, x, hx, by simp [hxa]⟩

/-- Adding `{0, h}` adds one point per `h`-end. -/
theorem card_two_point {U : Finset ℤ} {n h : ℤ} (hn : 0 < n) (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n) :
    ((resid (U + {0, h}) n).card : ℤ) = U.card + (cends U n h).card := by
  have e : resid (U + {0, h}) n = U ∪ (cends U n h).image (fun x => (x + h) % n) := by
    ext z; simp only [mem_resid, mem_union, mem_image, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      rcases hy with hy | hy
      · left; rw [hy, add_zero, Int.emod_eq_of_lt (hU x hx).1 (hU x hx).2]; exact hx
      · rw [hy]
        by_cases hxh : (x + h) % n ∈ U
        · left; exact hxh
        · right; exact ⟨x, mem_filter.2 ⟨hx, hxh⟩, rfl⟩
    · rintro (hz | ⟨x, hx, rfl⟩)
      · exact ⟨z + 0, ⟨z, hz, 0, Or.inl rfl, rfl⟩, by rw [add_zero, Int.emod_eq_of_lt (hU z hz).1 (hU z hz).2]⟩
      · exact ⟨x + h, ⟨x, (mem_filter.1 hx).1, h, Or.inr rfl, rfl⟩, rfl⟩
  have hdisj : Disjoint U ((cends U n h).image (fun x => (x + h) % n)) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz'
    exact (mem_filter.1 hx).2 hz
  have hinj : Set.InjOn (fun x => (x + h) % n) (cends U n h : Set ℤ) := by
    intro x hx x' hx' e
    have hb := hU x (mem_filter.1 hx).1; have hb' := hU x' (mem_filter.1 hx').1
    have := Int.ModEq.dvd (show (x' + h) % n = (x + h) % n from e.symm)
    rw [show x + h - (x' + h) = x - x' by ring] at this
    exact eq_of_dvd_of_bounds hb.1 hb.2 hb'.1 hb'.2 this
  rw [e, card_union_of_disjoint hdisj, card_image_of_injOn hinj]; push_cast; ring

end BridgePlan.Finite
