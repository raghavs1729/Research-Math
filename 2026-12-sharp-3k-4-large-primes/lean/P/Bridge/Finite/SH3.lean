import P.Bridge.Finite.SH2

/-!
# `lem:thshort`, two missing classes: the non-cyclic case

With `g = gcd(δ, m) ≥ 2` (so `g ≥ 3`, `m = gH`, `H ≥ 3` odd): `P` is `f` full classes modulo `g`
and `s` points of the class `c₀` of `x₀`, `1 ≤ s ≤ H − 1`; `2u + 1 = m` forces `g = 2f + 1`,
`H = 2s + 1`; `f ≥ 1` by generation. Two full classes adding to a class outside `P` would put
`2H − 1` integers of `T` into `H` classes outside `P`, at least `H − 1 ≥ 2` collisions, while at
most one class outside `P` is doubled; so `2U ⊆ U'` (`U` the full classes, `U' = U ∪ {c₀}`).
`f = 1` (`g = 3`) and `f = 2` (`g = 5`): `U'` is a progression and its position function is a height
modulo `g`; `f ≥ 3`: Kneser's theorem for `U + U` in `ℤ/g` (`TM.g2_false`).
`W.TC.two_missing`: two missing classes are impossible.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem gcd_prime_eq_one {d : ℤ} {n : ℕ} (hp : n.Prime) (h : ¬ (n : ℤ) ∣ d) : Int.gcd d n = 1 := by
  have e : Int.gcd d n = Nat.gcd d.natAbs n := by simp [Int.gcd]
  rw [e]
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right d.natAbs n) with h1 | h1
  · exact h1
  · exfalso; apply h
    have : n ∣ d.natAbs := by rw [← h1]; exact Nat.gcd_dvd_left _ _
    exact Int.ofNat_dvd_left.2 this

namespace TM

variable {m a δ x0 : ℤ} {A : Finset ℤ} (h : TM m a A δ x0)
include h

set_option maxHeartbeats 6400000 in
/-- **The non-cyclic case is impossible.** -/
theorem g2_false (hK : KneserRes) (hg1 : Int.gcd δ m ≠ 1) : False := by
  classical
  have hm0 := h.mpos
  have hPc := h.tc.Pcard
  have ha := h.tc.ha
  have hm := h.hm
  have hδ0 := h.hδ0; have hδm := h.hδm
  set P := resid A m with hP
  have hPb := h.tc.Pb
  set g : ℤ := (Int.gcd δ m : ℤ) with hgdef
  have hgm : g ∣ m := h.g_dvd_m
  have hgδ : g ∣ δ := h.g_dvd_δ
  have hgpos : 0 < g := by
    have : Int.gcd δ m ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    simp only [hgdef]; positivity
  have hg2 : 2 ≤ g := by
    have : g ≠ 1 := by simp only [hgdef]; exact_mod_cast hg1
    omega
  have hgle : g ≤ δ := Int.le_of_dvd hδ0 hgδ
  obtain ⟨H, hH⟩ := hgm
  have hHpos : 0 < H := by
    rcases lt_trichotomy H 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hH; omega
    · exact h'
  have hH2 : 2 ≤ H := by
    by_contra hc
    have : H = 1 := by omega
    rw [this, mul_one] at hH; omega
  -- `m` is odd, so `g` and `H` are odd
  have hgodd : g % 2 = 1 := by
    by_contra hc
    have : g % 2 = 0 := by omega
    obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero this
    rw [hw, mul_assoc] at hH
    omega
  have hHodd : H % 2 = 1 := by
    by_contra hc
    have : H % 2 = 0 := by omega
    obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero this
    rw [hw, mul_left_comm] at hH
    omega
  have hH3 : 3 ≤ H := by omega
  have hmH : m / g = H := by rw [hH]; exact Int.mul_ediv_cancel_left _ (by omega)
  have hcls : ∀ c, 0 ≤ c → c < g → (((Ico 0 m).filter (fun r => r % g = c)).card : ℤ) = H :=
    fun c h0 h1 => card_class hgpos hHpos hH h0 h1
  set c0 := x0 % g with hc0
  have hc0b : 0 ≤ c0 ∧ c0 < g := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hgpos⟩
  set U' := P.image (· % g) with hU'
  have hc0U : c0 ∈ U' := mem_image.2 ⟨x0, h.hx0, rfl⟩
  set U := U'.erase c0 with hU
  have hUb : ∀ c ∈ U', 0 ≤ c ∧ c < g := by
    intro c hc; obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hgpos⟩
  have hfull : ∀ c ∈ U, ∀ r, 0 ≤ r → r < m → r % g = c → r ∈ P := by
    intro c hc r h0 h1 hr
    obtain ⟨hcne, hcU'⟩ := mem_erase.1 hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hcU'
    exact h.full hx hcne h0 h1 hr
  have hU'c : (U'.card : ℤ) = U.card + 1 := by
    rw [hU, card_erase_of_mem hc0U]
    have : 1 ≤ U'.card := card_pos.2 ⟨c0, hc0U⟩
    push_cast [Nat.cast_sub this]; ring
  -- the count `|P| = f H + s`
  set P0 := P.filter (fun x => x % g = c0) with hP0
  have hPne : P.filter (fun x => ¬ x % g = c0) = (Ico 0 m).filter (fun r => r % g ∈ U) := by
    ext r; simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨hr, hrc⟩
      exact ⟨hPb r hr, mem_erase.2 ⟨hrc, mem_image.2 ⟨r, hr, rfl⟩⟩⟩
    · rintro ⟨⟨h0, h1⟩, hrU⟩
      exact ⟨hfull _ hrU r h0 h1 rfl, (mem_erase.1 hrU).1⟩
  have hfH : (((Ico 0 m).filter (fun r => r % g ∈ U)).card : ℤ) = U.card * H := by
    have this' : ∀ c ∈ U, (((Ico 0 m).filter (fun a => a % g ∈ U ∧ a % g = c)).card : ℤ) = H := by
      intro c hc
      have e : (Ico 0 m).filter (fun r => r % g ∈ U ∧ r % g = c) =
          (Ico 0 m).filter (fun r => r % g = c) := by
        apply filter_congr; intro r _
        constructor
        · exact fun h' => h'.2
        · intro h'; exact ⟨h' ▸ hc, h'⟩
      rw [e]; exact hcls c (hUb c (mem_of_mem_erase hc)).1 (hUb c (mem_of_mem_erase hc)).2
    rw [card_eq_sum_card_fiberwise (s := (Ico 0 m).filter (fun r => r % g ∈ U)) (f := (· % g))
      (t := U) (fun r hr => (mem_filter.1 hr).2)]
    simp only [filter_filter, Nat.cast_sum]
    rw [sum_congr rfl this', sum_const, nsmul_eq_mul]
  have hsplit := card_filter_add_card_filter_not (s := P) (p := fun x => x % g = c0)
  rw [hPne] at hsplit
  have hs1 : 1 ≤ P0.card := card_pos.2 ⟨x0, mem_filter.2 ⟨h.hx0, rfl⟩⟩
  have hsH : (P0.card : ℤ) ≤ H - 1 := by
    have hsub : P0 ⊆ ((Ico 0 m).filter (fun r => r % g = c0)).erase ((x0 + δ) % m) := by
      intro x hx
      obtain ⟨hxP, hxc⟩ := mem_filter.1 hx
      refine mem_erase.2 ⟨fun e => h.hx0δ (e ▸ hxP), mem_filter.2 ⟨mem_Ico.2 (hPb x hxP), hxc⟩⟩
    have hmem : (x0 + δ) % m ∈ (Ico 0 m).filter (fun r => r % g = c0) := by
      refine mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm0⟩, ?_⟩
      have := h.mod_g x0 1
      rw [one_mul] at this; exact this
    have := card_le_card hsub
    rw [card_erase_of_mem hmem] at this
    have := hcls c0 hc0b.1 hc0b.2
    omega
  set f : ℤ := (U.card : ℤ) with hfdef
  set s : ℤ := (P0.card : ℤ) with hsdef
  have hPfs : (a - 1 : ℤ) = f * H + s := by
    have h7 : P0.card + ((Ico 0 m).filter (fun r => r % g ∈ U)).card = P.card := hsplit
    have h8 : (P0.card : ℤ) + (((Ico 0 m).filter (fun r => r % g ∈ U)).card : ℤ) = P.card := by
      exact_mod_cast h7
    omega
  have hgf : g = 2 * f + 1 := by
    have e1 : (g - 2 * f) * H = 2 * s + 1 := by linear_combination (-1 : ℤ) * hH + hm + 2 * hPfs
    rcases lt_trichotomy (g - 2 * f) 1 with h' | h' | h'
    · have : (g - 2 * f) * H ≤ 0 := by nlinarith
      omega
    · omega
    · have : 2 * H ≤ (g - 2 * f) * H := by nlinarith
      omega
  -- `f ≥ 1`
  have hf1 : 1 ≤ f := by
    by_contra hc
    have hU0 : U = ∅ := by
      rw [← card_eq_zero]; omega
    have h0P : (0 : ℤ) ∈ P := (h.tc.memP).2 ⟨h.tc.h0, by omega⟩
    apply h.tc.subP g hg2 ⟨H, hH⟩
    intro x hx
    have hxU' : x % g ∈ U' := mem_image.2 ⟨x, hx, rfl⟩
    have h0U' : (0 : ℤ) % g ∈ U' := mem_image.2 ⟨0, h0P, rfl⟩
    by_contra hx0
    have hxc : x % g = c0 := by
      by_contra hne; have : x % g ∈ U := mem_erase.2 ⟨hne, hxU'⟩; rw [hU0] at this; simp at this
    have h0c : (0 : ℤ) % g = c0 := by
      by_contra hne; have : (0 : ℤ) % g ∈ U := mem_erase.2 ⟨hne, h0U'⟩
      rw [hU0] at this; simp at this
    simp at h0c
    omega
  -- `2U ⊆ U'`
  have hcnt := h.tc.count
  have hkn := h.tc.kneser hK
  have h2U : ∀ X ∈ U, ∀ Y ∈ U, (X + Y) % g ∈ U' := by
    intro X hX Y hY
    by_contra hZ
    have hXb := hUb X (mem_of_mem_erase hX); have hYb := hUb Y (mem_of_mem_erase hY)
    set S := (range (2 * H - 1).toNat).image (fun k : ℕ => X + Y + k * g) with hS
    have hSc : (S.card : ℤ) = 2 * H - 1 := by
      rw [hS, card_image_of_injective, card_range, Int.toNat_of_nonneg (by omega)]
      intro i j e; simp only at e
      have : (i : ℤ) * g = j * g := by linarith
      exact_mod_cast mul_right_cancel₀ (show g ≠ 0 by omega) this
    have hSsub : S ⊆ A + A := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      rw [mem_range] at hk
      set i : ℕ := min k (H - 1).toNat
      have hi : (i : ℤ) ≤ H - 1 := by
        have := min_le_right k (H - 1).toNat; omega
      have hik : i ≤ k := min_le_left _ _
      have hj : ((k - i : ℕ) : ℤ) ≤ H - 1 := by
        rw [Nat.cast_sub hik]
        rcases le_total k (H - 1).toNat with h' | h'
        · have : i = k := min_eq_left h'
          rw [this]; omega
        · have : i = (H - 1).toNat := min_eq_right h'
          rw [this]; omega
      have hxm : X + i * g < m := by rw [hH]; nlinarith
      have hym : Y + ((k - i : ℕ) : ℤ) * g < m := by rw [hH]; nlinarith
      have hig : (0 : ℤ) ≤ i * g := by positivity
      have hjg : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ) * g := by positivity
      have hxP : X + i * g ∈ P := hfull X hX _ (by omega) hxm (by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hXb.1 hXb.2])
      have hyP : Y + ((k - i : ℕ) : ℤ) * g ∈ P := hfull Y hY _ (by omega) hym (by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hYb.1 hYb.2])
      have hxA := ((h.tc.memP).1 hxP).1
      have hyA := ((h.tc.memP).1 hyP).1
      have := add_mem_add hxA hyA
      rwa [show X + i * g + (Y + ((k - i : ℕ) : ℤ) * g) = X + Y + (k : ℤ) * g by
        rw [Nat.cast_sub hik]; ring] at this
    have hout : ∀ t ∈ S, t % m ∉ P := by
      intro t ht htP
      obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      apply hZ
      have : ((X + Y + k * g) % m) % g = (X + Y) % g := by
        rw [Int.emod_emod_of_dvd _ ⟨H, hH⟩, Int.add_mul_emod_self_right]
      rw [← this]; exact mem_image.2 ⟨_, htP, rfl⟩
    have himg : S.image (· % m) ⊆ (Ico 0 m).filter (fun r => r % g = (X + Y) % g) := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      refine mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm0⟩, ?_⟩
      rw [Int.emod_emod_of_dvd _ ⟨H, hH⟩, Int.add_mul_emod_self_right]
    have hic := card_le_card himg
    have hcl := hcls ((X + Y) % g) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hgpos)
    have hb : (S.card : ℤ) - (S.image (· % m)).card ≤ betaR (A + A) m P := beta_ge' hSsub hout
    have hic' : ((S.image (· % m)).card : ℤ) ≤ H := by
      have : ((S.image (· % m)).card : ℤ) ≤
          (((Ico 0 m).filter (fun r => r % g = (X + Y) % g)).card : ℤ) := by exact_mod_cast hic
      omega
    have hcnt' : ((resid (A + A) m).card : ℤ) + betaR (A + A) m P ≤ 2 * a - 2 := hcnt
    have hβ1 : betaR (A + A) m P ≤ 1 := by omega
    omega
  -- the cases
  have hresA : resid A g = U' := by
    rw [hU', ← resid_resid A ⟨H, hH⟩]; rfl
  rcases (show f = 1 ∨ f = 2 ∨ 3 ≤ f by omega) with hf | hf | hf
  · -- `g = 3`
    have hg3 : g = 3 := by omega
    obtain ⟨c1, hc1U⟩ : U.Nonempty := card_pos.1 (by omega)
    have hc1U' := mem_of_mem_erase hc1U
    have hc1ne := (mem_erase.1 hc1U).1
    have hc1b := hUb c1 hc1U'
    have hU'eq : ∀ w ∈ U', w = c1 ∨ w = c0 := by
      intro w hw
      by_cases hwc : w = c0
      · exact Or.inr hwc
      · left
        have hwU : w ∈ U := mem_erase.2 ⟨hwc, hw⟩
        have : U.card = 1 := by omega
        obtain ⟨z, hz⟩ := card_eq_one.1 this
        rw [hz] at hwU hc1U
        rw [mem_singleton.1 hwU, mem_singleton.1 hc1U]
    refine h.tc.noRes hgpos ⟨H, hH⟩ ?_
    rw [hresA]
    refine ap_height (b := c1) (d := c0 - c1) (L := 2) hgpos le_rfl (by omega)
      (by rw [hg3]; exact_mod_cast gcd_prime_eq_one (n := 3) Nat.prime_three (by push_cast; omega))
      (fun w hw => ?_) ⟨c1, hc1U', rfl⟩ ⟨c0, hc0U, by ring_nf⟩
    rcases hU'eq w hw with rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by push_cast; ring_nf⟩
  · -- `g = 5`
    have hg5 : g = 5 := by omega
    have : U.card = 2 := by omega
    obtain ⟨x1, x2, hx12, hUe⟩ := card_eq_two.1 this
    have hx1U : x1 ∈ U := by rw [hUe]; simp
    have hx2U : x2 ∈ U := by rw [hUe]; simp
    have hx1b := hUb x1 (mem_of_mem_erase hx1U)
    have hx2b := hUb x2 (mem_of_mem_erase hx2U)
    have m11 := h2U x1 hx1U x1 hx1U
    have m12 := h2U x1 hx1U x2 hx2U
    have m22 := h2U x2 hx2U x2 hx2U
    have hsub3 : ({(x1 + x1) % g, (x1 + x2) % g, (x2 + x2) % g} : Finset ℤ) ⊆ U' := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({(x1 + x1) % g, (x1 + x2) % g, (x2 + x2) % g} : Finset ℤ).card = 3 := by
      rw [hg5]
      rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
    have hU'eq := eq_of_subset_of_card_le hsub3 (by rw [hc3]; omega)
    refine h.tc.noRes hgpos ⟨H, hH⟩ ?_
    rw [hresA]
    refine ap_height (b := x1 + x1) (d := x2 - x1) (L := 3) hgpos (by norm_num) (by omega)
      (by rw [hg5]; exact_mod_cast gcd_prime_eq_one (n := 5) Nat.prime_five (by push_cast; omega))
      (fun w hw => ?_) ⟨(x1 + x1) % g, m11, by rw [Int.emod_emod_of_dvd _ (dvd_refl g)]⟩
      ⟨(x1 + x2) % g, m12, by rw [Int.emod_emod_of_dvd _ (dvd_refl g)]; ring_nf⟩
    rw [← hU'eq] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by norm_num, by rw [Int.emod_emod_of_dvd _ (dvd_refl g)]; simp⟩
    · exact ⟨1, by norm_num, by rw [Int.emod_emod_of_dvd _ (dvd_refl g)]; push_cast; ring_nf⟩
    · exact ⟨2, by norm_num, by rw [Int.emod_emod_of_dvd _ (dvd_refl g)]; push_cast; ring_nf⟩
  · -- Kneser in `ℤ/g`
    obtain ⟨c1, hc1U⟩ : U.Nonempty := card_pos.1 (by omega)
    have hUb' : ∀ x ∈ U, 0 ≤ x ∧ x < g := fun x hx => hUb x (mem_of_mem_erase hx)
    obtain ⟨hk, hk0, hkg, hkS, -, hkK⟩ := hK g U U hgpos ⟨c1, hc1U⟩ ⟨c1, hc1U⟩ hUb' hUb'
    set S2 := (U + U).image (· % g) with hS2
    have hS2U' : S2 ⊆ U' := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
      exact h2U x hx y hy
    have hS2c := card_le_card hS2U'
    have hS2pos : 0 < S2.card := card_pos.2 ⟨(c1 + c1) % g, mem_image.2 ⟨c1 + c1,
      add_mem_add hc1U hc1U, rfl⟩⟩
    obtain ⟨t, ht⟩ := hkS
    have ht1 : 1 ≤ t := by
      by_contra hc
      have : hk * t ≤ 0 := by nlinarith
      omega
    obtain ⟨w, hw⟩ := hkg
    rcases (show t = 1 ∨ 2 ≤ t by omega) with ht' | ht'
    · rw [ht', mul_one] at ht
      -- `hk = |S2| ∈ {f, f + 1}` divides `2f + 1`
      have hk1 : hk ∣ 1 := by
        rcases (show hk = f ∨ hk = f + 1 by omega) with e | e
        · have : (1 : ℤ) = g - 2 * hk := by omega
          rw [this]; exact dvd_sub ⟨w, hw⟩ (dvd_mul_left _ _)
        · have : (1 : ℤ) = 2 * hk - g := by omega
          rw [this]; exact dvd_sub (dvd_mul_left _ _) ⟨w, hw⟩
      have := Int.eq_one_of_dvd_one hk0.le hk1
      omega
    · have : 2 * hk ≤ hk * t := by nlinarith
      have hk2 : hk = 2 := by omega
      have hf3 : f = 3 := by omega
      rw [hk2, hgf, hf3] at hw
      omega

end TM

/-- **Two missing classes are impossible** (`m = 2a − 1`). -/
theorem W.TC.two_missing {m a : ℤ} {A : Finset ℤ} (h : W.TC m a A) (hK : KneserRes)
    (hm : m = 2 * a - 1) {q q' : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hq'0 : 0 ≤ q') (hq'm : q' < m)
    (hne : q ≠ q') (hqD : q ∉ resid (A + A) m) (hq'D : q' ∉ resid (A + A) m) : False := by
  obtain ⟨δ, x0, hT⟩ := h.two_data hK hm hq0 hqm hq'0 hq'm hne hqD hq'D
  by_cases hg : Int.gcd δ m = 1
  · exact hT.g1_false hg
  · exact hT.g2_false hK hg

end BridgePlan.Finite
