import P.Bridge.Finite.E3Basic
import P.Bridge.Finite.Cosets

/-!
# Lemma E3, both `q, q'` odd, `k = 2` (`Λ + m/2 = Λ`)

`U = Λ mod a` has `n = a/2 ≥ 5` classes; `F, G₀` (the `n − 1` full classes of `P`, of `Q`) have
`F + G₀ ⊆ U`; the sumset `S = U + U mod a` has exactly `a − 1` classes (each class of `S` other than
`ᾱ + β̄` has both lifts in `D`, and `|D| = 2a − 2`). Kneser's theorem in `ℤ/a` for `(F, G₀)` then gives
either `n − 1 ∣ 2n` or `U`, hence `S`, closed under `+2`, so `n ∣ |S| = 2n − 1`: both impossible.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Kneser's theorem in `ℤ/n`, residue form (see `E3Odd.lean` for its use; proved as
`Finset.add_kneser`). -/
def KneserRes : Prop :=
  ∀ (n : ℤ) (s t : Finset ℤ), 0 < n → s.Nonempty → t.Nonempty →
    (∀ x ∈ s, 0 ≤ x ∧ x < n) → (∀ y ∈ t, 0 ≤ y ∧ y < n) →
    ∃ hk : ℤ, 0 < hk ∧ hk ∣ n ∧ hk ∣ ((s + t).image (· % n)).card ∧
      (∀ z ∈ (s + t).image (· % n), (z + n / hk) % n ∈ (s + t).image (· % n)) ∧
      (s.card : ℤ) + t.card ≤ ((s + t).image (· % n)).card + hk

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

/-- A residue with two representatives in `T` lies in `Λ`. -/
theorem two_reps {t : ℤ} (ht : t ∈ W.erase α + W.erase β) (ht' : t + m ∈ W.erase α + W.erase β) :
    t % m ∈ W := by
  have hm0 := h.mpos
  have htb : 0 ≤ t ∧ t ≤ m := by
    obtain ⟨u, hu, v, hv, e⟩ := mem_add.1 ht'
    obtain ⟨u', hu', v', hv', rfl⟩ := mem_add.1 ht
    have := h.mem_le (mem_erase.1 hu).2; have := h.mem_le (mem_erase.1 hv).2
    have := h.mem_le (mem_erase.1 hu').2; have := h.mem_le (mem_erase.1 hv').2
    constructor <;> omega
  rcases (show t = 0 ∨ t = m ∨ (1 ≤ t ∧ t ≤ m - 1) by omega) with e | e | e
  · rw [e, Int.zero_emod]; exact h.h0
  · rw [e, Int.emod_self]; exact h.h0
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    by_contra hc; exact h.nodup t e.1 e.2 hc ⟨ht, ht'⟩

/-- Residues of `D` are sums of residues of `Λ`. -/
theorem D_sum {s : ℤ} (hs : s ∈ resid (W.erase α + W.erase β) m) :
    ∃ x ∈ W.erase m, ∃ y ∈ W.erase m, (x + y) % m = s := by
  have hm0 := h.mpos
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
  have hu' := (mem_erase.1 hu).2; have hv' := (mem_erase.1 hv).2
  have hres : ∀ w ∈ W, w % m ∈ W.erase m := by
    intro w hw
    have := h.mem_le hw
    rcases lt_or_eq_of_le this.2 with e | e
    · rw [Int.emod_eq_of_lt this.1 e]; exact mem_erase.2 ⟨by omega, hw⟩
    · rw [e, Int.emod_self]; exact mem_erase.2 ⟨by omega, h.h0⟩
  exact ⟨u % m, hres u hu', v % m, hres v hv', by rw [← Int.add_emod]⟩

theorem half (hK : KneserRes) (a : ℤ) (hma : m = 2 * a)
    (hcl : ∀ i : ℤ, ∀ v ∈ W.erase m, (v + i * a) % m ∈ W.erase m) : False := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm := h.hm; have hm0 := h.mpos
  have hα1 := h.α1; have hα2 := h.α2; have hβ1 := h.β1; have hβ2 := h.β2
  have hD := h.hD
  set L := W.erase m with hL
  set D := resid (W.erase α + W.erase β) m with hDdef
  have ha0 : 0 < a := by omega
  have ham : a ∣ m := ⟨2, by omega⟩
  have mod_mem : ∀ v ∈ L, v % a ∈ L := by
    intro v hv
    have := hcl (-(v / a)) v hv
    rwa [show v + -(v / a) * a = v % a by rw [Int.emod_def]; ring,
      Int.emod_eq_of_lt (Int.emod_nonneg _ ha0.ne') (by have := Int.emod_lt_of_pos v ha0; omega)]
      at this
  have up_mem : ∀ u ∈ L, u < a → u + a ∈ L := by
    intro u hu hua
    have := hcl 1 u hu
    rwa [one_mul, Int.emod_eq_of_lt (by have := hLb u hu; omega) (by omega)] at this
  have hcard := card_closed ha0 ham hm0 hLb hcl
  set U := L.filter (· < a) with hU
  have hUL : ∀ u ∈ U, u ∈ L ∧ 0 ≤ u ∧ u < a := fun u hu => by
    rw [hU, mem_filter] at hu; exact ⟨hu.1, (hLb u hu.1).1, hu.2⟩
  have hcU : 2 * (U.card : ℤ) = a := by
    rw [show m / a = 2 by rw [hma]; exact Int.mul_ediv_cancel _ ha0.ne'] at hcard
    omega
  set n := (U.card : ℤ) with hn
  have hn5 : 5 ≤ n := by omega
  -- the classes of `α` and `β`
  have hαL : α ∈ L := mem_erase.2 ⟨by omega, h.αW⟩
  have hβL : β ∈ L := mem_erase.2 ⟨by omega, h.βW⟩
  have hαU : α % a ∈ U := mem_filter.2 ⟨mod_mem α hαL, Int.emod_lt_of_pos _ ha0⟩
  have hβU : β % a ∈ U := mem_filter.2 ⟨mod_mem β hβL, Int.emod_lt_of_pos _ ha0⟩
  have memA : ∀ x ∈ U, x ≠ α % a → x ∈ W.erase α ∧ x + a ∈ W.erase α := by
    intro x hx hxα
    obtain ⟨hxL, hx0, hxa⟩ := hUL x hx
    have hxa' := up_mem x hxL hxa
    refine ⟨mem_erase.2 ⟨fun e => hxα ?_, (mem_erase.1 hxL).2⟩,
      mem_erase.2 ⟨fun e => hxα ?_, (mem_erase.1 hxa').2⟩⟩
    · rw [← e, Int.emod_eq_of_lt hx0 hxa]
    · rw [← e, Int.add_emod_right, Int.emod_eq_of_lt hx0 hxa]
  have memB : ∀ y ∈ U, y ≠ β % a → y ∈ W.erase β ∧ y + a ∈ W.erase β := by
    intro y hy hyβ
    obtain ⟨hyL, hy0, hya⟩ := hUL y hy
    have hya' := up_mem y hyL hya
    refine ⟨mem_erase.2 ⟨fun e => hyβ ?_, (mem_erase.1 hyL).2⟩,
      mem_erase.2 ⟨fun e => hyβ ?_, (mem_erase.1 hya').2⟩⟩
    · rw [← e, Int.emod_eq_of_lt hy0 hya]
    · rw [← e, Int.add_emod_right, Int.emod_eq_of_lt hy0 hya]
  -- `F + G₀ ⊆ U`
  set F := U.erase (α % a)
  set G := U.erase (β % a)
  have hcF : (F.card : ℤ) = n - 1 := by rw [card_erase_of_mem hαU]; have := card_pos.2 ⟨_, hαU⟩; omega
  have hcG : (G.card : ℤ) = n - 1 := by rw [card_erase_of_mem hβU]; have := card_pos.2 ⟨_, hβU⟩; omega
  have hFG : (F + G).image (· % a) ⊆ U := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    obtain ⟨hxα, hxU⟩ := mem_erase.1 hx
    obtain ⟨hyβ, hyU⟩ := mem_erase.1 hy
    obtain ⟨hxA, hxA'⟩ := memA x hxU hxα
    obtain ⟨hyB, hyB'⟩ := memB y hyU hyβ
    have h2 := h.two_reps (add_mem_add hxA hyB)
      (by have := add_mem_add hxA' hyB'; rwa [show x + a + (y + a) = x + y + m by omega] at this)
    have hr : (x + y) % m ∈ L := mem_erase.2 ⟨by have := Int.emod_lt_of_pos (x + y) hm0; omega, h2⟩
    have := mod_mem _ hr
    rw [Int.emod_emod_of_dvd _ ham] at this
    exact mem_filter.2 ⟨this, Int.emod_lt_of_pos _ ha0⟩
  have hFb : ∀ x ∈ F, 0 ≤ x ∧ x < a := fun x hx => ⟨(hUL x (mem_of_mem_erase hx)).2.1,
    (hUL x (mem_of_mem_erase hx)).2.2⟩
  have hGb : ∀ y ∈ G, 0 ≤ y ∧ y < a := fun y hy => ⟨(hUL y (mem_of_mem_erase hy)).2.1,
    (hUL y (mem_of_mem_erase hy)).2.2⟩
  have hFne : F.Nonempty := card_pos.1 (by omega)
  have hGne : G.Nonempty := card_pos.1 (by omega)
  obtain ⟨hk, hk0, hka, hkS, hkcl, hkb⟩ := hK a F G ha0 hFne hGne hFb hGb
  set S0 := (F + G).image (· % a) with hS0
  have hS0U := card_le_card hFG
  have hS0lo : n - 1 ≤ (S0.card : ℤ) := by
    obtain ⟨y0, hy0⟩ := hGne
    have hsub : F.image (fun x => (x + y0) % a) ⊆ S0 :=
      fun z hz => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact mem_image.2 ⟨x + y0, add_mem_add hx hy0, rfl⟩
    have := card_le_card hsub
    rw [card_image_of_injOn] at this
    · omega
    · intro x hx x' hx' e
      simp only at e
      have h1 := hFb x hx; have h2 := hFb x' hx'
      apply eq_of_dvd_of_bounds h1.1 h1.2 h2.1 h2.2
      have d1 := dvd_sub_emod a (x + y0); have d2 := dvd_sub_emod a (x' + y0)
      rw [e] at d1
      have := dvd_sub d1 d2
      rwa [show x + y0 - (x' + y0) % a - (x' + y0 - (x' + y0) % a) = x - x' by ring] at this
  have hkle : hk ≤ S0.card := Int.le_of_dvd (by omega) hkS
  rcases (show (S0.card : ℤ) = n - 1 ∨ (S0.card : ℤ) = n by omega) with e | e
  · -- `|F + G₀| = n − 1`
    have hkv : hk = n - 1 := by omega
    rw [hkv] at hka
    have : n - 1 ∣ 2 := by
      have := dvd_sub hka (dvd_mul_left (n - 1) 2)
      rwa [show a - 2 * (n - 1) = 2 by omega] at this
    have := Int.le_of_dvd (by norm_num) this
    omega
  -- `|F + G₀| = n`: `U` is closed under `+2`
  have hkv : hk = n := by
    obtain ⟨c, hc⟩ := hkS
    rw [e] at hc
    rcases (show c ≤ 0 ∨ c = 1 ∨ 2 ≤ c by omega) with hc' | hc' | hc'
    · nlinarith
    · rw [hc'] at hc; omega
    · nlinarith
  have hS0e : S0 = U := eq_of_subset_of_card_le hFG (by omega)
  have hU2 : ∀ z ∈ U, (z + 2) % a ∈ U := by
    intro z hz
    have := hkcl z (by rw [hS0e]; exact hz)
    rwa [hS0e, hkv, show a / n = 2 by rw [← hcU, hn]; exact Int.mul_ediv_cancel _ (by omega)]
      at this
  -- the sumset `S = U + U mod a`
  set S := (U + U).image (· % a) with hS
  have hSb : ∀ z ∈ S, 0 ≤ z ∧ z < a := by
    intro z hz; obtain ⟨t, -, rfl⟩ := mem_image.1 hz
    exact ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hS2 : ∀ z ∈ S, (z + 2) % a ∈ S := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_add.1 ht
    refine mem_image.2 ⟨(u1 + 2) % a + u2, add_mem_add (hU2 u1 hu1) hu2, ?_⟩
    rw [emod_add_emod', emod_add_emod', show u1 + 2 + u2 = u1 + u2 + 2 by ring]
  have hSn : n ∣ S.card := by
    have hit := closed_iter hSb hS2
    have hcl2 : ∀ i : ℤ, ∀ z ∈ S, (z + i * 2) % a ∈ S := by
      intro i z hz
      have := hit (i % n).toNat z hz
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        show (z + i % n * 2) % a = (z + i * 2) % a from emod_eq_of_dvd (Int.emod_nonneg _ ha0.ne')
          (Int.emod_lt_of_pos _ ha0) (by
            have d1 := dvd_sub_emod a (z + i * 2)
            have e2 : z + i % n * 2 - (z + i * 2) % a = (z + i * 2 - (z + i * 2) % a) - a * (i / n) := by
              rw [Int.emod_def i n]; rw [← hcU]; ring
            rw [e2]; exact dvd_sub d1 (dvd_mul_right a _))] at this
    have := card_closed (g := 2) (by norm_num) ⟨n, by omega⟩ ha0 hSb hcl2
    rw [show a / 2 = n by omega] at this
    exact ⟨_, this⟩
  -- `|S| = a − 1`
  have hDS : D ⊆ S ∪ S.image (· + a) := by
    intro s hs
    obtain ⟨x, hx, y, hy, hxy⟩ := h.D_sum hs
    have hsb : 0 ≤ s ∧ s < m := by rw [← hxy]; exact ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩
    have hc : s % a ∈ S := by
      refine mem_image.2 ⟨x % a + y % a, add_mem_add (mem_filter.2 ⟨mod_mem x hx,
        Int.emod_lt_of_pos _ ha0⟩) (mem_filter.2 ⟨mod_mem y hy, Int.emod_lt_of_pos _ ha0⟩), ?_⟩
      rw [← Int.add_emod, ← hxy, Int.emod_emod_of_dvd _ ham]
    rcases lt_or_ge s a with e2 | e2
    · exact mem_union_left _ (by rwa [Int.emod_eq_of_lt hsb.1 e2] at hc)
    · refine mem_union_right _ (mem_image.2 ⟨s % a, hc, ?_⟩)
      rw [show s % a = s - a from emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩]; ring
  have hDle := card_le_card hDS
  have hcu := card_union_le S (S.image (· + a))
  have hci := card_image_le (s := S) (f := (· + a))
  -- both lifts
  have both : ∀ t c, t ∈ W.erase α + W.erase β → t + a ∈ W.erase α + W.erase β → t % a = c →
      c ∈ D ∧ c + a ∈ D := by
    intro t c ht ht' htc
    have hc0 : 0 ≤ c ∧ c < a := by rw [← htc]; exact ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
    have h1 : t % m = c ∨ t % m = c + a := by
      have e1 : (t % m) % a = c := by rw [Int.emod_emod_of_dvd _ ham, htc]
      have hb := Int.emod_nonneg t hm0.ne'; have hb' := Int.emod_lt_of_pos t hm0
      rcases lt_or_ge (t % m) a with e2 | e2
      · left; rwa [Int.emod_eq_of_lt hb e2] at e1
      · right; rw [show (t % m) % a = t % m - a from emod_eq_of_dvd (by omega) (by omega)
          ⟨1, by ring⟩] at e1; omega
    have hr1 : t % m ∈ D := mem_image.2 ⟨t, ht, rfl⟩
    have hr2 : (t + a) % m ∈ D := mem_image.2 ⟨t + a, ht', rfl⟩
    rcases h1 with e1 | e1
    · refine ⟨e1 ▸ hr1, ?_⟩
      rwa [show (t + a) % m = c + a by rw [← emod_add_emod', e1]; exact Int.emod_eq_of_lt (by omega) (by omega)] at hr2
    · refine ⟨?_, e1 ▸ hr1⟩
      rwa [show (t + a) % m = c by
        rw [← emod_add_emod', e1]
        exact emod_eq_of_dvd (by omega) (by omega) ⟨1, by omega⟩] at hr2
  set c0 := (α % a + β % a) % a with hc0
  have hlift : ∀ c ∈ S.erase c0, c ∈ D ∧ c + a ∈ D := by
    intro c hc
    obtain ⟨hcne, hcS⟩ := mem_erase.1 hc
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hcS
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_add.1 ht
    have hu1b := hUL u1 hu1; have hu2b := hUL u2 hu2
    by_cases h1 : u1 = α % a
    · have h2 : u2 ≠ β % a := fun e2 => hcne (by rw [h1, e2])
      obtain ⟨hyB, hyB'⟩ := memB u2 hu2 h2
      set x' := if u1 = α then u1 + a else u1
      have hx'A : x' ∈ W.erase α := by
        simp only [x']; split_ifs with e3
        · exact mem_erase.2 ⟨by omega, (mem_erase.1 (up_mem u1 hu1b.1 hu1b.2.2)).2⟩
        · exact mem_erase.2 ⟨e3, (mem_erase.1 hu1b.1).2⟩
      have hx'mod : (x' + u2) % a = (u1 + u2) % a := by
        simp only [x']; split_ifs
        · rw [show u1 + a + u2 = u1 + u2 + 1 * a by ring, Int.add_mul_emod_self_right]
        · rfl
      exact both (x' + u2) _ (add_mem_add hx'A hyB)
        (by have := add_mem_add hx'A hyB'; rwa [show x' + (u2 + a) = x' + u2 + a by ring] at this)
        hx'mod
    · obtain ⟨hxA, hxA'⟩ := memA u1 hu1 h1
      set y' := if u2 = β then u2 + a else u2
      have hy'B : y' ∈ W.erase β := by
        simp only [y']; split_ifs with e3
        · exact mem_erase.2 ⟨by omega, (mem_erase.1 (up_mem u2 hu2b.1 hu2b.2.2)).2⟩
        · exact mem_erase.2 ⟨e3, (mem_erase.1 hu2b.1).2⟩
      have hy'mod : (u1 + y') % a = (u1 + u2) % a := by
        simp only [y']; split_ifs
        · rw [show u1 + (u2 + a) = u1 + u2 + 1 * a by ring, Int.add_mul_emod_self_right]
        · rfl
      exact both (u1 + y') _ (add_mem_add hxA hy'B)
        (by have := add_mem_add hxA' hy'B; rwa [show u1 + a + y' = u1 + y' + a by ring] at this)
        hy'mod
  have hc0D : c0 ∈ S → ∃ r ∈ D, r % a = c0 := by
    intro _
    set x' := if α % a = α then α % a + a else α % a
    set y' := if β % a = β then β % a + a else β % a
    have hαb := hUL _ hαU; have hβb := hUL _ hβU
    have hx'A : x' ∈ W.erase α := by
      simp only [x']; split_ifs with e3
      · exact mem_erase.2 ⟨by omega, (mem_erase.1 (up_mem _ hαb.1 hαb.2.2)).2⟩
      · exact mem_erase.2 ⟨e3, (mem_erase.1 hαb.1).2⟩
    have hy'B : y' ∈ W.erase β := by
      simp only [y']; split_ifs with e3
      · exact mem_erase.2 ⟨by omega, (mem_erase.1 (up_mem _ hβb.1 hβb.2.2)).2⟩
      · exact mem_erase.2 ⟨e3, (mem_erase.1 hβb.1).2⟩
    refine ⟨(x' + y') % m, mem_image.2 ⟨_, add_mem_add hx'A hy'B, rfl⟩, ?_⟩
    rw [Int.emod_emod_of_dvd _ ham]
    simp only [x', y']; split_ifs <;>
      simp [Int.add_emod_right, show ∀ u v : ℤ, (u + a + v) % a = (u + v) % a from fun u v => by
        rw [show u + a + v = u + v + 1 * a by ring, Int.add_mul_emod_self_right],
        show ∀ u v : ℤ, (u + (v + a)) % a = (u + v) % a from fun u v => by
        rw [show u + (v + a) = u + v + 1 * a by ring, Int.add_mul_emod_self_right], hc0]
  have hDge : 2 * (S.card : ℤ) - 1 ≤ D.card := by
    set S' := S.erase c0
    have hsub1 : S' ∪ S'.image (· + a) ⊆ D := by
      intro z hz; rcases mem_union.1 hz with hz | hz
      · exact (hlift z hz).1
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hz; exact (hlift c hc).2
    have hdisj : Disjoint S' (S'.image (· + a)) := by
      rw [disjoint_left]; intro z h1 h2
      obtain ⟨c, hc, rfl⟩ := mem_image.1 h2
      have := hSb _ (mem_of_mem_erase h1); have := hSb c (mem_of_mem_erase hc); omega
    have hc1 : (2 * S'.card : ℤ) ≤ (S' ∪ S'.image (· + a)).card := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective _)]; push_cast; ring_nf; rfl
    by_cases hc0S : c0 ∈ S
    · obtain ⟨r, hr, hrc⟩ := hc0D hc0S
      have hrn : r ∉ S' ∪ S'.image (· + a) := by
        intro hr'
        rcases mem_union.1 hr' with hr' | hr'
        · have hrb := hSb r (mem_of_mem_erase hr')
          rw [Int.emod_eq_of_lt hrb.1 hrb.2] at hrc
          exact (mem_erase.1 hr').1 hrc
        · obtain ⟨c, hc, rfl⟩ := mem_image.1 hr'
          have hcb := hSb c (mem_of_mem_erase hc)
          rw [Int.add_emod_right, Int.emod_eq_of_lt hcb.1 hcb.2] at hrc
          exact (mem_erase.1 hc).1 hrc
      have := card_le_card (insert_subset hr hsub1)
      rw [card_insert_of_notMem hrn] at this
      have hS' : (S'.card : ℤ) = S.card - 1 := by
        rw [card_erase_of_mem hc0S]; have := card_pos.2 ⟨_, hc0S⟩; omega
      push_cast at this; omega
    · have := card_le_card hsub1
      have hS'e : S' = S := erase_eq_of_notMem hc0S
      rw [hS'e] at hc1 this
      push_cast at hc1 this; omega
  have hSc : (S.card : ℤ) = a - 1 := by omega
  have : n ∣ 1 := by
    have := dvd_sub (dvd_mul_left n 2) (show n ∣ (S.card : ℤ) from hSn)
    rwa [hSc, show 2 * n - (a - 1) = 1 by omega] at this
  have := Int.le_of_dvd (by norm_num) this
  omega

end E3P

end BridgePlan.Finite
