import P.Bridge.Finite.MC3
import P.Bridge.Finite.RigCor

/-!
# The missing class: all choices outer is impossible (w4.tex l.744–754)

`Z = Y + c`, `|Y| ≥ R + 2`. In `B + B ⊆ [0, 2m]` reduction modulo `p = 2m − 1` can only identify
`0 ≡ p` (iff `m − 1 ∈ B`) and `1 ≡ 2m` (iff `1 ∈ B`). No identification: `Y + Z` is isomorphic to an
integer sumset (`NoIntIsoHyp`). One: the integer `3k − 4` theorem (`IntDiamHyp`) bounds
`diam B ≤ m − 1`, but `diam B = m`. Both: by avoidance `Q ∩ [1, q)` is an initial and `Q ∩ (q, m)` a
final segment, so `Y` has at most two runs in direction `1` (`FourRunsHyp`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem gcd_one_of_mem {S : Finset ℤ} (h1 : (1 : ℤ) ∈ S) : S.gcd id = 1 := by
  have hd : S.gcd id ∣ id (1 : ℤ) := Finset.gcd_dvd h1
  have hn := Finset.normalize_gcd (s := S) (f := (id : ℤ → ℤ))
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hd) with h | h
  · exact h
  · rw [h, Int.normalize_of_nonpos (by norm_num)] at hn; norm_num at hn

namespace MC

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ} (h : MC X Y Z A B m)
include h

set_option maxHeartbeats 1600000 in
/-- **All choices outer is impossible.** -/
theorem outer_false (hN : NoIntIsoHyp p) (hI : IntDiamHyp) (hF : FourRunsHyp p) {q : ℤ}
    (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hout : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∉ A + B) : False := by
  have hm := h.mpos
  have hp := h.hp
  have hmab := h.hmab
  have haE := h.haE
  have hr := h.hr
  set c : ZMod p := -(q : ZMod p) - m with hc
  have hZ := h.outer_translate hq0 hqm hqD hDall hout
  have hb5 := h.outer_size ⟨c, hZ⟩
  have hcB := h.hB.2
  obtain ⟨⟨-, -, -, hav, -⟩, -⟩ := h.ext.bad
  -- `|Y + Y| ≤ p − |X|`
  have hYZ : Y + Z = (Y + Y).image (· + c) := by
    rw [hZ]; ext w; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨y, hy, _, ⟨y', hy', rfl⟩, rfl⟩; exact ⟨y + y', ⟨y, hy, y', hy', rfl⟩, by ring⟩
    · rintro ⟨_, ⟨y, hy, y', hy', rfl⟩, rfl⟩; exact ⟨y, hy, _, ⟨y', hy', rfl⟩, by ring⟩
  have hYYc : (Y + Y).card = (Y + Z).card := by
    rw [hYZ, card_image_of_injective _ (add_left_injective c)]
  have hYZle : (Y + Z).card + X.card ≤ p :=
    card_add_le_of_avoids (fun y hy z hz x hx => by
      have := hav x hx y hy z hz; rwa [show y + z + x = x + y + z by ring])
  -- the window count for `B + B`
  have hBB : ∀ s ∈ B + B, 0 ≤ s ∧ s ≤ 2 * m := by
    intro s hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
    have := h.wd.hB x hx; have := h.wd.hB y hy; constructor <;> omega
  have hwin := card_window (B + B) p (by omega) (fun s hs => by have := hBB s hs; omega)
  have hres : (resid (B + B) p).card = (Y + Y).card := by
    unfold resid; rw [card_resid_eq, image_cast_add h.hB h.hB]
  set W := (({0, 1, 2} : Finset ℤ)).filter (fun s => s ∈ B + B ∧ s + p ∈ B + B) with hW
  have h2W : (2 : ℤ) ∉ W := by
    intro h2; have := hBB _ (mem_filter.1 h2).2.2; omega
  have h0W : (0 : ℤ) ∈ W → m - 1 ∈ B := by
    intro h0
    obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 (mem_filter.1 h0).2.2
    have := h.wd.hB x hx; have := h.wd.hB y hy
    by_cases hxm : x = m
    · rw [show m - 1 = y by omega]; exact hy
    · rw [show m - 1 = x by omega]; exact hx
  have h1W : (1 : ℤ) ∈ W → (1 : ℤ) ∈ B := by
    intro h1
    obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 (mem_filter.1 h1).2.1
    have := h.wd.hB x hx; have := h.wd.hB y hy
    by_cases hx0 : x = 0
    · rw [show (1 : ℤ) = y by omega]; exact hy
    · rw [show (1 : ℤ) = x by omega]; exact hx
  have hWsub : W ⊆ {0, 1} := by
    intro s hs
    have hs' := (mem_filter.1 hs).1
    simp only [mem_insert, mem_singleton] at hs' ⊢
    rcases hs' with rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · exact absurd hs h2W
  by_cases hboth : (1 : ℤ) ∈ B ∧ m - 1 ∈ B
  · -- two runs
    obtain ⟨h1B, hm1B⟩ := hboth
    have hqQ : q ∉ resid B m := fun hq => hqD (by
      rw [← resid_add A B m]
      exact mem_resid.2 ⟨0 + q, add_mem_add (mem_resid.2 ⟨0, h.wd.h0A, by simp⟩) hq,
        by simp [Int.emod_eq_of_lt hq0 hqm]⟩)
    have hpt : ∀ x ∈ resid B m, 1 ≤ x → x < m → ((x : ZMod p) - m - q) ∈ Z :=
      fun x hx h1 hxm => h.point_outer hq0 hqm h1 hxm (hout x hx h1)
    -- down-closure below `q`
    have hdown : ∀ x ∈ B, 1 ≤ x → x < q → x - 1 ∈ B := by
      intro x hx h1 hxq
      have hxQ : x ∈ resid B m := mem_resid.2 ⟨x, hx, Int.emod_eq_of_lt (by omega) (by omega)⟩
      have := h.avoid hq0 hqm hqD (t := x - 1) (by omega) (by omega) (hpt x hxQ h1 (by omega))
        hm1B (by push_cast; ring)
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
      by_cases hx1 : x - 1 = 0
      · rw [hx1]; exact h.wd.h0B
      · exact h.memB this (by omega) (by omega)
    -- up-closure above `q`
    have hup : ∀ x ∈ B, q < x → x < m → x + 1 ∈ B := by
      intro x hx hqx hxm
      have hxQ : x ∈ resid B m := mem_resid.2 ⟨x, hx, Int.emod_eq_of_lt (by omega) hxm⟩
      have hp1 : (p : ZMod p) = 0 := ZMod.natCast_self p
      have hpm : 2 * (m : ZMod p) - 1 = 0 := by
        have : ((p : ℤ) : ZMod p) = ((2 * m - 1 : ℤ) : ZMod p) := by rw [hp]
        push_cast at this; rw [← this]; exact hp1
      have := h.avoid hq0 hqm hqD (t := x + 1 - m) (by omega) (by omega)
        (hpt x hxQ (by omega) hxm) h1B (by push_cast; ring)
      have e : (x + 1 - m) % m = (x + 1) % m := by
        rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl m)]
      rw [e] at this
      by_cases hx1 : x + 1 = m
      · rw [hx1]; exact h.wd.hmB
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
        exact h.memB this (by omega) (by omega)
    -- the final segment
    have hBq : (B.filter (fun x => q < x)).Nonempty := ⟨m, mem_filter.2 ⟨h.wd.hmB, hqm⟩⟩
    set k := (B.filter (fun x => q < x)).min' hBq with hk
    have hkB : k ∈ B ∧ q < k := mem_filter.1 (min'_mem _ hBq)
    have hseg : ∀ j : ℕ, k + j ≤ m → k + j ∈ B := by
      intro j
      induction j with
      | zero => intro _; simpa using hkB.1
      | succ j ih =>
        intro hj
        have := ih (by push_cast at hj; omega)
        by_cases hlt : k + j < m
        · have := hup _ this (by have := hkB.2; omega) hlt
          push_cast; rwa [← add_assoc]
        · push_cast at hj; omega
    -- `Y` has at most two runs
    have hYmem : ∀ b ∈ B, (b : ZMod p) ∈ Y := fun b hb => by
      rw [← h.hB.1]; exact mem_image_of_mem _ hb
    have hruns : runs Y 1 ≤ 2 := by
      unfold runs
      have hsub : Y.filter (fun y => y - 1 ∉ Y) ⊆ {0, (k : ZMod p)} := by
        intro y hy
        obtain ⟨hyY, hny⟩ := mem_filter.1 hy
        rw [← h.hB.1] at hyY
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hyY
        have hbb := h.wd.hB b hb
        simp only [mem_insert, mem_singleton]
        by_cases hb0 : b = 0
        · left; rw [hb0]; simp
        by_cases hbq : b < q
        · exfalso; apply hny
          have := hYmem _ (hdown b hb (by omega) hbq)
          push_cast at this; exact this
        have hqb : q < b := by
          rcases lt_or_eq_of_le (not_lt.1 hbq) with h' | h'
          · exact h'
          · exfalso; apply hqD; rw [h']
            exact mem_resid.2 ⟨0 + b, add_mem_add h.wd.h0A hb,
              by rw [zero_add, Int.emod_eq_of_lt hbb.1 (by omega)]⟩
        have hkb : k ≤ b := min'_le _ b (mem_filter.2 ⟨hb, hqb⟩)
        rcases lt_or_eq_of_le hkb with hkb' | hkb'
        · exfalso; apply hny
          have := hYmem _ (hseg (b - 1 - k).toNat (by omega))
          rw [show k + ((b - 1 - k).toNat : ℤ) = b - 1 by omega] at this
          push_cast at this; exact this
        · right; rw [hkb']
      exact (card_le_card hsub).trans (card_insert_le _ _) |>.trans (by simp)
    have := (hF X Y Z h.ext 1 one_ne_zero).2
    omega
  · -- at most one identification
    have hWle : W.card ≤ 1 := by
      have hWsub' : W ⊆ {0, 1} := hWsub
      by_contra hc
      have h2 : W.card = 2 := by
        have := (card_le_card hWsub').trans (card_insert_le _ _); simp at this; omega
      have : W = {0, 1} := eq_of_subset_of_card_le hWsub' (by rw [h2]; simp)
      apply hboth
      exact ⟨h1W (by rw [this]; simp), h0W (by rw [this]; simp)⟩
    rcases Nat.lt_or_ge W.card 1 with hW0 | hW1
    · -- no identification: an integer isomorphism of `Y + Z`
      have hcard : (B + B).card = (Y + Y).card := by
        have : W.card = 0 := by omega
        rw [this] at hwin; push_cast at hwin; rw [hres] at hwin; omega
      have hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) ((B + B : Finset ℤ) : Set ℤ) :=
        injOn_of_card_image_eq (by rw [image_cast_add h.hB h.hB, hcard])
      have hZY : ∀ z ∈ Z, z - c ∈ Y := by
        intro z hz; rw [hZ] at hz; obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        convert hy using 1; rw [hc]; ring
      apply hN X Y Z h.ext h.hr (liftOf B) (fun z => liftOf B (z - c))
      · intro y hy y' hy' e
        rw [← (liftOf_mem h.hB hy).2, ← (liftOf_mem h.hB hy').2, e]
      · intro z hz z' hz' e
        have e' := congrArg (fun s : ℤ => (s : ZMod p)) e
        simp only at e'
        rw [(liftOf_mem h.hB (hZY z hz)).2, (liftOf_mem h.hB (hZY z' hz')).2] at e'
        linear_combination e'
      · intro y hy y' hy' z hz z' hz'
        obtain ⟨a1, c1⟩ := liftOf_mem h.hB hy
        obtain ⟨a2, c2⟩ := liftOf_mem h.hB hy'
        obtain ⟨b1, d1⟩ := liftOf_mem h.hB (hZY z hz)
        obtain ⟨b2, d2⟩ := liftOf_mem h.hB (hZY z' hz')
        constructor
        · intro e
          apply hinj (add_mem_add a1 b1) (add_mem_add a2 b2)
          push_cast; rw [c1, c2, d1, d2]; linear_combination e
        · intro e
          have := congrArg (fun s : ℤ => (s : ZMod p)) e
          push_cast at this
          rw [c1, c2, d1, d2] at this
          linear_combination this
    · -- one identification: the integer `3k − 4` theorem
      have hW1' : W.card = 1 := by omega
      have hcard : ((B + B).card : ℤ) = (Y + Y).card + 1 := by
        rw [hW1'] at hwin; push_cast at hwin; rw [hres] at hwin; exact hwin
      have hone : (1 : ℤ) ∈ B ∨ m - 1 ∈ B := by
        obtain ⟨s, hs⟩ := card_eq_one.1 hW1'
        have hsW : s ∈ W := by rw [hs]; exact mem_singleton_self s
        have := hWsub hsW
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inr (h0W hsW)
        · exact Or.inl (h1W hsW)
      have hBn : B.Nonempty := ⟨0, h.wd.h0B⟩
      have hgcd : (B - B + (B - B)).gcd id = 1 := by
        apply gcd_one_of_mem
        rcases hone with h1 | h1
        · exact mem_add.2 ⟨1, mem_sub.2 ⟨1, h1, 0, h.wd.h0B, by ring⟩, 0,
            mem_sub.2 ⟨0, h.wd.h0B, 0, h.wd.h0B, by ring⟩, by ring⟩
        · exact mem_add.2 ⟨1, mem_sub.2 ⟨m, h.wd.hmB, m - 1, h1, by ring⟩, 0,
            mem_sub.2 ⟨0, h.wd.h0B, 0, h.wd.h0B, by ring⟩, by ring⟩
      have hδ : ∃ t : ℤ, B = B.image (· + t) := ⟨0, by simp⟩
      have hdiam := hI B B hBn hBn hgcd le_rfl (by
        rw [if_pos hδ, min_self, hcard]
        have : (Y.card : ℤ) = B.card := by rw [hcB]
        omega)
      have hmax : B.max' hBn = m := le_antisymm (max'_le _ _ _ (fun y hy => (h.wd.hB y hy).2))
        (le_max' _ _ h.wd.hmB)
      have hmin : B.min' hBn = 0 := le_antisymm (min'_le _ _ h.wd.h0B)
        (le_min' _ _ _ (fun y hy => (h.wd.hB y hy).1))
      rw [hmax, hmin, hcard] at hdiam
      have : (Y.card : ℤ) = B.card := by rw [hcB]
      omega

end MC

end BridgePlan.Finite
