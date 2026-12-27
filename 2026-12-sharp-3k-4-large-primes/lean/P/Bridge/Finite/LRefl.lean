import P.Bridge.Finite.LBasic

/-!
# Lemma L: the reflection `x ↦ l − x` of `A`, `y ↦ m − y` of `B`

It preserves the data `LD` (it maps `T` to `l + m − T`), the absence of few runs, and the
conclusion of Lemma L.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open E1P

set_option linter.unusedSectionVars false

theorem mem_rf_add2 {l m z : ℤ} {X Y : Finset ℤ} : z ∈ rf l X + rf m Y ↔ l + m - z ∈ X + Y := by
  simp only [mem_add, mem_rf]; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨l - a, ha, m - b, hb, by ring⟩
  · rintro ⟨a, ha, b, hb, e⟩; exact ⟨l - a, by simpa using ha, m - b, by simpa using hb, by linarith⟩

theorem rf_add (l m : ℤ) (X Y : Finset ℤ) : rf l X + rf m Y = rf (l + m) (X + Y) := by
  ext z; rw [mem_rf_add2, mem_rf]

theorem card_rf (c : ℤ) (X : Finset ℤ) : (rf c X).card = X.card :=
  card_image_of_injective _ (fun x y e => by simpa using e)

theorem rf_rf (c : ℤ) (X : Finset ℤ) : rf c (rf c X) = X := by
  ext z; simp [mem_rf]

theorem card_resid_rf (c n : ℤ) (hn : 0 < n) (T : Finset ℤ) :
    (resid (rf c T) n).card = (resid T n).card := by
  have : resid (rf c T) n = (resid T n).image (fun r => (c - r) % n) := by
    ext z
    simp only [resid, rf, mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t % n, ⟨t, ht, rfl⟩, by rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _),
        ← Int.sub_emod]⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨c - t, ⟨t, ht, rfl⟩, by rw [Int.sub_emod c (t % n), Int.emod_emod_of_dvd _ (dvd_refl _),
        ← Int.sub_emod]⟩
  rw [this]
  apply card_image_of_injOn
  intro r hr r' hr' e
  simp only [resid, coe_image, Set.mem_image, mem_coe] at hr hr'
  obtain ⟨t, -, rfl⟩ := hr; obtain ⟨t', -, rfl⟩ := hr'
  simp only at e
  have hd : n ∣ (c - t % n) - (c - t' % n) := Int.ModEq.dvd e.symm
  exact eq_of_dvd_of_bounds (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hn)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hn) (by
      have : t' % n - t % n = (c - t % n) - (c - t' % n) := by ring
      rw [this]; exact hd) |>.symm

theorem gcd_rf {l m : ℤ} {A B : Finset ℤ} (h0A : 0 ∈ A) (hlA : l ∈ A) (h0B : 0 ∈ B) (hmB : m ∈ B)
    (hg : (A ∪ B).gcd id = 1) : (rf l A ∪ rf m B).gcd id = 1 := by
  set g := (rf l A ∪ rf m B).gcd id
  have hd : ∀ x ∈ rf l A ∪ rf m B, g ∣ x := fun x hx => Finset.gcd_dvd hx
  have hl : g ∣ l := hd l (mem_union_left _ (mem_rf.2 (by simpa using h0A)))
  have hm : g ∣ m := hd m (mem_union_right _ (mem_rf.2 (by simpa using h0B)))
  have : g ∣ (A ∪ B).gcd id := by
    apply Finset.dvd_gcd
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · have := hd (l - x) (mem_union_left _ (mem_rf.2 (by simpa using hx)))
      have := dvd_sub hl this; simpa using this
    · have := hd (m - x) (mem_union_right _ (mem_rf.2 (by simpa using hx)))
      have := dvd_sub hm this; simpa using this
  rw [hg] at this
  have hg0 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  exact Int.eq_one_of_dvd_one hg0 this

theorem rigid_rf {l m : ℤ} {A B : Finset ℤ} (hR : Rigid A B) : Rigid (rf l A) (rf m B) := by
  intro f g hfg
  obtain ⟨c, μ, ν, hf, hg⟩ := hR (fun x => f (l - x)) (fun y => g (m - y)) (by
    intro x hx x' hx' y hy y' hy' e
    exact hfg _ (mem_rf.2 (by simpa using hx)) _ (mem_rf.2 (by simpa using hx'))
      _ (mem_rf.2 (by simpa using hy)) _ (mem_rf.2 (by simpa using hy')) (by linarith))
  refine ⟨-c, c * l + μ, c * m + ν, fun x hx => ?_, fun y hy => ?_⟩
  · have := hf (l - x) (mem_rf.1 hx); simp only [sub_sub_cancel] at this; rw [this]; push_cast; ring
  · have := hg (m - y) (mem_rf.1 hy); simp only [sub_sub_cancel] at this; rw [this]; push_cast; ring

theorem fewRuns_rf {l m : ℤ} {A B : Finset ℤ} (h : FewRuns (rf l A) (rf m B) m) : FewRuns A B m := by
  obtain ⟨d, h1, h2, h3⟩ := h
  rw [zruns_rf, zruns_rf] at h3
  exact ⟨d, h1, h2, h3⟩

namespace LD

variable {l m a b p : ℤ} {A B : Finset ℤ} (h : LD l m a b p A B)
include h

theorem rf : LD l m a b p (rf l A) (rf m B) := by
  have hmg := h.m_ge
  have hT' := rf_add l m A B
  refine ⟨h.ha, ?_, ?_, ?_, ?_, ?_, ?_, h.hl1, h.hl2, ?_, ?_, h.hab, h.hm, h.hp, ?_, ?_, ?_, ?_,
    gcd_rf h.h0A h.hlA h.h0B h.hmB h.hgcd, rigid_rf h.hR⟩
  · intro x hx; have := h.hA _ (mem_rf.1 hx); omega
  · intro x hx; have := h.hB _ (mem_rf.1 hx); omega
  · exact mem_rf.2 (by simpa using h.hlA)
  · exact mem_rf.2 (by simpa using h.h0A)
  · exact mem_rf.2 (by simpa using h.hmB)
  · exact mem_rf.2 (by simpa using h.h0B)
  · rw [card_rf]; exact h.hcA
  · rw [card_rf]; exact h.hcB
  · rw [hT', card_rf]; exact h.hT
  · rw [hT', card_resid_rf _ _ (by have := h.hp; omega), card_rf]; exact h.hTp
  · rw [hT', card_resid_rf _ _ (by omega)]; exact h.hres
  · intro s hs0 hs1 hsA ⟨hs, hsm⟩
    rw [hT', mem_rf] at hs hsm
    have hsA' : l - s ∉ A := fun e => hsA (mem_rf.2 e)
    by_cases hsl : s ≤ l
    · exact h.hdb (l - s) (by omega) (by have := h.hl2; omega) hsA'
        ⟨by rwa [show l - s = l + m - (s + m) by ring], by rwa [show l - s + m = l + m - s by ring]⟩
    · have := h.T_bd hsm; omega

/-- The conclusion of Lemma L transfers back from the reflection. -/
theorem cover_of_rf
    (hc : ∃ w : ℤ, ∀ s : ℤ, s % p ∉ resid (E1P.rf l A + E1P.rf m B) p →
      ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ (w - j - s) % p = 0) :
    ∃ w : ℤ, ∀ s : ℤ, s % p ∉ resid (A + B) p → ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ (w - j - s) % p = 0 := by
  obtain ⟨w, hw⟩ := hc
  refine ⟨2 * l + m - 1 - w, fun s hs => ?_⟩
  have hs' : (l + m - s) % p ∉ resid (E1P.rf l A + E1P.rf m B) p := by
    intro hm'
    obtain ⟨t, ht, e⟩ := mem_image.1 hm'
    rw [mem_rf_add2] at ht
    apply hs
    refine mem_image.2 ⟨l + m - t, ht, ?_⟩
    have hd : p ∣ t - (l + m - s) := Int.ModEq.dvd e.symm
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
    apply Int.emod_eq_zero_of_dvd
    have e2 : l + m - t - s = -(t - (l + m - s)) := by ring
    rw [e2]; exact (dvd_neg).2 hd
  obtain ⟨j, hj0, hj1, hj⟩ := hw _ hs'
  refine ⟨l - 1 - j, by omega, by omega, ?_⟩
  have := Int.dvd_of_emod_eq_zero hj
  apply Int.emod_eq_zero_of_dvd
  have e : 2 * l + m - 1 - w - (l - 1 - j) - s = -(w - j - (l + m - s)) := by ring
  rw [e]; exact (dvd_neg).2 this

end LD

end BridgePlan.Finite
