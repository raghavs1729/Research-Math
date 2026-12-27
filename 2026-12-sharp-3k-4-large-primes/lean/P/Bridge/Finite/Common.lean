import P.Bridge.Finite.W4bDefs

/-!
# Common helpers of block `Finite`

Residues (`inR`, `emod_eq_of_dvd`, …), counting runs by starts or ends, intervals from closure,
the reflection `z ↦ m − z` (`E1P.rf`, which preserves runs), and a count of sets inside two residue
classes. Kept in one shallow file: lake replays dependency logs once per import layer, so deep
import chains blow up its memory.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- Residue of `s` modulo `m` lies in `W`. -/
def inR (W : Finset ℤ) (m s : ℤ) : Prop := s % m ∈ W


/-- Counting runs by their ends: if every end of `X` in step `d` lies in `S`, then
`zruns X d ≤ |S|`. -/
theorem zruns_le_of_ends (X S : Finset ℤ) (d : ℤ) (hS : ∀ w ∈ X, w + d ∉ X → w ∈ S) :
    zruns X d ≤ S.card := by
  rw [zruns_eq_zends]
  exact card_le_card (fun w hw => hS w (mem_filter.1 hw).1 (mem_filter.1 hw).2)

theorem zruns_le_three (X : Finset ℤ) (d a b c : ℤ)
    (hS : ∀ w ∈ X, w + d ∉ X → w = a ∨ w = b ∨ w = c) : zruns X d ≤ 3 :=
  le_trans (zruns_le_of_ends X {a, b, c} d (fun w hw hn => by
    rcases hS w hw hn with rfl | rfl | rfl <;> simp)) card_le_three


/-- Downward closure gives an interval. -/
theorem Icc_sub_of_down (W : Finset ℤ) (z lo : ℤ) (hz : z ∈ W)
    (hstep : ∀ w ∈ W, lo < w → w ≤ z → w - 1 ∈ W) : ∀ t, lo ≤ t → t ≤ z → t ∈ W := by
  intro t hlo hz'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z - t = n := ⟨(z - t).toNat, by omega⟩
  induction n generalizing t with
  | zero => rwa [show t = z by omega]
  | succ n ih =>
    have := ih (t + 1) (by omega) (by omega) (by omega)
    have h2 := hstep (t + 1) this (by omega) (by omega)
    rwa [show t + 1 - 1 = t by ring] at h2

/-- Upward closure gives an interval. -/
theorem Icc_sub_of_up (W : Finset ℤ) (z hi : ℤ) (hz : z ∈ W)
    (hstep : ∀ w ∈ W, z ≤ w → w < hi → w + 1 ∈ W) : ∀ t, z ≤ t → t ≤ hi → t ∈ W := by
  intro t hz' hhi
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t - z = n := ⟨(t - z).toNat, by omega⟩
  induction n generalizing t with
  | zero => rwa [show t = z by omega]
  | succ n ih =>
    have := ih (t - 1) (by omega) (by omega) (by omega)
    have h2 := hstep (t - 1) this (by omega) (by omega)
    rwa [show t - 1 + 1 = t by ring] at h2

/-- Counting runs by their starts. -/
theorem zruns_le_three' (X : Finset ℤ) (d a b c : ℤ)
    (hS : ∀ w ∈ X, w - d ∉ X → w = a ∨ w = b ∨ w = c) : zruns X d ≤ 3 := by
  unfold zruns
  refine le_trans (card_le_card (t := {a, b, c}) ?_) card_le_three
  intro w hw
  rcases hS w (mem_filter.1 hw).1 (mem_filter.1 hw).2 with rfl | rfl | rfl <;> simp


theorem emod_eq_of_dvd {m s r : ℤ} (h0 : 0 ≤ r) (h1 : r < m) (hd : m ∣ s - r) : s % m = r := by
  obtain ⟨k, hk⟩ := hd
  rw [show s = r + m * k by linarith, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h0 h1

theorem dvd_sub_emod (m s : ℤ) : m ∣ s - s % m := ⟨s / m, by rw [Int.emod_def]; ring⟩


namespace E1P

/-- Reflection `z ↦ m − z` of a finite set of integers. -/
def rf (m : ℤ) (X : Finset ℤ) : Finset ℤ := X.image (m - ·)

theorem mem_rf {m z : ℤ} {X : Finset ℤ} : z ∈ rf m X ↔ m - z ∈ X := by
  unfold rf; constructor
  · rintro h; obtain ⟨w, hw, rfl⟩ := mem_image.1 h; simpa using hw
  · intro h; exact mem_image.2 ⟨m - z, h, by ring⟩

theorem rf_erase (m a : ℤ) (X : Finset ℤ) : rf m (X.erase a) = (rf m X).erase (m - a) := by
  ext z; simp only [mem_rf, mem_erase]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (by omega), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (by omega), h2⟩

theorem mem_rf_add {m z : ℤ} {X Y : Finset ℤ} : z ∈ rf m X + rf m Y ↔ 2 * m - z ∈ X + Y := by
  simp only [mem_add, mem_rf]; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨m - a, ha, m - b, hb, by ring⟩
  · rintro ⟨a, ha, b, hb, e⟩; exact ⟨m - a, by simpa using ha, m - b, by simpa using hb, by linarith⟩

theorem zruns_rf (m d : ℤ) (X : Finset ℤ) : zruns (rf m X) d = zruns X d := by
  rw [zruns_eq_zends X]
  unfold zruns zends
  refine card_bij (fun z _ => m - z) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_rf] at hz ⊢
    exact ⟨hz.1, by rw [show m - z + d = m - (z - d) by ring]; exact hz.2⟩
  · intro a _ b _ e; linarith
  · intro w hw
    simp only [mem_filter, mem_rf] at hw ⊢
    exact ⟨m - w, ⟨by simpa using hw.1, by simpa [show m - (m - w - d) = w + d by ring] using hw.2⟩,
      by ring⟩

end E1P


theorem eq_of_dvd_of_bounds {m a b : ℤ} (ha0 : 0 ≤ a) (ha : a < m) (hb0 : 0 ≤ b) (hb : b < m)
    (hd : m ∣ a - b) : a = b := by
  have := emod_eq_of_dvd (s := a) hb0 hb hd
  rwa [Int.emod_eq_of_lt ha0 ha] at this

theorem dvd_of_dvd_two_mul {m c : ℤ} (hodd : m % 2 = 1) (h : m ∣ 2 * c) : m ∣ c := by
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by have := Int.emod_add_ediv_mul m 2; omega⟩
  have : c = (2 * c) * (j + 1) - c * m := by rw [hj]; ring
  rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_left m c)


theorem inR_lt {W : Finset ℤ} {m s : ℤ} (h0 : 0 ≤ s) (h1 : s < m) : inR W m s ↔ s ∈ W := by
  unfold inR; rw [Int.emod_eq_of_lt h0 h1]

theorem inR_neg {W : Finset ℤ} {m s : ℤ} (h0 : -m ≤ s) (h1 : s < 0) : inR W m s ↔ s + m ∈ W := by
  unfold inR
  rw [show s % m = (s + m) % m by rw [Int.add_emod_right], Int.emod_eq_of_lt (by omega) (by omega)]

theorem inR_ge {W : Finset ℤ} {m s : ℤ} (h0 : m ≤ s) (h1 : s < 2 * m) : inR W m s ↔ s - m ∈ W := by
  unfold inR
  rw [show s % m = (s - m) % m by rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod],
    Int.emod_eq_of_lt (by omega) (by omega)]


/-- Runs split at a point outside the set. -/
theorem zruns_split (W : Finset ℤ) (q : ℤ) (hq : q ∉ W) :
    zruns W 1 = zruns (W.filter (· < q)) 1 + zruns (W.filter (q < ·)) 1 := by
  unfold zruns
  rw [← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hw, hn⟩
      rcases lt_trichotomy w q with h1 | rfl | h1
      · left; exact ⟨⟨hw, h1⟩, fun h' => hn h'.1⟩
      · exact absurd hw hq
      · right; refine ⟨⟨hw, h1⟩, fun h' => ?_⟩
        rcases lt_or_eq_of_le (show q ≤ w - 1 by omega) with h2 | h2
        · exact hn (by simpa using (show w - 1 ∈ W from h'.1))
        · exact hq (h2 ▸ h'.1)
    · rintro (⟨⟨hw, h1⟩, hn⟩ | ⟨⟨hw, h1⟩, hn⟩)
      · exact ⟨hw, fun h' => hn ⟨h', by omega⟩⟩
      · exact ⟨hw, fun h' => hn ⟨h', by
          rcases lt_or_eq_of_le (show q ≤ w - 1 by omega) with h2 | h2
          · exact h2
          · exact absurd (h2 ▸ h') hq⟩⟩
  · rw [disjoint_left]
    intro w h1 h2
    simp only [mem_filter] at h1 h2
    omega


/-- Counting a set of integers all of whose elements are `≡ 0` or `1` modulo `k`. -/
theorem card_le_of_mod01 (S : Finset ℤ) (k n : ℤ) (hk : 0 < k) (hn : 1 ≤ n)
    (hS : ∀ w ∈ S, 0 ≤ w ∧ w ≤ n ∧ (w % k = 0 ∨ w % k = 1)) :
    (S.card : ℤ) ≤ n / k + (n - 1) / k + 2 := by
  have hsplit : S = S.filter (fun w => w % k = 0) ∪ S.filter (fun w => w % k = 1) := by
    ext w; simp only [mem_union, mem_filter]
    constructor
    · intro hw; rcases (hS w hw).2.2 with e | e
      · left; exact ⟨hw, e⟩
      · right; exact ⟨hw, e⟩
    · rintro (⟨hw, -⟩ | ⟨hw, -⟩) <;> exact hw
  have h0 : (S.filter (fun w => w % k = 0)).card ≤ (Icc 0 (n / k)).card := by
    apply card_le_card_of_injOn (fun w => w / k)
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq] at hw
      have := hS w hw.1
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg this.1 hk.le, Int.ediv_le_ediv hk this.2.1⟩
    · intro w hw w' hw' e
      simp only [coe_filter, Set.mem_ofPred_eq] at hw hw'
      have a1 := Int.emod_add_ediv_mul w k; have a2 := Int.emod_add_ediv_mul w' k
      simp only at e
      rw [hw.2] at a1; rw [hw'.2] at a2; rw [e] at a1; linarith
  have h1 : (S.filter (fun w => w % k = 1)).card ≤ (Icc 0 ((n - 1) / k)).card := by
    apply card_le_card_of_injOn (fun w => w / k)
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq] at hw
      have hw' := hS w hw.1
      have a1 := Int.emod_add_ediv_mul w k
      rw [hw.2] at a1
      simp only [coe_Icc, Set.mem_Icc]
      refine ⟨Int.ediv_nonneg hw'.1 hk.le, ?_⟩
      have hq0 : 0 ≤ w / k := Int.ediv_nonneg hw'.1 hk.le
      -- `k * (w / k) = w - 1 ≤ n − 1`
      have : w / k * k ≤ n - 1 := by linarith [hw'.2.1]
      exact Int.le_ediv_of_mul_le hk this
    · intro w hw w' hw' e
      simp only [coe_filter, Set.mem_ofPred_eq] at hw hw'
      have a1 := Int.emod_add_ediv_mul w k; have a2 := Int.emod_add_ediv_mul w' k
      simp only at e
      rw [hw.2] at a1; rw [hw'.2] at a2; rw [e] at a1; linarith
  have hc := card_union_le (S.filter (fun w => w % k = 0)) (S.filter (fun w => w % k = 1))
  rw [← hsplit] at hc
  have e0 := Int.ediv_nonneg (show 0 ≤ n by omega) hk.le
  have e1 := Int.ediv_nonneg (show 0 ≤ n - 1 by omega) hk.le
  rw [Int.card_Icc] at h0 h1
  omega


/-- Runs bounded by a set of starts. -/
theorem zruns_le_card_starts (X S : Finset ℤ) (d : ℤ) (hS : ∀ w ∈ X, w - d ∉ X → w ∈ S) :
    zruns X d ≤ S.card :=
  card_le_card (fun w hw => hS w (mem_filter.1 hw).1 (mem_filter.1 hw).2)


theorem sum_mem_erase {W : Finset ℤ} {α β u v : ℤ} (hαβ : α ≠ β) (hu : u ∈ W) (hv : v ∈ W)
    (hne : ¬ (u = v ∧ (u = α ∨ u = β))) : u + v ∈ W.erase α + W.erase β := by
  by_cases h1 : u ≠ α ∧ v ≠ β
  · exact add_mem_add (mem_erase.2 ⟨h1.1, hu⟩) (mem_erase.2 ⟨h1.2, hv⟩)
  by_cases h2 : v ≠ α ∧ u ≠ β
  · rw [add_comm u v]; exact add_mem_add (mem_erase.2 ⟨h2.1, hv⟩) (mem_erase.2 ⟨h2.2, hu⟩)
  exfalso; apply hne
  push Not at h1 h2
  by_cases hux : u = α
  · subst hux
    by_cases hvx : v = u
    · exact ⟨hvx.symm, .inl rfl⟩
    · exact absurd (h2 hvx) hαβ
  · have hvy := h1 hux
    subst hvy
    by_cases hvx : v = α
    · exact absurd hvx.symm hαβ
    · exact ⟨h2 hvx, .inr (h2 hvx)⟩

end BridgePlan.Finite
