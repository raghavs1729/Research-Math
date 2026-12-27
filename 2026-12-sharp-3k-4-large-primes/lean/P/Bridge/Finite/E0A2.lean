import P.Bridge.Finite.E0A1

/-!
# Prop E0 (a): the aperiodic sum with a quasi-period of order two, lemmas (w4b l.768–780)

Here `n = 2K` and the classes of `P` (resp. `Q`) modulo `K` other than that of `x₀` (resp. `y₀`) are
full. `single_of_aper`: the exceptional parts are single points (else `D` has period `K`).
`full_quot`: a full quotient sum gives `|D| ≥ n − 1`. `defic`: if the quotient pair has the
quasi-period `k₂ ∣ K` with exceptional class `x₀'`, a class `Z ≠ x₀'` of `P` modulo `k₂` misses at most
one point, and none unless `x₀ ≢ x₀' (mod k₂)` (the misaligned case). `not_both`: `x₀` and `y₀` are not
both misaligned (a misaligned `x₀` makes the class of `y₀` in `V` a single point).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Two residues modulo `n = 2K` in the same class modulo `K`. -/
theorem pair_of {r x0 n K : ℤ} (hK : 0 < K) (hn : n = 2 * K) (hr : 0 ≤ r ∧ r < n)
    (hx0 : 0 ≤ x0 ∧ x0 < n) (e : r % K = x0 % K) : r = x0 ∨ r = (x0 + K) % n := by
  have hd : K ∣ r - x0 := Int.ModEq.dvd e.symm
  obtain ⟨t, ht⟩ := hd
  have ht1 : -2 < t := by
    by_contra hc; push Not at hc
    have : K * t ≤ K * (-2) := mul_le_mul_of_nonneg_left hc hK.le
    omega
  have ht2 : t < 2 := by
    by_contra hc; push Not at hc
    have : K * 2 ≤ K * t := mul_le_mul_of_nonneg_left hc hK.le
    omega
  interval_cases t
  · right
    rw [show x0 + K = (r) + 1 * n by omega, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt hr.1 hr.2]
  · left; omega
  · right
    rw [show x0 + K = r by omega, Int.emod_eq_of_lt hr.1 hr.2]

/-- If `P` is stable under `+ K` then `D = P + Q` is `K`-periodic. -/
theorem per_of_stable {A B : Finset ℤ} {n K : ℤ} (hn : 0 < n)
    (hst : ∀ x ∈ resid A n, (x + K) % n ∈ resid A n) :
    ∀ s ∈ resid (A + B) n, (s + K) % n ∈ resid (A + B) n := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 ht
  obtain ⟨a', ha', e⟩ := mem_resid.1 (hst (a % n) (mem_resid.2 ⟨a, ha, rfl⟩))
  refine mem_resid.2 ⟨a' + b, add_mem_add ha' hb, ?_⟩
  have e1 : a' ≡ a % n + K [ZMOD n] := e
  have e2 : a % n + K ≡ a + K [ZMOD n] := (Int.mod_modEq a n).add_right K
  have : a' + b ≡ (a + b) % n + K [ZMOD n] :=
    calc a' + b ≡ a + K + b [ZMOD n] := (e1.trans e2).add_right b
      _ = a + b + K := by ring
      _ ≡ (a + b) % n + K [ZMOD n] := ((Int.mod_modEq (a + b) n).add_right K).symm
  exact this

/-- The exceptional part is a single point. -/
theorem single_of_aper {A B : Finset ℤ} {n K x0 : ℤ} (hK : 0 < K) (hn : n = 2 * K)
    (hap : Aper n (resid (A + B) n)) (hx0 : x0 ∈ resid A n)
    (hfP : ∀ x ∈ resid A n, x % K ≠ x0 % K → ∀ x', 0 ≤ x' → x' < n → x' % K = x % K →
      x' ∈ resid A n) :
    ∀ x ∈ resid A n, x % K = x0 % K → x = x0 := by
  have hn0 : 0 < n := by omega
  intro x hx e
  by_contra hne
  have hst : ∀ z ∈ resid A n, (z + K) % n ∈ resid A n := by
    intro z hz
    have hzb := resid_bd hn0 hz
    have hw : 0 ≤ (z + K) % n ∧ (z + K) % n < n :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn0⟩
    have hwK : (z + K) % n % K = z % K := by
      rw [Int.emod_emod_of_dvd _ ⟨2, by omega⟩, Int.add_emod_right]
    by_cases hz0 : z % K = x0 % K
    · -- the class of `x₀` is `{x₀, x}`
      rcases pair_of hK hn hw (resid_bd hn0 hx0) (by rw [hwK, hz0]) with h' | h'
      · rw [h']; exact hx0
      · rcases pair_of hK hn (resid_bd hn0 hx) (resid_bd hn0 hx0) e with h'' | h''
        · exact absurd h'' hne
        · rw [h', ← h'']; exact hx
    · exact hfP z hz hz0 _ hw.1 hw.2 hwK
  obtain ⟨s, hs, hs'⟩ := hap K hK (by omega)
  exact hs' (per_of_stable hn0 hst s hs)

/-- A full quotient sum: `|D| ≥ n − 1`. -/
theorem full_quot {A B : Finset ℤ} {n K x0 y0 : ℤ} (hK : 0 < K) (hn : n = 2 * K)
    (hx0 : x0 ∈ resid A n) (hy0 : y0 ∈ resid B n)
    (hfP : ∀ x ∈ resid A n, x % K ≠ x0 % K → ∀ x', 0 ≤ x' → x' < n → x' % K = x % K →
      x' ∈ resid A n)
    (hfQ : ∀ y ∈ resid B n, y % K ≠ y0 % K → ∀ y', 0 ≤ y' → y' < n → y' % K = y % K →
      y' ∈ resid B n)
    (huq : ∀ x ∈ resid A n, ∀ y ∈ resid B n, (x + y) % K = (x0 + y0) % K →
      x % K = x0 % K ∧ y % K = y0 % K)
    (hfull : ((resid (A + B) K).card : ℤ) = K) :
    n - 1 ≤ ((resid (A + B) n).card : ℤ) := by
  have hn0 : 0 < n := by omega
  have hKd : K ∣ n := ⟨2, by omega⟩
  set γ := (x0 + y0) % K
  have hWfull : ∀ c, 0 ≤ c → c < K → c ∈ resid (A + B) K := by
    intro c h0 h1
    by_contra hc
    have := card_le_card (show resid (A + B) K ⊆ (Ico 0 K).erase c by
      intro z hz; exact mem_erase.2 ⟨fun e => hc (e ▸ hz), mem_Ico.2 (resid_bd hK hz)⟩)
    rw [card_erase_of_mem (mem_Ico.2 ⟨h0, h1⟩), Int.card_Ico] at this
    omega
  have hsub : (Ico 0 n).filter (fun r => r % K ≠ γ) ⊆ resid (A + B) n := by
    intro r hr
    obtain ⟨hr1, hrγ⟩ := mem_filter.1 hr
    obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
    have hc := hWfull (r % K) (Int.emod_nonneg _ hK.ne') (Int.emod_lt_of_pos _ hK)
    rw [← resid_resid (A + B) hKd, ← resid_add A B n, resid_resid _ hKd] at hc
    obtain ⟨t, ht, et⟩ := mem_resid.1 hc
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have hxb := resid_bd hn0 hx; have hyb := resid_bd hn0 hy
    have hxy : x % K ≠ x0 % K ∨ y % K ≠ y0 % K := by
      by_contra hc'; push Not at hc'
      apply hrγ; rw [← et, Int.add_emod, hc'.1, hc'.2, ← Int.add_emod]
    rw [← resid_add A B n]
    rcases hxy with hxy | hxy
    · -- `x' = r − y` lies in the full class of `x`
      set x' := (r - y) % n
      have hx'b : 0 ≤ x' ∧ x' < n := ⟨Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩
      have hx'K : x' % K = x % K := by
        rw [Int.emod_emod_of_dvd _ hKd]
        have : (r - y) % K = ((x + y) - y) % K := by
          rw [Int.sub_emod, ← et, ← Int.sub_emod]
        rw [this]; ring_nf
      have hx' := hfP x hx hxy x' hx'b.1 hx'b.2 hx'K
      refine mem_resid.2 ⟨x' + y, add_mem_add hx' hy, ?_⟩
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod, sub_add_cancel,
        Int.emod_eq_of_lt h0 h1]
    · set y' := (r - x) % n
      have hy'b : 0 ≤ y' ∧ y' < n := ⟨Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩
      have hy'K : y' % K = y % K := by
        rw [Int.emod_emod_of_dvd _ hKd]
        have : (r - x) % K = ((x + y) - x) % K := by
          rw [Int.sub_emod, ← et, ← Int.sub_emod]
        rw [this]; ring_nf
      have hy' := hfQ y hy hxy y' hy'b.1 hy'b.2 hy'K
      refine mem_resid.2 ⟨x + y', add_mem_add hx hy', ?_⟩
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod, add_sub_cancel,
        Int.emod_eq_of_lt h0 h1]
  have hγmem : (x0 + y0) % n ∈ resid (A + B) n := by
    rw [← resid_add A B n]; exact mem_resid.2 ⟨x0 + y0, add_mem_add hx0 hy0, rfl⟩
  have hγnot : (x0 + y0) % n ∉ (Ico 0 n).filter (fun r => r % K ≠ γ) := by
    intro h'; apply (mem_filter.1 h').2; rw [Int.emod_emod_of_dvd _ hKd]
  have hcl := card_class (l := n) hK (show (0 : ℤ) < 2 by norm_num) (by omega)
    (Int.emod_nonneg (x0 + y0) hK.ne') (Int.emod_lt_of_pos (x0 + y0) hK)
  have hsplit := card_filter_add_card_filter_not (s := Ico 0 n) (fun r => r % K = γ)
  rw [Int.card_Ico] at hsplit
  have := card_le_card (insert_subset hγmem hsub)
  rw [card_insert_of_notMem hγnot] at this
  simp only [ne_eq] at this hsplit
  have hcl' : (((Ico 0 n).filter (fun r => r % K = γ)).card : ℤ) = 2 := hcl
  have h3 : (((Ico 0 n).filter (fun r => r % K = γ)).card : ℤ) +
      ((Ico 0 n).filter (fun a => ¬ a % K = γ)).card = n := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hsplit
    simp only [Nat.cast_add] at this
    rw [this, Int.toNat_of_nonneg (by omega)]; ring
  have h4 : (((Ico 0 n).filter (fun a => ¬ a % K = γ)).card : ℤ) + 1 ≤ (resid (A + B) n).card := by
    exact_mod_cast this
  omega

/-- Uniqueness of `x₀ + y₀` at the level of classes modulo `K`. -/
theorem huqK {A B : Finset ℤ} {n K x0 y0 : ℤ} (hKd : K ∣ n)
    (huq : ∀ x ∈ resid A n, ∀ y ∈ resid B n, (x + y) % K = (x0 + y0) % K →
      x % K = x0 % K ∧ y % K = y0 % K) :
    UniqRep K (resid A K) (resid B K) (x0 % K) (y0 % K) := by
  intro X hX Y hY e
  rw [← resid_resid A hKd] at hX; rw [← resid_resid B hKd] at hY
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
  exact huq x hx y hy (by rw [Int.add_emod, e, ← Int.add_emod])

/-- `x₀` and `y₀` are not both misaligned. -/
theorem not_both {A B : Finset ℤ} {n K k2 x0 y0 x0' y0' : ℤ} (hK : 0 < K) (hKd : K ∣ n)
    (hk2 : 0 < k2) (hk2K : k2 < K) (hk2d : k2 ∣ K) (hx0 : x0 ∈ resid A n) (hy0 : y0 ∈ resid B n)
    (huq : ∀ x ∈ resid A n, ∀ y ∈ resid B n, (x + y) % K = (x0 + y0) % K →
      x % K = x0 % K ∧ y % K = y0 % K)
    (fU : ∀ x ∈ resid A K, x % k2 ≠ x0' % k2 → ∀ x', 0 ≤ x' → x' < K → x' % k2 = x % k2 →
      x' ∈ resid A K)
    (fV : ∀ y ∈ resid B K, y % k2 ≠ y0' % k2 → ∀ y', 0 ≤ y' → y' < K → y' % k2 = y % k2 →
      y' ∈ resid B K) :
    x0 % k2 = x0' % k2 ∨ y0 % k2 = y0' % k2 := by
  by_contra hc; push Not at hc
  obtain ⟨hxa, hya⟩ := hc
  have hα : x0 % K ∈ resid A K := by
    rw [← resid_resid A hKd]; exact mem_resid.2 ⟨x0, hx0, rfl⟩
  have hβ : y0 % K ∈ resid B K := by
    rw [← resid_resid B hKd]; exact mem_resid.2 ⟨y0, hy0, rfl⟩
  have hαk : x0 % K % k2 = x0 % k2 := Int.emod_emod_of_dvd _ hk2d
  have hβk : y0 % K % k2 = y0 % k2 := Int.emod_emod_of_dvd _ hk2d
  set y := (y0 % K + k2) % K
  set x := (x0 % K - k2) % K
  have hyk : y % k2 = y0 % K % k2 := by
    rw [Int.emod_emod_of_dvd _ hk2d, Int.add_emod_right]
  have hxk : x % k2 = x0 % K % k2 := by
    rw [Int.emod_emod_of_dvd _ hk2d, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
  have hy : y ∈ resid B K := fV _ hβ (by rw [hβk]; exact hya) y (Int.emod_nonneg _ hK.ne')
    (Int.emod_lt_of_pos _ hK) hyk
  have hx : x ∈ resid A K := fU _ hα (by rw [hαk]; exact hxa) x (Int.emod_nonneg _ hK.ne')
    (Int.emod_lt_of_pos _ hK) hxk
  have e : (x + y) % K = (x0 % K + y0 % K) % K := by
    have : x + y ≡ x0 % K + y0 % K [ZMOD K] :=
      calc x + y ≡ (x0 % K - k2) + (y0 % K + k2) [ZMOD K] :=
            (Int.mod_modEq _ K).add (Int.mod_modEq _ K)
        _ = x0 % K + y0 % K := by ring
    exact this
  have := (huqK hKd huq) x hx y hy e
  have hyy : (y0 % K + k2) % K = y0 % K := this.2
  have hd : K ∣ k2 := by
    have : y0 % K + k2 ≡ y0 % K [ZMOD K] := by
      show (y0 % K + k2) % K = (y0 % K) % K; rw [hyy, Int.emod_emod]
    have := (Int.ModEq.dvd this.symm)
    simpa using this
  have := Int.le_of_dvd hk2 hd
  omega

/-- A class `Z ≠ x₀'` of `P` modulo `k₂` misses at most one point, and none if `x₀` is aligned. -/
theorem defic {A : Finset ℤ} {n K k2 x0 x0' Z : ℤ} (hK : 0 < K) (hn : n = 2 * K)
    (hk2 : 0 < k2) (hk2d : k2 ∣ K) (hx0 : x0 ∈ resid A n)
    (hfP : ∀ x ∈ resid A n, x % K ≠ x0 % K → ∀ x', 0 ≤ x' → x' < n → x' % K = x % K →
      x' ∈ resid A n)
    (fU : ∀ x ∈ resid A K, x % k2 ≠ x0' % k2 → ∀ x', 0 ≤ x' → x' < K → x' % k2 = x % k2 →
      x' ∈ resid A K)
    (hZ : Z ∈ resid A k2) (hZx : Z ≠ x0' % k2) :
    n / k2 - (((resid A n).filter (fun x => x % k2 = Z)).card : ℤ) ≤
      if x0 % k2 = x0' % k2 then 0 else 1 := by
  have hn0 : 0 < n := by omega
  have hKd : K ∣ n := ⟨2, by omega⟩
  have hk2n : k2 ∣ n := dvd_trans hk2d hKd
  have key : ∀ r, 0 ≤ r → r < n → r % k2 = Z →
      r ∈ resid A n ∨ (r = (x0 + K) % n ∧ x0 % k2 ≠ x0' % k2) := by
    intro r h0 h1 hrZ
    by_cases hrx : r % K = x0 % K
    · rcases pair_of hK hn ⟨h0, h1⟩ (resid_bd hn0 hx0) hrx with h' | h'
      · left; rw [h']; exact hx0
      · right; refine ⟨h', ?_⟩
        rw [← Int.emod_emod_of_dvd x0 hk2d, ← hrx, Int.emod_emod_of_dvd r hk2d, hrZ]; exact hZx
    · left
      obtain ⟨z, hz, rfl⟩ := mem_resid.1 hZ
      have hzK : z % K ∈ resid A K := mem_resid.2 ⟨z, hz, rfl⟩
      have hrK : r % K ∈ resid A K := fU _ hzK (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hZx)
        (r % K) (Int.emod_nonneg _ hK.ne') (Int.emod_lt_of_pos _ hK)
        (by rw [Int.emod_emod_of_dvd _ hk2d, Int.emod_emod_of_dvd _ hk2d, hrZ])
      obtain ⟨w, hw, ew⟩ := mem_resid.1 hrK
      have hwP : w % n ∈ resid A n := mem_resid.2 ⟨w, hw, rfl⟩
      have hwK : w % n % K = w % K := Int.emod_emod_of_dvd _ hKd
      exact hfP (w % n) hwP (by rw [hwK, ew]; exact hrx) r h0 h1 (by rw [hwK, ew])
  have hcl := card_class (l := n) hk2 (Int.ediv_pos_of_pos_of_dvd hn0 hk2.le hk2n)
    (Int.mul_ediv_cancel' hk2n).symm (resid_bd hk2 hZ).1 (resid_bd hk2 hZ).2
  split_ifs with hal
  · have : (Ico 0 n).filter (fun r => r % k2 = Z) ⊆ (resid A n).filter (fun x => x % k2 = Z) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
      rcases key r h0 h1 hr2 with h' | h'
      · exact mem_filter.2 ⟨h', hr2⟩
      · exact absurd hal h'.2
    have := card_le_card this
    omega
  · have : (Ico 0 n).filter (fun r => r % k2 = Z) ⊆
        insert ((x0 + K) % n) ((resid A n).filter (fun x => x % k2 = Z)) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
      rcases key r h0 h1 hr2 with h' | h'
      · exact mem_insert_of_mem (mem_filter.2 ⟨h', hr2⟩)
      · rw [h'.1]; exact mem_insert_self _ _
    have := (card_le_card this).trans (card_insert_le _ _)
    omega

end BridgePlan.Finite
