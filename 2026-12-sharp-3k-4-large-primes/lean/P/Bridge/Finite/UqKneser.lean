import P.Bridge.Finite.UqCrit
import P.Bridge.Finite.LQL3

/-!
# Kneser's theorem in the general form (residue form), and missing points over a set of classes

* `kneser_gen`: for `s, t ⊆ [0, n)` and `L` the least period of `E = (s + t) mod n` (`L = n` if
  aperiodic), `(n/L)(|s mod L| + |t mod L|) ≤ |E| + n/L` (Grynkiewicz, Theorem 2.3, as quoted at the start
  of the proof of `prop:unequal`), derived from `KneserRes` applied to the `L`-saturations of `s`, `t`.
* `card_pre`: the preimage in `[0, m)` of a set of classes modulo `K` has `(m/K)·|W|` elements;
  `miss_union`: the points of those classes missing from `S` number `(m/K)|S mod K| − |S|`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

/-- The preimage in `[0, m)` of a set of classes modulo `K`. -/
theorem card_pre {W : Finset ℤ} {m K : ℤ} (hm : 0 < m) (hK : 0 < K) (hKm : K ∣ m)
    (hW : ∀ w ∈ W, 0 ≤ w ∧ w < K) :
    (((Ico 0 m).filter (fun r => r % K ∈ W)).card : ℤ) = (m / K) * W.card := by
  have hcl := card_closed (X := (Ico 0 m).filter (fun r => r % K ∈ W)) hK hKm hm
    (fun v hv => mem_Ico.1 (mem_filter.1 hv).1) (by
      intro i v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      refine mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, ?_⟩
      rw [Int.emod_emod_of_dvd _ hKm, Int.add_mul_emod_self_right]; exact hv2)
  have e : ((Ico 0 m).filter (fun r => r % K ∈ W)).filter (· < K) = W := by
    ext r
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨⟨h0, -⟩, h2⟩, h3⟩
      rwa [Int.emod_eq_of_lt h0 h3] at h2
    · intro hr
      have := hW r hr
      refine ⟨⟨⟨this.1, by have := Int.le_of_dvd hm hKm; omega⟩, ?_⟩, this.2⟩
      rwa [Int.emod_eq_of_lt this.1 this.2]
  rw [hcl, e]

/-- Missing points over the classes of `S`. -/
theorem miss_union {S : Finset ℤ} {m K : ℤ} (hm : 0 < m) (hK : 0 < K) (hKm : K ∣ m)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < m) :
    (((Ico 0 m).filter (fun r => r % K ∈ resid S K ∧ r ∉ S)).card : ℤ) =
      (m / K) * (resid S K).card - S.card := by
  have h1 := card_pre (W := resid S K) hm hK hKm (fun w hw => resid_bd hK hw)
  have hsub : S ⊆ (Ico 0 m).filter (fun r => r % K ∈ resid S K) := fun x hx =>
    mem_filter.2 ⟨mem_Ico.2 (hS x hx), mem_resid.2 ⟨x, hx, rfl⟩⟩
  have e : (Ico 0 m).filter (fun r => r % K ∈ resid S K ∧ r ∉ S) =
      (Ico 0 m).filter (fun r => r % K ∈ resid S K) \ S := by
    ext r; simp only [mem_filter, mem_sdiff]; tauto
  rw [e, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  push_cast [this]
  omega

/-- **Kneser's theorem, general form** (residue form). -/
theorem kneser_gen (hKn : KneserRes) {n : ℤ} {s t : Finset ℤ} (hn : 0 < n) (hs : s.Nonempty)
    (ht : t.Nonempty) (hsb : ∀ x ∈ s, 0 ≤ x ∧ x < n) (htb : ∀ y ∈ t, 0 ≤ y ∧ y < n) :
    ∃ L : ℤ, 0 < L ∧ L ∣ n ∧ (∀ z ∈ resid (s + t) n, (z + L) % n ∈ resid (s + t) n) ∧
      (∀ g, 0 < g → g < L → ¬ ∀ z ∈ resid (s + t) n, (z + g) % n ∈ resid (s + t) n) ∧
      (n / L) * ((resid s L).card + (resid t L).card) ≤ (resid (s + t) n).card + n / L := by
  classical
  set E := resid (s + t) n with hE
  have hEb : ∀ z ∈ E, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
  obtain ⟨L, hL0, hLn, hLcl, hLmin⟩ : ∃ L : ℤ, 0 < L ∧ L ∣ n ∧ (∀ z ∈ E, (z + L) % n ∈ E) ∧
      (∀ g, 0 < g → g < L → ¬ ∀ z ∈ E, (z + g) % n ∈ E) := by
    by_cases hper : ∃ g, 0 < g ∧ g < n ∧ ∀ z ∈ E, (z + g) % n ∈ E
    · obtain ⟨L, h1, -, h3, h4, h5⟩ := min_period hn hEb hper
      exact ⟨L, h1, h3, h4, h5⟩
    · push Not at hper
      refine ⟨n, hn, dvd_refl n, fun z hz => ?_, fun g hg0 hg1 hcl => ?_⟩
      · rw [Int.add_emod_right, Int.emod_eq_of_lt (hEb z hz).1 (hEb z hz).2]; exact hz
      · obtain ⟨z, hz, hz'⟩ := hper g hg0 hg1; exact hz' (hcl z hz)
  refine ⟨L, hL0, hLn, hLcl, hLmin, ?_⟩
  set s' := (Ico 0 n).filter (fun r => r % L ∈ resid s L)
  set t' := (Ico 0 n).filter (fun r => r % L ∈ resid t L)
  have cs := card_pre (W := resid s L) hn hL0 hLn (fun w hw => resid_bd hL0 hw)
  have ct := card_pre (W := resid t L) hn hL0 hLn (fun w hw => resid_bd hL0 hw)
  have hss : s ⊆ s' := fun x hx => mem_filter.2 ⟨mem_Ico.2 (hsb x hx), mem_resid.2 ⟨x, hx, rfl⟩⟩
  have htt : t ⊆ t' := fun x hx => mem_filter.2 ⟨mem_Ico.2 (htb x hx), mem_resid.2 ⟨x, hx, rfl⟩⟩
  have hLmul := closed_mul hn hL0 hLn hEb hLcl
  have hres : resid (s' + t') n = E := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_resid.1 hz
      obtain ⟨r, hr, r', hr', rfl⟩ := mem_add.1 hw
      obtain ⟨-, hr2⟩ := mem_filter.1 hr
      obtain ⟨-, hr2'⟩ := mem_filter.1 hr'
      obtain ⟨x, hx, hxe⟩ := mem_resid.1 hr2
      obtain ⟨y, hy, hye⟩ := mem_resid.1 hr2'
      have hxy : (x + y) % n ∈ E := mem_resid.2 ⟨x + y, add_mem_add hx hy, rfl⟩
      have hdiv : L ∣ (r + r') - (x + y) := by
        have h1 : L ∣ r - x := Int.ModEq.dvd hxe
        have h2 : L ∣ r' - y := Int.ModEq.dvd hye
        have := dvd_add h1 h2
        rwa [show r - x + (r' - y) = r + r' - (x + y) by ring] at this
      obtain ⟨i, hi⟩ := hdiv
      have := hLmul i _ hxy
      rwa [emod_add_emod', show x + y + i * L = r + r' by linarith] at this
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_resid.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
      exact mem_resid.2 ⟨x + y, add_mem_add (hss hx) (htt hy), rfl⟩
  obtain ⟨hk, hk0, hkn, -, hkper, hkb⟩ := hKn n s' t' hn (hs.mono hss) (ht.mono htt)
    (fun x hx => mem_Ico.1 (mem_filter.1 hx).1) (fun x hx => mem_Ico.1 (mem_filter.1 hx).1)
  have hres' : (s' + t').image (· % n) = E := hres
  rw [hres'] at hkper hkb
  -- the period `n/hk` is a multiple of `L`
  obtain ⟨q, hq⟩ := hkn
  have hq0 : 0 < q := by
    by_contra hc; push Not at hc
    have : hk * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le hc
    omega
  have hnk : n / hk = q := by rw [hq, Int.mul_ediv_cancel_left _ hk0.ne']
  have hLq : L ∣ q := by
    rw [← hnk]
    by_cases hq1 : n / hk < n
    · exact period_mult hn hEb hL0 hLcl hLmin hkper
    · rw [show n / hk = n from le_antisymm (Int.ediv_le_self hk hn.le) (not_lt.1 hq1)]
      exact hLn
  obtain ⟨w, hw⟩ := hLq
  have hw0 : 0 < w := by
    by_contra hc; push Not at hc
    have : L * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL0.le hc
    omega
  have hnL : n / L = hk * w := by
    rw [hq, hw, show hk * (L * w) = L * (hk * w) by ring, Int.mul_ediv_cancel_left _ hL0.ne']
  have hkle : hk ≤ n / L := by rw [hnL]; nlinarith
  have := card_le_card (show s' ⊆ s' from Subset.refl _)
  rw [cs, ct] at hkb
  push_cast at hkb ⊢
  linarith

end Uq

end BridgePlan.Finite
