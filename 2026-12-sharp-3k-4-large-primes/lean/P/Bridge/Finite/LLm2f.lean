import P.Bridge.Finite.LLm2e
import P.Bridge.Finite.LClass

/-!
# The non-generator case (w4b l.1265–1270)

`X ⊆ ℤ/n`, `n` odd, `|X| = (n − 1)/2`, with at most one `d`-end, `g = gcd(d, n) > 1`: at most one
class modulo `g` (a `d`-cycle) is partial, so some class is full and some empty, and then every block
of `g` consecutive residues holds a `1`-start (or a `1`-end) of `X`: at least `n/g ≥ 3` of them.
-/

open Finset

namespace BridgePlan.Finite

set_option maxHeartbeats 1600000 in
theorem nongen_false {X : Finset ℤ} {n d : ℤ} (hn : 7 ≤ n) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n)
    (hc : 2 * (X.card : ℤ) + 1 = n) (hd0 : 0 < d) (hdn : d < n) (hg1 : Int.gcd d n ≠ 1)
    (hE : (cends X n d).card ≤ 1) (hS1 : (cstarts X n 1).card ≤ 2) (hE1 : (cends X n 1).card ≤ 2) :
    False := by
  classical
  have hnpos : 0 < n := by omega
  set g : ℤ := (Int.gcd d n : ℤ) with hgdef
  have hgd : g ∣ d := Int.gcd_dvd_left d n
  have hgn : g ∣ n := Int.gcd_dvd_right d n
  have hg0 : 0 < g := by
    have : Int.gcd d n ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    omega
  have hg2 : 2 ≤ g := by
    have : (Int.gcd d n : ℤ) ≠ 1 := by exact_mod_cast hg1
    omega
  have hgle : g ≤ d := Int.le_of_dvd hd0 hgd
  obtain ⟨k, hk⟩ := hgn
  have hk0 : 0 < k := by
    rcases lt_trichotomy k 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hk; omega
    · exact h'
  have hk3 : 3 ≤ k := by
    have hodd : n % 2 = 1 := by omega
    have hk1 : k ≠ 1 := by intro e; rw [e, mul_one] at hk; omega
    have hk2 : k ≠ 2 := by intro e; rw [e] at hk; omega
    omega
  have hg3 : 3 ≤ g := by
    have : g ≠ 2 := by intro e; rw [e] at hk; omega
    omega
  -- classes
  have hmodg : ∀ x, x % n % g = x % g := fun x => Int.emod_emod_of_dvd x ⟨k, hk⟩
  have hdg : ∀ x (i : ℤ), (x + i * d) % g = x % g := by
    intro x i; obtain ⟨u, hu⟩ := hgd; rw [hu, show x + i * (g * u) = x + g * (i * u) by ring,
      Int.add_mul_emod_self_left]
  let full := fun c : ℤ => ∀ r, 0 ≤ r → r < n → r % g = c → r ∈ X
  let empty := fun c : ℤ => ∀ r, 0 ≤ r → r < n → r % g = c → r ∉ X
  -- a partial class contains a `d`-end
  have hpart : ∀ c, ¬ full c → ¬ empty c → c ∈ (cends X n d).image (· % g) := by
    intro c hf he
    simp only [full, empty, not_forall, not_not] at hf he
    obtain ⟨y, hy0, hy1, hyc, hyX⟩ := hf
    obtain ⟨x, hx0, hx1, hxc, hxX⟩ := he
    obtain ⟨j, hj⟩ := orbit_reach (d := d) (x := x) (y := y) hnpos (by
      rw [← hgdef]; exact Int.ModEq.dvd (hxc.trans hyc.symm))
    rw [Int.emod_eq_of_lt hy0 hy1] at hj
    obtain ⟨i, -, he⟩ := orbit_end hnpos hX j x hxX (by rw [hj]; exact hyX)
    exact mem_image.2 ⟨_, he, by rw [hmodg, hdg, hxc]⟩
  have hcl : ∀ c, 0 ≤ c → c < g → (((Ico 0 n).filter (fun r => r % g = c)).card : ℤ) = k :=
    fun c h0 h1 => card_class hg0 hk0 hk h0 h1
  have hXc : ∀ c, 0 ≤ c → c < g → ((X.filter (fun x => x % g = c)).card : ℤ) ≤ k := by
    intro c h0 h1
    rw [← hcl c h0 h1]
    exact_mod_cast card_le_card (fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_Ico.2 (hX x hx1), hx2⟩)
  have hXfull : ∀ c, 0 ≤ c → c < g → full c → ((X.filter (fun x => x % g = c)).card : ℤ) = k := by
    intro c h0 h1 hf
    rw [← hcl c h0 h1]
    congr 2; ext r; simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨hr, hrc⟩; exact ⟨hX r hr, hrc⟩
    · rintro ⟨⟨h0', h1'⟩, hrc⟩; exact ⟨hf r h0' h1' hrc, hrc⟩
  have hXempty : ∀ c, empty c → X.filter (fun x => x % g = c) = ∅ := by
    intro c he
    ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hx hxc; exact he x (hX x hx).1 (hX x hx).2 hxc hx
  have hsum : X.card = ∑ c ∈ Ico 0 g, (X.filter (fun x => x % g = c)).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ hg0⟩)
  have hPa : ((Ico 0 g).filter (fun c => ¬ full c ∧ ¬ empty c)).card ≤ 1 := by
    refine (card_le_card (fun c hc => hpart c (mem_filter.1 hc).2.1 (mem_filter.1 hc).2.2)).trans
      (card_image_le.trans hE)
  -- a full class and an empty class
  have hX' : (X.card : ℤ) = ∑ c ∈ Ico 0 g, ((X.filter (fun x => x % g = c)).card : ℤ) := by
    rw [hsum]; push_cast; rfl
  have hfull : ∃ c, 0 ≤ c ∧ c < g ∧ full c := by
    by_contra hno
    push Not at hno
    have hsp := sum_filter_add_sum_filter_not (Ico 0 g) (fun c => ¬ full c ∧ ¬ empty c)
      (fun c => ((X.filter (fun x => x % g = c)).card : ℤ))
    have h1 : ∑ c ∈ (Ico 0 g).filter (fun c => ¬ full c ∧ ¬ empty c),
        ((X.filter (fun x => x % g = c)).card : ℤ) ≤
        ((Ico 0 g).filter (fun c => ¬ full c ∧ ¬ empty c)).card * k := by
      have := sum_le_sum (s := (Ico 0 g).filter (fun c => ¬ full c ∧ ¬ empty c))
        (f := fun c => ((X.filter (fun x => x % g = c)).card : ℤ)) (g := fun _ => k)
        (fun c hc => by
          obtain ⟨h0, h1⟩ := mem_Ico.1 (mem_filter.1 hc).1; exact hXc c h0 h1)
      rwa [sum_const, nsmul_eq_mul] at this
    have h2 : ∑ c ∈ (Ico 0 g).filter (fun c => ¬ (¬ full c ∧ ¬ empty c)),
        ((X.filter (fun x => x % g = c)).card : ℤ) = 0 := by
      apply sum_eq_zero
      intro c hc
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
      obtain ⟨h0, h1⟩ := mem_Ico.1 hc1
      have he : empty c := by
        by_contra he; exact hc2 ⟨hno c h0 h1, he⟩
      rw [hXempty c he]; simp
    have hP : (((Ico 0 g).filter (fun c => ¬ full c ∧ ¬ empty c)).card : ℤ) ≤ 1 := by
      exact_mod_cast hPa
    have : (X.card : ℤ) ≤ k := by
      rw [hX', ← hsp, h2]; nlinarith
    nlinarith
  have hempty : ∃ c, 0 ≤ c ∧ c < g ∧ empty c := by
    by_contra hno
    push Not at hno
    have h1 : ((Ico 0 g).filter (fun c => full c)).card * k ≤
        ∑ c ∈ (Ico 0 g).filter (fun c => full c), ((X.filter (fun x => x % g = c)).card : ℤ) := by
      have := sum_le_sum (s := (Ico 0 g).filter (fun c => full c))
        (g := fun c => ((X.filter (fun x => x % g = c)).card : ℤ)) (f := fun _ => k)
        (fun c hc => by
          obtain ⟨h0, h1⟩ := mem_Ico.1 (mem_filter.1 hc).1
          exact (hXfull c h0 h1 (mem_filter.1 hc).2).ge)
      rwa [sum_const, nsmul_eq_mul] at this
    have h2 : ∑ c ∈ (Ico 0 g).filter (fun c => full c), ((X.filter (fun x => x % g = c)).card : ℤ)
        ≤ ∑ c ∈ Ico 0 g, ((X.filter (fun x => x % g = c)).card : ℤ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hsplit := card_filter_add_card_filter_not (s := Ico 0 g) (p := fun c => full c)
    have hnf : (Ico 0 g).filter (fun c => ¬ full c) ⊆
        (Ico 0 g).filter (fun c => ¬ full c ∧ ¬ empty c) := by
      intro c hc
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
      obtain ⟨h0, h1⟩ := mem_Ico.1 hc1
      exact mem_filter.2 ⟨hc1, hc2, hno c h0 h1⟩
    have h3 := card_le_card hnf
    rw [Int.card_Ico] at hsplit
    have : (((Ico 0 g).filter (fun c => full c)).card : ℤ) ≥ g - 1 := by omega
    have : k * (g - 1) ≤ (X.card : ℤ) := by rw [hX']; nlinarith
    nlinarith
  obtain ⟨c0, hc00, hc0g, hc0⟩ := hfull
  obtain ⟨e0, he00, he0g, he0⟩ := hempty
  have hce : c0 ≠ e0 := by
    intro e; subst e
    exact he0 c0 hc00 (by omega) (Int.emod_eq_of_lt hc00 hc0g) (hc0 c0 hc00 (by omega)
      (Int.emod_eq_of_lt hc00 hc0g))
  have hjb : ∀ (j : ℤ), 0 ≤ j → j < k → ∀ c, 0 ≤ c → c < g → 0 ≤ c + j * g ∧ c + j * g < n ∧
      (c + j * g) % g = c := by
    intro j hj0 hj1 c h0 h1
    refine ⟨by positivity, by rw [hk]; nlinarith, ?_⟩
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  rcases lt_or_gt_of_ne (Ne.symm hce) with hlt | hlt
  · -- starts in `(e0 + jg, c0 + jg]`
    have hsub : (range k.toNat).image (fun j : ℕ => (j : ℤ)) ⊆ (cstarts X n 1).image (· / g) := by
      intro j hj
      obtain ⟨j, hj', rfl⟩ := mem_image.1 hj
      have hj1 : (j : ℤ) < k := by
        have h1 := Int.toNat_of_nonneg hk0.le
        have h2 : j < k.toNat := mem_range.1 hj'
        have h3 : (j : ℤ) < (k.toNat : ℤ) := by exact_mod_cast h2
        omega
      obtain ⟨hlo0, hlon, hloc⟩ := hjb j (by positivity) hj1 e0 he00 he0g
      obtain ⟨hhi0, hhin, hhic⟩ := hjb j (by positivity) hj1 c0 hc00 hc0g
      obtain ⟨x, hx1, hx2, hxX, hx'⟩ := exists_start X (lo := e0 + j * g) (hi := c0 + j * g)
        (by omega) (he0 _ hlo0 hlon hloc) (hc0 _ hhi0 hhin hhic)
      refine mem_image.2 ⟨x, mem_filter.2 ⟨hxX, by
        rwa [Int.emod_eq_of_lt (by omega) (by omega)]⟩, ?_⟩
      have : x = (x - j * g) + g * j := by ring
      rw [this, Int.add_mul_ediv_left _ _ hg0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    have := card_le_card hsub
    rw [card_image_of_injective _ (fun a b e => by exact_mod_cast e), card_range] at this
    have := (card_image_le (s := cstarts X n 1) (f := (· / g)))
    have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0.le
    omega
  · -- ends in `[c0 + jg, e0 + jg)`
    have hsub : (range k.toNat).image (fun j : ℕ => (j : ℤ)) ⊆ (cends X n 1).image (· / g) := by
      intro j hj
      obtain ⟨j, hj', rfl⟩ := mem_image.1 hj
      have hj1 : (j : ℤ) < k := by
        have h1 := Int.toNat_of_nonneg hk0.le
        have h2 : j < k.toNat := mem_range.1 hj'
        have h3 : (j : ℤ) < (k.toNat : ℤ) := by exact_mod_cast h2
        omega
      obtain ⟨hlo0, hlon, hloc⟩ := hjb j (by positivity) hj1 c0 hc00 hc0g
      obtain ⟨hhi0, hhin, hhic⟩ := hjb j (by positivity) hj1 e0 he00 he0g
      obtain ⟨x, hx1, hx2, hxX, hx'⟩ := exists_end X (lo := c0 + j * g) (hi := e0 + j * g)
        (by omega) (hc0 _ hlo0 hlon hloc) (he0 _ hhi0 hhin hhic)
      refine mem_image.2 ⟨x, mem_filter.2 ⟨hxX, by
        rwa [Int.emod_eq_of_lt (by omega) (by omega)]⟩, ?_⟩
      have : x = (x - j * g) + g * j := by ring
      rw [this, Int.add_mul_ediv_left _ _ hg0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    have := card_le_card hsub
    rw [card_image_of_injective _ (fun a b e => by exact_mod_cast e), card_range] at this
    have := (card_image_le (s := cends X n 1) (f := (· / g)))
    have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0.le
    omega

end BridgePlan.Finite
