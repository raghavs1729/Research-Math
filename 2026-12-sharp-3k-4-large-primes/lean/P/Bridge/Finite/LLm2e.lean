import P.Bridge.Finite.LCount

/-!
# Residue lemmas for the end of the case `l = m − 2`

Sets of residues modulo `n` are finite sets of integers in `[0, n)`. `cends X n d`: the points `x`
with `x + d ∉ X` (cyclically); `cstarts`: with `x − d ∉ X`.

* `exists_start`, `exists_end`: an integer interval from a non-point to a point contains a run start
  (resp. end).
* `orbit_end`: leaving `X` along `x, x + d, x + 2d, …` passes an end.
* `orbit_reach`: `x + jd ≡ y (mod n)` for some `j ≥ 0` when `gcd(d, n) ∣ y − x`.
* `ap_index`: if `gcd(d, n) = 1` and `s` is the only end, every `x ∈ X` is `s − i d` with `i < |X|`.
-/

open Finset

namespace BridgePlan.Finite

def cends (X : Finset ℤ) (n d : ℤ) : Finset ℤ := X.filter (fun x => (x + d) % n ∉ X)

def cstarts (X : Finset ℤ) (n d : ℤ) : Finset ℤ := X.filter (fun x => (x - d) % n ∉ X)

theorem exists_start (X : Finset ℤ) {lo hi : ℤ} (hlh : lo < hi) (hlo : lo ∉ X) (hhi : hi ∈ X) :
    ∃ x, lo < x ∧ x ≤ hi ∧ x ∈ X ∧ x - 1 ∉ X := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hi - lo = k := ⟨(hi - lo).toNat, by omega⟩
  induction k generalizing hi with
  | zero => omega
  | succ k ih =>
    by_cases h1 : hi - 1 ∈ X
    · obtain ⟨x, h1', h2', h3', h4'⟩ := ih (hi := hi - 1) (by
        by_contra hc; have : hi - 1 = lo := by omega
        exact hlo (this ▸ h1)) h1 (by push_cast at hk; omega)
      exact ⟨x, h1', by omega, h3', h4'⟩
    · exact ⟨hi, hlh, le_rfl, hhi, h1⟩

theorem exists_end (X : Finset ℤ) {lo hi : ℤ} (hlh : lo < hi) (hlo : lo ∈ X) (hhi : hi ∉ X) :
    ∃ x, lo ≤ x ∧ x < hi ∧ x ∈ X ∧ x + 1 ∉ X := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hi - lo = k := ⟨(hi - lo).toNat, by omega⟩
  induction k generalizing lo with
  | zero => omega
  | succ k ih =>
    by_cases h1 : lo + 1 ∈ X
    · obtain ⟨x, h1', h2', h3', h4'⟩ := ih (lo := lo + 1) (by
        by_contra hc; have : lo + 1 = hi := by omega
        exact hhi (this ▸ h1)) h1 (by push_cast at hk; omega)
      exact ⟨x, by omega, h2', h3', h4'⟩
    · exact ⟨lo, le_rfl, hlh, hlo, h1⟩

theorem orbit_end {X : Finset ℤ} {n d : ℤ} (hn : 0 < n) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n) :
    ∀ j : ℕ, ∀ x ∈ X, (x + j * d) % n ∉ X → ∃ i : ℕ, i < j ∧ (x + i * d) % n ∈ cends X n d := by
  intro j
  induction j with
  | zero =>
    intro x hx h
    exact absurd (by simpa [Int.emod_eq_of_lt (hX x hx).1 (hX x hx).2] using hx) h
  | succ j ih =>
    intro x hx h
    by_cases h1 : (x + d) % n ∈ X
    · obtain ⟨i, hi, he⟩ := ih _ h1 (by
        rwa [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod,
          show x + d + j * d = x + ((j + 1 : ℕ) : ℤ) * d by push_cast; ring])
      refine ⟨i + 1, by omega, ?_⟩
      rwa [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod,
        show x + d + i * d = x + ((i + 1 : ℕ) : ℤ) * d by push_cast; ring] at he
    · refine ⟨0, by omega, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Int.emod_eq_of_lt (hX x hx).1 (hX x hx).2]
      exact mem_filter.2 ⟨hx, h1⟩

theorem orbit_reach {n d x y : ℤ} (hn : 0 < n) (hg : (Int.gcd d n : ℤ) ∣ y - x) :
    ∃ j : ℕ, (x + j * d) % n = y % n := by
  obtain ⟨k, hk⟩ := hg
  have hb := Int.gcd_eq_gcd_ab d n
  set j' := k * Int.gcdA d n
  refine ⟨(j' % n).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
  have e1 : (x + j' % n * d) % n = (x + j' * d) % n := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.mul_emod,
      ← Int.add_emod]
  rw [e1]
  have e2 : x + j' * d = y + n * (-(k * Int.gcdB d n)) := by
    have : y - x = (d * Int.gcdA d n + n * Int.gcdB d n) * k := by rw [← hb]; exact hk
    simp only [j']; linarith
  rw [e2, Int.add_mul_emod_self_left]

/-- Generator case: the index of a point from the unique end. -/
theorem ap_index {X : Finset ℤ} {n d s d' : ℤ} (hn : 0 < n) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n)
    (hg : Int.gcd d n = 1) (hd' : (d * d') % n = 1 % n) (hs : ∀ e ∈ cends X n d, e = s)
    {x : ℤ} (hx : x ∈ X) : ((s - x) * d') % n < X.card := by
  set i := ((s - x) * d') % n with hi
  have hi0 : 0 ≤ i := Int.emod_nonneg _ hn.ne'
  have hin : i < n := Int.emod_lt_of_pos _ hn
  have hcop : ∀ u : ℤ, n ∣ u * d → n ∣ u := fun u hu => by
    have : IsCoprime n d := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hg
    exact this.dvd_of_dvd_mul_right hu
  have hxs : (x + i * d) % n = s % n := by
    have : (i * d) % n = (s - x) % n := by
      rw [hi, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.mul_emod,
        show (s - x) * d' * d = (s - x) * (d * d') by ring, Int.mul_emod, hd', ← Int.mul_emod,
        mul_one]
    rw [Int.add_emod, this, ← Int.add_emod]; ring_nf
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
    have hdv := hcop _ this
    have : i - i0 = 0 := by
      obtain ⟨k, hk⟩ := hdv
      have : k = 0 := by
        have : 0 < k ∨ k ≤ 0 := by omega
        rcases this with h' | h'
        · nlinarith
        · by_contra hk0; have : k < 0 := by omega
          have : (i0 : ℤ) < j := by exact_mod_cast hi0j
          nlinarith
      rw [hk, this, mul_zero]
    have : (i0 : ℤ) < j := by exact_mod_cast hi0j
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
    obtain ⟨k, hk⟩ := hcop _ this
    have hj1 : (j : ℤ) ≤ i := by omega
    have hj2 : (j' : ℤ) ≤ i := by omega
    have hj3 : (0 : ℤ) ≤ j := by positivity
    have hj4 : (0 : ℤ) ≤ j' := by positivity
    have : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h' | h'
      · nlinarith
      · nlinarith
    rw [this, mul_zero, sub_eq_zero] at hk
    exact_mod_cast hk
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

end BridgePlan.Finite
