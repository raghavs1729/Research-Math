import P.Bridge.Finite.Common

/-!
# Residue classes modulo a divisor: closure and counting

Sets of residues are `Finset ℤ` inside `[0, m)`. A set closed under `v ↦ (v + d) % m` is closed under
`+ gcd(d, m)` (Bézout) and under every integer multiple of it; a set closed under `+g` (`g ∣ m`) is a
union of classes modulo `g`, so its size is `(m/g) · |X ∩ [0, g)|`.
-/

open Finset

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem emod_add_emod' (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

theorem closed_iter {L : Finset ℤ} {m d : ℤ} (hLb : ∀ v ∈ L, 0 ≤ v ∧ v < m)
    (hL : ∀ v ∈ L, (v + d) % m ∈ L) : ∀ j : ℕ, ∀ v ∈ L, (v + j * d) % m ∈ L := by
  intro j
  induction j with
  | zero =>
    intro v hv
    rw [Nat.cast_zero, zero_mul, add_zero, Int.emod_eq_of_lt (hLb v hv).1 (hLb v hv).2]; exact hv
  | succ j ih =>
    intro v hv
    have := hL _ (ih v hv)
    rwa [emod_add_emod', show v + ↑j * d + d = v + ↑(j + 1) * d by push_cast; ring] at this

/-- Closure under `+d` gives closure under every integer multiple of `gcd(d, m)`. -/
theorem closed_gcd {L : Finset ℤ} {m d : ℤ} (hm : 0 < m) (hLb : ∀ v ∈ L, 0 ≤ v ∧ v < m)
    (hL : ∀ v ∈ L, (v + d) % m ∈ L) : ∀ i : ℤ, ∀ v ∈ L, (v + i * (Int.gcd d m : ℤ)) % m ∈ L := by
  intro i v hv
  set x := Int.gcdA d m
  set y := Int.gcdB d m
  have hb := Int.gcd_eq_gcd_ab d m
  set j := ((i * x) % m).toNat with hj
  have hj' : (j : ℤ) = (i * x) % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  have := closed_iter hLb hL j v hv
  rwa [show (v + (j : ℤ) * d) % m = (v + i * (Int.gcd d m : ℤ)) % m by
    apply emod_eq_emod_of_dvd_sub' m
    rw [hj', hb]
    have := dvd_sub_emod m (i * x)
    have e : v + (i * x) % m * d - (v + i * (d * x + m * y)) = -((i * x - (i * x) % m) * d) - m * (i * y) := by ring
    rw [e]
    exact dvd_sub (dvd_neg.2 (dvd_mul_of_dvd_left this d)) (dvd_mul_right m _)] at this
where
  emod_eq_emod_of_dvd_sub' (m : ℤ) {a b : ℤ} (h : m ∣ a - b) : a % m = b % m :=
    (Int.emod_emod_of_dvd _ (dvd_refl m)).symm.trans (by
      rw [Int.emod_emod_of_dvd _ (dvd_refl m)]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2
        (Int.emod_eq_zero_of_dvd h))

/-- A set of residues closed under `+g` (`g ∣ m`) has size `(m/g)·|X ∩ [0, g)|`. -/
theorem card_closed {X : Finset ℤ} {m g : ℤ} (hg : 0 < g) (hgm : g ∣ m) (hm : 0 < m)
    (hXb : ∀ v ∈ X, 0 ≤ v ∧ v < m) (hX : ∀ i : ℤ, ∀ v ∈ X, (v + i * g) % m ∈ X) :
    (X.card : ℤ) = (m / g) * (X.filter (· < g)).card := by
  obtain ⟨k, hk⟩ := hgm
  have hk0 : 0 < k := by nlinarith
  rw [hk, Int.mul_ediv_cancel_left _ hg.ne']
  have : X.card = ((X.filter (· < g)) ×ˢ (range k.toNat)).card := by
    apply card_bij' (fun v _ => (v % g, (v / g).toNat)) (fun p _ => p.1 + p.2 * g)
    · intro v hv
      have hvb := hXb v hv
      simp only [mem_product, mem_filter, mem_range]
      refine ⟨⟨?_, Int.emod_lt_of_pos v hg⟩, ?_⟩
      · have := hX (-(v / g)) v hv
        rwa [show v + -(v / g) * g = v % g by rw [Int.emod_def]; ring,
          Int.emod_eq_of_lt (Int.emod_nonneg v hg.ne') (by have := Int.emod_lt_of_pos v hg; nlinarith)]
          at this
      · have h1 : v / g < k := by
          rw [Int.ediv_lt_iff_lt_mul hg]; nlinarith
        have h2 := Int.ediv_nonneg hvb.1 hg.le
        omega
    · intro p hp
      simp only [mem_product, mem_filter, mem_range] at hp
      have hpb := hXb p.1 hp.1.1
      have := hX p.2 p.1 hp.1.1
      rwa [Int.emod_eq_of_lt (by nlinarith) (by
        have : (p.2 : ℤ) + 1 ≤ k := by omega
        nlinarith)] at this
    · intro v hv
      have hvb := hXb v hv
      simp only
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg hvb.1 hg.le), Int.emod_def]; ring
    · intro p hp
      simp only [mem_product, mem_filter, mem_range] at hp
      have hpb := hXb p.1 hp.1.1
      have h1 : (p.1 + p.2 * g) % g = p.1 := by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hpb.1 hp.1.2]
      have h2 : (p.1 + p.2 * g) / g = p.2 := by
        rw [Int.add_mul_ediv_right _ _ hg.ne', Int.ediv_eq_zero_of_lt hpb.1 hp.1.2, zero_add]
      simp only [h1, h2, Int.toNat_natCast]
  rw [this, card_product, card_range]; push_cast
  rw [Int.toNat_of_nonneg hk0.le]; ring

end BridgePlan.Finite
