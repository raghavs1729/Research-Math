import P.Bridge.Finite2.Runs3.Contacts
import P.Bridge.Finite2.Runs3.Gap

/-!
# First and last elements of runs as lift indices

For a lift `R : RunLift U k` (`k > 0`): `x` is a first element of a run of `U` iff `x ≡ R.S j` for some
`j < k`, and a last element iff `x ≡ R.S j + R.L j - 1`; distinct `j < k` give distinct residues.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

namespace RunLift

variable {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) (hk : 0 < k)

omit [Fact p.Prime] in
/-- Reduce an index into `[0, k)`. -/
theorem _root_.BridgePlan.Finite2.reduce_idx {k : ℕ} (hk : 0 < k) (i : ℤ) :
    ∃ j : ℕ, j < k ∧ ∃ q : ℤ, i = j + k * q := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h0 := Int.emod_nonneg i hk'.ne'
  have h1 := Int.emod_lt_of_pos i hk'
  refine ⟨(i % k).toNat, by omega, i / k, ?_⟩
  rw [Int.toNat_of_nonneg h0]; have := Int.emod_add_ediv_mul i k; linarith

theorem S_mem (i : ℤ) : ((R.S i : ℤ) : ZMod p) ∈ U :=
  (R.mem _).2 ⟨i, le_rfl, by have := R.pos i; omega⟩

theorem E_mem (i : ℤ) : ((R.S i + R.L i - 1 : ℤ) : ZMod p) ∈ U :=
  (R.mem _).2 ⟨i, by have := R.pos i; omega, by omega⟩

theorem isFirst_S (i : ℤ) : IsFirst U ((R.S i : ℤ) : ZMod p) := by
  refine ⟨R.S_mem i, fun h => ?_⟩
  rw [show ((R.S i : ℤ) : ZMod p) - 1 = ((R.S i - 1 : ℤ) : ZMod p) by push_cast; ring, R.mem] at h
  obtain ⟨i', h1, h2⟩ := h
  rcases lt_trichotomy i' i with hlt | heq | hgt
  · have := R.gap i'; have := R.S_le_iff.2 (show i' + 1 ≤ i by omega); omega
  · subst heq; omega
  · have := R.S_le_iff.2 (show i ≤ i' by omega); omega

theorem isLast_E (i : ℤ) : IsLast U ((R.S i + R.L i - 1 : ℤ) : ZMod p) := by
  refine ⟨R.E_mem i, fun h => ?_⟩
  rw [show ((R.S i + R.L i - 1 : ℤ) : ZMod p) + 1 = ((R.S i + R.L i : ℤ) : ZMod p) by push_cast; ring,
    R.mem] at h
  obtain ⟨i', h1, h2⟩ := h
  rcases lt_trichotomy i' i with hlt | heq | hgt
  · have := R.pos i; have := R.gap i'; have := R.S_le_iff.2 (show i' + 1 ≤ i by omega); omega
  · subst heq; omega
  · have := R.gap i; have := R.S_le_iff.2 (show i + 1 ≤ i' by omega); omega

include hk in
/-- Every first element is a start of the lift with index in `[0, k)`. -/
theorem exists_of_isFirst {x : ZMod p} (hx : IsFirst U x) :
    ∃ j : ℕ, j < k ∧ ((R.S j : ℤ) : ZMod p) = x := by
  obtain ⟨n, -, -, rfl⟩ := exists_rep (p := p) 0 x
  obtain ⟨i, h1, h2⟩ := (R.mem n).1 hx.1
  have hn : n = R.S i := by
    by_contra hne
    exact hx.2 (by
      rw [show ((n : ℤ) : ZMod p) - 1 = ((n - 1 : ℤ) : ZMod p) by push_cast; ring, R.mem]
      exact ⟨i, by omega, by omega⟩)
  obtain ⟨j, hj, q, rfl⟩ := reduce_idx hk i
  refine ⟨j, hj, ?_⟩
  rw [hn, R.perS_mul]; push_cast; simp

include hk in
theorem exists_of_isLast {x : ZMod p} (hx : IsLast U x) :
    ∃ j : ℕ, j < k ∧ ((R.S j + R.L j - 1 : ℤ) : ZMod p) = x := by
  obtain ⟨n, -, -, rfl⟩ := exists_rep (p := p) 0 x
  obtain ⟨i, h1, h2⟩ := (R.mem n).1 hx.1
  have hn : n = R.S i + R.L i - 1 := by
    by_contra hne
    exact hx.2 (by
      rw [show ((n : ℤ) : ZMod p) + 1 = ((n + 1 : ℤ) : ZMod p) by push_cast; ring, R.mem]
      exact ⟨i, by omega, by omega⟩)
  obtain ⟨j, hj, q, rfl⟩ := reduce_idx hk i
  refine ⟨j, hj, ?_⟩
  rw [hn, R.perS_mul, R.perL_mul]; push_cast; simp

/-- Starts with indices in `[0, k)` are distinct residues. -/
theorem S_inj {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (e : ((R.S j : ℤ) : ZMod p) = ((R.S j' : ℤ) : ZMod p)) : j = j' := by
  have h0 := R.perS 0
  rw [zero_add] at h0
  have a1 := R.S_le_iff.2 (show (0 : ℤ) ≤ j by positivity)
  have a2 := R.S_lt_iff.2 (show (j : ℤ) < k by exact_mod_cast hj)
  have a3 := R.S_le_iff.2 (show (0 : ℤ) ≤ j' by positivity)
  have a4 := R.S_lt_iff.2 (show (j' : ℤ) < k by exact_mod_cast hj')
  have := cast_eq_iff_of_window (a := R.S 0) ⟨a1, by omega⟩ ⟨a3, by omega⟩ e
  exact_mod_cast R.S_strictMono.injective this

theorem E_inj {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (e : ((R.S j + R.L j - 1 : ℤ) : ZMod p) = ((R.S j' + R.L j' - 1 : ℤ) : ZMod p)) : j = j' := by
  have h0 := R.perS 0
  rw [zero_add] at h0
  have g1 := R.gap j; have g2 := R.gap j'
  have l1 := R.pos j; have l2 := R.pos j'
  have a1 := R.S_le_iff.2 (show (0 : ℤ) ≤ j by positivity)
  have a2 := R.S_le_iff.2 (show (j : ℤ) + 1 ≤ k by exact_mod_cast hj)
  have a3 := R.S_le_iff.2 (show (0 : ℤ) ≤ j' by positivity)
  have a4 := R.S_le_iff.2 (show (j' : ℤ) + 1 ≤ k by exact_mod_cast hj')
  have := cast_eq_iff_of_window (a := R.S 0) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := R.S_le_iff.2 (show (j : ℤ) + 1 ≤ j' by exact_mod_cast h); omega
  · have := R.S_le_iff.2 (show (j' : ℤ) + 1 ≤ j by exact_mod_cast h); omega

end RunLift

/-- First elements of `A` from a lift of `W = -A`: the reflections of the last elements of `W`. -/
theorem isFirst_neg {A : Finset (ZMod p)} {x : ZMod p} :
    IsFirst A x ↔ IsLast (A.image (fun y => -y)) (-x) := by
  simp only [IsFirst, IsLast, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h1, rfl⟩, fun ⟨y, hy, e⟩ => h2 (by rw [show x - 1 = y by linear_combination e]; exact hy)⟩
  · rintro ⟨⟨y, hy, e⟩, h2⟩
    rw [show x = y by linear_combination e]
    exact ⟨hy, fun h => h2 ⟨y - 1, h, by linear_combination e⟩⟩

theorem isLast_neg {A : Finset (ZMod p)} {x : ZMod p} :
    IsLast A x ↔ IsFirst (A.image (fun y => -y)) (-x) := by
  simp only [IsFirst, IsLast, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h1, rfl⟩, fun ⟨y, hy, e⟩ => h2 (by rw [show x + 1 = y by linear_combination e]; exact hy)⟩
  · rintro ⟨⟨y, hy, e⟩, h2⟩
    rw [show x = y by linear_combination e]
    exact ⟨hy, fun h => h2 ⟨y + 1, h, by linear_combination e⟩⟩

end BridgePlan.Finite2
