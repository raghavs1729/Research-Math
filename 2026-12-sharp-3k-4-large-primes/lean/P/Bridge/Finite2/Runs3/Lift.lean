import P.Bridge.Finite2.Runs3.IntRuns
import P.Bridge.Defs

/-!
# Periodic run lifts of a subset of `ZMod p` (direction `1`)

A `RunLift U k` lists the runs of `U` as integer intervals `[S i, S i + L i)`, indexed by `i ∈ ℤ`, with
`S (i + k) = S i + p`, lengths `≥ 1` and gaps `≥ 1` (Definition `w9-table`, lifts of the runs).
`exists_runLift`: every `U ≠ ∅, univ` has one with `k = runs U 1`.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Periodic lift of the runs of `U` (direction `1`). -/
structure RunLift (U : Finset (ZMod p)) (k : ℕ) where
  S : ℤ → ℤ
  L : ℤ → ℤ
  perS : ∀ i, S (i + k) = S i + p
  perL : ∀ i, L (i + k) = L i
  pos : ∀ i, 1 ≤ L i
  gap : ∀ i, S i + L i < S (i + 1)
  mem : ∀ n : ℤ, (n : ZMod p) ∈ U ↔ ∃ i, S i ≤ n ∧ n < S i + L i

namespace RunLift

variable {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k)

theorem S_lt_succ (i : ℤ) : R.S i < R.S (i + 1) := by
  have := R.gap i; have := R.pos i; omega

theorem S_strictMono : StrictMono R.S := by
  intro i j hij
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = i + 1 + t := ⟨(j - i - 1).toNat, by omega⟩
  induction t with
  | zero => simpa using R.S_lt_succ i
  | succ t ih =>
    have := R.S_lt_succ (i + 1 + t)
    push_cast at this ⊢
    have h := ih (by omega)
    rw [show i + 1 + ((t : ℤ) + 1) = i + 1 + t + 1 by ring]
    omega

theorem S_lt_iff {i j : ℤ} : R.S i < R.S j ↔ i < j := R.S_strictMono.lt_iff_lt

theorem S_le_iff {i j : ℤ} : R.S i ≤ R.S j ↔ i ≤ j := R.S_strictMono.le_iff_le

/-- The run containing `n` is unique. -/
theorem run_unique {n i j : ℤ} (hi : R.S i ≤ n ∧ n < R.S i + R.L i)
    (hj : R.S j ≤ n ∧ n < R.S j + R.L j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := R.gap i; have := R.S_le_iff.2 (show i + 1 ≤ j by omega); omega
  · have := R.gap j; have := R.S_le_iff.2 (show j + 1 ≤ i by omega); omega

theorem perS_mul (i : ℤ) (q : ℤ) : R.S (i + k * q) = R.S i + p * q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show i + k * (q + 1) = i + k * q + k by ring, R.perS, ih]; ring
  | pred q ih =>
    have := R.perS (i + k * (-q - 1))
    rw [show i + k * (-q - 1) + k = i + k * -q by ring, ih] at this
    linarith

theorem perL_mul (i : ℤ) (q : ℤ) : R.L (i + k * q) = R.L i := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [show i + k * (q + 1) = i + k * q + k by ring, R.perL, ih]
  | pred q ih =>
    have := R.perL (i + k * (-q - 1))
    rw [show i + k * (-q - 1) + k = i + k * -q by ring, ih] at this
    exact this.symm

/-- Membership in a window of one period: the index lies in `[i₀, i₀ + k)`. -/
theorem mem_window {i₀ n : ℤ} (hn0 : R.S i₀ ≤ n) (hn1 : n < R.S i₀ + p) :
    (n : ZMod p) ∈ U ↔ ∃ i, i₀ ≤ i ∧ i < i₀ + k ∧ R.S i ≤ n ∧ n < R.S i + R.L i := by
  rw [R.mem]
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, ?_, ?_, h1, h2⟩
    · by_contra hc; push Not at hc
      have := R.gap i; have := R.S_le_iff.2 (show i + 1 ≤ i₀ by omega); omega
    · by_contra hc; push Not at hc
      have := R.S_le_iff.2 hc; have := R.perS i₀; omega
  · rintro ⟨i, -, -, h⟩; exact ⟨i, h⟩

/-- The residues of a window of `p` consecutive integers are all of `ZMod p`, once each. -/
theorem card_eq_sum (hk : 0 < k) : (U.card : ℤ) = ∑ i ∈ range k, R.L i := by
  classical
  set a := R.S 0
  set V := (Ico a (a + p)).filter (fun n : ℤ => (n : ZMod p) ∈ U)
  have hcast : (V.image (fun n : ℤ => (n : ZMod p))) = U := by
    ext x; simp only [mem_image, V, mem_filter, mem_Ico]
    constructor
    · rintro ⟨n, ⟨-, h⟩, rfl⟩; exact h
    · intro hx
      have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have h1 := Int.emod_nonneg ((x.val : ℤ) - a) hp0.ne'
      have h2 := Int.emod_lt_of_pos ((x.val : ℤ) - a) hp0
      have e : ((a + ((x.val : ℤ) - a) % p : ℤ) : ZMod p) = x := by
        rw [Int.cast_add, ZMod.intCast_mod, Int.cast_sub]; simp
      refine ⟨a + ((x.val : ℤ) - a) % p, ⟨⟨by omega, by omega⟩, ?_⟩, e⟩
      rw [e]; exact hx
  have hinj : Set.InjOn (fun n : ℤ => (n : ZMod p)) V := by
    intro n hn m hm e
    simp only [V, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hn hm
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    obtain ⟨c, hc⟩ := this
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h | h
      · nlinarith
      · nlinarith
    subst this; omega
  have hV : V = (range k).biUnion (fun i => Ico (R.S i) (R.S i + R.L i)) := by
    ext n
    simp only [V, mem_filter, mem_Ico, mem_biUnion, mem_range]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      obtain ⟨i, hi0, hi1, h2, h3⟩ := (R.mem_window h0 (by omega)).1 h
      exact ⟨i.toNat, by omega, by rw [Int.toNat_of_nonneg hi0]; omega,
        by rw [Int.toNat_of_nonneg hi0]; omega⟩
    · rintro ⟨i, hi, h2, h3⟩
      have hS0 : R.S 0 ≤ R.S i := R.S_le_iff.2 (by omega)
      have hSk : R.S (i + 1) ≤ R.S k := R.S_le_iff.2 (by omega)
      have hpk := R.perS 0; simp only [zero_add] at hpk
      have := R.gap i
      exact ⟨⟨by omega, by omega⟩, (R.mem n).2 ⟨i, h2, h3⟩⟩
  have hdisj : (↑(range k) : Set ℕ).PairwiseDisjoint (fun i : ℕ => Ico (R.S i) (R.S i + R.L i)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro n hn hn'
    simp only [mem_Ico] at hn hn'
    exact hij (by exact_mod_cast R.run_unique ⟨hn.1, hn.2⟩ ⟨hn'.1, hn'.2⟩)
  have hc : U.card = V.card := by rw [← card_image_of_injOn hinj, hcast]
  rw [hc, hV, card_biUnion hdisj]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [Int.card_Ico]; have := R.pos i; omega

end RunLift

end BridgePlan.Finite2
