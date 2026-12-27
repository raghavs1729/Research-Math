import P.Bridge.Finite2.Runs3.LiftExists

/-!
# Gap tables (Definition `w9-table`, Lemma `w9-table`)

`RunLift.pos R n`: the index `i` with `S (i-1) ≤ n < S i`; a residue outside `U` lies in the gap before
run `pos n`. For lifts `RW` of `W = -Z`, `RX` of `X`, `RY` of `Y` with `X + Y` disjoint from `W`,
`gtab RW RX RY j l = RW.pos (RX.S j + RY.S l)` is the gap table: the interval `X_j + Y_l` lies in the gap
`G_{gtab j l}` (`gtab_lo`, `gtab_hi`), the table is nondecreasing and `F(j+α,l) = F(j,l)+γ = F(j,l+β)`.
Index shifts and reflection of lifts (`RunLift.shift`, `RunLift.neg`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

namespace RunLift

variable {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k)

theorem S_unbounded_above (_hk : 0 < k) (n : ℤ) : ∃ i, n < R.S i := by
  refine ⟨k * ((n - R.S 0).toNat + 1), ?_⟩
  have := R.perS_mul 0 ((n - R.S 0).toNat + 1)
  simp only [zero_add] at this
  rw [this]
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have : ((n - R.S 0).toNat : ℤ) + 1 ≤ p * (((n - R.S 0).toNat : ℤ) + 1) := by nlinarith
  omega

theorem S_unbounded_below (_hk : 0 < k) (n : ℤ) : ∃ i, R.S i ≤ n := by
  refine ⟨k * (-((R.S 0 - n).toNat : ℤ)), ?_⟩
  have := R.perS_mul 0 (-((R.S 0 - n).toNat : ℤ))
  simp only [zero_add] at this
  rw [this, mul_neg]
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h0 : (0 : ℤ) ≤ ((R.S 0 - n).toNat : ℤ) := by positivity
  have : ((R.S 0 - n).toNat : ℤ) ≤ p * ((R.S 0 - n).toNat : ℤ) := by nlinarith
  omega

theorem exists_pos (hk : 0 < k) (n : ℤ) : ∃ i, R.S (i - 1) ≤ n ∧ n < R.S i := by
  obtain ⟨i1, hi1⟩ := R.S_unbounded_above hk n
  obtain ⟨i0, hi0⟩ := R.S_unbounded_below hk n
  have hlt : i0 < i1 := R.S_lt_iff.1 (by omega)
  set T := (Icc i0 i1).filter (fun i => R.S i ≤ n)
  have hT : T.Nonempty := ⟨i0, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hlt.le⟩, hi0⟩⟩
  have hm := mem_filter.1 (T.max'_mem hT)
  refine ⟨T.max' hT + 1, by simpa using hm.2, ?_⟩
  by_contra hc; push Not at hc
  have hle : T.max' hT + 1 ≤ i1 := by
    by_contra h'; push Not at h'
    have : T.max' hT = i1 := by have := (mem_Icc.1 hm.1).2; omega
    rw [this] at hm; omega
  have := T.le_max' (T.max' hT + 1) (mem_filter.2 ⟨mem_Icc.2 ⟨by have := (mem_Icc.1 hm.1).1; omega,
    hle⟩, hc⟩)
  omega

/-- The index of the first run starting after `n`. -/
noncomputable def ipos (hk : 0 < k) (n : ℤ) : ℤ := Classical.choose (R.exists_pos hk n)

variable (hk : 0 < k)

theorem ipos_spec (n : ℤ) : R.S (R.ipos hk n - 1) ≤ n ∧ n < R.S (R.ipos hk n) :=
  Classical.choose_spec (R.exists_pos hk n)

theorem ipos_eq {n i : ℤ} (h1 : R.S (i - 1) ≤ n) (h2 : n < R.S i) : R.ipos hk n = i := by
  obtain ⟨h3, h4⟩ := R.ipos_spec hk n
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := R.S_le_iff.2 (show R.ipos hk n ≤ i - 1 by omega); omega
  · have := R.S_le_iff.2 (show i ≤ R.ipos hk n - 1 by omega); omega

theorem ipos_mono {n m : ℤ} (h : n ≤ m) : R.ipos hk n ≤ R.ipos hk m := by
  obtain ⟨-, h2⟩ := R.ipos_spec hk m
  obtain ⟨h3, -⟩ := R.ipos_spec hk n
  by_contra hc; push Not at hc
  have := R.S_le_iff.2 (show R.ipos hk m ≤ R.ipos hk n - 1 by omega)
  omega

theorem ipos_add_p (n : ℤ) : R.ipos hk (n + p) = R.ipos hk n + k := by
  obtain ⟨h1, h2⟩ := R.ipos_spec hk n
  apply R.ipos_eq hk
  · rw [show R.ipos hk n + k - 1 = R.ipos hk n - 1 + k by ring, R.perS]; omega
  · rw [R.perS]; omega

/-- A point outside `U` lies after the end of run `pos n - 1`. -/
theorem ipos_gap {n : ℤ} (hn : (n : ZMod p) ∉ U) :
    R.S (R.ipos hk n - 1) + R.L (R.ipos hk n - 1) ≤ n := by
  by_contra hc; push Not at hc
  exact hn ((R.mem n).2 ⟨_, (R.ipos_spec hk n).1, hc⟩)

/-- Index shift of a lift (another choice of the run numbered `0`). -/
def shift (t : ℤ) : RunLift U k where
  S i := R.S (i + t)
  L i := R.L (i + t)
  perS i := by rw [show i + k + t = i + t + k by ring, R.perS]
  perL i := by rw [show i + k + t = i + t + k by ring, R.perL]
  pos i := R.pos (i + t)
  gap i := by rw [show i + 1 + t = i + t + 1 by ring]; exact R.gap _
  mem n := by
    rw [R.mem]
    exact ⟨fun ⟨i, h⟩ => ⟨i - t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨i + t, h⟩⟩

/-- Reflection: a lift of `-U`, run `i` being the reflection of run `-i`. -/
def neg : RunLift (U.image (fun x => -x)) k where
  S i := -(R.S (-i) + R.L (-i) - 1)
  L i := R.L (-i)
  perS i := by
    have h1 := R.perS (-i - k)
    have h2 := R.perL (-i - k)
    rw [show -i - k + k = -i by ring] at h1 h2
    rw [show -(i + k) = -i - k by ring]; omega
  perL i := by
    have h2 := R.perL (-i - k)
    rw [show -i - k + k = -i by ring] at h2
    rw [show -(i + k) = -i - k by ring]; exact h2.symm
  pos i := R.pos (-i)
  gap i := by
    have := R.gap (-i - 1)
    rw [show -i - 1 + 1 = -i by ring] at this
    rw [show -(i + 1) = -i - 1 by ring]; omega
  mem n := by
    have e : ((n : ZMod p) ∈ U.image (fun x => -x)) ↔ ((-n : ℤ) : ZMod p) ∈ U := by
      simp only [mem_image, Int.cast_neg]
      exact ⟨fun ⟨x, hx, h⟩ => by rw [← h, neg_neg]; exact hx, fun h => ⟨_, h, neg_neg _⟩⟩
    rw [e, R.mem]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨-i, by simp only [neg_neg]; omega, by simp only [neg_neg]; omega⟩
    · rintro ⟨i, h1, h2⟩; exact ⟨-i, by omega, by omega⟩

end RunLift

section Table

variable {W X Y : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α)
  (RY : RunLift Y β) (hγ : 0 < γ)

/-- The gap table `F[X, Y; W]`. -/
noncomputable def gtab (j l : ℤ) : ℤ := RW.ipos hγ (RX.S j + RY.S l)

variable (hav : ∀ x ∈ X, ∀ y ∈ Y, x + y ∉ W)
include hav

/-- Every integer of `X_j + Y_l` has its residue outside `W`. -/
theorem sum_not_mem {j l n : ℤ} (h1 : RX.S j + RY.S l ≤ n)
    (h2 : n ≤ RX.S j + RX.L j + RY.S l + RY.L l - 2) : (n : ZMod p) ∉ W := by
  have hx := RX.pos j; have hy := RY.pos l
  set x := min (RX.S j + RX.L j - 1) (n - RY.S l)
  have hxX : ((x : ℤ) : ZMod p) ∈ X := (RX.mem x).2 ⟨j, by omega, by omega⟩
  have hyY : ((n - x : ℤ) : ZMod p) ∈ Y := (RY.mem (n - x)).2 ⟨l, by omega, by omega⟩
  have := hav _ hxX _ hyY
  rwa [← Int.cast_add, show x + (n - x) = n by ring] at this

/-- Lemma `w9-table`(a), lower end. -/
theorem gtab_lo (j l : ℤ) :
    RW.S (gtab RW RX RY hγ j l - 1) + RW.L (gtab RW RX RY hγ j l - 1) ≤ RX.S j + RY.S l :=
  RW.ipos_gap hγ (sum_not_mem RX RY hav le_rfl (by have := RX.pos j; have := RY.pos l; omega))

/-- Lemma `w9-table`(a), upper end. -/
theorem gtab_hi (j l : ℤ) :
    RX.S j + RX.L j + RY.S l + RY.L l - 2 < RW.S (gtab RW RX RY hγ j l) := by
  by_contra hc; push Not at hc
  have h1 := (RW.ipos_spec hγ (RX.S j + RY.S l)).2
  have hS : ((RW.S (gtab RW RX RY hγ j l) : ℤ) : ZMod p) ∈ W :=
    (RW.mem _).2 ⟨_, le_rfl, by have := RW.pos (gtab RW RX RY hγ j l); omega⟩
  exact sum_not_mem RX RY hav (le_of_lt h1) hc hS

end Table

section TableProps

variable {W X Y : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α)
  (RY : RunLift Y β) (hγ : 0 < γ)

/-- Lemma `w9-table`(b): periodicity. -/
theorem gtab_add_left (j l : ℤ) : gtab RW RX RY hγ (j + α) l = gtab RW RX RY hγ j l + γ := by
  unfold gtab; rw [RX.perS, show RX.S j + p + RY.S l = RX.S j + RY.S l + p by ring, RW.ipos_add_p]

theorem gtab_add_right (j l : ℤ) : gtab RW RX RY hγ j (l + β) = gtab RW RX RY hγ j l + γ := by
  unfold gtab; rw [RY.perS, ← add_assoc, RW.ipos_add_p]

/-- Lemma `w9-table`(b): monotonicity. -/
theorem gtab_mono {j j' l l' : ℤ} (hj : j ≤ j') (hl : l ≤ l') :
    gtab RW RX RY hγ j l ≤ gtab RW RX RY hγ j' l' :=
  RW.ipos_mono hγ (add_le_add (RX.S_le_iff.2 hj) (RY.S_le_iff.2 hl))

end TableProps

end BridgePlan.Finite2
