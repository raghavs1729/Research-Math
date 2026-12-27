import P.Bridge.Finite2.Runs3.Sym
import P.Bridge.Finite2.Runs3.Rank

/-!
# The two other gap tables (Lemma `w9-inverse`)

For lifts `RW` of `W = -A` (3 runs), `RB`, `RC` with `B + C` disjoint from `W`, and `RA` the lift of `A`
obtained by reflecting `RW`, the gap table of `(B, A; -C)` is `1 - L(j, i)` with
`L(j, i) = min {l : F(j, l) > -i}` (`gtab_inv`).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Transport of a lift along an equality of sets. -/
def RunLift.congr {U U' : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) (h : U = U') : RunLift U' k where
  S := R.S
  L := R.L
  perS := R.perS
  perL := R.perL
  pos := R.pos
  gap := R.gap
  mem n := h ▸ R.mem n

theorem image_neg_neg (A : Finset (ZMod p)) : (A.image (fun x => -x)).image (fun x => -x) = A := by
  rw [image_image]; conv_rhs => rw [← image_id (s := A)]
  exact image_congr fun x _ => by simp

/-- The lift of `A` from the lift of `W = -A`. -/
def liftA {A : Finset (ZMod p)} (RW : RunLift (A.image (fun x => -x)) 3) : RunLift A 3 :=
  RW.neg.congr (image_neg_neg A)

theorem RunLift.end_mono {U : Finset (ZMod p)} {k : ℕ} (R : RunLift U k) {a b : ℤ} (h : a ≤ b) :
    R.S a + R.L a ≤ R.S b + R.L b := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · have := R.gap a; have := R.S_le_iff.2 (show a + 1 ≤ b by omega); have := R.pos b; omega

section

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c)

theorem exists_L (hc : 0 < c) (j i : ℤ) :
    ∃ l, gtab RW RB RC (by norm_num) j (l - 1) ≤ -i ∧ -i < gtab RW RB RC (by norm_num) j l := by
  set G := gtab RW RB RC (by norm_num)
  have hu : ∀ q : ℤ, G j (c * q) = G j 0 + 3 * q := fun q => by
    have := gtab_mul_right RW RB RC (by norm_num) j 0 q; simpa using this
  have a1 := le_abs_self i; have a2 := neg_abs_le i
  have a3 := le_abs_self (G j 0); have a4 := neg_abs_le (G j 0)
  obtain ⟨l₁, hl₁⟩ : ∃ l, -i < G j l := ⟨c * (|i| + |G j 0| + 1), by rw [hu]; linarith⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, G j l ≤ -i := ⟨c * (-(|i| + |G j 0| + 1)), by rw [hu]; linarith⟩
  have hlt : l₀ < l₁ := by
    by_contra h; push Not at h
    have hm : G j l₁ ≤ G j l₀ := gtab_mono RW RB RC (by norm_num) (le_refl j) h
    omega
  set T := (Icc l₀ l₁).filter (fun l => G j l ≤ -i)
  have hT : T.Nonempty := ⟨l₀, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hlt.le⟩, hl₀⟩⟩
  have hm := mem_filter.1 (T.max'_mem hT)
  refine ⟨T.max' hT + 1, by simpa using hm.2, ?_⟩
  by_contra hc'; push Not at hc'
  have hle : T.max' hT + 1 ≤ l₁ := by
    by_contra h'; push Not at h'
    have : T.max' hT = l₁ := by have := (mem_Icc.1 hm.1).2; omega
    rw [this] at hm; omega
  have := T.le_max' (T.max' hT + 1) (mem_filter.2 ⟨mem_Icc.2 ⟨by have := (mem_Icc.1 hm.1).1; omega,
    hle⟩, hc'⟩)
  omega

/-- `L(j, i)`. -/
noncomputable def Lmin (hc : 0 < c) (j i : ℤ) : ℤ := (exists_L RW RB RC hc j i).choose

theorem Lmin_spec (hc : 0 < c) (j i : ℤ) :
    gtab RW RB RC (by norm_num) j (Lmin RW RB RC hc j i - 1) ≤ -i ∧
      -i < gtab RW RB RC (by norm_num) j (Lmin RW RB RC hc j i) :=
  (exists_L RW RB RC hc j i).choose_spec

theorem Lmin_eq (hc : 0 < c) {j i l : ℤ} (h1 : gtab RW RB RC (by norm_num) j (l - 1) ≤ -i)
    (h2 : -i < gtab RW RB RC (by norm_num) j l) : Lmin RW RB RC hc j i = l := by
  obtain ⟨h3, h4⟩ := Lmin_spec RW RB RC hc j i
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := gtab_mono RW RB RC (by norm_num) (le_refl j) (show Lmin RW RB RC hc j i ≤ l - 1 by omega)
    omega
  · have := gtab_mono RW RB RC (by norm_num) (le_refl j) (show l ≤ Lmin RW RB RC hc j i - 1 by omega)
    omega

variable (hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x))
include hav

/-- **Lemma `w9-inverse`.** -/
theorem gtab_inv (hc : 0 < c) (j i : ℤ) :
    gtab RC.neg RB (liftA RW) hc j i = 1 - Lmin RW RB RC hc j i := by
  obtain ⟨h1, h2⟩ := Lmin_spec RW RB RC hc j i
  set L := Lmin RW RB RC hc j i
  have hlo := gtab_lo RW RB RC (by norm_num) hav j L
  have hhi := gtab_hi RW RB RC (by norm_num) hav j (L - 1)
  have e1 := RW.end_mono (show -i ≤ gtab RW RB RC (by norm_num) j L - 1 by omega)
  have e2 := RW.S_le_iff.2 h1
  have hpB := RB.pos j; have hpC := RC.pos L; have hpW := RW.pos (-i)
  apply RC.neg.ipos_eq hc
  · show -(RC.S (-(1 - L - 1)) + RC.L (-(1 - L - 1)) - 1) ≤ RB.S j + -(RW.S (-i) + RW.L (-i) - 1)
    rw [show -(1 - L - 1) = L by ring]; omega
  · show RB.S j + -(RW.S (-i) + RW.L (-i) - 1) < -(RC.S (-(1 - L)) + RC.L (-(1 - L)) - 1)
    rw [show -(1 - L) = L - 1 by ring]; omega

end

end BridgePlan.Finite2
