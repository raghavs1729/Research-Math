import P.Claim4.SecGrid
import P.Grid.PairOffsets

/-!
# `GridOK` at every multiple of a common denominator

`Trio.GridOK T Q` (SecRoots.lean) collects what the section bound needs of the grid order `Q`. For a matched minimum
all endpoints are rational (`MM.rational`), so for every multiple `Q` of a common denominator `D` of the six families
of endpoints the hypotheses hold (`gridOK_of_dvd`):
* `Q b_a`, `Q e_a` are integers (`Circle.Grid.int_of_den_dvd`, `Grid/PairOffsets.lean`);
* `b_a ≤ e_a` (`ArcList.pos`);
* `Q K_{ijk} ≤ Q b_i + Q b_j + Q b_k`: `K = ⌊b_i + b_j + b_k⌋` (no avoidance needed);
* digits of one list with equal residues are equal and lie on the same arc: `Circle.Grid.eq_of_cast_eq` and
  `Circle.Grid.arcReps_disjoint` (`Grid/Digits.lean`), since `Trio.digs` of an arc is the grid
  block's `arcReps` with the source's convention (closed on `A, B`, open on `C`).
-/

open Finset

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- a common denominator of all six families of endpoints -/
theorem exists_common_den_all (T : Trio m₁ m₂ m₃) (hr : T.Rational) : ∃ D : ℕ, 0 < D ∧ ∀ Q : ℕ, D ∣ Q →
    ∀ a : Idx m₁ m₂ m₃, (∃ z : ℤ, (Q : ℝ) * T.startOf a = z) ∧ ∃ z : ℤ, (Q : ℝ) * T.endOf a = z := by
  classical
  obtain ⟨hA, hB, hC⟩ := hr
  choose qAb hqAb using fun i => (hA i).1
  choose qAe hqAe using fun i => (hA i).2
  choose qBb hqBb using fun j => (hB j).1
  choose qBe hqBe using fun j => (hB j).2
  choose qCb hqCb using fun k => (hC k).1
  choose qCe hqCe using fun k => (hC k).2
  set DA := ∏ i, ((qAb i).den * (qAe i).den)
  set DB := ∏ j, ((qBb j).den * (qBe j).den)
  set DC := ∏ k, ((qCb k).den * (qCe k).den)
  refine ⟨DA * DB * DC, by positivity, fun Q hQ => ?_⟩
  have hDA : DA ∣ Q := dvd_trans (dvd_trans (dvd_mul_right DA DB) (dvd_mul_right (DA * DB) DC)) hQ
  have hDB : DB ∣ Q := dvd_trans (dvd_trans (dvd_mul_left DB DA) (dvd_mul_right (DA * DB) DC)) hQ
  have hDC : DC ∣ Q := dvd_trans (dvd_mul_left DC (DA * DB)) hQ
  have pA : ∀ i, (qAb i).den * (qAe i).den ∣ Q := fun i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun i => (qAb i).den * (qAe i).den) (mem_univ i)) hDA
  have pB : ∀ j, (qBb j).den * (qBe j).den ∣ Q := fun j =>
    dvd_trans (Finset.dvd_prod_of_mem (fun j => (qBb j).den * (qBe j).den) (mem_univ j)) hDB
  have pC : ∀ k, (qCb k).den * (qCe k).den ∣ Q := fun k =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k => (qCb k).den * (qCe k).den) (mem_univ k)) hDC
  rintro (i | j | k)
  · refine ⟨?_, ?_⟩
    · show ∃ z : ℤ, (Q : ℝ) * T.A.b i = z
      rw [hqAb]; exact Grid.int_of_den_dvd (dvd_trans (dvd_mul_right _ _) (pA i))
    · show ∃ z : ℤ, (Q : ℝ) * T.A.e i = z
      rw [hqAe]; exact Grid.int_of_den_dvd (dvd_trans (dvd_mul_left _ _) (pA i))
  · refine ⟨?_, ?_⟩
    · show ∃ z : ℤ, (Q : ℝ) * T.B.b j = z
      rw [hqBb]; exact Grid.int_of_den_dvd (dvd_trans (dvd_mul_right _ _) (pB j))
    · show ∃ z : ℤ, (Q : ℝ) * T.B.e j = z
      rw [hqBe]; exact Grid.int_of_den_dvd (dvd_trans (dvd_mul_left _ _) (pB j))
  · refine ⟨?_, ?_⟩
    · show ∃ z : ℤ, (Q : ℝ) * T.C.b k = z
      rw [hqCb]; exact Grid.int_of_den_dvd (dvd_trans (dvd_mul_right _ _) (pC k))
    · show ∃ z : ℤ, (Q : ℝ) * T.C.e k = z
      rw [hqCe]; exact Grid.int_of_den_dvd (dvd_trans (dvd_mul_left _ _) (pC k))

namespace Trio

variable (T : Trio m₁ m₂ m₃)

theorem startOf_le_endOf (a : Idx m₁ m₂ m₃) : T.startOf a ≤ T.endOf a := by
  rcases a with i | j | k
  · exact (T.A.pos i).le
  · exact (T.B.pos j).le
  · exact (T.C.pos k).le

/-- digits of one list with equal residues are equal and on the same arc -/
theorem digs_sep (Q : ℕ) [NeZero Q] (a a' : Idx m₁ m₂ m₃) (hl : listOf a = listOf a')
    (d : ℤ) (hd : d ∈ T.digs Q a) (d' : ℤ) (hd' : d' ∈ T.digs Q a') (h : (d : ZMod Q) = d') :
    a = a' ∧ d = d' := by
  rcases a with i | j | k <;> rcases a' with i' | j' | k' <;> simp [listOf] at hl
  · replace hd : d ∈ arcReps Q T.A true i := hd
    replace hd' : d' ∈ arcReps Q T.A true i' := hd'
    have e := Grid.eq_of_cast_eq Q T.A true hd hd' h
    subst e
    by_cases hii : i = i'
    · exact ⟨by rw [hii], rfl⟩
    · exact absurd (Finset.disjoint_left.1 (Grid.arcReps_disjoint Q T.A true hii) hd) (by simpa using hd')
  · replace hd : d ∈ arcReps Q T.B true j := hd
    replace hd' : d' ∈ arcReps Q T.B true j' := hd'
    have e := Grid.eq_of_cast_eq Q T.B true hd hd' h
    subst e
    by_cases hjj : j = j'
    · exact ⟨by rw [hjj], rfl⟩
    · exact absurd (Finset.disjoint_left.1 (Grid.arcReps_disjoint Q T.B true hjj) hd) (by simpa using hd')
  · replace hd : d ∈ arcReps Q T.C false k := hd
    replace hd' : d' ∈ arcReps Q T.C false k' := hd'
    have e := Grid.eq_of_cast_eq Q T.C false hd hd' h
    subst e
    by_cases hkk : k = k'
    · exact ⟨by rw [hkk], rfl⟩
    · exact absurd (Finset.disjoint_left.1 (Grid.arcReps_disjoint Q T.C false hkk) hd) (by simpa using hd')

/-- **`GridOK` from integral endpoints** -/
theorem gridOK_of_int (Q : ℕ) [NeZero Q]
    (hint : ∀ a : Idx m₁ m₂ m₃, (∃ z : ℤ, (Q : ℝ) * T.startOf a = z) ∧ ∃ z : ℤ, (Q : ℝ) * T.endOf a = z) :
    T.GridOK Q where
  hb a := by
    obtain ⟨z, hz⟩ := (hint a).1
    simp only [shiftOf, hz, Int.floor_intCast]
  he a := by
    obtain ⟨z, hz⟩ := (hint a).2
    simp only [hz, Int.floor_intCast]
  hbe a := T.startOf_le_endOf a
  hK i j k := by
    obtain ⟨z₁, h₁⟩ := (hint (Sum.inl i)).1
    obtain ⟨z₂, h₂⟩ := (hint (Sum.inr (Sum.inl j))).1
    obtain ⟨z₃, h₃⟩ := (hint (Sum.inr (Sum.inr k))).1
    simp only [shiftOf, h₁, h₂, h₃, Int.floor_intCast]
    have hfl : (T.K i j k : ℝ) ≤ T.A.b i + T.B.b j + T.C.b k := Int.floor_le _
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have e₁ : (Q : ℝ) * T.A.b i = z₁ := h₁
    have e₂ : (Q : ℝ) * T.B.b j = z₂ := h₂
    have e₃ : (Q : ℝ) * T.C.b k = z₃ := h₃
    have : ((Q * T.K i j k : ℤ) : ℝ) ≤ ((z₁ + z₂ + z₃ : ℤ) : ℝ) := by
      push_cast; rw [← e₁, ← e₂, ← e₃]; nlinarith
    exact_mod_cast this
  sep a a' hl d hd d' hd' h := T.digs_sep Q a a' hl d hd d' hd' h

end Trio

/-- **`GridOK` at every multiple of a common denominator** (matched minimum: rational endpoints) -/
theorem exists_gridOK (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ D : ℕ, 0 < D ∧ ∀ Q : ℕ, ∀ [NeZero Q], D ∣ Q → MM.T.GridOK Q := by
  obtain ⟨D, hD, h⟩ := exists_common_den_all MM.T MM.rational
  exact ⟨D, hD, fun Q _ hQ => MM.T.gridOK_of_int Q (h Q hQ)⟩

end Circle
