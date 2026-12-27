import P.Bridge.Finite.LBasic

/-!
# Lemma L: the set `F`, inner and outer points, facts (F1)–(F3)

`F = ℤ/m ∖ (q − P)`, represented in `[0, m)`; it has `b` elements, contains `Q = B ∩ [0, m)`, and
`F = Q ∪ {z}` with `z ∉ B`. A point `x ∈ F ∖ {0}` is *outer* if `q + m − x ∉ T`, *inner* otherwise;
then the other representative of the class `q − x` is a hole.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Data of Lemma L together with the missing residue `q`. -/
structure LQ (l m a b p q : ℤ) (A B : Finset ℤ) : Prop where
  ld : LD l m a b p A B
  hq1 : 1 ≤ q
  hq2 : q < m
  hqT : q ∉ A + B
  hqmT : q + m ∉ A + B
  hall : ∀ s, 0 ≤ s → s < m → s ≠ q → (s ∈ A + B ∨ s + m ∈ A + B)

theorem LD.toLQ {l m a b p : ℤ} {A B : Finset ℤ} (h : LD l m a b p A B) :
    ∃ q, LQ l m a b p q A B := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := h.exists_q
  exact ⟨q, h, h1, h2, h3, h4, h5⟩

/-- `x ∈ F`. -/
def inF (q m : ℤ) (A : Finset ℤ) (x : ℤ) : Prop := 0 ≤ x ∧ x < m ∧ (q - x) % m ∉ A

/-- `F` as a finset. -/
def Fset (q m : ℤ) (A : Finset ℤ) : Finset ℤ := (Ico 0 m).filter (fun x => (q - x) % m ∉ A)

theorem mem_Fset {q m x : ℤ} {A : Finset ℤ} : x ∈ Fset q m A ↔ inF q m A x := by
  simp [Fset, inF, and_assoc]

theorem dvd_cases2 {m d : ℤ} (hm : 0 < m) (hd : m ∣ d) (h1 : -2 * m < d) (h2 : d < m) :
    d = 0 ∨ d = -m := by
  obtain ⟨k, rfl⟩ := hd
  have : -2 < k := by by_contra hk; push Not at hk; nlinarith
  have : k < 1 := by by_contra hk; push Not at hk; nlinarith
  interval_cases k <;> simp

/-- `(q − (q − x) % m) % m = x` for `x ∈ [0, m)`. -/
theorem sub_sub_emod {q m x : ℤ} (h0 : 0 ≤ x) (h1 : x < m) : (q - (q - x) % m) % m = x := by
  rw [Int.sub_emod q ((q - x) % m), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
    show q - (q - x) = x by ring, Int.emod_eq_of_lt h0 h1]

theorem dvd_emod_sub (m s : ℤ) : m ∣ s % m - s := by
  have := dvd_sub_emod m s
  have e : s % m - s = -(s - s % m) := by ring
  rw [e]; exact dvd_neg.2 this

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

theorem m_pos : 0 < m := by have := h.ld.m_ge; omega

theorem q_notA : q ∉ A := fun hq => h.hqT (h.ld.inA hq).1

/-- Exactly one representative of a class outside `A` and `≠ q`. -/
theorem one_rep {s : ℤ} (h0 : 0 ≤ s) (h1 : s < m) (hsA : s ∉ A) (hsq : s ≠ q) :
    (s ∈ A + B ↔ s + m ∉ A + B) := by
  constructor
  · intro hs hsm; exact h.ld.hdb s h0 h1 hsA ⟨hs, hsm⟩
  · intro hsm; rcases h.hall s h0 h1 hsq with hs | hs
    · exact hs
    · exact absurd hs hsm

theorem emod_lt (s : ℤ) : 0 ≤ s % m ∧ s % m < m :=
  ⟨Int.emod_nonneg _ (by have := h.m_pos; omega), Int.emod_lt_of_pos _ h.m_pos⟩

theorem inF_of_B {y : ℤ} (hy : y ∈ B) (hym : y < m) : inF q m A y := by
  have hy0 := (h.ld.hB y hy).1
  have hq1 := h.hq1; have hq2 := h.hq2
  refine ⟨hy0, hym, fun hx => ?_⟩
  have hxT := h.ld.mem_T hx hy
  have hx' := h.emod_lt (q - y)
  have hd : m ∣ q - ((q - y) % m + y) := by
    have := dvd_sub_emod m (q - y)
    rwa [show q - y - (q - y) % m = q - ((q - y) % m + y) by ring] at this
  rcases dvd_cases2 h.m_pos hd (by omega) (by omega) with e | e
  · exact h.hqT (by rwa [show q = (q - y) % m + y by omega])
  · exact h.hqmT (by rwa [show q + m = (q - y) % m + y by omega])

theorem q_notF : ¬ inF q m A q := by
  rintro ⟨-, -, h3⟩; rw [sub_self, Int.zero_emod] at h3; exact h3 h.ld.h0A

theorem ne_q {x : ℤ} (hx : inF q m A x) : x ≠ q := by
  intro e; rw [e] at hx; exact h.q_notF hx

/-- `|F| = b`. -/
theorem card_F : ((Fset q m A).card : ℤ) = b := by
  have hsub : A ⊆ Ico 0 m := fun x hx => by
    have := h.ld.A_bd hx; exact mem_Ico.2 ⟨this.1, by omega⟩
  have hc : ((Ico 0 m \ A).card : ℤ) = b := by
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    simp only [Int.card_Ico, sub_zero] at this ⊢
    have := h.ld.hcA; have := h.ld.hm; have := h.m_pos; omega
  rw [← hc]
  congr 1
  refine card_bij' (fun x _ => (q - x) % m) (fun x _ => (q - x) % m) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Fset] at hx
    exact mem_sdiff.2 ⟨mem_Ico.2 (h.emod_lt _), hx.2.2⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    obtain ⟨h1, h1'⟩ := mem_Ico.1 h1
    rw [mem_Fset]
    exact ⟨(h.emod_lt _).1, (h.emod_lt _).2, by rwa [sub_sub_emod h1 h1']⟩
  · intro x hx
    rw [mem_Fset] at hx
    exact sub_sub_emod hx.1 hx.2.1
  · intro x hx
    obtain ⟨h1, -⟩ := mem_sdiff.1 hx
    obtain ⟨h1, h1'⟩ := mem_Ico.1 h1
    exact sub_sub_emod h1 h1'

/-- The extra point `z` of `F`. -/
theorem exists_z : ∃ z, inF q m A z ∧ z ∉ B ∧ 0 < z ∧ ∀ x, inF q m A x → x ∉ B → x = z := by
  have hsub : B.erase m ⊆ Fset q m A := fun y hy => by
    obtain ⟨hne, hy⟩ := mem_erase.1 hy
    have := h.ld.hB y hy
    exact mem_Fset.2 (h.inF_of_B hy (by omega))
  have hcQ : ((B.erase m).card : ℤ) = b - 1 := by
    rw [card_erase_of_mem h.ld.hmB]; have := h.ld.hcB
    have : 1 ≤ B.card := card_pos.2 ⟨m, h.ld.hmB⟩
    omega
  have hc : ((Fset q m A \ B.erase m).card : ℤ) = 1 := by
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub; have := h.card_F; omega
  obtain ⟨z, hz⟩ := card_eq_one.1 (by exact_mod_cast hc)
  have hzm : z ∈ Fset q m A \ B.erase m := by rw [hz]; exact mem_singleton_self z
  obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hzm
  rw [mem_Fset] at hz1
  have hzB : z ∉ B := fun hb => hz2 (mem_erase.2 ⟨by have := hz1.2.1; omega, hb⟩)
  refine ⟨z, hz1, hzB, ?_, ?_⟩
  · rcases lt_or_eq_of_le hz1.1 with h0 | h0
    · exact h0
    · exact absurd (h0 ▸ h.ld.h0B) hzB
  · intro x hx hxB
    have : x ∈ Fset q m A \ B.erase m :=
      mem_sdiff.2 ⟨mem_Fset.2 hx, fun hb => hxB (mem_erase.1 hb).2⟩
    rw [hz] at this; exact mem_singleton.1 this

/-- `x` is outer. -/
def outer (q m : ℤ) (A B : Finset ℤ) (x : ℤ) : Prop := q + m - x ∉ A + B

/-- The class `q − x` for `x ∈ F ∖ {0}`. -/
theorem cls_notA {x : ℤ} (hx : inF q m A x) (hx0 : x ≠ 0) :
    (x < q → q - x ∉ A ∧ q - x ≠ q) ∧ (q < x → q - x + m ∉ A ∧ q - x + m ≠ q) := by
  obtain ⟨h0, h1, h2⟩ := hx
  have hq1 := h.hq1; have hq2 := h.hq2
  constructor
  · intro hlt
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
    exact ⟨h2, by omega⟩
  · intro hlt
    rw [emod_eq_of_dvd (r := q - x + m) (by omega) (by omega) ⟨-1, by ring⟩] at h2
    exact ⟨h2, by omega⟩

/-- Holes of inner points: `q − x` (`x < q`) or `q − x + 2m` (`x > q`). -/
theorem inner_hole {x : ℤ} (hx : inF q m A x) (hx0 : x ≠ 0) (hin : ¬ outer q m A B x) :
    (x < q → q - x ∉ A + B) ∧ (q < x → q - x + 2 * m ∉ A + B) := by
  have hc := h.cls_notA hx hx0
  have := hx.2.1; have := hx.1; have hq1 := h.hq1; have hq2 := h.hq2
  unfold outer at hin; push Not at hin
  constructor
  · intro hlt
    obtain ⟨h1, h2⟩ := hc.1 hlt
    intro hT
    exact (h.one_rep (by omega) (by omega) h1 h2).1 hT (by rwa [show q - x + m = q + m - x by ring])
  · intro hlt
    obtain ⟨h1, h2⟩ := hc.2 hlt
    intro hT
    have := (h.one_rep (by omega) (by omega) h1 h2).1 (by rwa [show q - x + m = q + m - x by ring])
    exact this (by rwa [show q - x + m + m = q - x + 2 * m by ring])

/-- Outer points with `x > q` have the upper representative `q − x + 2m` in `T`. -/
theorem outer_gt {x : ℤ} (hx : inF q m A x) (hx0 : x ≠ 0) (ho : outer q m A B x) (hlt : q < x) :
    q - x + 2 * m ∈ A + B := by
  obtain ⟨h1, h2⟩ := (h.cls_notA hx hx0).2 hlt
  have := hx.2.1; have := h.hq1; have := h.hq2
  rcases h.hall (q - x + m) (by omega) (by omega) h2 with e | e
  · exact absurd (by rwa [show q - x + m = q + m - x by ring] at e) ho
  · rwa [show q - x + m + m = q - x + 2 * m by ring] at e

/-- Outer points with `x < q` have `q − x ∈ T`. -/
theorem outer_lt {x : ℤ} (hx : inF q m A x) (hx0 : x ≠ 0) (ho : outer q m A B x) (hlt : x < q) :
    q - x ∈ A + B := by
  obtain ⟨h1, h2⟩ := (h.cls_notA hx hx0).1 hlt
  have := hx.1; have := h.hq2
  rcases h.hall (q - x) (by omega) (by omega) h2 with e | e
  · exact e
  · exact absurd (by rwa [show q - x + m = q + m - x by ring] at e) ho

/-- **(F2)**, outer case. -/
theorem F2_outer {x y : ℤ} (hx : inF q m A x) (ho : outer q m A B x)
    (hy : y ∈ B) (hym : y < m) (h1 : q < x + y) (h2 : x + y ≤ q + m) : inF q m A ((x + y) % m) := by
  refine ⟨(h.emod_lt _).1, (h.emod_lt _).2, fun hA => ?_⟩
  have hy0 := (h.ld.hB y hy).1
  rw [Int.sub_emod q ((x + y) % m), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
    emod_eq_of_dvd (r := q + m - x - y) (by omega) (by omega) ⟨-1, by ring⟩] at hA
  exact ho (by rw [show q + m - x = (q + m - x - y) + y by ring]; exact h.ld.mem_T hA hy)

/-- **(F2)**, inner case. -/
theorem F2_inner {x y : ℤ} (hx : inF q m A x) (hx0 : x ≠ 0) (hin : ¬ outer q m A B x)
    (hy : y ∈ B) (hym : y < m) (hxy : x + y ≤ q ∨ q + m < x + y) : inF q m A ((x + y) % m) := by
  refine ⟨(h.emod_lt _).1, (h.emod_lt _).2, fun hA => ?_⟩
  have hy0 := (h.ld.hB y hy).1
  have hxq := h.ne_q hx
  have hx1 := hx.2.1; have hx2 := hx.1; have hq1 := h.hq1; have hq2 := h.hq2
  have hh := h.inner_hole hx hx0 hin
  rw [Int.sub_emod q ((x + y) % m), Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod] at hA
  rcases hxy with hxy | hxy
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hA
    exact hh.1 (by omega) (by rw [show q - x = (q - (x + y)) + y by ring]; exact h.ld.mem_T hA hy)
  · rw [emod_eq_of_dvd (r := q - x - y + 2 * m) (by omega) (by omega) ⟨-2, by ring⟩] at hA
    exact hh.2 (by omega)
      (by rw [show q - x + 2 * m = (q - x - y + 2 * m) + y by ring]; exact h.ld.mem_T hA hy)

/-- **(F1)**. -/
theorem F1 {x : ℤ} (hx : inF q m A x) (hx0 : x ≠ 0) :
    ∃ y ∈ B, y < m ∧ ¬ inF q m A ((x + y) % m) := by
  have hr := h.emod_lt (q - x)
  have hx1 := hx.1; have hx2 := hx.2.1; have hq1 := h.hq1; have hq2 := h.hq2
  have hrq : (q - x) % m ≠ q := by
    intro e
    have : m ∣ (q - x) - (q - x) % m := dvd_sub_emod m (q - x)
    rw [e] at this
    rw [show q - x - q = -x by ring, dvd_neg] at this
    have := Int.le_of_dvd (by omega) this
    omega
  have key : ∀ t ∈ A + B, m ∣ t - (q - x) → ∃ y ∈ B, y < m ∧ ¬ inF q m A ((x + y) % m) := by
    intro t ht hd
    obtain ⟨x', hx', y, hy, rfl⟩ := mem_add.1 ht
    have hy' := h.ld.hB y hy
    have hx'b := h.ld.A_bd hx'
    refine ⟨y % m, ?_, (h.emod_lt y).2, fun hF => hF.2.2 ?_⟩
    · by_cases hym : y < m
      · rwa [Int.emod_eq_of_lt hy'.1 hym]
      · rw [show y = m by omega, Int.emod_self]; exact h.ld.h0B
    · have hD : m ∣ (q - (x + y % m) % m) - x' := by
        have e : (q - (x + y % m) % m) - x' =
            -((x' + y) - (q - x)) + ((x + y % m) - (x + y % m) % m) + (y - y % m) := by ring
        rw [e]
        exact dvd_add (dvd_add (dvd_neg.2 hd) (dvd_sub_emod m _)) (dvd_sub_emod m y)
      rw [emod_eq_of_dvd hx'b.1 (by omega) hD]; exact hx'
  rcases h.hall _ hr.1 hr.2 hrq with ht | ht
  · exact key _ ht (dvd_emod_sub m (q - x))
  · exact key _ ht (by
      have e : (q - x) % m + m - (q - x) = ((q - x) % m - (q - x)) + m := by ring
      rw [e]; exact dvd_add (dvd_emod_sub m (q - x)) (dvd_refl m))

/-- **(F3)**: outer `x` and inner `y` in `Q ∖ {0}` have their sum in `F`. -/
theorem F3 {x y : ℤ} (hxB : x ∈ B) (hxm : x < m) (hx0 : x ≠ 0) (hyB : y ∈ B) (hym : y < m)
    (hy0 : y ≠ 0) (ho : outer q m A B x) (hin : ¬ outer q m A B y) : inF q m A ((x + y) % m) := by
  by_cases hc : q < x + y ∧ x + y ≤ q + m
  · exact h.F2_outer (h.inF_of_B hxB hxm) ho hyB hym hc.1 hc.2
  · have := h.F2_inner (h.inF_of_B hyB hym) hy0 hin hxB hxm (by omega)
    rwa [add_comm y x] at this

end LQ

end BridgePlan.Finite
