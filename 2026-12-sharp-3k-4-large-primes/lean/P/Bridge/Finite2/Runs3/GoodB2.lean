import P.Bridge.Finite2.Runs3.GoodB1

/-!
# (B2) for an extremal failure, in table form

If two runs `i < i'` of one set each have, among their possible start contacts, only the tight contact
`u₁` (resp. `u₂`), then `u₁` and `u₂` share no run of a second set (`unique_start` in the six
arrangements of the trio). In table form (`goodB2_side0`): some other possible contact of `i` or `i'`
is tight.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2

open LowDensity SysB Cert

variable {p : ℕ} [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c) (F : Table)
  (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l)
include hF

theorem possB0_eq {u u' : Contact} (hu : u ∈ possB b c F 0) (hu' : u' ∈ possB b c F 0)
    (h : u.1 = u'.1) : u = u' := by
  obtain ⟨j, hj, l, hl, -, rfl⟩ := (mem_possB0 RW RB RC F hF).1 hu
  obtain ⟨j', hj', l', hl', -, rfl⟩ := (mem_possB0 RW RB RC F hF).1 hu'
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rfl

theorem possB1_eq {u u' : Contact} (hu : u ∈ possB b c F 1) (hu' : u' ∈ possB b c F 1)
    (h : u.1 = u'.1) : u = u' := by
  obtain ⟨j, hj, l, hl, -, rfl⟩ := (mem_possB1 RW RB RC F hF).1 hu
  obtain ⟨j', hj', l', hl', -, rfl⟩ := (mem_possB1 RW RB RC F hF).1 hu'
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rfl

variable (Q P : ℤ) (hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x))
include hav

/-- A tight possible start contact is a start contact. -/
theorem cont_of_possB0 {u : Contact} (hu : u ∈ possB b c F 0)
    (hx : dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0) :
    u.1.1 < 3 ∧ u.1.2.1 < b ∧ u.1.2.2 < c ∧ Cont0 RW RB RC u.1.1 u.1.2.1 u.1.2.2 := by
  obtain ⟨j, hj, l, hl, -, rfl⟩ := (mem_possB0 RW RB RC F hF).1 hu
  simp only at hx ⊢
  rw [dot_loF RW RB RC F hF Q P hj hl] at hx
  have hlo := gtab_lo RW RB RC (by norm_num) hav j l
  exact ⟨(decomp3 _).2, hj, hl, (cont0_iff RW RB RC hav (decomp3 _).2 j l).2 ⟨rfl, by omega⟩⟩

/-- A tight possible end contact is an end contact. -/
theorem cont_of_possB1 {u : Contact} (hu : u ∈ possB b c F 1)
    (hx : dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0) :
    u.1.1 < 3 ∧ u.1.2.1 < b ∧ u.1.2.2 < c ∧ Cont1 RW RB RC u.1.1 u.1.2.1 u.1.2.2 := by
  obtain ⟨j, hj, l, hl, -, rfl⟩ := (mem_possB1 RW RB RC F hF).1 hu
  simp only at hx ⊢
  rw [dot_hiF RW RB RC F hF Q P hj hl] at hx
  have hhi := gtab_hi RW RB RC (by norm_num) hav j l
  exact ⟨(decomp3 _).2, hj, hl, (cont1_iff RW RB RC hav (decomp3 _).2 j l).2 ⟨rfl, by omega⟩⟩

end

section Distinct

variable {A B C : Finset (ZMod p)} {b c : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
  (RB : RunLift B b) (RC : RunLift C c)

/-- The only start contact of run `i` of set `t` is `k`. -/
def Uniq0 (t i : ℕ) (k : ℕ × ℕ × ℕ) : Prop :=
  ∀ i₀ j l : ℕ, i₀ < 3 → j < b → l < c → Cont0 RW RB RC i₀ j l → runOf (i₀, j, l) t = i →
    (i₀, j, l) = k

theorem fA_inj {i i' : ℕ} (hi : i < 3) (hi' : i' < 3) (e : fA RW i = fA RW i') : i = i' := by
  refine RW.E_inj hi hi' ?_
  unfold fA at e; push_cast at e ⊢; linear_combination -e

/-- Partners of two uniquely contacted start endpoints are distinct, in every second set. -/
theorem partners_distinct0 (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c)
    {t i i' : ℕ} (ht : t < 3) (hii : i ≠ i') {k₁ k₂ : ℕ × ℕ × ℕ}
    (hk₁ : k₁.1 < 3 ∧ k₁.2.1 < b ∧ k₁.2.2 < c ∧ Cont0 RW RB RC k₁.1 k₁.2.1 k₁.2.2)
    (hk₂ : k₂.1 < 3 ∧ k₂.2.1 < b ∧ k₂.2.2 < c ∧ Cont0 RW RB RC k₂.1 k₂.2.1 k₂.2.2)
    (ht₁ : runOf k₁ t = i) (ht₂ : runOf k₂ t = i')
    (hu₁ : Uniq0 RW RB RC t i k₁) (hu₂ : Uniq0 RW RB RC t i' k₂) :
    ∀ s < 3, s ≠ t → runOf k₁ s ≠ runOf k₂ s := by
  obtain ⟨i₁, j₁, l₁⟩ := k₁
  obtain ⟨i₂, j₂, l₂⟩ := k₂
  obtain ⟨hi₁, hj₁, hl₁, hc₁⟩ := hk₁
  obtain ⟨hi₂, hj₂, hl₂, hc₂⟩ := hk₂
  simp only at hi₁ hj₁ hl₁ hc₁ hi₂ hj₂ hl₂ hc₂
  unfold Cont0 at hc₁ hc₂
  have r12 := Finite.trioR_swap12 A B C
  have r23 := Finite.trioR_swap23 A B C
  intro s hs hst
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
    simp only [runOf] at ht₁ ht₂ <;> subst ht₁ ht₂
  · -- `t = 0`: endpoints in `A`, partners in `B` and `C`
    have hne : fA RW i₁ ≠ fA RW i₂ := fun e => hii (fA_inj RW hi₁ hi₂ e)
    have hyB : ((RB.S j₁ : ℤ) : ZMod p) ≠ ((RB.S j₂ : ℤ) : ZMod p) :=
      unique_start hD h (z := (((RC.S l₁ : ℤ) : ZMod p))) (z' := (((RC.S l₂ : ℤ) : ZMod p))) hr (isFirst_fA RW i₁) (isFirst_fA RW i₂) hne hc₁ hc₂ (RB.S_mem j₁)
        (fun y z hy hz e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₁ i₁ j l hi₁ hj hl e rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
        (fun y z hy hz e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₂ i₂ j l hi₂ hj hl e rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
    have hzC : ((RC.S l₁ : ℤ) : ZMod p) ≠ ((RC.S l₂ : ℤ) : ZMod p) :=
      unique_start hD h.swap23 (z := (((RB.S j₁ : ℤ) : ZMod p))) (z' := (((RB.S j₂ : ℤ) : ZMod p))) (by rw [r23]; exact hr) (isFirst_fA RW i₁) (isFirst_fA RW i₂) hne
        (by linear_combination hc₁) (by linear_combination hc₂) (RC.S_mem l₁)
        (fun z y hz hy e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₁ i₁ j l hi₁ hj hl (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
        (fun z y hz hy e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₂ i₂ j l hi₂ hj hl (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
    rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> simp only [runOf] <;> intro e
    · exact hyB (by rw [e])
    · exact hzC (by rw [e])
  · -- `t = 1`: endpoints in `B`, partners in `A` and `C`
    have hne : ((RB.S j₁ : ℤ) : ZMod p) ≠ ((RB.S j₂ : ℤ) : ZMod p) :=
      fun e => hii (RB.S_inj hj₁ hj₂ e)
    have hxA : fA RW i₁ ≠ fA RW i₂ :=
      unique_start hD h.swap12 (z := (((RC.S l₁ : ℤ) : ZMod p))) (z' := (((RC.S l₂ : ℤ) : ZMod p))) (by rw [r12]; exact hr) (RB.isFirst_S j₁) (RB.isFirst_S j₂) hne
        (by linear_combination hc₁) (by linear_combination hc₂) (isFirst_fA RW i₁).1
        (fun x z hx hz e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₁ i₀ j₁ l hi₀ hj₁ hl (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
        (fun x z hx hz e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₂ i₀ j₂ l hi₀ hj₂ hl (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
    have hzC : ((RC.S l₁ : ℤ) : ZMod p) ≠ ((RC.S l₂ : ℤ) : ZMod p) :=
      unique_start hD h.swap12.swap23 (z := (fA RW i₁)) (z' := (fA RW i₂)) (by rw [Finite.trioR_swap23, r12]; exact hr) (RB.isFirst_S j₁)
        (RB.isFirst_S j₂) hne (by linear_combination hc₁) (by linear_combination hc₂) (RC.S_mem l₁)
        (fun z x hz hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₁ i₀ j₁ l hi₀ hj₁ hl (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
        (fun z x hz hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isFirst hc hz
          have := hu₂ i₀ j₂ l hi₀ hj₂ hl (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
    rcases (show s = 0 ∨ s = 2 by omega) with rfl | rfl <;> simp only [runOf] <;> intro e
    · exact hxA (by rw [e])
    · exact hzC (by rw [e])
  · -- `t = 2`: endpoints in `C`, partners in `A` and `B`
    have hne : ((RC.S l₁ : ℤ) : ZMod p) ≠ ((RC.S l₂ : ℤ) : ZMod p) :=
      fun e => hii (RC.S_inj hl₁ hl₂ e)
    have hxA : fA RW i₁ ≠ fA RW i₂ :=
      unique_start hD h.swap23.swap12 (z := (((RB.S j₁ : ℤ) : ZMod p))) (z' := (((RB.S j₂ : ℤ) : ZMod p))) (by rw [Finite.trioR_swap12, r23]; exact hr) (RC.isFirst_S l₁)
        (RC.isFirst_S l₂) hne (by linear_combination hc₁) (by linear_combination hc₂)
        (isFirst_fA RW i₁).1
        (fun x y hx hy e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          have := hu₁ i₀ j l₁ hi₀ hj hl₁ (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
        (fun x y hx hy e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          have := hu₂ i₀ j l₂ hi₀ hj hl₂ (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
    have hyB : ((RB.S j₁ : ℤ) : ZMod p) ≠ ((RB.S j₂ : ℤ) : ZMod p) :=
      unique_start hD h.swap23.swap12.swap23 (z := (fA RW i₁)) (z' := (fA RW i₂))
        (by rw [Finite.trioR_swap23, Finite.trioR_swap12, r23]; exact hr) (RC.isFirst_S l₁)
        (RC.isFirst_S l₂) hne (by linear_combination hc₁) (by linear_combination hc₂) (RB.S_mem j₁)
        (fun y x hy hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          have := hu₁ i₀ j l₁ hi₀ hj hl₁ (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
        (fun y x hy hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := fA_of_isFirst RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
          have := hu₂ i₀ j l₂ hi₀ hj hl₂ (by unfold Cont0; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp only [runOf] <;> intro e
    · exact hxA (by rw [e])
    · exact hyB (by rw [e])

/-- The only end contact of run `i` of set `t` is `k`. -/
def Uniq1 (t i : ℕ) (k : ℕ × ℕ × ℕ) : Prop :=
  ∀ i₀ j l : ℕ, i₀ < 3 → j < b → l < c → Cont1 RW RB RC i₀ j l → runOf (i₀, j, l) t = i →
    (i₀, j, l) = k

theorem lA_inj {i i' : ℕ} (hi : i < 3) (hi' : i' < 3) (e : lA RW i = lA RW i') : i = i' := by
  refine RW.S_inj hi hi' ?_
  unfold lA at e; push_cast at e ⊢; linear_combination -e

/-- Partners of two uniquely contacted end endpoints are distinct, in every second set. -/
theorem partners_distinct1 (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c)
    {t i i' : ℕ} (ht : t < 3) (hii : i ≠ i') {k₁ k₂ : ℕ × ℕ × ℕ}
    (hk₁ : k₁.1 < 3 ∧ k₁.2.1 < b ∧ k₁.2.2 < c ∧ Cont1 RW RB RC k₁.1 k₁.2.1 k₁.2.2)
    (hk₂ : k₂.1 < 3 ∧ k₂.2.1 < b ∧ k₂.2.2 < c ∧ Cont1 RW RB RC k₂.1 k₂.2.1 k₂.2.2)
    (ht₁ : runOf k₁ t = i) (ht₂ : runOf k₂ t = i')
    (hu₁ : Uniq1 RW RB RC t i k₁) (hu₂ : Uniq1 RW RB RC t i' k₂) :
    ∀ s < 3, s ≠ t → runOf k₁ s ≠ runOf k₂ s := by
  obtain ⟨i₁, j₁, l₁⟩ := k₁
  obtain ⟨i₂, j₂, l₂⟩ := k₂
  obtain ⟨hi₁, hj₁, hl₁, hc₁⟩ := hk₁
  obtain ⟨hi₂, hj₂, hl₂, hc₂⟩ := hk₂
  simp only at hi₁ hj₁ hl₁ hc₁ hi₂ hj₂ hl₂ hc₂
  unfold Cont1 at hc₁ hc₂
  have r12 := Finite.trioR_swap12 A B C
  have r23 := Finite.trioR_swap23 A B C
  intro s hs hst
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
    simp only [runOf] at ht₁ ht₂ <;> subst ht₁ ht₂
  · -- `t = 0`: endpoints in `A`, partners in `B` and `C`
    have hne : lA RW i₁ ≠ lA RW i₂ := fun e => hii (lA_inj RW hi₁ hi₂ e)
    have hyB : ((RB.S j₁ + RB.L j₁ - 1 : ℤ) : ZMod p) ≠ ((RB.S j₂ + RB.L j₂ - 1 : ℤ) : ZMod p) :=
      unique_end hD h (z := (((RC.S l₁ + RC.L l₁ - 1 : ℤ) : ZMod p))) (z' := (((RC.S l₂ + RC.L l₂ - 1 : ℤ) : ZMod p))) hr (isLast_lA RW i₁) (isLast_lA RW i₂) hne hc₁ hc₂ (RB.E_mem j₁)
        (fun y z hy hz e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₁ i₁ j l hi₁ hj hl e rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
        (fun y z hy hz e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₂ i₂ j l hi₂ hj hl e rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
    have hzC : ((RC.S l₁ + RC.L l₁ - 1 : ℤ) : ZMod p) ≠ ((RC.S l₂ + RC.L l₂ - 1 : ℤ) : ZMod p) :=
      unique_end hD h.swap23 (z := (((RB.S j₁ + RB.L j₁ - 1 : ℤ) : ZMod p))) (z' := (((RB.S j₂ + RB.L j₂ - 1 : ℤ) : ZMod p))) (by rw [r23]; exact hr) (isLast_lA RW i₁) (isLast_lA RW i₂) hne
        (by linear_combination hc₁) (by linear_combination hc₂) (RC.E_mem l₁)
        (fun z y hz hy e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₁ i₁ j l hi₁ hj hl (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
        (fun z y hz hy e => by
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₂ i₂ j l hi₂ hj hl (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
    rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> simp only [runOf] <;> intro e
    · exact hyB (by rw [e])
    · exact hzC (by rw [e])
  · -- `t = 1`: endpoints in `B`, partners in `A` and `C`
    have hne : ((RB.S j₁ + RB.L j₁ - 1 : ℤ) : ZMod p) ≠ ((RB.S j₂ + RB.L j₂ - 1 : ℤ) : ZMod p) :=
      fun e => hii (RB.E_inj hj₁ hj₂ e)
    have hxA : lA RW i₁ ≠ lA RW i₂ :=
      unique_end hD h.swap12 (z := (((RC.S l₁ + RC.L l₁ - 1 : ℤ) : ZMod p))) (z' := (((RC.S l₂ + RC.L l₂ - 1 : ℤ) : ZMod p))) (by rw [r12]; exact hr) (RB.isLast_E j₁) (RB.isLast_E j₂) hne
        (by linear_combination hc₁) (by linear_combination hc₂) (isLast_lA RW i₁).1
        (fun x z hx hz e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₁ i₀ j₁ l hi₀ hj₁ hl (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
        (fun x z hx hz e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₂ i₀ j₂ l hi₀ hj₂ hl (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
    have hzC : ((RC.S l₁ + RC.L l₁ - 1 : ℤ) : ZMod p) ≠ ((RC.S l₂ + RC.L l₂ - 1 : ℤ) : ZMod p) :=
      unique_end hD h.swap12.swap23 (z := (lA RW i₁)) (z' := (lA RW i₂)) (by rw [Finite.trioR_swap23, r12]; exact hr) (RB.isLast_E j₁)
        (RB.isLast_E j₂) hne (by linear_combination hc₁) (by linear_combination hc₂) (RC.E_mem l₁)
        (fun z x hz hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₁ i₀ j₁ l hi₀ hj₁ hl (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
        (fun z x hz hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨l, hl, rfl⟩ := RC.exists_of_isLast hc hz
          have := hu₂ i₀ j₂ l hi₀ hj₂ hl (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.2])
    rcases (show s = 0 ∨ s = 2 by omega) with rfl | rfl <;> simp only [runOf] <;> intro e
    · exact hxA (by rw [e])
    · exact hzC (by rw [e])
  · -- `t = 2`: endpoints in `C`, partners in `A` and `B`
    have hne : ((RC.S l₁ + RC.L l₁ - 1 : ℤ) : ZMod p) ≠ ((RC.S l₂ + RC.L l₂ - 1 : ℤ) : ZMod p) :=
      fun e => hii (RC.E_inj hl₁ hl₂ e)
    have hxA : lA RW i₁ ≠ lA RW i₂ :=
      unique_end hD h.swap23.swap12 (z := (((RB.S j₁ + RB.L j₁ - 1 : ℤ) : ZMod p))) (z' := (((RB.S j₂ + RB.L j₂ - 1 : ℤ) : ZMod p))) (by rw [Finite.trioR_swap12, r23]; exact hr) (RC.isLast_E l₁)
        (RC.isLast_E l₂) hne (by linear_combination hc₁) (by linear_combination hc₂)
        (isLast_lA RW i₁).1
        (fun x y hx hy e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          have := hu₁ i₀ j l₁ hi₀ hj hl₁ (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
        (fun x y hx hy e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          have := hu₂ i₀ j l₂ hi₀ hj hl₂ (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.1])
    have hyB : ((RB.S j₁ + RB.L j₁ - 1 : ℤ) : ZMod p) ≠ ((RB.S j₂ + RB.L j₂ - 1 : ℤ) : ZMod p) :=
      unique_end hD h.swap23.swap12.swap23 (z := (lA RW i₁)) (z' := (lA RW i₂))
        (by rw [Finite.trioR_swap23, Finite.trioR_swap12, r23]; exact hr) (RC.isLast_E l₁)
        (RC.isLast_E l₂) hne (by linear_combination hc₁) (by linear_combination hc₂) (RB.E_mem j₁)
        (fun y x hy hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          have := hu₁ i₀ j l₁ hi₀ hj hl₁ (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
        (fun y x hy hx e => by
          obtain ⟨i₀, hi₀, rfl⟩ := lA_of_isLast RW hx
          obtain ⟨j, hj, rfl⟩ := RB.exists_of_isLast hb hy
          have := hu₂ i₀ j l₂ hi₀ hj hl₂ (by unfold Cont1; linear_combination e) rfl
          simp only [Prod.mk.injEq] at this; rw [this.2.1])
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp only [runOf] <;> intro e
    · exact hxA (by rw [e])
    · exact hyB (by rw [e])

end Distinct

/-- **(B2)**, start side, for an extremal failure. -/
theorem goodB2_side0 (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l) (Q P : ℤ) :
    ∀ t i i', t < 3 → i < i' → i' < dim b c t →
      ∀ u₁ ∈ possB b c F 0, runOf u₁.1 t = i → ∀ u₂ ∈ possB b c F 0, runOf u₂.1 t = i' →
        (∃ s < 3, s ≠ t ∧ runOf u₁.1 s = runOf u₂.1 s) →
        ∃ u ∈ possB b c F 0, (runOf u.1 t = i ∨ runOf u.1 t = i') ∧ u.1 ≠ u₁.1 ∧ u.1 ≠ u₂.1 ∧
          dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0 := by
  have hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x) := by
    intro x hx y hy hm
    obtain ⟨a, ha, e⟩ := mem_image.1 hm
    exact avoids_of h a ha x hx y hy (by linear_combination -e)
  intro t i i' ht hii hi' u₁ hu₁ ht₁ u₂ hu₂ ht₂ hsh
  by_contra hno
  push Not at hno
  set x := mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P
  have hB1 := goodB1 h hb hc RW RB RC F hF Q P
  -- the tight contacts of `i` and `i'` are `u₁` and `u₂`
  have tight : ∀ (k : ℕ) (u : Contact), u ∈ possB b c F 0 → runOf u.1 t = k → (k = i ∨ k = i') →
      dot u.2 x ≤ 0 → u.1 = u₁.1 ∨ u.1 = u₂.1 := by
    intro k u hu hk hki hux
    by_contra hc'
    push Not at hc'
    have := hno u hu (by rcases hki with rfl | rfl; exacts [Or.inl hk, Or.inr hk]) hc'.1 hc'.2
    omega
  have tight₁ : dot u₁.2 x ≤ 0 := by
    obtain ⟨w, hw, hwt, hwx⟩ := hB1 0 t i (by omega) ht (by omega)
    rcases tight i w hw hwt (Or.inl rfl) hwx with e | e
    · rw [← possB0_eq RW RB RC F hF hw hu₁ e]; exact hwx
    · rw [e] at hwt; omega
  have tight₂ : dot u₂.2 x ≤ 0 := by
    obtain ⟨w, hw, hwt, hwx⟩ := hB1 0 t i' (by omega) ht hi'
    rcases tight i' w hw hwt (Or.inr rfl) hwx with e | e
    · rw [e] at hwt; omega
    · rw [← possB0_eq RW RB RC F hF hw hu₂ e]; exact hwx
  have hk₁ := cont_of_possB0 RW RB RC F hF Q P hav hu₁ tight₁
  have hk₂ := cont_of_possB0 RW RB RC F hF Q P hav hu₂ tight₂
  have uniq₁ : Uniq0 RW RB RC t i u₁.1 := by
    intro i₀ j l hi₀ hj hl hcont hrun
    obtain ⟨w, hw, hw1, hwx⟩ := possB0_of_cont RW RB RC F hF Q P hav hi₀ hj hl hcont
    rcases tight i w hw (by rw [hw1]; exact hrun) (Or.inl rfl) hwx with e | e
    · rw [← hw1, e]
    · rw [hw1] at e; rw [e] at hrun; omega
  have uniq₂ : Uniq0 RW RB RC t i' u₂.1 := by
    intro i₀ j l hi₀ hj hl hcont hrun
    obtain ⟨w, hw, hw1, hwx⟩ := possB0_of_cont RW RB RC F hF Q P hav hi₀ hj hl hcont
    rcases tight i' w hw (by rw [hw1]; exact hrun) (Or.inr rfl) hwx with e | e
    · rw [hw1] at e; rw [e] at hrun; omega
    · rw [← hw1, e]
  obtain ⟨s, hs, hst, heq⟩ := hsh
  exact partners_distinct0 hD h hr hb hc RW RB RC ht (ne_of_lt hii) hk₁ hk₂ ht₁ ht₂ uniq₁ uniq₂ s hs
    hst heq

/-- **(B2)**, end side, for an extremal failure. -/
theorem goodB2_side1 (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l) (Q P : ℤ) :
    ∀ t i i', t < 3 → i < i' → i' < dim b c t →
      ∀ u₁ ∈ possB b c F 1, runOf u₁.1 t = i → ∀ u₂ ∈ possB b c F 1, runOf u₂.1 t = i' →
        (∃ s < 3, s ≠ t ∧ runOf u₁.1 s = runOf u₂.1 s) →
        ∃ u ∈ possB b c F 1, (runOf u.1 t = i ∨ runOf u.1 t = i') ∧ u.1 ≠ u₁.1 ∧ u.1 ≠ u₂.1 ∧
          dot u.2 (mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P) ≤ 0 := by
  have hav : ∀ x ∈ B, ∀ y ∈ C, x + y ∉ A.image (fun x => -x) := by
    intro x hx y hy hm
    obtain ⟨a, ha, e⟩ := mem_image.1 hm
    exact avoids_of h a ha x hx y hy (by linear_combination -e)
  intro t i i' ht hii hi' u₁ hu₁ ht₁ u₂ hu₂ ht₂ hsh
  by_contra hno
  push Not at hno
  set x := mpt b c (stOf RW RB RC) (lnOf RW RB RC) p Q P
  have hB1 := goodB1 h hb hc RW RB RC F hF Q P
  -- the tight contacts of `i` and `i'` are `u₁` and `u₂`
  have tight : ∀ (k : ℕ) (u : Contact), u ∈ possB b c F 1 → runOf u.1 t = k → (k = i ∨ k = i') →
      dot u.2 x ≤ 0 → u.1 = u₁.1 ∨ u.1 = u₂.1 := by
    intro k u hu hk hki hux
    by_contra hc'
    push Not at hc'
    have := hno u hu (by rcases hki with rfl | rfl; exacts [Or.inl hk, Or.inr hk]) hc'.1 hc'.2
    omega
  have tight₁ : dot u₁.2 x ≤ 0 := by
    obtain ⟨w, hw, hwt, hwx⟩ := hB1 1 t i (by omega) ht (by omega)
    rcases tight i w hw hwt (Or.inl rfl) hwx with e | e
    · rw [← possB1_eq RW RB RC F hF hw hu₁ e]; exact hwx
    · rw [e] at hwt; omega
  have tight₂ : dot u₂.2 x ≤ 0 := by
    obtain ⟨w, hw, hwt, hwx⟩ := hB1 1 t i' (by omega) ht hi'
    rcases tight i' w hw hwt (Or.inr rfl) hwx with e | e
    · rw [e] at hwt; omega
    · rw [← possB1_eq RW RB RC F hF hw hu₂ e]; exact hwx
  have hk₁ := cont_of_possB1 RW RB RC F hF Q P hav hu₁ tight₁
  have hk₂ := cont_of_possB1 RW RB RC F hF Q P hav hu₂ tight₂
  have uniq₁ : Uniq1 RW RB RC t i u₁.1 := by
    intro i₀ j l hi₀ hj hl hcont hrun
    obtain ⟨w, hw, hw1, hwx⟩ := possB1_of_cont RW RB RC F hF Q P hav hi₀ hj hl hcont
    rcases tight i w hw (by rw [hw1]; exact hrun) (Or.inl rfl) hwx with e | e
    · rw [← hw1, e]
    · rw [hw1] at e; rw [e] at hrun; omega
  have uniq₂ : Uniq1 RW RB RC t i' u₂.1 := by
    intro i₀ j l hi₀ hj hl hcont hrun
    obtain ⟨w, hw, hw1, hwx⟩ := possB1_of_cont RW RB RC F hF Q P hav hi₀ hj hl hcont
    rcases tight i' w hw (by rw [hw1]; exact hrun) (Or.inr rfl) hwx with e | e
    · rw [hw1] at e; rw [e] at hrun; omega
    · rw [← hw1, e]
  obtain ⟨s, hs, hst, heq⟩ := hsh
  exact partners_distinct1 hD h hr hb hc RW RB RC ht (ne_of_lt hii) hk₁ hk₂ ht₁ ht₂ uniq₁ uniq₂ s hs
    hst heq

end BridgePlan.Finite2
