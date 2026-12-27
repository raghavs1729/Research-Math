import P.Bridge.HalfA.Three

-- ===== ChargeFrame =====

/-!
# A doubled-weight charging frame (THREERESIDUES (7), l.65–99)

Rows `X : Fin 3` charge units `u ∈ U` with weight `2` (`P X`, primary) or `1` (`H X`, halves).
`load u = Σ_X (2·[u ∈ P X] + [u ∈ H X])`. If every unit satisfies
`load u + [u ∈ spare] ≤ 2 + [u ∈ bad]`, then `Σ_X (2|P X| + |H X|) + |spare ∩ U| ≤ 2|U| + |bad ∩ U|`.
-/

open Finset

namespace BridgePlan.HalfA

theorem charge_frame {α : Type*} [DecidableEq α] (U : Finset α) (P H : Fin 3 → Finset α)
    (bad spare : Finset α) (hP : ∀ X, P X ⊆ U) (hH : ∀ X, H X ⊆ U)
    (hpt : ∀ u ∈ U, (∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) : ℕ) +
      (if u ∈ spare then 1 else 0) ≤ 2 + (if u ∈ bad then 1 else 0)) :
    (∑ X : Fin 3, (2 * (P X).card + (H X).card)) + (U.filter (· ∈ spare)).card ≤
      2 * U.card + (U.filter (· ∈ bad)).card := by
  classical
  have hcount : ∀ X, 2 * (P X).card + (H X).card =
      ∑ u ∈ U, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) := by
    intro X
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      mul_one, filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.2 (hP X), inter_eq_right.2 (hH X)]
    ring
  have h1 : ∑ X : Fin 3, (2 * (P X).card + (H X).card) =
      ∑ u ∈ U, ∑ X : Fin 3, ((if u ∈ P X then 2 else 0) + (if u ∈ H X then 1 else 0)) := by
    rw [sum_comm]; exact sum_congr rfl (fun X _ => hcount X)
  have h2 : (U.filter (· ∈ spare)).card = ∑ u ∈ U, (if u ∈ spare then 1 else 0) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have h3 : (U.filter (· ∈ bad)).card = ∑ u ∈ U, (if u ∈ bad then 1 else 0) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h1, h2, h3, ← sum_add_distrib, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun u hu => by have := hpt u hu; simpa using this)

end BridgePlan.HalfA

-- ===== CanonUnits =====

/-!
# Canonical units

A label `(R, P, t)` (row `R`, partner `P`, position `t ∈ J_R`, `t ∉ S_P`) is the unit of `σ_Z`,
`Z = third R P`, at position `t` (if `P = Z + 1`) or `q − t` (if `P = Z + 2`) in the coordinates of
side `Z + 1`. A unit has exactly the two labels `(R, P, t)` and `(P, R, q − t)`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def third (R P : Fin 3) : Fin 3 := -(R + P)

theorem third_spec (R P : Fin 3) (h : R ≠ P) :
    third R P ≠ R ∧ third R P ≠ P ∧ ((P = third R P + 1 ∧ R = third R P + 2) ∨
      (P = third R P + 2 ∧ R = third R P + 1)) := by
  unfold third; fin_cases R <;> fin_cases P <;> simp at h ⊢ <;> decide

def cu (c : LiftCfg p) (R P : Fin 3) (t : ℤ) : Fin 3 × ℤ :=
  (third R P, if P = third R P + 1 then t else c.q - t)

theorem fin_two_ne_one (Z : Fin 3) : Z + 2 ≠ Z + 1 := by fin_cases Z <;> decide

/-- A unit label gives a genuine unit of `σ_Z` in the coordinates of `Z + 1`. -/
theorem cu_valid (R P : Fin 3) (h : R ≠ P) (t : ℤ) (h0 : 0 ≤ t) (hq : t ≤ c.q) (hP : t ∉ c.S P)
    (hR : c.q - t ∉ c.S R) :
    0 ≤ (c.cu R P t).2 ∧ (c.cu R P t).2 ≤ c.q ∧ (c.cu R P t).2 ∉ c.S ((c.cu R P t).1 + 1) ∧
      c.q - (c.cu R P t).2 ∉ c.S ((c.cu R P t).1 + 2) := by
  obtain ⟨-, -, h1⟩ := third_spec R P h
  unfold cu
  generalize third R P = Z at h1 ⊢
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e1 e2
    simp only [if_pos rfl]; exact ⟨h0, hq, hP, hR⟩
  · subst e1 e2
    simp only [if_neg (fin_two_ne_one Z)]
    rw [show c.q - (c.q - t) = t by ring]
    exact ⟨by omega, by omega, hR, hP⟩

theorem cu_inj (R P P' : Fin 3) (hP : R ≠ P) (hP' : R ≠ P') (t t' : ℤ) (h : c.cu R P t = c.cu R P' t') :
    P = P' ∧ t = t' := by
  have h1 : third R P = third R P' := congrArg Prod.fst h
  have hPP : P = P' := by
    unfold third at h1; fin_cases R <;> fin_cases P <;> fin_cases P' <;> simp at hP hP' h1 ⊢
  subst hPP
  refine ⟨rfl, ?_⟩
  have h2 := congrArg Prod.snd h
  by_cases hc : P = third R P + 1
  · simp only [cu, if_pos hc] at h2; exact h2
  · simp only [cu, if_neg hc] at h2; omega

/-- The other label of a unit. -/
theorem cu_other (R P R' P' : Fin 3) (hRP : R ≠ P) (hRP' : R' ≠ P') (hRR : R ≠ R') (t t' : ℤ)
    (h : c.cu R P t = c.cu R' P' t') : R' = P ∧ P' = R ∧ t' = c.q - t := by
  have h1 : third R P = third R' P' := congrArg Prod.fst h
  have hR' : R' = P ∧ P' = R := by
    unfold third at h1
    fin_cases R <;> fin_cases P <;> fin_cases R' <;> fin_cases P' <;> simp at hRP hRP' hRR h1 ⊢
  refine ⟨hR'.1, hR'.2, ?_⟩
  rw [hR'.1, hR'.2] at h
  have h2 := congrArg Prod.snd h
  have hsym : third P R = third R P := by unfold third; abel
  obtain ⟨-, -, h3⟩ := third_spec R P hRP
  unfold cu at h2
  rw [hsym] at h2
  generalize third R P = Z at h2 h3
  rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e1 e2
    simp [fin_two_ne_one Z] at h2; omega
  · subst e1 e2
    simp [fin_two_ne_one Z] at h2; omega

/-- Genuine units in one `σ_Z` are at most `σ_Z`; hence a set of genuine units has at most `S`. -/
theorem card_units_le (hq : 0 ≤ c.q) (U : Finset (Fin 3 × ℤ))
    (hU : ∀ u ∈ U, 0 ≤ u.2 ∧ u.2 ≤ c.q ∧ u.2 ∉ c.S (u.1 + 1) ∧ c.q - u.2 ∉ c.S (u.1 + 2)) :
    (U.card : ℤ) ≤ c.sig 0 + c.sig 1 + c.sig 2 := by
  classical
  have hfib : ∀ Z : Fin 3, ((U.filter (fun u => u.1 = Z)).card : ℤ) ≤ c.sig Z := by
    intro Z
    have hinj : Set.InjOn Prod.snd (U.filter (fun u => u.1 = Z) : Set (Fin 3 × ℤ)) := by
      intro a ha b hb hab
      have ha' := (mem_filter.1 (mem_coe.1 ha)).2
      have hb' := (mem_filter.1 (mem_coe.1 hb)).2
      exact Prod.ext (ha'.trans hb'.symm) hab
    have h := slack_ge hq (Z + 2) (Z + 1) Z (fin3_ne12 Z).symm (fin3_ne2 Z) (fin3_ne1 Z)
      ((U.filter (fun u => u.1 = Z)).image Prod.snd) (by
        intro t ht
        simp only [mem_image, mem_filter] at ht
        obtain ⟨u, ⟨hu, hZ⟩, rfl⟩ := ht
        have := hU u hu; rw [hZ] at this; exact this)
    rwa [card_image_of_injOn hinj] at h
  have hsplit := card_eq_sum_card_fiberwise (f := Prod.fst) (s := U) (t := univ) (fun u _ => mem_univ _)
  rw [hsplit]
  push_cast
  simp only [Fin.sum_univ_three]
  have := hfib 0; have := hfib 1; have := hfib 2
  linarith

end LiftCfg

end BridgePlan.HalfA
