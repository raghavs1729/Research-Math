import P.Bridge.HalfA.Endpoint2

-- ===== OutlierAddition =====

/-!
# ENDPOINT (E6), I8 with `h = k = 3`: integer addition for external outliers (TIPS l.91–95)

For `0 ≤ d` below every outlier index of `Y`, the differences `F_Y − O_X(d)` (outlier indices minus
occupied low indices of `X` through `d`) are missing low indices of `Z`: `a_Z ≥ f_Y + d − h_X(d)`.
Missing counts grow by at most one per position.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- Integer addition for differences into a target set. -/
theorem int_add_sub {F O M : Finset ℤ} (hF : F.Nonempty) (hO : O.Nonempty) (hsub : ∀ s ∈ F, ∀ i ∈ O, s - i ∈ M) :
    (F.card : ℤ) + O.card - 1 ≤ M.card := by
  have h1 := card_sub_ge F O hF hO
  have h2 : F + O.image (fun b => -b) ⊆ M := by
    intro w hw
    obtain ⟨s, hs, b, hb, rfl⟩ := mem_add.1 hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    rw [← sub_eq_add_neg]; exact hsub s hs i hi
  have := card_le_card h2
  omega

/-- Missing low indices of side `V` through `d`. -/
def hMiss (c : LiftCfg p) (V : Fin 3) (d : ℤ) : Finset ℤ := (Icc 0 d).filter (fun t => 3 * t ∉ c.S V)

/-- Low outlier indices of side `V` through `K`. -/
def outF (c : LiftCfg p) (V : Fin 3) (K : ℤ) : Finset ℤ := (Icc 0 K).filter (fun s => c.q - 3 * s ∈ c.S V)

/-- **Integer addition** (TIPS l.91): outlier indices of `Y = 1` all `≥ d`, then
`f_Y + d − h_X(d) ≤ a_Z` (`X = 0`, `Z = 2`); and the same with `X`, `Z` exchanged. -/
theorem add_outliers {K d : ℤ} (hd : 0 ≤ d) (hF : (c.outF 1 K).Nonempty) (hge : ∀ s ∈ c.outF 1 K, d ≤ s) :
    ((c.outF 1 K).card : ℤ) + d - (c.hMiss 0 d).card ≤ (c.hMiss 2 K).card ∧
    ((c.outF 1 K).card : ℤ) + d - (c.hMiss 2 d).card ≤ (c.hMiss 0 K).card := by
  have occ : ∀ V : Fin 3, (((Icc 0 d).filter (fun t => 3 * t ∈ c.S V)).card : ℤ) = d + 1 - (c.hMiss V d).card := by
    intro V
    have h := card_filter_add_card_filter_not (s := Icc 0 d) (fun t => 3 * t ∈ c.S V)
    have h3 : ((Icc 0 d).card : ℤ) = d + 1 := by rw [Int.card_Icc]; omega
    unfold hMiss
    have : (((Icc 0 d).filter (fun t => 3 * t ∈ c.S V)).card : ℤ) +
        ((Icc 0 d).filter (fun t => ¬ 3 * t ∈ c.S V)).card = (Icc 0 d).card := by exact_mod_cast h
    omega
  have ne : ∀ V : Fin 3, ((Icc 0 d).filter (fun t => 3 * t ∈ c.S V)).Nonempty := fun V =>
    ⟨0, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hd⟩, by simpa using c.zero_mem V⟩⟩
  constructor
  · have := int_add_sub (M := c.hMiss 2 K) hF (ne 0) (fun s hs i hi => by
      have hs' := hs; simp only [outF, mem_filter, mem_Icc] at hs'
      simp only [mem_filter, mem_Icc] at hi
      have := hge s hs
      refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, fun h2 => ?_⟩
      apply c.avoid (3 * i) hi.2 (c.q - 3 * s) hs'.2 (3 * (s - i)) h2
      rw [show 3 * i + (c.q - 3 * s) + 3 * (s - i) - c.q = 0 by ring]; exact dvd_zero _)
    have := occ 0; omega
  · have := int_add_sub (M := c.hMiss 0 K) hF (ne 2) (fun s hs i hi => by
      have hs' := hs; simp only [outF, mem_filter, mem_Icc] at hs'
      simp only [mem_filter, mem_Icc] at hi
      have := hge s hs
      refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, fun h0 => ?_⟩
      apply c.avoid (3 * (s - i)) h0 (c.q - 3 * s) hs'.2 (3 * i) hi.2
      rw [show 3 * (s - i) + (c.q - 3 * s) + 3 * i - c.q = 0 by ring]; exact dvd_zero _)
    have := occ 2; omega

/-- Missing counts grow by at most one per position. -/
theorem hMiss_growth (V : Fin 3) {d d' : ℤ} (hd : 0 ≤ d) :
    ((c.hMiss V d').card : ℤ) - (c.hMiss V d).card ≤ max 0 (d' - d) := by
  rcases le_or_gt d' d with h | h
  · have : c.hMiss V d' ⊆ c.hMiss V d := filter_subset_filter _ (Icc_subset_Icc le_rfl h)
    have := card_le_card this
    have : ((c.hMiss V d').card : ℤ) ≤ (c.hMiss V d).card := by exact_mod_cast this
    have := le_max_left 0 (d' - d); linarith
  · have sp := count_split (fun t => 3 * t ∉ c.S V) 0 d d' (by omega) h.le
    have : ((Icc (d + 1) d').filter (fun t => 3 * t ∉ c.S V)).card ≤ (Icc (d + 1) d').card := card_filter_le _ _
    have h3 : ((Icc (d + 1) d').card : ℤ) = d' - d := by rw [Int.card_Icc]; omega
    have : (((Icc (d + 1) d').filter (fun t => 3 * t ∉ c.S V)).card : ℤ) ≤ d' - d := by
      rw [← h3]; exact_mod_cast this
    unfold hMiss
    have := le_max_right 0 (d' - d)
    linarith

-- ===== SwapXZ =====

/-- Exchange of the sides `0` and `2` (side `1` fixed). -/
def swap02 (c : LiftCfg p) : LiftCfg p where
  S := ![c.S 2, c.S 1, c.S 0]
  L := ![c.L 2, c.L 1, c.L 0]
  q := c.q
  sub i := by fin_cases i <;> simp <;> [exact c.sub 2; exact c.sub 1; exact c.sub 0]
  zero_mem i := by fin_cases i <;> simp <;> [exact c.zero_mem 2; exact c.zero_mem 1; exact c.zero_mem 0]
  L_mem i := by fin_cases i <;> simp <;> [exact c.L_mem 2; exact c.L_mem 1; exact c.L_mem 0]
  L_lt i := by fin_cases i <;> simp <;> [exact c.L_lt 2; exact c.L_lt 1; exact c.L_lt 0]
  avoid x hx y hy z hz := by
    have := c.avoid z hz y hy x hx
    rwa [show z + y + x - c.q = x + y + z - c.q by ring] at this

theorem swap02_S0 : c.swap02.S 0 = c.S 2 := rfl
theorem swap02_S1 : c.swap02.S 1 = c.S 1 := rfl
theorem swap02_S2 : c.swap02.S 2 = c.S 0 := rfl
theorem swap02_q : c.swap02.q = c.q := rfl
theorem swap02_P : c.swap02.P = c.P := by
  unfold P; simp only [swap02]; simp; ring
theorem swap02_q' : c.swap02.q' = c.q' := by unfold q'; rw [swap02_P, swap02_q]
theorem swap02_D0 : c.swap02.D 0 = c.D 2 := by unfold D; rw [swap02_P]; rfl
theorem swap02_D1 : c.swap02.D 1 = c.D 1 := by unfold D; rw [swap02_P]; rfl
theorem swap02_D2 : c.swap02.D 2 = c.D 0 := by unfold D; rw [swap02_P]; rfl
theorem swap02_r : c.swap02.r = c.r := by unfold r sz; simp only [swap02]; simp; ring
theorem swap02_ee0 : c.swap02.ee 0 = c.ee 2 := by unfold ee; rw [swap02_r]; rfl
theorem swap02_ee1 : c.swap02.ee 1 = c.ee 1 := by unfold ee; rw [swap02_r]; rfl
theorem swap02_ee2 : c.swap02.ee 2 = c.ee 0 := by unfold ee; rw [swap02_r]; rfl
theorem swap02_E0 : c.swap02.E 0 = c.E 2 := by unfold E; rw [swap02_r]; rfl
theorem swap02_E1 : c.swap02.E 1 = c.E 1 := by unfold E; rw [swap02_r]; rfl
theorem swap02_E2 : c.swap02.E 2 = c.E 0 := by unfold E; rw [swap02_r]; rfl
theorem rot_ee (i : Fin 3) : c.rot.ee i = c.ee (i + 1) := by unfold ee; rw [rot_r]; rfl

end LiftCfg

end BridgePlan.HalfA
