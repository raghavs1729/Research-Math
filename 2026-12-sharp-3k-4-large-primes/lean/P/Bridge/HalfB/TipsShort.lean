import P.Bridge.HalfB.Tips

/-!
# Block `HalfB`: common tips of step one, the short sets (paper w8b-s4.tex, Lemma w8b-tips)

With step-one tips (`H_X = [0, h_X − 1]` for all three sets), a short set `X` (`D_X < q`) satisfies
(w8b-II) through `short_side`; the casework of the paper (one, two or three short sets) is the integer
lemma `tips_case`; it ends with two short sets `X, Y` with `h_X = h_Y`, `P⁺ = β = 0`, `D = k − 1` and equality
in the pair count (`Good`). `good_eq` identifies them: `S_X = S_Y`. With `tips_allLong` (Tips.lean) and
`ident_false` this gives `tips_one`: step-one tips are impossible on a clean cut at a positive lift.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

/-- The facts of one side used by the casework: short with (w8b-II) data, or long. Here
`k = h_Y + h_Z − 1` and `Sg = σ_Y + σ_Z`. -/
def SideOK (q D k Sg P : ℤ) : Prop :=
  (D < q ∧ ((D ≤ k - 1 ∧ k - 1 - D ≤ P ∧ D ≤ Sg) ∨ (k ≤ D ∧ 2 * k - D ≤ Sg))) ∨ q + k ≤ D

/-- The end of the casework for one side: short, `P⁺ = β = 0`, `D = k − 1 = σ_Y + σ_Z`. -/
def Good (q D k Sg P b : ℤ) : Prop := D < q ∧ P = 0 ∧ b = 0 ∧ D = k - 1 ∧ D = Sg

/-- The integer data of the casework of Lemma w8b-tips. -/
structure Ar (q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ : ℤ) : Prop where
  hq : 1 ≤ q
  hX1 : 1 ≤ hX
  hY1 : 1 ≤ hY
  hZ1 : 1 ≤ hZ
  sX0 : 0 ≤ sX
  sY0 : 0 ≤ sY
  sZ0 : 0 ≤ sZ
  sXq : sX ≤ q - 1
  sYq : sY ≤ q - 1
  sZq : sZ ≤ q - 1
  PX0 : 0 ≤ PX
  PY0 : 0 ≤ PY
  PZ0 : 0 ≤ PZ
  bX0 : 0 ≤ bX
  bY0 : 0 ≤ bY
  bZ0 : 0 ≤ bZ
  DX0 : 0 ≤ DX
  DY0 : 0 ≤ DY
  DZ0 : 0 ≤ DZ
  eX : DX = hX + hY + hZ + hX - 3 - bX - (sY + sZ) - PX - (PX + PY + PZ)
  eY : DY = hX + hY + hZ + hY - 3 - bY - (sZ + sX) - PY - (PX + PY + PZ)
  eZ : DZ = hX + hY + hZ + hZ - 3 - bZ - (sX + sY) - PZ - (PX + PY + PZ)
  odd : (DX + DY + DZ) % 2 = 1
  cX : SideOK q DX (hY + hZ - 1) (sY + sZ) PX
  cY : SideOK q DY (hZ + hX - 1) (sZ + sX) PY
  cZ : SideOK q DZ (hX + hY - 1) (sX + sY) PZ

namespace Ar

variable {q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ : ℤ}

theorem rot (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) :
    Ar q hY hZ hX DY DZ DX sY sZ sX PY PZ PX bY bZ bX where
  hq := a.hq
  hX1 := a.hY1
  hY1 := a.hZ1
  hZ1 := a.hX1
  sX0 := a.sY0
  sY0 := a.sZ0
  sZ0 := a.sX0
  sXq := a.sYq
  sYq := a.sZq
  sZq := a.sXq
  PX0 := a.PY0
  PY0 := a.PZ0
  PZ0 := a.PX0
  bX0 := a.bY0
  bY0 := a.bZ0
  bZ0 := a.bX0
  DX0 := a.DY0
  DY0 := a.DZ0
  DZ0 := a.DX0
  eX := by have := a.eY; linarith
  eY := by have := a.eZ; linarith
  eZ := by have := a.eX; linarith
  odd := by have := a.odd; rw [show DY + DZ + DX = DX + DY + DZ by ring]; exact this
  cX := a.cY
  cY := a.cZ
  cZ := a.cX

/-- (w8b-II), weak form, for a short side (first set of the triple). -/
theorem IIw (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (hs : DX < q) :
    bX - 1 + (PX + PY + PZ) - PX ≤ 3 * hX - (hX + hY + hZ) := by
  have e := a.eX
  have := a.PX0; have := a.hY1; have := a.hZ1; have := a.sY0; have := a.sZ0
  rcases a.cX with ⟨-, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩ | h <;> linarith

/-- (w8b-II), strong form when `D_X ≥ k_X`. -/
theorem II1 (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (h1 : hY + hZ - 1 ≤ DX)
    (h2 : 2 * (hY + hZ - 1) - DX ≤ sY + sZ) :
    bX + 1 + (PX + PY + PZ) + PX ≤ 3 * hX - (hX + hY + hZ) := by
  have e := a.eX; linarith

/-- Exactly one short set is impossible. -/
theorem one_short (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (hs : DX < q)
    (hlY : q + (hZ + hX - 1) ≤ DY) (hlZ : q + (hX + hY - 1) ≤ DZ) : False := by
  have w := a.IIw hs
  have := a.eX; have := a.eY; have := a.eZ
  have := a.sX0; have := a.sY0; have := a.sZ0; have := a.PX0; have := a.PY0; have := a.PZ0
  have := a.bY0; have := a.bZ0; have := a.DX0
  linarith

/-- A short set with `b = 0` and equality in (w8b-II) is `Good`. -/
theorem good_of (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (hs : DX < q)
    (hP : PX = 0) (hb : bX = 0)
    (heq : 3 * hX - (hX + hY + hZ) = -1 + (PX + PY + PZ) - PX) :
    Good q DX (hY + hZ - 1) (sY + sZ) PX bX := by
  have e := a.eX
  have := a.PX0; have := a.hY1; have := a.hZ1
  rcases a.cX with ⟨-, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩ | h
  · refine ⟨hs, hP, hb, by linarith, by linarith⟩
  · have := a.II1 h1 h2; linarith
  · linarith

/-- Exactly two short sets `X, Y`: they have equal counts and are `Good`. -/
theorem two_short (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (hsX : DX < q)
    (hsY : DY < q) (hlZ : q + (hX + hY - 1) ≤ DZ) :
    hX = hY ∧ Good q DX (hY + hZ - 1) (sY + sZ) PX bX ∧
      Good q DY (hZ + hX - 1) (sZ + sX) PY bY := by
  have wX := a.IIw hsX
  have wY := a.rot.IIw hsY
  have := a.eX; have := a.eY; have := a.eZ
  have := a.sX0; have := a.sY0; have := a.sZ0; have := a.PX0; have := a.PY0; have := a.PZ0
  have := a.bX0; have := a.bY0; have := a.bZ0; have := a.sZq
  have h1 : hX ≤ hY := by linarith
  have h2 : hY ≤ hX := by linarith
  have hPZ : PZ = 0 := by linarith
  have hPY : PY = 0 := by linarith
  have hPX : PX = 0 := by linarith
  have hbX : bX = 0 := by linarith
  have hbY : bY = 0 := by linarith
  refine ⟨by linarith, a.good_of hsX hPX hbX (by linarith),
    a.rot.good_of hsY hPY hbY (by linarith)⟩

theorem counts3 (hX hY hZ : ℤ) (h1 : hX + hY + hZ - 1 ≤ 3 * hX) (h2 : hX + hY + hZ - 1 ≤ 3 * hY)
    (h3 : hX + hY + hZ - 1 ≤ 3 * hZ) :
    (hX = hY ∧ hY = hZ) ∨ (hX = hY ∧ hZ = hX + 1) ∨ (hY = hZ ∧ hX = hY + 1) ∨
      (hZ = hX ∧ hY = hZ + 1) := by
  omega

/-- With equal counts, a short side has `D_X < k_X` (the case `b > 0` of (w8b-II) is excluded). -/
theorem low_of_eq (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (hs : DX < q)
    (heq : 3 * hX = hX + hY + hZ) :
    DX ≤ hY + hZ - 1 - 1 ∧ hY + hZ - 1 - 1 - DX ≤ PX := by
  have := a.PX0; have := a.PY0; have := a.PZ0; have := a.bX0
  rcases a.cX with ⟨-, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩ | h
  · exact ⟨h1, h2⟩
  · have := a.II1 h1 h2; linarith
  · have := a.hY1; have := a.hZ1; linarith

theorem odd_false (h DX DY DZ : ℤ) (hX : DX = 2 * h - 2) (hY : DY = 2 * h - 2) (hZ : DZ = 2 * h - 2)
    (odd : (DX + DY + DZ) % 2 = 1) : False := by
  omega

/-- Three short sets: two of them with equal counts are `Good`. -/
theorem three_short (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ) (hsX : DX < q)
    (hsY : DY < q) (hsZ : DZ < q) :
    (hX = hY ∧ Good q DX (hY + hZ - 1) (sY + sZ) PX bX ∧
      Good q DY (hZ + hX - 1) (sZ + sX) PY bY) ∨
    (hY = hZ ∧ Good q DY (hZ + hX - 1) (sZ + sX) PY bY ∧
      Good q DZ (hX + hY - 1) (sX + sY) PZ bZ) ∨
    (hZ = hX ∧ Good q DZ (hX + hY - 1) (sX + sY) PZ bZ ∧
      Good q DX (hY + hZ - 1) (sY + sZ) PX bX) := by
  have wX := a.IIw hsX
  have wY := a.rot.IIw hsY
  have wZ := a.rot.rot.IIw hsZ
  have := a.PX0; have := a.PY0; have := a.PZ0; have := a.bX0; have := a.bY0; have := a.bZ0
  rcases counts3 hX hY hZ (by linarith) (by linarith) (by linarith) with
    ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- all counts equal
    obtain ⟨lX, lX'⟩ := a.low_of_eq hsX (by linarith)
    obtain ⟨lY, lY'⟩ := a.rot.low_of_eq hsY (by linarith)
    obtain ⟨lZ, lZ'⟩ := a.rot.rot.low_of_eq hsZ (by linarith)
    have hA : PX + PY + PZ ≤ 1 := by linarith
    rcases (show PX + PY + PZ = 0 ∨ PX + PY + PZ = 1 by omega) with h0 | h1
    · exfalso
      exact odd_false hX DX DY DZ (by linarith) (by linarith) (by linarith) a.odd
    · rcases (show (PX = 1 ∧ PY = 0 ∧ PZ = 0) ∨ (PX = 0 ∧ PY = 1 ∧ PZ = 0) ∨
          (PX = 0 ∧ PY = 0 ∧ PZ = 1) by omega) with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
      · right; left
        exact ⟨by linarith, a.rot.good_of hsY p2 (by linarith) (by linarith),
          a.rot.rot.good_of hsZ p3 (by linarith) (by linarith)⟩
      · right; right
        exact ⟨by linarith, a.rot.rot.good_of hsZ p3 (by linarith) (by linarith),
          a.good_of hsX p1 (by linarith) (by linarith)⟩
      · left
        exact ⟨by linarith, a.good_of hsX p1 (by linarith) (by linarith),
          a.rot.good_of hsY p2 (by linarith) (by linarith)⟩
  · -- `h, h, h + 1` with `Z` larger
    left
    exact ⟨e1, a.good_of hsX (by linarith) (by linarith) (by linarith),
      a.rot.good_of hsY (by linarith) (by linarith) (by linarith)⟩
  · right; left
    exact ⟨e1, a.rot.good_of hsY (by linarith) (by linarith) (by linarith),
      a.rot.rot.good_of hsZ (by linarith) (by linarith) (by linarith)⟩
  · right; right
    exact ⟨e1, a.rot.rot.good_of hsZ (by linarith) (by linarith) (by linarith),
      a.good_of hsX (by linarith) (by linarith) (by linarith)⟩

/-- **The casework of Lemma w8b-tips**: if some set is short, two sets with equal counts are `Good`. -/
theorem casework (a : Ar q hX hY hZ DX DY DZ sX sY sZ PX PY PZ bX bY bZ)
    (hshort : DX < q ∨ DY < q ∨ DZ < q) :
    (hX = hY ∧ Good q DX (hY + hZ - 1) (sY + sZ) PX bX ∧
      Good q DY (hZ + hX - 1) (sZ + sX) PY bY) ∨
    (hY = hZ ∧ Good q DY (hZ + hX - 1) (sZ + sX) PY bY ∧
      Good q DZ (hX + hY - 1) (sX + sY) PZ bZ) ∨
    (hZ = hX ∧ Good q DZ (hX + hY - 1) (sX + sY) PZ bZ ∧
      Good q DX (hY + hZ - 1) (sY + sZ) PX bX) := by
  have lng : ∀ {D k Sg P : ℤ}, SideOK q D k Sg P → ¬ D < q → q + k ≤ D := by
    intro D k Sg P h hn
    rcases h with ⟨h1, -⟩ | h
    · exact absurd h1 hn
    · exact h
  by_cases hX : DX < q <;> by_cases hY : DY < q <;> by_cases hZ : DZ < q
  · exact a.three_short hX hY hZ
  · exact Or.inl (a.two_short hX hY (lng a.cZ hZ))
  · exact Or.inr (Or.inr (a.rot.rot.two_short hZ hX (lng a.cY hY)))
  · exact absurd (a.one_short hX (lng a.cY hY) (lng a.cZ hZ)) id
  · exact Or.inr (Or.inl (a.rot.two_short hY hZ (lng a.cX hX)))
  · exact absurd (a.rot.one_short hY (lng a.cZ hZ) (lng a.cX hX)) id
  · exact absurd (a.rot.rot.one_short hZ (lng a.cX hX) (lng a.cY hY)) id
  · exfalso; rcases hshort with h | h | h <;> contradiction

end Ar

namespace Config

variable {p : ℕ} {K : Config p}

theorem sg_nonneg {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) : 0 ≤ K.sg i := by
  have := card_JJ_sub_j hc.q_nn (j3 i)
  rw [k3_j3] at this; rw [← this]; positivity

theorem s_pos {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) : 1 ≤ K.s i := by
  unfold s
  have : (0 : ℤ) ∈ (K.S i).filter (fun v => v ≤ K.q) := mem_filter.2 ⟨K.zero_mem i, hc.q_nn⟩
  have := card_pos.2 ⟨_, this⟩
  omega

theorem sg_le {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) : K.sg i ≤ K.q - 1 := by
  have := s_pos hc (j3 i); have := s_pos hc (k3 i); unfold sg; omega

theorem d_nonneg (n : ℤ) (i : Fin 3) : 0 ≤ K.d n i := by
  rw [← card_T n i]; positivity

theorem Pp_nonneg (n : ℤ) (i : Fin 3) : 0 ≤ K.Pp n i := by unfold Pp; positivity

/-- A short set with step-one tips: low part of `J_X`. -/
theorem JJ_low {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) (i : Fin 3) (hs : K.D i < K.q)
    {v : ℤ} (h1 : 0 ≤ v) (h2 : K.D i - (K.h n (j3 i) + K.h n (k3 i) - 1) + 1 ≤ v) (h3 : v ≤ K.D i) :
    v ∈ K.JJ i := by
  have hmem := mem_FF_of_prog hp (i := i) (s := K.D i - v) (by omega) (by omega)
    (one_le_h hc.n_nn _) (one_le_h hc.n_nn _)
  have hm : K.m i = K.D i - K.q := rfl
  have := FF_mid hmem (by omega) (by omega)
  simpa using this

/-- A short set with step-one tips and `D_X ≤ k_X − 1` has `P⁺_X ≥ k_X − 1 − D_X`. -/
theorem Pp_ge {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) (i : Fin 3) :
    K.h n (j3 i) + K.h n (k3 i) - 2 - K.D i ≤ K.Pp n i := by
  have c := FF_high_card hc i
  have hsub : Icc (K.D i + 1) (K.h n (j3 i) + K.h n (k3 i) - 2) ⊆
      (K.FF n i).filter (fun s' => K.D i < s') := by
    intro s hs
    rw [mem_Icc] at hs
    exact mem_filter.2 ⟨mem_FF_of_prog hp (by have := hc.D_nn i; omega) hs.2
      (one_le_h hc.n_nn _) (one_le_h hc.n_nn _), by omega⟩
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  have : ((K.h n (j3 i) + K.h n (k3 i) - 2 + 1 - (K.D i + 1)).toNat : ℤ) ≤ K.Pp n i := by
    exact le_trans (by exact_mod_cast this) c
  omega

/-- The least integer of `(D_X, q]` outside `J_X`, for a short set. -/
theorem exists_w (i : Fin 3) (hs : K.D i < K.q) :
    ∃ w, K.D i < w ∧ w ≤ K.q ∧ w ∉ K.JJ i ∧ ∀ v, K.D i < v → v < w → v ∈ K.JJ i := by
  classical
  have hne : ((Icc (K.D i + 1) K.q).filter (fun v => v ∉ K.JJ i)).Nonempty :=
    ⟨K.q, by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, le_rfl⟩, K.q_notMem_JJ i⟩⟩
  set w := ((Icc (K.D i + 1) K.q).filter (fun v => v ∉ K.JJ i)).min' hne with hw
  have hm := min'_mem _ hne
  rw [← hw] at hm
  simp only [mem_filter, mem_Icc] at hm
  refine ⟨w, by omega, hm.1.2, hm.2, fun v h1 h2 => ?_⟩
  by_contra hv
  have : w ≤ v := by
    rw [hw]; exact min'_le _ v (by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hv⟩)
  omega

/-- **(w8b-II) for a short set with step-one tips.** -/
theorem short_side {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) (i : Fin 3)
    (hs : K.D i < K.q) :
    (K.D i ≤ (K.h n (j3 i) + K.h n (k3 i) - 1) - 1 ∧
      (K.h n (j3 i) + K.h n (k3 i) - 1) - 1 - K.D i ≤ K.Pp n i ∧
      K.D i ≤ K.sg (j3 i) + K.sg (k3 i)) ∨
    ((K.h n (j3 i) + K.h n (k3 i) - 1) ≤ K.D i ∧
      2 * (K.h n (j3 i) + K.h n (k3 i) - 1) - K.D i ≤ K.sg (j3 i) + K.sg (k3 i)) := by
  set k := K.h n (j3 i) + K.h n (k3 i) - 1 with hk
  have hD0 := hc.D_nn i
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_w i hs
  have hpc := K.pair_count hc.q_nn i w hw3 hw2
  -- `J_X ⊇ [lo, w − 1]`
  have hJ : ∀ v, 0 ≤ v → K.D i - k + 1 ≤ v → v < w → v ∈ K.JJ i := by
    intro v h1 h2 h3
    rcases le_or_gt v (K.D i) with h | h
    · exact JJ_low hc hp i hs h1 (by omega) h
    · exact hw4 v h h3
  set lo := max (K.D i - k + 1) 1 with hlo
  have hsub : Icc lo (w - lo) ⊆ (Icc 1 (w - 1)).filter (fun a => a ∈ K.JJ i ∧ w - a ∈ K.JJ i) := by
    intro a ha
    rw [mem_Icc] at ha
    have : 1 ≤ lo := le_max_right _ _
    have : K.D i - k + 1 ≤ lo := le_max_left _ _
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hJ a (by omega) (by omega) (by omega),
      hJ _ (by omega) (by omega) (by omega)⟩
  have hcard := card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hcard' : ((w - lo + 1 - lo).toNat : ℤ) ≤ K.sg (j3 i) + K.sg (k3 i) :=
    le_trans (by exact_mod_cast hcard) hpc
  have hsg := sg_nonneg hc (j3 i); have hsg' := sg_nonneg hc (k3 i)
  rcases le_or_gt (K.D i) (k - 1) with h | h
  · left
    have hlo1 : lo = 1 := by rw [hlo]; exact max_eq_right (by omega)
    rw [hlo1] at hcard'
    refine ⟨h, ?_, by omega⟩
    have := Pp_ge hc hp i; omega
  · right
    have hlo1 : lo = K.D i - k + 1 := by rw [hlo]; exact max_eq_left (by omega)
    rw [hlo1] at hcard'
    refine ⟨by omega, by omega⟩

end Config

end BridgePlan.HalfB
