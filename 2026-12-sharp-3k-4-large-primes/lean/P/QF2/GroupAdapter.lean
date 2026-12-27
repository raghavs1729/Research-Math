import P.QF2.Kernel2
import P.S45.AlgBranchGroup

/-!
# QF2/GroupAdapter — Block B `GroupSymQ` from `groupStepSym`

`Circle.S45.AlgBranch.groupStepSym : Circle.QF.GroupStepSym` (files
`P/S45/AlgBranchSym.lean`, `P/S45/AlgBranchGroup.lean`, `P/QA/Companion.lean`
`P/QF/GroupStep.lean` copied unchanged) is the group step on a closed grid. For
`GroupSymQ` (no grid in the statement) we build one: `Q = 2 q₁`, `B_a = Q b_a`, `E_a = Q e_a`, the order of
the arcs from `QC.list_data`; then `compB = compan (polB)` since `q^{B_a} = e^{2πi b_a}`.

Results: **`groupSymQ : GroupSymQ`**, hence **`spanClaimQ35_proved : SpanClaimQ35`** and
**`q35Fi_proved : Q35Fi`**.
-/

open MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF2

open Circle.QB Circle.QF Circle.QC

variable {m₁ m₂ m₃ : ℕ}

lemma card_listIdx_ge3 (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) : 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ l) := by
  fin_cases l
  · show 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 0)
    rw [Fintype.card_congr listEquiv0, Fintype.card_fin]; exact QM.counts.1
  · show 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 1)
    rw [Fintype.card_congr listEquiv1, Fintype.card_fin]; exact QM.counts.2.1
  · show 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 2)
    rw [Fintype.card_congr listEquiv2, Fintype.card_fin]; exact QM.counts.2.2

/-- **Block B** -/
theorem groupSymQ : GroupSymQ := by
  classical
  intro _ m₁ m₂ m₃ QM l m hcard b L hLh hLB hLE
  obtain ⟨q₁, hq₁, -, hden⟩ := exists_q1 QM
  choose zs hzs using fun a => (hden a).1
  choose ze hze using fun a => (hden a).2
  obtain ⟨m', e', -, hord', hwrap', hpos', -⟩ := list_data QM.T l
  have hm' : m' = m := by rw [← hcard, Fintype.card_congr e', Fintype.card_fin]
  set Q := 2 * q₁ with hQdef
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hBr : ∀ a : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * QM.T.startOf a.1 = ((2 * zs a.1 : ℤ) : ℝ) := fun a => by
    rw [hQdef]; push_cast; linear_combination 2 * hzs a.1
  have hEr : ∀ a : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * QM.T.endOf a.1 = ((2 * ze a.1 : ℤ) : ℝ) := fun a => by
    rw [hQdef]; push_cast; linear_combination 2 * hze a.1
  let e : ListIdx m₁ m₂ m₃ l ≃ Fin m := e'.trans (finCongr hm')
  have he : ∀ a a' : ListIdx m₁ m₂ m₃ l, e a < e a' → e' a < e' a' := fun a a' h => by
    rw [Fin.lt_def] at h ⊢; exact h
  have hle : ∀ a : ListIdx m₁ m₂ m₃ l, 2 * zs a.1 ≤ 2 * ze a.1 := fun a => by
    have h1 : ((2 * zs a.1 : ℤ) : ℝ) ≤ ((2 * ze a.1 : ℤ) : ℝ) := by
      rw [← hBr, ← hEr]; nlinarith [hpos' a]
    exact_mod_cast h1
  have hord : ∀ a a' : ListIdx m₁ m₂ m₃ l, e a < e a' → 2 * ze a.1 < 2 * zs a'.1 := fun a a' h => by
    have h1 : ((2 * ze a.1 : ℤ) : ℝ) < ((2 * zs a'.1 : ℤ) : ℝ) := by
      rw [← hBr, ← hEr]; nlinarith [hord' a a' (he a a' h)]
    exact_mod_cast h1
  have hwrap : ∀ a a' : ListIdx m₁ m₂ m₃ l, 2 * ze a'.1 < 2 * zs a.1 + Q := fun a a' => by
    have h1 : ((2 * ze a'.1 : ℤ) : ℝ) < ((2 * zs a.1 : ℤ) : ℝ) + Q := by
      rw [← hBr, ← hEr]; nlinarith [hwrap' a a']
    exact_mod_cast h1
  have hdig : ∀ a : ListIdx m₁ m₂ m₃ l, fullDigits QM.T Q a.1 = Finset.Icc (2 * zs a.1) (2 * ze a.1) := by
    intro a
    rw [fullDigits, hBr, hEr, Int.ceil_intCast, Int.floor_intCast]
  have hm : 3 ≤ m := hcard ▸ card_listIdx_ge3 QM l
  let G : LGrid QM.T Q l :=
    ⟨m, e, fun a => 2 * zs a.1, fun a => 2 * ze a.1, hle, hord, hwrap, hdig, hm⟩
  have hcB : compan m (polB (q := zq Q) G.B) = compB QM.T l m := by
    rw [compB, polB]; congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [zq_pow_eq_cis1 hQ _ _ (hBr a)]
  have hcE : compan m (polE (q := zq Q) G.E) = compE QM.T l m := by
    rw [compE, polE]; congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [zq_pow_eq_cis1 hQ _ _ (hEr a)]
  by_cases hL0 : L = ⊥
  · exact Or.inl hL0
  · refine Or.inr (le_antisymm hLh fun H hH => ?_)
    refine Circle.S45.AlgBranch.groupStepSym QM l Q hQ G b L (fun a => (hBr a).symm) (fun a => (hEr a).symm)
      (fun H hH => hLh hH) (fun H hH => ?_) (fun H hH => ?_) hL0 H hH
    · have := hLB H hH; rw [← hcB] at this; exact this
    · have := hLE H hH; rw [← hcE] at this; exact this

/-- **`SpanClaimQ35`, proved** -/
theorem spanClaimQ35_proved : SpanClaimQ35 := spanClaimQ35_of_group groupSymQ

/-- **`Q35Fi`, proved** -/
theorem q35Fi_proved : Q35Fi := q35Fi_of_group groupSymQ

end Circle.QF2
