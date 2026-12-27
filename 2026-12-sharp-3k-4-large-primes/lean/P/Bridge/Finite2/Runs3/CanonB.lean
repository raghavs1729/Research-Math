import P.Bridge.Finite2.Runs3.Leaves
import P.Bridge.Finite2.Runs3.RowCol
import P.Bridge.Finite2.Runs3.Dilate

/-!
# The canonical table of an extremal failure (part (b))

`canonB`: an extremal failure with lifts `RW` (3 runs), `RB`, `RC` has a symmetric version (index shifts,
reflection, and if `b = c` the exchange of `B` and `C`), with lifts, whose gap table is the sample `F` of a
canonical table: `F ∈ leavesB b c`, `colsOK c F`, `canonical b c F` (rows and columns by `row_contra`,
`col_contra`). Every symmetric version is extremal with the same excess and the same size of `A`.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity SysB

variable {p : ℕ} [Fact p.Prime]

/-- A realization of a table function by lifts of an extremal trio of the same excess and `|A|`. -/
def Realizes (A B C : Finset (ZMod p)) (b c : ℕ) (Fn : ℤ → ℤ → ℤ) : Prop :=
  ∃ (A' B' C' : Finset (ZMod p)) (RW' : RunLift (A'.image (fun x => -x)) 3) (RB' : RunLift B' b)
    (RC' : RunLift C' c), Extremal A' B' C' ∧ trioR A' B' C' = trioR A B C ∧ A'.card = A.card ∧
      ∀ j l, gtab RW' RB' RC' (by norm_num) j l = Fn j l

theorem realizes_shift {A B C A' B' C' : Finset (ZMod p)} {b c : ℕ}
    (RW : RunLift (A'.image (fun x => -x)) 3) (RB : RunLift B' b) (RC : RunLift C' c)
    (h' : Extremal A' B' C') (hr : trioR A' B' C' = trioR A B C) (hA : A'.card = A.card) (s t : ℤ) :
    Realizes A B C b c (shiftF (gtab RW RB RC (by norm_num)) s t) :=
  ⟨A', B', C', RW.shift (gtab RW RB RC (by norm_num) s t), RB.shift s, RC.shift t, h', hr, hA,
    fun j l => by rw [gtab_shift]; rfl⟩

theorem realizes_of_base {A B C : Finset (ZMod p)} (h : Extremal A B C) {b c : ℕ}
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c)
    {H : ℤ → ℤ → ℤ} (hH : H ∈ baseF b c (gtab RW RB RC (by norm_num))) (s t : ℤ) :
    Realizes A B C b c (shiftF H s t) := by
  have hav := avoid_of_extremal h
  have hav' : ∀ x ∈ C, ∀ y ∈ B, x + y ∉ A.image (fun x => -x) := fun x hx y hy => by
    rw [add_comm]; exact hav y hy x hx
  have hneg : Extremal (A.image (fun x => -x)) (B.image (fun x => -x)) (C.image (fun x => -x)) := by
    have := extremal_dil (u := (-1 : ZMod p)) (neg_ne_zero.2 one_ne_zero) h
    rwa [dil_neg_one, dil_neg_one, dil_neg_one] at this
  have hrneg : trioR (A.image (fun x => -x)) (B.image (fun x => -x)) (C.image (fun x => -x)) =
      trioR A B C := by
    have := trioR_dil (u := (-1 : ZMod p)) (neg_ne_zero.2 one_ne_zero) A B C
    rwa [dil_neg_one, dil_neg_one, dil_neg_one] at this
  have hAneg : (A.image (fun x => -x)).card = A.card := card_image_of_injective _ neg_injective
  unfold baseF at hH
  split_ifs at hH with hbc
  · subst hbc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl
    · exact realizes_shift RW RB RC h rfl rfl s t
    · have e : reflF (gtab RW RB RC (by norm_num)) = gtab RW.neg RB.neg RC.neg (by norm_num) := by
        funext j l; rw [gtab_neg RW RB RC (by norm_num) hav]; rfl
      rw [e]; exact realizes_shift RW.neg RB.neg RC.neg hneg hrneg hAneg s t
    · have e : transF (gtab RW RB RC (by norm_num)) = gtab RW RC RB (by norm_num) := by
        funext j l; rw [gtab_swap]; rfl
      rw [e]; exact realizes_shift RW RC RB h.swap23 (Finite.trioR_swap23 A B C) rfl s t
    · have e : reflF (transF (gtab RW RB RC (by norm_num))) = gtab RW.neg RC.neg RB.neg (by norm_num) := by
        funext j l; rw [gtab_neg RW RC RB (by norm_num) hav', gtab_swap]; rfl
      rw [e]
      exact realizes_shift RW.neg RC.neg RB.neg hneg.swap23 (by rw [Finite.trioR_swap23, hrneg]) hAneg s t
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · exact realizes_shift RW RB RC h rfl rfl s t
    · have e : reflF (gtab RW RB RC (by norm_num)) = gtab RW.neg RB.neg RC.neg (by norm_num) := by
        funext j l; rw [gtab_neg RW RB RC (by norm_num) hav]; rfl
      rw [e]; exact realizes_shift RW.neg RB.neg RC.neg hneg hrneg hAneg s t

/-- **The canonical table.** -/
theorem canonB (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C) {b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b)
    (RC : RunLift C c) :
    ∃ (A' B' C' : Finset (ZMod p)) (RW' : RunLift (A'.image (fun x => -x)) 3) (RB' : RunLift B' b)
      (RC' : RunLift C' c) (F : Table), Extremal A' B' C' ∧ trioR A' B' C' = trioR A B C ∧
        A'.card = A.card ∧ (∀ j l : ℤ, tget b c F j l = gtab RW' RB' RC' (by norm_num) j l) ∧
        F = tab b c (gtab RW' RB' RC' (by norm_num)) ∧
        F ∈ leavesB b c ∧ colsOK c F = true ∧ canonical b c F = true := by
  have hG : PerTab b c (gtab RW RB RC (by norm_num)) :=
    ⟨gtab_add_left RW RB RC (by norm_num), gtab_add_right RW RB RC (by norm_num)⟩
  obtain ⟨H, hH, s, hs, t, ht, hcan⟩ := exists_canonical hb hc hG
  obtain ⟨A', B', C', RW', RB', RC', h', hr', hA', hreal⟩ := realizes_of_base h RW RB RC hH s t
  set Fn := shiftF H s t
  have hper : PerTab b c Fn :=
    ⟨fun j l => by rw [← hreal, ← hreal, gtab_add_left]; norm_num,
     fun j l => by rw [← hreal, ← hreal, gtab_add_right]; norm_num⟩
  have hFg : ∀ j l : ℤ, tget b c (tab b c Fn) j l = gtab RW' RB' RC' (by norm_num) j l := by
    intro j l; rw [tget_tab hb hc hper, hreal]
  -- rows and columns take two values modulo `3`
  have hrows : ∀ j : ℕ, j < b → ∃ l : ℕ, l < c ∧ (Fn j l - Fn j 0) % 3 ≠ 0 := by
    intro j _
    by_contra hno
    push Not at hno
    apply row_contra RW' RB' RC' hD h' j (Fn j 0)
    intro l
    obtain ⟨hl, el⟩ := decomp_mod hc l
    rw [hreal, el, hper.mul_r]
    have := hno _ hl
    omega
  have hcols : colsOK c (tab b c Fn) = true := by
    by_contra hno
    unfold colsOK at hno
    rw [List.all_eq_true] at hno
    push Not at hno
    obtain ⟨l, hl, hcol⟩ := hno
    rw [List.mem_range] at hl
    simp only [Bool.not_eq_true, List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at hcol
    apply col_contra RW' RB' RC' hD h' l (Fn 0 l)
    intro j
    obtain ⟨hj, ej⟩ := decomp_mod hb j
    rw [hreal, ej, hper.mul_l]
    have hmem : Fn ((j % b).toNat : ℕ) l ∈ (tab b c Fn).map fun row => row.getD l 0 := by
      unfold tab
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp]
      exact ⟨_, hj, by simp [List.getD_eq_getElem?_getD, hl]⟩
    have h1 := hcol _ hmem
    have h0 : ((tab b c Fn).map fun row => row.getD l 0).headD 0 = Fn 0 l := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      unfold tab
      rw [List.range_succ_eq_map]
      simp [List.getD_eq_getElem?_getD, hl]
    rw [h0] at h1
    omega
  have hnorm : NormTab b c Fn :=
    ⟨hper, fun j j' l l' hj hl => by rw [← hreal, ← hreal]; exact gtab_mono _ _ _ _ hj hl,
      by simp [Fn, shiftF], hrows, hcan⟩
  have hFn : Fn = gtab RW' RB' RC' (by norm_num) := by funext j l; exact (hreal j l).symm
  exact ⟨A', B', C', RW', RB', RC', tab b c Fn, h', hr', hA', hFg, by rw [hFn],
    mem_leavesB hb hc hnorm, hcols, hcan⟩

end BridgePlan.Finite2
