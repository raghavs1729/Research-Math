import P.Bridge.Finite2.Runs3.CanonB
import P.Bridge.Finite2.Runs3.Close
import P.Bridge.Finite2.Runs3.WitnessContra

/-!
# The certificates of part (b) and their soundness

A `Verdict` excludes a table: a rank witness of `F`, of `F'`, of `F''`, or a certificate tree.
`AllVerdictsB b c` says every canonical leaf passing `colsOK` has an accepted verdict; it is proved by
kernel evaluation of `chunkOK` on data, chunk by chunk (`allVerdicts_of_chunks`). `certsB_sound`: then
no extremal failure with `10 ≤ r`, lifts with run counts `(3, b, c)` and `e_A ≤ 5 - c` exists.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity SysB Cert

variable {p : ℕ} [Fact p.Prime]

/-- Ways to exclude a table. -/
inductive Verdict where
  | rankF (d : List ℤ)
  | rankInv (T : Table) (d : List ℤ)
  | rankInv2 (T : Table) (d : List ℤ)
  | tree (t : Tree)

def nonzeroOK (γ : ℕ) (d : List ℤ) : Bool := (List.range γ).any fun k => d.getD k 0 != 0

/-- The check of a verdict. -/
def checkVerdict (b c : ℕ) (F : Table) : Verdict → Bool
  | .rankF d => mixedOK 3 b c F d && nonzeroOK 3 d && decide (|Dsum 3 d| ≤ 12)
  | .rankInv T d => invOK b c F T && mixedOK c b 3 T d && nonzeroOK c d
  | .rankInv2 T d => invOK c b (transTab b c F) T && mixedOK b c 3 T d && nonzeroOK b d
  | .tree t => check (disjB b c F) (fun _ => false) (sysB b c F) t

theorem nonzeroOK_sound {γ : ℕ} {d : List ℤ} (h : nonzeroOK γ d = true) :
    ∃ k : ℕ, k < γ ∧ d.getD k 0 ≠ 0 := by
  unfold nonzeroOK at h
  obtain ⟨k, hk, hne⟩ := List.any_eq_true.1 h
  exact ⟨k, List.mem_range.1 hk, by simpa using hne⟩

/-- Every canonical leaf passing the column test has an accepted verdict. -/
def AllVerdictsB (b c : ℕ) : Prop :=
  ∀ F ∈ leavesB b c, colsOK c F = true → canonical b c F = true → ∃ v, checkVerdict b c F v = true

/-- **Soundness of the certificates of part (b).** -/
theorem certsB_sound (hR : RigidH) (hD : DiamPairH) {b c : ℕ} (hall : AllVerdictsB b c)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr10 : 10 ≤ trioR A B C) (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c)
    (heA : (A.card : ℤ) - trioR A B C - 3 ≤ 5 - c) : False := by
  obtain ⟨A', B', C', RW', RB', RC', F, h', hr', hA', hF, hFtab, hleaf, hcols, hcan⟩ :=
    canonB hD h hb hc RW RB RC
  have hr1 : 1 ≤ trioR A' B' C' := by omega
  obtain ⟨v, hv⟩ := hall F hleaf hcols hcan
  cases v with
  | rankF d =>
    simp only [checkVerdict, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact witnessF_contra hR h' hr1 hb hc RW' RB' RC' F hF d hv.1.1 (nonzeroOK_sound hv.1.2) hv.2
  | rankInv T d =>
    simp only [checkVerdict, Bool.and_eq_true] at hv
    exact witnessInv_contra hR h' hr1 hb hc RW' RB' RC' F hF T d hv.1.1 hv.1.2 (nonzeroOK_sound hv.2)
  | rankInv2 T d =>
    simp only [checkVerdict, Bool.and_eq_true] at hv
    have hG : PerTab b c (gtab RW' RB' RC' (by norm_num)) :=
      ⟨gtab_add_left RW' RB' RC' (by norm_num), gtab_add_right RW' RB' RC' (by norm_num)⟩
    have hFT : ∀ j l : ℤ, tget c b (transTab b c F) j l = gtab RW' RC' RB' (by norm_num) j l := by
      intro j l
      rw [hFtab, transTab_tab, tget_tab hc hb hG.transF, gtab_swap]; rfl
    exact witnessInv_contra hR h'.swap23 (by rw [Finite.trioR_swap23]; exact hr1) hc hb RW' RC' RB'
      (transTab b c F) hFT T d hv.1.1 hv.1.2 (nonzeroOK_sound hv.2)
  | tree t =>
    simp only [checkVerdict] at hv
    exact no_tree hD h' hr1 (by omega) hb hc RW' RB' RC' F hF (by rw [hA', hr']; exact heA) []
      (by simp) t (by simpa using hv)

/-! ### Chunks -/

/-- The leaves with a given first row. -/
def leavesHead (b c : ℕ) (head : List ℤ) : List Table :=
  (extendB (rowsFor c head) (b - 1) head).map (head :: ·)

/-- A chunk: the canonical leaves passing `colsOK` with first row `head`, matched in order with data. -/
def chunkOK (b c : ℕ) (head : List ℤ) (data : List Verdict) : Bool :=
  let L := (leavesHead b c head).filter fun F => colsOK c F && canonical b c F
  L.length == data.length && (L.zip data).all fun Fv => checkVerdict b c Fv.1 Fv.2

theorem chunkOK_sound {b c : ℕ} {head : List ℤ} {data : List Verdict} (h : chunkOK b c head data = true) :
    ∀ F ∈ leavesHead b c head, colsOK c F = true → canonical b c F = true →
      ∃ v, checkVerdict b c F v = true := by
  intro F hF h1 h2
  unfold chunkOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hall⟩ := h
  set L := (leavesHead b c head).filter fun F => colsOK c F && canonical b c F
  have hmem : F ∈ L := List.mem_filter.2 ⟨hF, by simp [h1, h2]⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hmem
  have hn' : n < data.length := hlen ▸ hn
  have hnz : n < (L.zip data).length := by simp [List.length_zip, hn, hn']
  have := List.all_eq_true.1 hall _ (List.getElem_mem hnz)
  rw [List.getElem_zip] at this
  exact ⟨_, this⟩

/-- `AllVerdictsB` from one accepted chunk per admissible first row. -/
theorem allVerdicts_of_chunks {b c : ℕ}
    (h : ∀ head ∈ (firsts c).filter minShift, ∃ data, chunkOK b c head data = true) :
    AllVerdictsB b c := by
  intro F hF h1 h2
  unfold leavesB at hF
  obtain ⟨head, hhead, hF⟩ := List.mem_flatMap.1 hF
  obtain ⟨data, hd⟩ := h head hhead
  exact chunkOK_sound hd F hF h1 h2

end BridgePlan.Finite2
