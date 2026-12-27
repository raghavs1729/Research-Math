import P.Bridge.Finite2.Runs3.CertsB

/-!
# Smaller chunks for the data of part (b)

The kernel check of `canonical` on every leaf costs too much memory (64 images per leaf). Here a leaf
is either given a verdict, or excluded by the index of one of its images that is strictly smaller
(then the leaf is not canonical); `canonical` is never evaluated. Chunks are keyed by the first two rows.
-/

namespace BridgePlan.Finite2

open SysB Cert

/-- A data item: a verdict, or the index of a strictly smaller image. -/
inductive Item where
  | v (x : Verdict)
  | skip (n : ℕ)

def itemOK (b c : ℕ) (F : Table) : Item → Bool
  | .v x => checkVerdict b c F x
  | .skip n => decide (n < (images b c F).length) && !tabLE F ((images b c F).getD n [])

theorem itemOK_sound {b c : ℕ} {F : Table} {it : Item} (h : itemOK b c F it = true)
    (hcan : canonical b c F = true) : ∃ v, checkVerdict b c F v = true := by
  cases it with
  | v x => exact ⟨x, h⟩
  | skip n =>
    exfalso
    simp only [itemOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨hn, hle⟩ := h
    unfold canonical at hcan
    have := List.all_eq_true.1 hcan _ (List.getElem_mem hn)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some] at hle
    rw [hle] at this
    exact Bool.false_ne_true this

/-- The leaves with first rows `head` and `s`. -/
def leaves2 (b c : ℕ) (head s : List ℤ) : List Table :=
  (extendB (rowsFor c head) (b - 2) s).map fun t => head :: s :: t

/-- A chunk keyed by the first two rows. -/
def chunk2OK (b c : ℕ) (head s : List ℤ) (data : List Item) : Bool :=
  let L := (leaves2 b c head s).filter fun F => colsOK c F
  L.length == data.length && (L.zip data).all fun Fv => itemOK b c Fv.1 Fv.2

theorem chunk2OK_sound {b c : ℕ} {head s : List ℤ} {data : List Item}
    (h : chunk2OK b c head s data = true) :
    ∀ F ∈ leaves2 b c head s, colsOK c F = true → canonical b c F = true →
      ∃ v, checkVerdict b c F v = true := by
  intro F hF h1 h2
  unfold chunk2OK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hall⟩ := h
  set L := (leaves2 b c head s).filter fun F => colsOK c F
  have hmem : F ∈ L := List.mem_filter.2 ⟨hF, h1⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hmem
  have hn' : n < data.length := hlen ▸ hn
  have hnz : n < (L.zip data).length := by simp [List.length_zip, hn, hn']
  have := List.all_eq_true.1 hall _ (List.getElem_mem hnz)
  rw [List.getElem_zip] at this
  exact itemOK_sound this h2

/-- The second rows of a first row. -/
def seconds (c : ℕ) (head : List ℤ) : List (List ℤ) := (rowsFor c head).filter (leRow head)

theorem mem_leavesHead {b c : ℕ} (hb : 2 ≤ b) {head : List ℤ} {F : Table} (hF : F ∈ leavesHead b c head) :
    ∃ s ∈ seconds c head, F ∈ leaves2 b c head s := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  unfold leavesHead at hF
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hF
  rw [show b' + 2 - 1 = b' + 1 by omega] at ht
  unfold extendB at ht
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact ⟨s, hs, List.mem_map.2 ⟨u, by simpa using hu, rfl⟩⟩

/-- `AllVerdictsB` from one accepted chunk per admissible pair of first rows. -/
theorem allVerdicts_of_chunks2 {b c : ℕ} (hb : 2 ≤ b)
    (h : ∀ head ∈ (firsts c).filter minShift, ∀ s ∈ seconds c head, ∃ data, chunk2OK b c head s data = true) :
    AllVerdictsB b c := by
  intro F hF h1 h2
  unfold leavesB at hF
  obtain ⟨head, hhead, hF⟩ := List.mem_flatMap.1 hF
  obtain ⟨s, hs, hF2⟩ := mem_leavesHead hb hF
  obtain ⟨data, hd⟩ := h head hhead s hs
  exact chunk2OK_sound hd F hF2 h1 h2

end BridgePlan.Finite2
