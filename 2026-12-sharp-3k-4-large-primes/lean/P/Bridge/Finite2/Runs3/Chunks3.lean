import P.Bridge.Finite2.Runs3.Chunks2

/-!
# Chunks keyed by the first three rows

As `Chunks2`, one level deeper, so that every kernel check stays small.
-/

namespace BridgePlan.Finite2

open SysB Cert

/-- The leaves with first rows `head`, `s`, `u`. -/
def leaves3 (b c : ℕ) (head s u : List ℤ) : List Table :=
  (extendB (rowsFor c head) (b - 3) u).map fun t => head :: s :: u :: t

/-- A chunk keyed by the first three rows. -/
def chunk3OK (b c : ℕ) (head s u : List ℤ) (data : List Item) : Bool :=
  let L := (leaves3 b c head s u).filter fun F => colsOK c F
  L.length == data.length && (L.zip data).all fun Fv => itemOK b c Fv.1 Fv.2

theorem chunk3OK_sound {b c : ℕ} {head s u : List ℤ} {data : List Item}
    (h : chunk3OK b c head s u data = true) :
    ∀ F ∈ leaves3 b c head s u, colsOK c F = true → canonical b c F = true →
      ∃ v, checkVerdict b c F v = true := by
  intro F hF h1 h2
  unfold chunk3OK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hall⟩ := h
  set L := (leaves3 b c head s u).filter fun F => colsOK c F
  have hmem : F ∈ L := List.mem_filter.2 ⟨hF, h1⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hmem
  have hn' : n < data.length := hlen ▸ hn
  have hnz : n < (L.zip data).length := by simp [List.length_zip, hn, hn']
  have := List.all_eq_true.1 hall _ (List.getElem_mem hnz)
  rw [List.getElem_zip] at this
  exact itemOK_sound this h2

/-- The third rows after a second row. -/
def thirds (c : ℕ) (head s : List ℤ) : List (List ℤ) := (rowsFor c head).filter (leRow s)

theorem mem_leaves2 {b c : ℕ} (hb : 3 ≤ b) {head s : List ℤ} {F : Table} (hF : F ∈ leaves2 b c head s) :
    ∃ u ∈ thirds c head s, F ∈ leaves3 b c head s u := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
  unfold leaves2 at hF
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hF
  rw [show b' + 3 - 2 = b' + 1 by omega] at ht
  unfold extendB at ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
  exact ⟨u, hu, List.mem_map.2 ⟨w, by simpa using hw, rfl⟩⟩

/-- A chunk keyed by two rows, from chunks keyed by three rows. -/
theorem chunk2_of_chunks3 {b c : ℕ} (hb : 3 ≤ b) {head s : List ℤ}
    (h : ∀ u ∈ thirds c head s, ∃ data, chunk3OK b c head s u data = true) :
    ∀ F ∈ leaves2 b c head s, colsOK c F = true → canonical b c F = true →
      ∃ v, checkVerdict b c F v = true := by
  intro F hF h1 h2
  obtain ⟨u, hu, hF3⟩ := mem_leaves2 hb hF
  obtain ⟨data, hd⟩ := h u hu
  exact chunk3OK_sound hd F hF3 h1 h2

/-- `AllVerdictsB` from per-pair statements. -/
theorem allVerdicts_of_pairs {b c : ℕ} (hb : 2 ≤ b)
    (h : ∀ head ∈ (firsts c).filter minShift, ∀ s ∈ seconds c head,
      ∀ F ∈ leaves2 b c head s, colsOK c F = true → canonical b c F = true →
        ∃ v, checkVerdict b c F v = true) :
    AllVerdictsB b c := by
  intro F hF h1 h2
  unfold leavesB at hF
  obtain ⟨head, hhead, hF⟩ := List.mem_flatMap.1 hF
  obtain ⟨s, hs, hF2⟩ := mem_leavesHead hb hF
  exact h head hhead s hs F hF2 h1 h2

end BridgePlan.Finite2
