import P.Bridge.Finite2.Runs3.Chunks3

/-!
# Slices of a chunk

Kernel memory grows with the content of one declaration, so a large chunk is checked in slices, one
declaration each, and the slices are joined by `slice_step`.
-/

namespace BridgePlan.Finite2

open SysB Cert

/-- The items of `data` check against the tables of `L`, in order. -/
def itemsOK (b c : ℕ) (L : List Table) (data : List Item) : Bool :=
  L.length == data.length && (L.zip data).all fun Fv => itemOK b c Fv.1 Fv.2

/-- The tables of a chunk. -/
def chunkL (b c : ℕ) (head s u : List ℤ) : List Table :=
  (leaves3 b c head s u).filter fun F => colsOK c F

theorem itemsOK_append {b c : ℕ} {L M : List Table} {d e : List Item} (h1 : itemsOK b c L d = true)
    (h2 : itemsOK b c M e = true) : itemsOK b c (L ++ M) (d ++ e) = true := by
  unfold itemsOK at *
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at *
  obtain ⟨hl1, ha1⟩ := h1
  obtain ⟨hl2, ha2⟩ := h2
  refine ⟨by simp [hl1, hl2], ?_⟩
  rw [List.zip_append hl1]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ha1 x hx
  · exact ha2 x hx

theorem slice_step {b c : ℕ} {L : List Table} {k n k' : ℕ} {d e : List Item} (hk : k + n = k')
    (h1 : itemsOK b c ((L.drop k).take n) d = true) (h2 : itemsOK b c (L.drop k') e = true) :
    itemsOK b c (L.drop k) (d ++ e) = true := by
  have : L.drop k = (L.drop k).take n ++ L.drop k' := by
    rw [← hk, ← List.drop_drop, List.take_append_drop]
  rw [this]
  exact itemsOK_append h1 h2

theorem chunk3OK_of_slices {b c : ℕ} {head s u : List ℤ} {data : List Item}
    (h : itemsOK b c ((chunkL b c head s u).drop 0) data = true) : chunk3OK b c head s u data = true := by
  simpa [itemsOK, chunkL, chunk3OK] using h

end BridgePlan.Finite2
