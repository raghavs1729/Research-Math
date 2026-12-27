import P.Bridge.Finite.Runs

/-!
# Runs of a finite set of integers: sorted starts and ends interleave

For a finite `V ⊆ ℤ` with `k` runs (direction `1`), the sorted starts `s₀ < … < s_{k-1}` and sorted ends
`e₀ < … < e_{k-1}` satisfy `s_i ≤ e_i`, `e_i + 1 < s_j` for `i < j`, and `V = ⋃ [s_i, e_i]`.
-/

open Finset

namespace BridgePlan.Finite2

/-- Starts of the runs of a finite set of integers. -/
def zst (V : Finset ℤ) : Finset ℤ := V.filter (fun n => n - 1 ∉ V)

/-- Ends of the runs. -/
def zen (V : Finset ℤ) : Finset ℤ := V.filter (fun n => n + 1 ∉ V)

theorem card_zst_eq_zen (V : Finset ℤ) : (zst V).card = (zen V).card :=
  Finite.zruns_eq_zends V 1

/-- The end of the run through `n` (defined for every `n`; meaningful for `n ∈ V`). -/
theorem exists_exit (V : Finset ℤ) (n : ℤ) : ∃ t : ℕ, n + t + 1 ∉ V := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ x ∈ V, x ≤ M := by
    rcases V.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨V.max' h, fun x hx => le_max' _ _ hx⟩
  refine ⟨(M - n).toNat, fun h => ?_⟩
  have := hM _ h; omega

theorem exists_entry (V : Finset ℤ) (n : ℤ) : ∃ t : ℕ, n - t - 1 ∉ V := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ x ∈ V, M ≤ x := by
    rcases V.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨V.min' h, fun x hx => min'_le _ _ hx⟩
  refine ⟨(n - M).toNat, fun h => ?_⟩
  have := hM _ h; omega

open Classical in
/-- End of the run of `n`. -/
noncomputable def runEnd (V : Finset ℤ) (n : ℤ) : ℤ := n + Nat.find (exists_exit V n)

open Classical in
/-- Start of the run of `n`. -/
noncomputable def runStart (V : Finset ℤ) (n : ℤ) : ℤ := n - Nat.find (exists_entry V n)

theorem runEnd_not_mem (V : Finset ℤ) (n : ℤ) : runEnd V n + 1 ∉ V := by
  classical
  unfold runEnd; exact Nat.find_spec (exists_exit V n)

theorem runStart_not_mem (V : Finset ℤ) (n : ℤ) : runStart V n - 1 ∉ V := by
  classical
  unfold runStart; exact Nat.find_spec (exists_entry V n)

theorem le_runEnd (V : Finset ℤ) (n : ℤ) : n ≤ runEnd V n := by
  unfold runEnd; omega

theorem runStart_le (V : Finset ℤ) (n : ℤ) : runStart V n ≤ n := by
  unfold runStart; omega

/-- Between `n` and its run end, everything is in `V` (if `n ∈ V`). -/
theorem mem_of_le_runEnd {V : Finset ℤ} {n : ℤ} (hn : n ∈ V) {m : ℤ} (h1 : n ≤ m)
    (h2 : m ≤ runEnd V n) : m ∈ V := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = n + t := ⟨(m - n).toNat, by omega⟩
  unfold runEnd at h2
  have ht : t ≤ Nat.find (exists_exit V n) := by omega
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · simpa [h0] using hn
  · have := Nat.find_min (exists_exit V n) (show t - 1 < Nat.find (exists_exit V n) by omega)
    push Not at this
    have e : n + ((t - 1 : ℕ) : ℤ) + 1 = n + (t : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ t)]; ring
    rw [e] at this; exact this

theorem mem_of_runStart_le {V : Finset ℤ} {n : ℤ} (hn : n ∈ V) {m : ℤ} (h1 : runStart V n ≤ m)
    (h2 : m ≤ n) : m ∈ V := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = n - t := ⟨(n - m).toNat, by omega⟩
  unfold runStart at h1
  have ht : t ≤ Nat.find (exists_entry V n) := by omega
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · simpa [h0] using hn
  · have := Nat.find_min (exists_entry V n) (show t - 1 < Nat.find (exists_entry V n) by omega)
    push Not at this
    have e : n - ((t - 1 : ℕ) : ℤ) - 1 = n - (t : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ t)]; ring
    rw [e] at this; exact this

theorem runEnd_mem_zen {V : Finset ℤ} {n : ℤ} (hn : n ∈ V) : runEnd V n ∈ zen V :=
  mem_filter.2 ⟨mem_of_le_runEnd hn (le_runEnd V n) le_rfl, runEnd_not_mem V n⟩

theorem runStart_mem_zst {V : Finset ℤ} {n : ℤ} (hn : n ∈ V) : runStart V n ∈ zst V :=
  mem_filter.2 ⟨mem_of_runStart_le hn le_rfl (runStart_le V n), runStart_not_mem V n⟩

/-- The run end of a start lies before the next start. -/
theorem runEnd_lt_of_start {V : Finset ℤ} {s s' : ℤ} (hs : s ∈ zst V) (hs' : s' ∈ zst V)
    (hlt : s < s') : runEnd V s + 1 < s' := by
  have hsV := (mem_filter.1 hs).1
  have h1 := (mem_filter.1 hs').2
  have h2 := (mem_filter.1 hs').1
  have hlt' : runEnd V s < s' := by
    by_contra hc; push Not at hc
    exact h1 (mem_of_le_runEnd hsV (by omega) (by omega))
  rcases lt_or_eq_of_le (show runEnd V s + 1 ≤ s' by omega) with h | h
  · exact h
  · exact absurd (h ▸ h2) (runEnd_not_mem V s)

/-- **Interleaving.** -/
theorem interleave (V : Finset ℤ) {k : ℕ} (hk : (zst V).card = k) :
    let s := (zst V).orderEmbOfFin hk
    let e := (zen V).orderEmbOfFin ((card_zst_eq_zen V).symm.trans hk)
    (∀ i, e i = runEnd V (s i)) ∧ (∀ i, s i ≤ e i) ∧ (∀ i j, i < j → e i + 1 < s j) ∧
      (∀ n, n ∈ V ↔ ∃ i, s i ≤ n ∧ n ≤ e i) := by
  intro s e
  have hs : ∀ i, s i ∈ zst V := fun i => orderEmbOfFin_mem _ _ i
  have hsV : ∀ i, s i ∈ V := fun i => (mem_filter.1 (hs i)).1
  have hfm : StrictMono (fun i => runEnd V (s i)) := by
    intro i j hij
    have := runEnd_lt_of_start (hs i) (hs j) (s.strictMono hij)
    have := le_runEnd V (s j)
    show runEnd V (s i) < runEnd V (s j)
    omega
  have he : ∀ i, e i = runEnd V (s i) := fun i =>
    (congrFun (orderEmbOfFin_unique _ (fun i => runEnd_mem_zen (hsV i)) hfm) i).symm
  refine ⟨he, fun i => he i ▸ le_runEnd V (s i), fun i j hij => ?_, fun n => ⟨fun hn => ?_, ?_⟩⟩
  · rw [he i]; exact runEnd_lt_of_start (hs i) (hs j) (s.strictMono hij)
  · have hst := runStart_mem_zst hn
    have hr : runStart V n ∈ Set.range s := by
      rw [range_orderEmbOfFin]; exact hst
    obtain ⟨i, hi⟩ := hr
    refine ⟨i, hi ▸ runStart_le V n, ?_⟩
    rw [he i, hi]
    by_contra hc; push Not at hc
    -- `runEnd (runStart n) + 1 ∈ V`, a contradiction
    exact runEnd_not_mem V (runStart V n)
      (mem_of_runStart_le hn (by have := le_runEnd V (runStart V n); omega) (by omega))
  · rintro ⟨i, h1, h2⟩
    rw [he i] at h2
    exact mem_of_le_runEnd (hsV i) h1 h2

end BridgePlan.Finite2
