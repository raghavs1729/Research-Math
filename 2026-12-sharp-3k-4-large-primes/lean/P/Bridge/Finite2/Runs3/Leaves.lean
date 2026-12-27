import P.Bridge.Finite2.Runs3.CanonExists

/-!
# Completeness of the row generator (`leavesB`)

A table function `Fn` that is periodic, nondecreasing, normalized (`Fn 0 0 = 0`), whose rows take two
values modulo `3` and whose sample is canonical has its sample among `leavesB b c` (`mem_leavesB`).
-/

namespace BridgePlan.Finite2.SysB

/-- `ndl` contains every nondecreasing list with entries in `[lo, 3]`. -/
theorem mem_ndl : ∀ (m : ℕ) (lo : ℤ) (L : List ℤ), L.length = m → L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, lo ≤ x ∧ x ≤ 3) → L ∈ ndl m lo
  | 0, _, L, hl, _, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [ndl]
  | m + 1, lo, L, hl, hc, hb => by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hx := hb x List.mem_cons_self
    obtain ⟨hxs, hcs⟩ := List.pairwise_cons.1 hc
    unfold ndl
    have hr : (x - lo).toNat ∈ List.range (4 - lo).toNat := List.mem_range.2 (by omega)
    have he : lo + (((x - lo).toNat : ℕ) : ℤ) = x := by rw [Int.toNat_of_nonneg (by omega)]; ring
    refine List.mem_flatMap.2 ⟨x, List.mem_map.2 ⟨(x - lo).toNat, hr, he⟩,
      List.mem_map.2 ⟨xs, mem_ndl m x xs hl hcs ?_, rfl⟩⟩
    intro y hy
    exact ⟨hxs y hy, (hb y (List.mem_cons_of_mem _ hy)).2⟩

/-- Chains of rows, each in `rows` and entrywise above the previous one. -/
def RowChain (rows : List (List ℤ)) : List ℤ → List (List ℤ) → Prop
  | _, [] => True
  | last, x :: xs => (x ∈ rows ∧ leRow last x = true) ∧ RowChain rows x xs

/-- `extendB` contains every chain of rows. -/
theorem mem_extendB (rows : List (List ℤ)) : ∀ (n : ℕ) (last : List ℤ) (L : List (List ℤ)),
    L.length = n → RowChain rows last L → L ∈ extendB rows n last
  | 0, _, L, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [extendB]
  | n + 1, last, L, hl, hc => by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨⟨hx, hle⟩, hc'⟩ := hc
    unfold extendB
    exact List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, hle⟩,
      List.mem_map.2 ⟨xs, mem_extendB rows n x xs hl hc', rfl⟩⟩

/-- The cyclic shifts of a periodic row. -/
theorem shiftsRow_eq {c : ℕ} (g : ℤ → ℤ) (hg : ∀ l, g (l + c) = g l + 3) :
    shiftsRow ((List.range c).map fun l : ℕ => g l) =
      (List.range c).map fun j : ℕ => (List.range c).map fun l : ℕ => g ((l : ℤ) + j) - g j := by
  unfold shiftsRow
  rw [List.length_map, List.length_range]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  have hgj : ((List.range c).map fun l : ℕ => g l).getD j 0 = g j := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hgj]
  apply List.ext_getElem
  · simp; omega
  · intro l h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem_append]
    split_ifs with h
    · simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
      push_cast; ring_nf
    · simp only [List.length_drop, List.length_map, List.length_range] at h
      simp only [List.getElem_map, List.getElem_take, List.getElem_range, List.length_drop,
        List.length_map, List.length_range]
      have := hg ((l - (c - j) : ℕ) : ℤ)
      rw [show (((l - (c - j) : ℕ) : ℤ) + c) = (l : ℤ) + j by push_cast [Nat.cast_sub (by omega : c - j ≤ l), Nat.cast_sub hj.le]; ring] at this
      rw [this]

variable {b c : ℕ} {Fn : ℤ → ℤ → ℤ}

/-- The hypotheses on a normalized table function. -/
structure NormTab (b c : ℕ) (Fn : ℤ → ℤ → ℤ) : Prop where
  per : PerTab b c Fn
  mono : ∀ j j' l l', j ≤ j' → l ≤ l' → Fn j l ≤ Fn j' l'
  zero : Fn 0 0 = 0
  rows : ∀ j : ℕ, j < b → ∃ l : ℕ, l < c ∧ (Fn j l - Fn j 0) % 3 ≠ 0
  canon : canonical b c (tab b c Fn) = true

theorem tabLE_head {r s : List ℤ} {F G : Table} (h : tabLE (r :: F) (s :: G) = true) :
    lexLE r s = true := by
  simp only [tabLE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact h
  · exact lexLE_refl r

theorem row_tab (j : ℕ) (hj : j < b) :
    (tab b c Fn)[j]? = some ((List.range c).map fun l : ℕ => Fn j l) := by
  unfold tab; simp [hj]

/-- Every cyclic shift of every row lies above the first row. -/
theorem canon_rows (hb : 0 < b) (hc : 0 < c) (h : NormTab b c Fn) (j : ℕ) (hj : j < b) :
    ∀ s ∈ shiftsRow ((List.range c).map fun l : ℕ => Fn j l),
      lexLE ((List.range c).map fun l : ℕ => Fn 0 l) s = true := by
  rw [shiftsRow_eq _ (fun l => h.per.pr j l)]
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  rw [List.mem_range] at ht
  have hI : shiftTab b c (tab b c Fn) j t ∈ images b c (tab b c Fn) := by
    unfold images
    refine List.mem_flatMap.2 ⟨tab b c Fn, by split_ifs <;> simp, List.mem_flatMap.2
      ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩⟩⟩
  have hle := List.all_eq_true.1 h.canon _ hI
  rw [shiftTab_tab hb hc h.per] at hle
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  unfold tab at hle
  rw [List.range_succ_eq_map, List.map_cons, List.map_cons] at hle
  have := tabLE_head hle
  convert this using 2
  unfold shiftF; simp

theorem normRow_eq (c' : ℕ) (g : ℤ → ℤ) :
    ((List.range (c' + 1)).map fun l : ℕ => g l - g 0) =
      0 :: (List.range c').map fun l : ℕ => g ((l : ℤ) + 1) - g 0 := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.cast_zero, sub_self]
  congr 1

theorem normRow_mem_firsts (hc : 0 < c) (h : NormTab b c Fn) (j : ℕ) (hj : j < b) :
    ((List.range c).map fun l : ℕ => Fn j l - Fn j 0) ∈ firsts c := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hspan : ∀ l : ℤ, 0 ≤ l → l ≤ c' + 1 → 0 ≤ Fn j l - Fn j 0 ∧ Fn j l - Fn j 0 ≤ 3 := by
    intro l h0 hl
    have h1 := h.mono j j 0 l le_rfl h0
    have h2 := h.mono j j l (0 + (c' + 1 : ℕ)) le_rfl (by push_cast; omega)
    rw [h.per.pr] at h2
    constructor <;> omega
  rw [normRow_eq c' (Fn j)]
  unfold firsts
  refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_ndl c' 0 _ (by simp) ?_ ?_, ?_⟩, rfl⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (R := fun a b' : ℕ => a < b') ?_ List.pairwise_lt_range
    intro a b' hab
    have := h.mono j j ((a : ℤ) + 1) ((b' : ℤ) + 1) le_rfl (by omega)
    omega
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hl
    exact hspan (l + 1) (by omega) (by omega)
  · obtain ⟨l, hl, hl3⟩ := h.rows j hj
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp at hl3
    · have hs := hspan l (by omega) (by omega)
      simp only [List.any_eq_true, List.mem_map, List.mem_range, Bool.or_eq_true, beq_iff_eq]
      refine ⟨_, ⟨l - 1, by omega, rfl⟩, ?_⟩
      have e : ((l - 1 : ℕ) : ℤ) + 1 = l := by push_cast [Nat.cast_sub (by omega : 1 ≤ l)]; ring
      rw [e]
      omega


/-- Row `j` of the sample. -/
def rowf (c : ℕ) (Fn : ℤ → ℤ → ℤ) (j : ℕ) : List ℤ := (List.range c).map fun l : ℕ => Fn j l

theorem leRow_rowf (h : NormTab b c Fn) {j j' : ℕ} (hjj : j ≤ j') : leRow (rowf c Fn j) (rowf c Fn j') = true := by
  unfold leRow rowf
  rw [List.all_eq_true]
  intro xy hxy
  rw [List.zip_map', List.mem_map] at hxy
  obtain ⟨l, -, rfl⟩ := hxy
  simpa using h.mono j j' l l (by exact_mod_cast hjj) le_rfl

theorem rowf_mem_rowsFor (hb : 0 < b) (hc : 0 < c) (h : NormTab b c Fn) (j : ℕ) (hj : j < b) :
    rowf c Fn j ∈ rowsFor c (rowf c Fn 0) := by
  have ht0 : 0 ≤ Fn j 0 := by have := h.mono 0 j 0 0 (by positivity) le_rfl; rw [h.zero] at this; exact this
  have ht3 : Fn j 0 ≤ 3 := by
    have := h.mono j (0 + b) 0 0 (by push_cast; omega) le_rfl
    rw [h.per.pl, h.zero] at this; omega
  unfold rowsFor
  refine List.mem_flatMap.2 ⟨Fn j 0, List.mem_map.2 ⟨(Fn j 0).toNat, List.mem_range.2 (by omega),
    by rw [Int.toNat_of_nonneg ht0]⟩, List.mem_map.2 ⟨(List.range c).map fun l : ℕ => Fn j l - Fn j 0,
    List.mem_filter.2 ⟨normRow_mem_firsts hc h j hj, ?_⟩, ?_⟩⟩
  · rw [Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro sft hsft
      have hc' := canon_rows hb hc h j hj
      have e1 := shiftsRow_eq (c := c) (fun l : ℤ => Fn j l - Fn j 0)
        (fun l => by rw [h.per.pr]; ring)
      have e2 := shiftsRow_eq (c := c) (fun l : ℤ => Fn j l) (fun l => h.per.pr j l)
      rw [e1] at hsft
      rw [e2] at hc'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hsft
      have key := hc' _ (List.mem_map.2 ⟨t, ht, rfl⟩)
      have eqs : ((List.range c).map fun l : ℕ => Fn j ((l : ℤ) + t) - Fn j 0 - (Fn j t - Fn j 0)) =
          (List.range c).map fun l : ℕ => Fn j ((l : ℤ) + t) - Fn j t :=
        List.map_congr_left fun l _ => by ring
      rw [eqs]; exact key
    · rw [List.all_eq_true]
      intro xy hxy
      unfold rowf at hxy
      rw [List.zip_map', List.mem_map] at hxy
      obtain ⟨l, -, rfl⟩ := hxy
      have := h.mono j (0 + b) l l (by push_cast; omega) le_rfl
      rw [h.per.pl] at this
      simp only [decide_eq_true_eq, Nat.cast_zero]; linarith
  · unfold rowf
    rw [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp

theorem rowChain_rowf (hb : 0 < b) (hc : 0 < c) (h : NormTab b c Fn) :
    ∀ n k : ℕ, k + n < b →
      RowChain (rowsFor c (rowf c Fn 0)) (rowf c Fn k) ((List.range n).map fun i => rowf c Fn (k + 1 + i))
  | 0, _, _ => by simp [RowChain]
  | n + 1, k, hkn => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨⟨rowf_mem_rowsFor hb hc h _ (by omega), leRow_rowf h (by omega)⟩, ?_⟩
    have := rowChain_rowf hb hc h n (k + 1) (by omega)
    convert this using 2
    funext i
    simp only [Function.comp]; congr 1; omega

/-- **Completeness of the generator.** -/
theorem mem_leavesB (hb : 0 < b) (hc : 0 < c) (h : NormTab b c Fn) : tab b c Fn ∈ leavesB b c := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have htab : tab (b' + 1) c Fn = rowf c Fn 0 :: (List.range b').map fun i => rowf c Fn (0 + 1 + i) := by
    unfold tab rowf
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [Nat.succ_eq_add_one, add_comm]
  rw [htab]
  have h0 : rowf c Fn 0 = (List.range c).map fun l : ℕ => Fn 0 l - Fn 0 0 := by
    unfold rowf; rw [h.zero]; simp
  unfold leavesB
  refine List.mem_flatMap.2 ⟨rowf c Fn 0, List.mem_filter.2 ⟨h0 ▸ normRow_mem_firsts hc h 0 hb, ?_⟩,
    List.mem_map.2 ⟨_, mem_extendB _ b' _ _ (by simp) (rowChain_rowf hb hc h b' 0 (by omega)), rfl⟩⟩
  unfold minShift
  rw [List.all_eq_true]
  exact canon_rows hb hc h 0 hb

end BridgePlan.Finite2.SysB
