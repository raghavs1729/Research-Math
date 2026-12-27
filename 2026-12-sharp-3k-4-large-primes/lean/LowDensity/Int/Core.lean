/-
Integer 3k-4 theorem: the diameter bound for the longer set (Lev–Smeliansky, with the refinement
for `A ⊄ B` of Grynkiewicz–Serra), by reduction modulo `ℓ = max A` and Kneser's theorem.

For a normalised pair with `gcd A = 1`:
  `|A + B| ≥ min (ℓ + |B|, |A| + 2|B| - 2 - δ)`, where `δ = 1` if `A ⊆ B` (then `m = ℓ`), else `0`.
-/
import LowDensity.Int.Stab
import LowDensity.Int.Residues

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

variable {n : ℕ} [NeZero n] {A B : Finset ℤ} {m : ℤ}

omit [NeZero n] in
/-- The integers of `A` other than `n` lie in the window `[0, n)`. -/
theorem erase_subset_Ico_core {X : Finset ℤ} {t : ℤ} (hX : X ⊆ Icc 0 t) (ht : t ≤ n) :
    X.erase n ⊆ Ico (0 : ℤ) (0 + n) := by
  intro x hx
  obtain ⟨hne, hxX⟩ := Finset.mem_erase.1 hx
  have := Finset.mem_Icc.1 (hX hxX)
  exact Finset.mem_Ico.2 ⟨this.1, by omega⟩

/-- Counting the elements of a set of representatives whose residue satisfies `P` is the same as
counting the residues satisfying `P`. -/
theorem card_filter_red {X : Finset ℤ} (hX : X ⊆ Ico (0 : ℤ) (0 + n)) (P : ZMod n → Prop)
    [DecidablePred P] :
    #(X.filter (fun x : ℤ => P (x : ZMod n))) = #((red n X).filter P) := by
  have : (red n X).filter P = red n (X.filter (fun x : ℤ => P (x : ZMod n))) := by
    unfold red
    rw [Finset.filter_image]
  rw [this, card_red_of_subset_Ico ((Finset.filter_subset _ _).trans hX)]

/-- Two integers of the window `[0, n)` with the same residue are equal. -/
theorem eq_of_cast_eq {x y : ℤ} (hx : x ∈ Ico (0 : ℤ) (0 + n)) (hy : y ∈ Ico (0 : ℤ) (0 + n))
    (hxy : (x : ZMod n) = (y : ZMod n)) : x = y := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).1 hxy
  obtain ⟨k, hk⟩ := h1
  have hx' := Finset.mem_Ico.1 hx
  have hy' := Finset.mem_Ico.1 hy
  have hn : (0 : ℤ) < n := by
    have := NeZero.ne n
    omega
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℤ) * k ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    · have : (n : ℤ) * 1 ≤ n * k := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
  subst hk0
  omega

/-- The coset `g + H` as a finset. -/
def coset (H : Finset (ZMod n)) (g : ZMod n) : Finset (ZMod n) := H.image (fun η => g + η)

omit [NeZero n] in
theorem mem_coset {H : Finset (ZMod n)} (_hH : FinSubgroup H) {g t : ZMod n} :
    t ∈ coset H g ↔ t - g ∈ H := by
  unfold coset
  constructor
  · intro ht
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ht
    simpa using hη
  · intro ht
    exact Finset.mem_image.2 ⟨t - g, ht, by abel⟩

omit [NeZero n] in
theorem card_coset (H : Finset (ZMod n)) (g : ZMod n) : #(coset H g) = #H :=
  Finset.card_image_of_injective _ (add_right_injective g)

/-- The elements of `X ⊆ [0, n)` whose residue lies in the coset of `H` through the residue `u` of
some element of `X` number at least `|H| - (|X̄ + H| - |X̄|)`. -/
theorem card_coset_filter_ge {X : Finset ℤ} (hX : X ⊆ Ico (0 : ℤ) (0 + n))
    {H : Finset (ZMod n)} (hH : FinSubgroup H) {u : ZMod n} (hu : u ∈ red n X) :
    #H + #(red n X) ≤ #(red n X + H) + #(X.filter (fun x : ℤ => (x : ZMod n) - u ∈ H)) := by
  rw [card_filter_red hX (fun g : ZMod n => g - u ∈ H)]
  exact card_coset_inter_ge hH hu

omit [NeZero n] in
theorem filter_coset_nonempty {X : Finset ℤ} {H : Finset (ZMod n)} (hH : FinSubgroup H)
    {u : ZMod n} (hu : u ∈ red n X) :
    (X.filter (fun x : ℤ => (x : ZMod n) - u ∈ H)).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  exact ⟨x, Finset.mem_filter.2 ⟨hx, by simpa using hH.zero_mem⟩⟩

omit [NeZero n] in
theorem card_le_card_add_subgroup {H S : Finset (ZMod n)} (hH : FinSubgroup H) :
    #S ≤ #(S + H) :=
  Finset.card_le_card (fun x hx => Finset.mem_add.2 ⟨x, hx, 0, hH.zero_mem, add_zero x⟩)

/-- Step 3 of the modular argument: the coset `T = (u + v) + H` (`u ∈ Ā`, `v ∈ B̄`) contains at
least `|H| - 1 - ρ` doubly represented residues. -/
theorem dbl_inter_coset_ge (h : Normal A B n m) {H : Finset (ZMod n)} (hH : FinSubgroup H)
    {u v : ZMod n} (hu : u ∈ red n (A.erase n)) (hv : v ∈ red n (B.erase n)) :
    #H + #(red n (A.erase n)) + #(red n (B.erase n)) ≤
      #(red n (A.erase n) + H) + #(red n (B.erase n) + H)
        + #(dbl n (A + B) ∩ coset H (u + v)) + 1 := by
  classical
  have hA0 := erase_subset_Ico_core (n := n) h.subA le_rfl
  have hB0 := erase_subset_Ico_core (n := n) h.subB h.le
  have h1 := card_coset_filter_ge hA0 hH hu
  have h2 := card_coset_filter_ge hB0 hH hv
  have h3 := card_add_card_le_dbl_inter h (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (filter_coset_nonempty hH hu) (filter_coset_nonempty hH hv) (T := coset H (u + v)) (by
      intro t ht
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      rw [mem_coset hH]
      have := hH.add_mem _ (Finset.mem_filter.1 hx).2 _ (Finset.mem_filter.1 hy).2
      have e : ((x : ℤ) : ZMod n) + (y : ZMod n) - (u + v) =
          ((x : ZMod n) - u) + ((y : ZMod n) - v) := by abel
      rw [e]
      exact this)
  rw [card_coset] at h3
  omega

/-- The counting core of the modular argument.  `H` is the stabilizer of
`S = Ā + B̄` (`Ā = red n (A.erase n)`, `B̄ = red n (B.erase n)`), `H` is a proper subgroup, and
`ρ = (|Ā + H| - |Ā|) + (|B̄ + H| - |B̄|)`.  Then the doubly represented residues satisfy
`|dbl| + ρ ≥ |B̄| + |H| - 1`, and one more if `m = n` and `A ⊄ B`. -/
theorem dbl_card_ge (h : Normal A B n m) (hA : Primitive A) {H : Finset (ZMod n)}
    (hH : FinSubgroup H)
    (hper : (red n (A.erase n) + red n (B.erase n)) + H = red n (A.erase n) + red n (B.erase n))
    (hmax : ∀ x : ZMod n, (∀ c ∈ red n (A.erase n) + red n (B.erase n),
      x + c ∈ red n (A.erase n) + red n (B.erase n)) → x ∈ H)
    (hproper : ∃ x : ZMod n, x ∉ H) :
    ((#(red n (B.erase n)) : ℤ) + #H - 1 ≤
        #(dbl n (A + B)) + (#(red n (A.erase n) + H) - #(red n (A.erase n)))
          + (#(red n (B.erase n) + H) - #(red n (B.erase n)))) ∧
    (m = n → ¬ A ⊆ B → (#(red n (B.erase n)) : ℤ) + #H ≤
        #(dbl n (A + B)) + (#(red n (A.erase n) + H) - #(red n (A.erase n)))
          + (#(red n (B.erase n) + H) - #(red n (B.erase n)))) := by
  classical
  have hA0 := erase_subset_Ico_core (n := n) h.subA le_rfl
  have hB0 := erase_subset_Ico_core (n := n) h.subB h.le
  -- Step 1: the residues of `A` are not all in `H`.
  have hnotsub : ¬ red n (A.erase n) ⊆ H := by
    intro hsub
    obtain ⟨x, hx⟩ := hproper
    refine hx (finSubgroup_eq_univ hH hA (fun a ha => ?_) x)
    by_cases han : a = n
    · subst han
      simpa using hH.zero_mem
    · exact hsub (Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨han, ha⟩, rfl⟩)
  -- Step 2: an escaping pair, and its coset `T`.
  obtain ⟨u, hu, v, hv, hesc⟩ := exists_escape hH hper hmax hnotsub
  have hkey := dbl_inter_coset_ge h hH hu hv
  have hBD := red_erase_right_subset_dbl h
  have hdisj : Disjoint (red n (B.erase n)) (dbl n (A + B) ∩ coset H (u + v)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have h1 := (mem_coset hH).1 (Finset.mem_inter.1 ht').2
    have h2 := hH.neg_mem _ h1
    rw [neg_sub] at h2
    exact hesc t ht h2
  have hunion : red n (B.erase n) ∪ (dbl n (A + B) ∩ coset H (u + v)) ⊆ dbl n (A + B) :=
    Finset.union_subset hBD Finset.inter_subset_left
  have hcard : #(red n (B.erase n)) + #(dbl n (A + B) ∩ coset H (u + v)) ≤ #(dbl n (A + B)) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hAH : #(red n (A.erase n)) ≤ #(red n (A.erase n) + H) := card_le_card_add_subgroup hH
  have hBH : #(red n (B.erase n)) ≤ #(red n (B.erase n) + H) := card_le_card_add_subgroup hH
  refine ⟨by omega, fun hm hsub => ?_⟩
  -- Part (b): an element `z` of `A` outside `B`.
  obtain ⟨z, hzA, hzB⟩ := Finset.not_subset.1 hsub
  have hzn : z ≠ n := by
    rintro rfl
    exact hzB (hm ▸ h.topB)
  have hz0 : z ∈ A.erase n := Finset.mem_erase.2 ⟨hzn, hzA⟩
  have hzred : ((z : ℤ) : ZMod n) ∈ red n (A.erase n) := Finset.mem_image.2 ⟨z, hz0, rfl⟩
  have hzD : ((z : ℤ) : ZMod n) ∈ dbl n (A + B) := red_erase_left_subset_dbl h hm hzred
  have hzB' : ((z : ℤ) : ZMod n) ∉ red n (B.erase n) := by
    intro hmem
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 hmem
    have := eq_of_cast_eq (hB0 hy) (hA0 hz0) hyz
    exact hzB (this ▸ (Finset.mem_erase.1 hy).2)
  by_cases hzT : ((z : ℤ) : ZMod n) ∈ coset H (u + v)
  · -- the coset of `H` through the residue of `z` is `T`, and its part in `Ā` is in `D`.
    have h1 := card_coset_filter_ge hA0 hH hzred
    have hsubT : red n ((A.erase n).filter (fun x : ℤ => (x : ZMod n) - (z : ZMod n) ∈ H)) ⊆
        dbl n (A + B) ∩ coset H (u + v) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hx0, hxH⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_inter.2 ⟨red_erase_left_subset_dbl h hm
        (Finset.mem_image.2 ⟨x, hx0, rfl⟩), ?_⟩
      rw [mem_coset hH] at hzT ⊢
      have := hH.add_mem _ hxH _ hzT
      have e : ((x : ℤ) : ZMod n) - (u + v) =
          ((x : ZMod n) - (z : ZMod n)) + ((z : ZMod n) - (u + v)) := by abel
      rw [e]
      exact this
    have h2 := Finset.card_le_card hsubT
    rw [card_red_of_subset_Ico ((Finset.filter_subset _ _).trans hA0)] at h2
    omega
  · have hins : insert ((z : ℤ) : ZMod n)
        (red n (B.erase n) ∪ (dbl n (A + B) ∩ coset H (u + v))) ⊆ dbl n (A + B) :=
      Finset.insert_subset hzD hunion
    have hnot : ((z : ℤ) : ZMod n) ∉ red n (B.erase n) ∪ (dbl n (A + B) ∩ coset H (u + v)) := by
      intro hmem
      rcases Finset.mem_union.1 hmem with h1 | h1
      · exact hzB' h1
      · exact hzT (Finset.mem_inter.1 h1).2
    have h3 := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj] at h3
    omega

/-- The modular theorem with `ℓ = n` a positive natural number. -/
theorem core_nat (h : Normal A B n m) (hA : Primitive A) :
    ((n : ℤ) + #B ≤ #(A + B) ∨ (#A : ℤ) + 2 * #B - 3 ≤ #(A + B)) ∧
    (¬ A ⊆ B → ((n : ℤ) + #B ≤ #(A + B) ∨ (#A : ℤ) + 2 * #B - 2 ≤ #(A + B))) := by
  classical
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hAne : (red n (A.erase n)).Nonempty :=
    ⟨((0 : ℤ) : ZMod n), Finset.mem_image.2
      ⟨0, Finset.mem_erase.2 ⟨fun h0 => hn0 h0.symm, h.zeroA⟩, rfl⟩⟩
  have hBne : (red n (B.erase n)).Nonempty :=
    ⟨((0 : ℤ) : ZMod n), Finset.mem_image.2
      ⟨0, Finset.mem_erase.2 ⟨fun h0 => hn0 h0.symm, h.zeroB⟩, rfl⟩⟩
  obtain ⟨H, hH, hper, hmax, hkn⟩ := exists_stabilizer _ _ hAne hBne
  have hfold := card_add_ge_fold h
  rw [red_add_eq h] at hfold
  have hcA := card_red_erase_left h
  have hcB := card_red_erase_right h
  have hD1 : (#(red n (B.erase n)) : ℤ) ≤ #(dbl n (A + B)) := by
    exact_mod_cast Finset.card_le_card (red_erase_right_subset_dbl h)
  have hkn' : (#(red n (A.erase n) + H) : ℤ) + #(red n (B.erase n) + H) ≤
      #(red n (A.erase n) + red n (B.erase n)) + #H := by exact_mod_cast hkn
  by_cases hall : ∀ x : ZMod n, x ∈ H
  · have hS : #(red n (A.erase n) + red n (B.erase n)) = n := by
      have huniv : red n (A.erase n) + red n (B.erase n) = Finset.univ := by
        rw [← hper]
        ext x
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨s, hs⟩ := hAne.add hBne
        exact Finset.mem_add.2 ⟨s, hs, x - s, hall _, by abel⟩
      rw [huniv, Finset.card_univ, ZMod.card]
    rw [hS] at hfold
    have hmain : (n : ℤ) + #B ≤ #(A + B) := by
      by_cases hm : m = n
      · simp only [hm, ite_true] at hfold hcB
        linarith
      · simp only [hm, ite_false] at hfold hcB
        linarith
    exact ⟨Or.inl hmain, fun _ => Or.inl hmain⟩
  · simp only [not_forall] at hall
    obtain ⟨hd1, hd2⟩ := dbl_card_ge h hA hH hper hmax hall
    by_cases hm : m = n
    · simp only [hm, ite_true] at hfold hcB
      refine ⟨Or.inr (by linarith), fun hsub => Or.inr ?_⟩
      have := hd2 hm hsub
      linarith
    · simp only [hm, ite_false] at hfold hcB
      exact ⟨Or.inr (by linarith), fun _ => Or.inr (by linarith)⟩

/-- **Diameter of the longer set.**  For a normalised pair with `gcd A = 1`:
`|A + B| ≥ min (ℓ + |B|, |A| + 2|B| - 3)`, and `|A + B| ≥ min (ℓ + |B|, |A| + 2|B| - 2)` unless
`A ⊆ B`. -/
theorem core {ℓ : ℤ} (h : Normal A B ℓ m) (hA : Primitive A) :
    (ℓ + #B ≤ #(A + B) ∨ (#A : ℤ) + 2 * #B - 3 ≤ #(A + B)) ∧
    (¬ A ⊆ B → (ℓ + #B ≤ #(A + B) ∨ (#A : ℤ) + 2 * #B - 2 ≤ #(A + B))) := by
  have hℓ0 : 0 ≤ ℓ := (Finset.mem_Icc.1 (h.subA h.topA)).1
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    have hu := hA 0 (fun a ha => by
      have := Finset.mem_Icc.1 (h.subA ha)
      have ha0 : a = 0 := by omega
      simp [ha0])
    simp at hu
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ0
  have : NeZero n := ⟨by rintro rfl; simp at hℓ⟩
  exact core_nat h hA

end LowDensityLib.Int

#print axioms LowDensityLib.Int.dbl_card_ge
