/-
Tier 2, input (H1): reduction of Proposition 2.11, (3) ⇒ (1), to the integer 3k-4 theorem.

`IntThreeKFour` is the integer 3k-4 theorem for two distinct summands, with the refinement for
translates and with the long progression inside the sumset (Freiman; Lev–Smeliansky; Stanchescu;
Bardaji–Grynkiewicz; stated as Theorem 1.1 in arXiv:2402.15028v1).  It is stated as
a `Prop` here and proved in `Int/Main.lean` (`intThreeKFour`).  `prop211Published_of_int` shows that it implies `Prop211Published p`:
two sets inside progressions with a common difference whose lengths sum to at most `p + 1` are
Freiman-isomorphic to sets of integers.
-/
import LowDensity.Vosper

open Finset
open scoped Pointwise

namespace LowDensityLib

/-- The integer 3k-4 theorem: if `|A| ≥ |B|` and `|A + B| = |A| + |B| + r ≤ |A| + 2|B| - 3 - δ`
(`δ = 1` if `A` is a translate of `B`, else `0`), then `A`, `B` lie in progressions with a common
difference `g > 0` of at most `|A| + r + 1`, `|B| + r + 1` terms, and `A + B` contains a
progression with difference `g` of at least `|A| + |B| - 1` terms. -/
def IntThreeKFour : Prop :=
  ∀ (A B : Finset ℤ), A.Nonempty → B.Nonempty → B.card ≤ A.card →
    ∀ r : ℤ, ((A + B).card : ℤ) = A.card + B.card + r →
      r ≤ (B.card : ℤ) - 3 - (open Classical in if ∃ t : ℤ, A = B.image (fun x => x + t) then 1 else 0) →
      ∃ (g a₀ b₀ c₀ : ℤ) (nA nB nC : ℕ), 0 < g ∧
        (nA : ℤ) ≤ A.card + r + 1 ∧ (nB : ℤ) ≤ B.card + r + 1 ∧
        (A.card : ℤ) + B.card - 1 ≤ nC ∧
        A ⊆ (Finset.range nA).image (fun i : ℕ => a₀ + (i : ℤ) * g) ∧
        B ⊆ (Finset.range nB).image (fun i : ℕ => b₀ + (i : ℤ) * g) ∧
        (Finset.range nC).image (fun i : ℕ => c₀ + (i : ℤ) * g) ⊆ A + B

variable {p : ℕ} [Fact p.Prime]

/-- Integers at distance less than `p` with the same residue modulo `p` are equal. -/
theorem intCast_inj_of_abs_lt {i j : ℤ} (hlt : |i - j| < (p : ℤ))
    (h : (i : ZMod p) = (j : ZMod p)) : i = j := by
  have h0 : ((i - j : ℤ) : ZMod p) = 0 := by push_cast; rw [h]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have := Int.eq_zero_of_abs_lt_dvd h0 hlt
  omega

/-- A subset of the progression `{a + i d : i < n}`, `n ≤ p`, is the bijective image of a set of
integers in `[0, n)`. -/
theorem exists_pull {a d : ZMod p} (hd : d ≠ 0) {n : ℕ} (hn : n ≤ p) {B : Finset (ZMod p)}
    (hB : B ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * d)) :
    ∃ B' : Finset ℤ, (∀ i ∈ B', 0 ≤ i ∧ i < (n : ℤ)) ∧
      B'.image (fun i : ℤ => a + (i : ZMod p) * d) = B ∧ B'.card = B.card := by
  classical
  let B' := (Finset.Ico (0 : ℤ) n).filter (fun i : ℤ => a + (i : ZMod p) * d ∈ B)
  have hmem : ∀ i ∈ B', 0 ≤ i ∧ i < (n : ℤ) := fun i hi =>
    Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
  have himg : B'.image (fun i : ℤ => a + (i : ZMod p) * d) = B := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hB hx)
      have := Finset.mem_range.mp hi
      exact ⟨(i : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by simpa using hx⟩, by simp⟩
  refine ⟨B', hmem, himg, ?_⟩
  have hinj : Set.InjOn (fun i : ℤ => a + (i : ZMod p) * d) (B' : Set ℤ) := by
    intro i hi j hj hij
    have h1 := hmem i (Finset.mem_coe.mp hi)
    have h2 := hmem j (Finset.mem_coe.mp hj)
    exact intCast_inj_of_abs_lt (p := p) (by rw [abs_lt]; constructor <;> omega)
      (mul_right_cancel₀ hd (add_left_cancel hij))
  have hc := Finset.card_image_of_injOn hinj
  rw [himg] at hc
  exact hc.symm

/-- The reduction when the first set of the covered pair is the larger one. -/
theorem solved_of_int_aux (h : IntThreeKFour) {A B C : Finset (ZMod p)} (hadm : Admissible A B C)
    (hr : 0 ≤ trioR A B C) {d : ZMod p} (hd : d ≠ 0) (hcov : PairCover d B C)
    (hle : C.card ≤ B.card) : Solved (trioR A B C) A B C := by
  classical
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := hadm
  obtain ⟨a, b, n, m, hnm, hBs, hCs⟩ := hcov
  have hrdef : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  have hn1 : 1 ≤ n := by
    obtain ⟨x, hx⟩ := hB
    obtain ⟨i, hi, -⟩ := Finset.mem_image.mp (hBs hx)
    have := Finset.mem_range.mp hi; omega
  have hm1 : 1 ≤ m := by
    obtain ⟨x, hx⟩ := hC
    obtain ⟨i, hi, -⟩ := Finset.mem_image.mp (hCs hx)
    have := Finset.mem_range.mp hi; omega
  -- integer models of `B` and `C`
  obtain ⟨B', hBmem, hBi, hBc⟩ := exists_pull hd (by omega : n ≤ p) hBs
  obtain ⟨C', hCmem, hCi, hCc⟩ := exists_pull hd (by omega : m ≤ p) hCs
  have hrange : ∀ k ∈ B' + C', 0 ≤ k ∧ k < (p : ℤ) := by
    intro k hk
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hk
    have := hBmem i hi; have := hCmem j hj
    omega
  have hsum : (B' + C').image (fun k : ℤ => (a + b) + (k : ZMod p) * d) = B + C := by
    ext x
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨k, ⟨i, hi, j, hj, rfl⟩, rfl⟩
      exact ⟨_, hBi.le (Finset.mem_image_of_mem _ hi), _,
        hCi.le (Finset.mem_image_of_mem _ hj), by push_cast; ring⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hBi.ge hy)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hCi.ge hz)
      exact ⟨i + j, ⟨i, hi, j, hj, rfl⟩, by push_cast; ring⟩
  have hsc : (B' + C').card = (B + C).card := by
    rw [← hsum, Finset.card_image_of_injOn]
    intro k hk l hl hkl
    have h1 := hrange k (Finset.mem_coe.mp hk)
    have h2 := hrange l (Finset.mem_coe.mp hl)
    exact intCast_inj_of_abs_lt (p := p) (by rw [abs_lt]; constructor <;> omega)
      (mul_right_cancel₀ hd (add_left_cancel hkl))
  -- `B + C` misses `-A`
  have hAv : (B + C).card + A.card ≤ p := by
    have hdisj : Disjoint (B + C) (A.image (fun x => -x)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hx'
      exact hav w hw y hy z hz (by linear_combination -hwe)
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 := Finset.card_le_univ ((B + C) ∪ A.image (fun x => -x))
    rw [ZMod.card, h1, Finset.card_image_of_injective _ neg_injective] at h2
    exact h2
  -- translates over the integers give translates modulo `p`
  have htr : (∃ t : ℤ, B' = C'.image (fun x => x + t)) → (C.card : ℤ) ≥ trioR A B C + 4 := by
    rintro ⟨t, ht⟩
    have hT : IsTranslate B C := by
      refine ⟨a - b + (t : ZMod p) * d, ?_⟩
      rw [← hBi, ← hCi, ht, Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro j _
      simp only [Function.comp_apply]
      push_cast; ring
    have := delta_eq_one (r := trioR A B C) (X := C) (Y := A) (Z := B)
      (Or.inl ⟨hr, Or.inr hT.symm⟩)
    linarith
  have hdC := delta_nonneg (trioR A B C) C A B
  have hB'ne : B'.Nonempty := by rw [← Finset.card_pos, hBc]; exact hB.card_pos
  have hC'ne : C'.Nonempty := by rw [← Finset.card_pos, hCc]; exact hC.card_pos
  have hhyp : ((B' + C').card : ℤ) - B'.card - C'.card ≤ (C'.card : ℤ) - 3 -
      (if ∃ t : ℤ, B' = C'.image (fun x => x + t) then 1 else 0) := by
    split_ifs with ht
    · have := htr ht; omega
    · omega
  obtain ⟨g, a₀, b₀, c₀, nA, nB, nC, hg, hnA, hnB, hnC, hBg, hCg, hPg⟩ :=
    h B' C' hB'ne hC'ne (by omega) (((B' + C').card : ℤ) - B'.card - C'.card) (by ring) hhyp
  -- the common difference is nonzero modulo `p`
  have hgp : (g : ZMod p) ≠ 0 := by
    intro hg0
    have h2 : 1 < B'.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hBg hx)
    obtain ⟨j, -, hyj⟩ := Finset.mem_image.mp (hBg hy)
    apply hxy
    have := hBmem _ hx; have := hBmem _ hy
    exact intCast_inj_of_abs_lt (p := p) (by rw [abs_lt]; constructor <;> omega)
      (by rw [← hxi, ← hyj]; push_cast; rw [hg0]; ring)
  have he : (g : ZMod p) * d ≠ 0 := mul_ne_zero hgp hd
  have covB : CoveredBy ((g : ZMod p) * d) (B.card + trioR A B C + 1) B := by
    refine ⟨a + (a₀ : ZMod p) * d, nA, by omega, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hBi.ge hx)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hBg hi)
    exact Finset.mem_image.mpr ⟨k, hk, by push_cast; ring⟩
  have covC : CoveredBy ((g : ZMod p) * d) (C.card + trioR A B C + 1) C := by
    refine ⟨b + (b₀ : ZMod p) * d, nB, by omega, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hCi.ge hx)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hCg hi)
    exact Finset.mem_image.mpr ⟨k, hk, by push_cast; ring⟩
  -- the long progression inside `B + C`, and its complement
  have hnCle : nC ≤ (B' + C').card := by
    have hc : ((Finset.range nC).image (fun i : ℕ => c₀ + (i : ℤ) * g)).card = nC := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro i j hij
      have h3 : (i : ℤ) = j := mul_right_cancel₀ hg.ne' (add_left_cancel hij)
      exact_mod_cast h3
    rw [← hc]; exact Finset.card_le_card hPg
  have hP : apSet (a + b + (c₀ : ZMod p) * d) ((g : ZMod p) * d) nC ⊆ B + C := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hx
    rw [← hsum]
    exact Finset.mem_image.mpr ⟨c₀ + i * g,
      hPg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩), by push_cast; ring⟩
  have hApos := hA.card_pos
  have hnCp : nC < p := by omega
  have covA : CoveredBy ((g : ZMod p) * d) (A.card + trioR A B C + 1) A := by
    refine ⟨-(a + b + (c₀ : ZMod p) * d + (nC : ZMod p) * ((g : ZMod p) * d)) -
      ((p - nC - 1 : ℕ) : ZMod p) * ((g : ZMod p) * d), p - nC, by omega, ?_⟩
    intro x hx
    have hmem : -x ∈ (apSet (a + b + (c₀ : ZMod p) * d) ((g : ZMod p) * d) nC)ᶜ := by
      rw [Finset.mem_compl]
      intro hc
      obtain ⟨y, hy, z, hz, e⟩ := Finset.mem_add.mp (hP hc)
      exact hav x hx y hy z hz (by linear_combination e)
    rw [apSet_compl he hnCp.le] at hmem
    have hx' : x ∈ -(apSet (a + b + (c₀ : ZMod p) * d + (nC : ZMod p) * ((g : ZMod p) * d))
        ((g : ZMod p) * d) (p - nC)) := Finset.mem_neg.mpr ⟨-x, hmem, neg_neg x⟩
    rw [neg_apSet _ _ (by omega)] at hx'
    exact hx'
  exact ⟨(g : ZMod p) * d, he, covA, covB, covC⟩

/-- Proposition 2.11, (3) ⇒ (1), for excess `r ≥ 0`, from the integer 3k-4 theorem. -/
theorem prop211Published_of_int (h : IntThreeKFour) : Prop211Published p := by
  intro A B C hadm hr ⟨d, hd, hcov⟩
  by_cases hle : C.card ≤ B.card
  · exact solved_of_int_aux h hadm hr hd hcov hle
  · have hr' : trioR A C B = trioR A B C := by unfold trioR; ring
    obtain ⟨a, b, n, m, hnm, hBs, hCs⟩ := hcov
    obtain ⟨e, he, cA, cC, cB⟩ := solved_of_int_aux h hadm.swap.rotate (by rw [hr']; exact hr) hd
      ⟨b, a, m, n, by omega, hCs, hBs⟩ (by omega)
    rw [hr'] at cA cC cB
    exact ⟨e, he, cA, cB, cC⟩

end LowDensityLib

#print axioms LowDensityLib.prop211Published_of_int
