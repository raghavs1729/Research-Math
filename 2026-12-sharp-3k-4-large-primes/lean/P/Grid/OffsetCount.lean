import P.Grid.PairOffsets
import P.Grid.Claim2

/-!
# Grid/OffsetCount — B2.12, toward `¬ PairOffsets`: the total length of the classes of `A + B`
(minimuminputs.md l.136–152)

Under `PairOffsets T`:
* `width_add_lt_one`: every pair interval has length `p_i + q_j < 1`;
* `sum_le_of_offsets`: for pairs with pairwise non-congruent start sums,
  `Σ (p_i + q_j) ≤ 1 − a` (`A + B` misses `−C°`). Proof by counting residues on the grid `ℤ/Q`: the
  pair sums of distinct classes give disjoint residue sets (by `PairOffsets`), of sizes
  `≥ Q(p_i + q_j) − 3`, inside `X₀(A) + X₀(B)`, which misses `−X₀(C)` (digit avoidance), of size
  `≥ Qa − m₃`; let `Q → ∞`.
-/

open Finset Pointwise

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

theorem width_add_lt_one {T : Trio m₁ m₂ m₃} (hoff : PairOffsets T) (i : Fin m₁) (j : Fin m₂) :
    T.A.width i + T.B.width j < 1 := by
  by_contra h
  push_neg at h
  have := hoff i i j j (T.A.b i + T.B.b j + 1) (T.A.b i + T.B.b j)
    ⟨by linarith, by simp only [ArcList.width] at h; linarith⟩
    ⟨le_refl _, by linarith [T.A.pos i, T.B.pos j]⟩ ⟨1, by push_cast; ring⟩
  linarith

theorem mem_arcReps_true_iff {m : ℕ} (Q : ℕ) (X : ArcList m) (i : Fin m) (u : ℤ) :
    u ∈ arcReps Q X true i ↔ ⌈(Q : ℝ) * X.b i⌉ ≤ u ∧ u ≤ ⌊(Q : ℝ) * X.e i⌋ := by
  simp [arcReps]

/-- the integer interval of pair sums on the grid -/
def pairInt (Q : ℕ) (T : Trio m₁ m₂ m₃) (r : Fin m₁ × Fin m₂) : Finset ℤ :=
  Icc (⌈(Q : ℝ) * T.A.b r.1⌉ + ⌈(Q : ℝ) * T.B.b r.2⌉) (⌊(Q : ℝ) * T.A.e r.1⌋ + ⌊(Q : ℝ) * T.B.e r.2⌋)

theorem mem_pairInt_bounds {Q : ℕ} {T : Trio m₁ m₂ m₃} {r : Fin m₁ × Fin m₂} {w : ℤ}
    (hw : w ∈ pairInt Q T r) :
    (Q : ℝ) * (T.A.b r.1 + T.B.b r.2) ≤ w ∧ (w : ℝ) ≤ Q * (T.A.e r.1 + T.B.e r.2) := by
  rw [pairInt, mem_Icc] at hw
  have h1 : ((⌈(Q : ℝ) * T.A.b r.1⌉ + ⌈(Q : ℝ) * T.B.b r.2⌉ : ℤ) : ℝ) ≤ w := by exact_mod_cast hw.1
  have h2 : (w : ℝ) ≤ ((⌊(Q : ℝ) * T.A.e r.1⌋ + ⌊(Q : ℝ) * T.B.e r.2⌋ : ℤ) : ℝ) := by
    exact_mod_cast hw.2
  push_cast at h1 h2
  constructor
  · nlinarith [Int.le_ceil ((Q : ℝ) * T.A.b r.1), Int.le_ceil ((Q : ℝ) * T.B.b r.2)]
  · nlinarith [Int.floor_le ((Q : ℝ) * T.A.e r.1), Int.floor_le ((Q : ℝ) * T.B.e r.2)]

theorem card_pairInt_ge (Q : ℕ) (T : Trio m₁ m₂ m₃) (r : Fin m₁ × Fin m₂) :
    (Q : ℝ) * (T.A.width r.1 + T.B.width r.2) - 3 ≤ (pairInt Q T r).card := by
  rw [pairInt, Int.card_Icc]
  set lo := ⌈(Q : ℝ) * T.A.b r.1⌉ + ⌈(Q : ℝ) * T.B.b r.2⌉
  set hi := ⌊(Q : ℝ) * T.A.e r.1⌋ + ⌊(Q : ℝ) * T.B.e r.2⌋
  have hz : ((hi + 1 - lo : ℤ) : ℝ) ≤ ((hi + 1 - lo).toNat : ℤ) := by exact_mod_cast Int.self_le_toNat _
  have hlo : (lo : ℝ) < Q * T.A.b r.1 + Q * T.B.b r.2 + 2 := by
    simp only [lo]; push_cast
    linarith [Int.ceil_lt_add_one ((Q : ℝ) * T.A.b r.1), Int.ceil_lt_add_one ((Q : ℝ) * T.B.b r.2)]
  have hhi : Q * T.A.e r.1 + Q * T.B.e r.2 - 2 < (hi : ℝ) := by
    simp only [hi]; push_cast
    linarith [Int.lt_floor_add_one ((Q : ℝ) * T.A.e r.1), Int.lt_floor_add_one ((Q : ℝ) * T.B.e r.2)]
  push_cast at hz
  simp only [ArcList.width]
  have : ((hi + 1 - lo).toNat : ℝ) = (((hi + 1 - lo).toNat : ℤ) : ℝ) := by norm_cast
  rw [this]
  nlinarith

theorem ceil_le_floor_of_width {m : ℕ} {Q : ℕ} {X : ArcList m} {i : Fin m}
    (h : 1 ≤ (Q : ℝ) * X.width i) : ⌈(Q : ℝ) * X.b i⌉ ≤ ⌊(Q : ℝ) * X.e i⌋ := by
  apply Int.le_floor.2
  have := Int.ceil_lt_add_one ((Q : ℝ) * X.b i)
  simp only [ArcList.width] at h
  linarith

/-- the counting bound on one grid -/
theorem count_bound (MM : MatchedMinimum m₁ m₂ m₃) (hoff : PairOffsets MM.T)
    (R : Finset (Fin m₁ × Fin m₂))
    (hR : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ n : ℤ,
      (MM.T.A.b r.1 + MM.T.B.b r.2) - (MM.T.A.b r'.1 + MM.T.B.b r'.2) ≠ n)
    (Q : ℕ) [NeZero Q] (hQA : ∀ i, 1 ≤ (Q : ℝ) * MM.T.A.width i)
    (hQB : ∀ j, 1 ≤ (Q : ℝ) * MM.T.B.width j) :
    (Q : ℝ) * ∑ r ∈ R, (MM.T.A.width r.1 + MM.T.B.width r.2) ≤
      Q * (1 - MM.T.A.mass) + m₃ + 3 * R.card := by
  classical
  set T := MM.T
  set X0 := digits MM Q
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  let img : Fin m₁ × Fin m₂ → Finset (ZMod Q) := fun r => (pairInt Q T r).image (Int.cast : ℤ → ZMod Q)
  set S := R.biUnion img
  -- inside `X₀(A) + X₀(B)`
  have hsub : S ⊆ X0 0 + X0 1 := by
    intro z hz
    obtain ⟨r, -, hz⟩ := mem_biUnion.1 hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    rw [pairInt, mem_Icc] at hw
    have hA := ceil_le_floor_of_width (hQA r.1)
    have hB := ceil_le_floor_of_width (hQB r.2)
    set uu := min ⌊(Q : ℝ) * T.A.e r.1⌋ (w - ⌈(Q : ℝ) * T.B.b r.2⌉)
    have huu : uu ∈ arcReps Q T.A true r.1 := (mem_arcReps_true_iff _ _ _ _).2 ⟨by omega, by omega⟩
    have hvv : w - uu ∈ arcReps Q T.B true r.2 :=
      (mem_arcReps_true_iff _ _ _ _).2 ⟨by omega, by omega⟩
    refine mem_add.2 ⟨(uu : ZMod Q), ?_, ((w - uu : ℤ) : ZMod Q), ?_, by push_cast; ring⟩
    · show _ ∈ listDigits Q T.A true
      rw [listDigits_eq, digitsOf, mem_biUnion]; exact ⟨r.1, mem_univ _, mem_image_of_mem _ huu⟩
    · show _ ∈ listDigits Q T.B true
      rw [listDigits_eq, digitsOf, mem_biUnion]; exact ⟨r.2, mem_univ _, mem_image_of_mem _ hvv⟩
  -- distinct classes give disjoint residues
  have hdisj : (R : Set (Fin m₁ × Fin m₂)).PairwiseDisjoint img := by
    intro r hr r' hr' hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    obtain ⟨w', hw', he⟩ := mem_image.1 hz'
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w' w Q).1 he
    have b1 := mem_pairInt_bounds hw
    have b2 := mem_pairInt_bounds hw'
    have hx : (w : ℝ) / Q - (w' : ℝ) / Q = n := by
      have : ((w - w' : ℤ) : ℝ) = Q * n := by exact_mod_cast (by linarith [hn] : w - w' = Q * n)
      push_cast at this; field_simp; linarith
    have := hoff r.1 r'.1 r.2 r'.2 ((w : ℝ) / Q) ((w' : ℝ) / Q)
      ⟨by rw [le_div_iff₀ hQ]; linarith [b1.1], by rw [div_le_iff₀ hQ]; linarith [b1.2]⟩
      ⟨by rw [le_div_iff₀ hQ]; linarith [b2.1], by rw [div_le_iff₀ hQ]; linarith [b2.2]⟩ ⟨n, hx⟩
    exact hR r (by exact_mod_cast hr) r' (by exact_mod_cast hr') hne n (this.trans hx)
  -- injectivity on one class
  have hcard : ∀ r, (img r).card = (pairInt Q T r).card := by
    intro r
    apply card_image_of_injOn
    intro w hw w' hw' he
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w w' Q).1 he
    have b1 := mem_pairInt_bounds (mem_coe.1 hw)
    have b2 := mem_pairInt_bounds (mem_coe.1 hw')
    have hl := width_add_lt_one hoff r.1 r.2
    simp only [ArcList.width] at hl
    have habs : |w' - w| < (Q : ℤ) := by
      have : |((w' - w : ℤ) : ℝ)| < Q := by
        push_cast; rw [abs_lt]; constructor <;> nlinarith
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd ⟨n, by linarith [hn]⟩ habs
    linarith
  have hS : (S.card : ℝ) = ∑ r ∈ R, ((pairInt Q T r).card : ℝ) := by
    rw [card_biUnion hdisj]; push_cast; exact Finset.sum_congr rfl fun r _ => by rw [hcard]
  -- `X₀(A) + X₀(B)` misses `−X₀(C)`
  have hneg : Disjoint (X0 0 + X0 1) ((X0 2).image Neg.neg) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
    obtain ⟨w, hw, hwe⟩ := mem_image.1 hz'
    exact digits_avoid MM Q u hu v hv w hw (by rw [← hwe]; ring)
  have hnegc : ((X0 2).image Neg.neg).card = (X0 2).card :=
    card_image_of_injective _ neg_injective
  have htot : (X0 0 + X0 1).card + (X0 2).card ≤ Q := by
    rw [← hnegc, ← card_union_of_disjoint hneg]
    calc _ ≤ (univ : Finset (ZMod Q)).card := card_le_univ _
      _ = Q := by simp
  have hC : (Q : ℝ) * T.A.mass - m₃ ≤ (X0 2).card := by
    have := card_listDigits_ge Q T.C false
    rw [show T.C.mass = T.A.mass from MM.balanced.2.symm.trans MM.balanced.1.symm] at this
    exact this
  have hSle : (S.card : ℝ) ≤ (X0 0 + X0 1).card := by exact_mod_cast card_le_card hsub
  have htot' : ((X0 0 + X0 1).card : ℝ) + (X0 2).card ≤ Q := by exact_mod_cast htot
  have hsum : (Q : ℝ) * ∑ r ∈ R, (T.A.width r.1 + T.B.width r.2) - 3 * R.card ≤ S.card := by
    rw [hS, Finset.mul_sum]
    have := Finset.sum_le_sum fun r (_ : r ∈ R) => card_pairInt_ge Q T r
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  linarith

/-- **the classes of `A + B` have total length at most `1 − a`** -/
theorem sum_le_of_offsets (MM : MatchedMinimum m₁ m₂ m₃) (hoff : PairOffsets MM.T)
    (R : Finset (Fin m₁ × Fin m₂))
    (hR : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ n : ℤ,
      (MM.T.A.b r.1 + MM.T.B.b r.2) - (MM.T.A.b r'.1 + MM.T.B.b r'.2) ≠ n) :
    ∑ r ∈ R, (MM.T.A.width r.1 + MM.T.B.width r.2) ≤ 1 - MM.T.A.mass := by
  by_contra h
  push_neg at h
  set σ := ∑ r ∈ R, (MM.T.A.width r.1 + MM.T.B.width r.2)
  set ε := σ - (1 - MM.T.A.mass)
  have hε : 0 < ε := by simp only [ε]; linarith
  set W := ∑ i, 1 / MM.T.A.width i + ∑ j, 1 / MM.T.B.width j
  have hW : ∀ i, 1 / MM.T.A.width i ≤ W := fun i => by
    have h1 := Finset.single_le_sum (fun i _ => (one_div_pos.2 (MM.T.A.width_pos i)).le) (mem_univ i)
    have h2 : 0 ≤ ∑ j, 1 / MM.T.B.width j :=
      Finset.sum_nonneg fun j _ => (one_div_pos.2 (MM.T.B.width_pos j)).le
    linarith
  have hW' : ∀ j, 1 / MM.T.B.width j ≤ W := fun j => by
    have h1 := Finset.single_le_sum (fun j _ => (one_div_pos.2 (MM.T.B.width_pos j)).le) (mem_univ j)
    have h2 : 0 ≤ ∑ i, 1 / MM.T.A.width i :=
      Finset.sum_nonneg fun i _ => (one_div_pos.2 (MM.T.A.width_pos i)).le
    linarith
  set Q := ⌈((m₃ : ℝ) + 3 * R.card) / ε⌉₊ + ⌈W⌉₊ + 1
  haveI : NeZero Q := ⟨by omega⟩
  have hQ1 : ((m₃ : ℝ) + 3 * R.card) / ε < Q := by
    have := Nat.le_ceil (((m₃ : ℝ) + 3 * R.card) / ε)
    have : (0 : ℝ) ≤ ⌈W⌉₊ := by positivity
    simp only [Q]; push_cast; linarith
  have hQ2 : W ≤ Q := by
    have := Nat.le_ceil W
    have : (0 : ℝ) ≤ ⌈((m₃ : ℝ) + 3 * R.card) / ε⌉₊ := by positivity
    simp only [Q]; push_cast; linarith
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQA : ∀ i, 1 ≤ (Q : ℝ) * MM.T.A.width i := fun i => by
    have := (hW i).trans hQ2
    rw [div_le_iff₀ (MM.T.A.width_pos i)] at this; linarith
  have hQB : ∀ j, 1 ≤ (Q : ℝ) * MM.T.B.width j := fun j => by
    have := (hW' j).trans hQ2
    rw [div_le_iff₀ (MM.T.B.width_pos j)] at this; linarith
  have key := count_bound MM hoff R hR Q hQA hQB
  rw [div_lt_iff₀ hε] at hQ1
  have : (Q : ℝ) * σ = Q * (1 - MM.T.A.mass) + Q * ε := by simp only [ε]; ring
  linarith

end Circle.Grid
