import P.Kneser.SheetSample
import Mathlib.Algebra.Field.ZMod

/-!
# Kneser's theorem on `ℝ/Mℤ × F` for sheet unions of arcs (MISSING M3, compact case)

`CirclePlan.compact_kneser_sheets`: if `X, Y ⊆ ℝ/Mℤ × F` (`F` finite abelian) have every sheet a
finite union of closed arcs of positive length and `mass (X + Y) < mass X + mass Y`, then
`X + Y = (ℝ/Mℤ) × (sheets X + sheets Y)`: the sum is a union of whole sheets, so its stabilizer
contains `ℝ/Mℤ × {0}`. With finite Kneser on `F` (`Finset.add_kneser`) this is what
finite/strip.md l.40–48 uses (`CirclePlan.compact_kneser_mass`).

Proof by sampling on `ZMod p × F` for large primes `p`: the stabilizer of the sampled sumset either
contains `ZMod p × {0}` or has at most `#F` elements (`stab_dichotomy`); the second case contradicts
`mass (X+Y) < mass X + mass Y` for large `p` by finite Kneser and the counting bounds; in the first
case every grid point of each sheet `f + g` (`f, g` occupied) lies in `X + Y`, and the grids are
dense (`eq_univ_of_grid`).
-/

open MeasureTheory Set Pointwise Filter Topology
open scoped Finset

noncomputable section

namespace CirclePlan

variable {M : ℝ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Stabilizers in `ZMod p × F` for a prime `p > #F`: they contain `ZMod p × {0}` or are small. -/
lemma stab_dichotomy [DecidableEq F] {p : ℕ} [Fact p.Prime] (hp : Fintype.card F < p)
    {S : Finset (ZMod p × F)} (hS : S.Nonempty) :
    (∀ k : ZMod p, ((k, 0) : ZMod p × F) ∈ S.addStab) ∨ #S.addStab ≤ Fintype.card F := by
  by_cases h : ∃ z ∈ S.addStab, z.1 ≠ 0
  · left
    obtain ⟨⟨a, e⟩, hz, ha⟩ := h
    let K := S.addStabSubgroup hS
    set n := Fintype.card F
    have h1 : ((n • a, (0 : F)) : ZMod p × F) ∈ K := by
      have := K.nsmul_mem (x := (a, e)) hz n
      rwa [Prod.smul_mk, card_nsmul_eq_zero] at this
    have hn0 : (n : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hn : 0 < n := Fintype.card_pos_iff.2 ⟨0⟩
      exact absurd (Nat.le_of_dvd hn h0) (not_le.2 hp)
    have hna : n • a ≠ 0 := by
      rw [nsmul_eq_mul]
      exact mul_ne_zero hn0 ha
    intro k
    have := K.nsmul_mem h1 (k * (n • a)⁻¹).val
    rwa [Prod.smul_mk, smul_zero, nsmul_eq_mul, ZMod.natCast_zmod_val,
      inv_mul_cancel_right₀ hna] at this
  · right
    simp only [not_exists, not_and, not_not] at h
    calc #S.addStab ≤ #(Finset.univ : Finset F) :=
          Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
            (fun z hz w hw hzw => Prod.ext ((h z hz).trans (h w hw).symm) hzw)
      _ = Fintype.card F := Finset.card_univ

variable [hM : Fact (0 < M)]

/-- An arc of positive length contains a grid point once the mesh is below its length. -/
lemma exists_grid_mem_arc (c ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ P : ℕ, ∀ p, P ≤ p → ∃ k : ZMod p, gridHom M p k ∈ arc M c ℓ := by
  refine ⟨⌈M / min ℓ M⌉₊ + 1, fun p hp => ?_⟩
  have : NeZero p := ⟨by omega⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hmin : 0 < min ℓ M := lt_min hℓ hM.out
  have h1 := floor_le_card_sample_arc (N := M) p c (min ℓ M) hmin.le (min_le_right _ _)
  have h2 : 1 ≤ ⌊min ℓ M / (M / p)⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ (div_pos hM.out hp0), one_mul,
      div_le_iff₀ hp0]
    have := Nat.le_ceil (M / min ℓ M)
    have hp' : (⌈M / min ℓ M⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp
    rw [div_le_iff₀ hmin] at this
    nlinarith
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < #(sample M p (arc M c (min ℓ M))))
  exact ⟨k, arc_mono (min_le_left ℓ M) (mem_sample.1 hk)⟩

/-- A closed set containing all grid points for all large primes is everything. -/
lemma eq_univ_of_grid (Z : Set (AddCircle M)) (hZ : IsClosed Z) (P0 : ℕ)
    (h : ∀ p, P0 ≤ p → p.Prime → ∀ k : ZMod p, gridHom M p k ∈ Z) : Z = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hq : ∀ n : ℕ, ∃ p, max P0 (n + 1) ≤ p ∧ p.Prime := fun n => Nat.exists_infinite_primes _
  choose q hq hqp using hq
  let a : ℕ → ℝ := fun n => (⌊y * q n / M⌋ : ℝ) * (M / q n)
  have hmem : ∀ n, ((a n : ℝ) : AddCircle M) ∈ Z := by
    intro n
    have := h (q n) (le_of_max_le_left (hq n)) (hqp n) (⌊y * q n / M⌋ : ZMod (q n))
    rwa [gridHom_intCast] at this
  have hbounds : ∀ n : ℕ, y - M * (1 / ((n : ℝ) + 1)) ≤ a n ∧ a n ≤ y := by
    intro n
    have hq0 : (0 : ℝ) < q n := by exact_mod_cast (hqp n).pos
    have hqn : (n : ℝ) + 1 ≤ q n := by exact_mod_cast le_of_max_le_right (hq n)
    have hMq : 0 < M / q n := div_pos hM.out hq0
    have f1 := Int.floor_le (y * q n / M)
    have f2 := Int.sub_one_lt_floor (y * q n / M)
    have e : y * q n / M * (M / q n) = y := by field_simp [hM.out.ne', hq0.ne']
    constructor
    · have : (y * q n / M - 1) * (M / q n) ≤ a n := mul_le_mul_of_nonneg_right f2.le hMq.le
      rw [sub_mul, e, one_mul] at this
      have : M / q n ≤ M * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hM.out.le (by positivity) hqn
      linarith
    · have := mul_le_mul_of_nonneg_right f1 hMq.le
      rwa [e] at this
  have hlim : Tendsto a atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => y - M * (1 / ((n : ℝ) + 1))) atTop (𝓝 y) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).const_sub y
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => (hbounds n).1) (fun n => (hbounds n).2)
  exact hZ.mem_of_tendsto ((AddCircle.continuous_mk' M).continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hmem)

/-- **Kneser on `ℝ/Mℤ × F`** for sheet unions of arcs: a sum with mass deficit is a union of
whole sheets. -/
theorem compact_kneser_sheets {X Y : Set (AddCircle M × F)} (hX : IsSheetArcUnion M X)
    (hY : IsSheetArcUnion M Y) (h : mass (X + Y) < mass X + mass Y) :
    X + Y = univ ×ˢ (↑(sheets X + sheets Y) : Set F) := by
  classical
  apply Subset.antisymm
  · rintro ⟨x, k⟩ ⟨⟨a, f⟩, ha, ⟨b, g⟩, hb, he⟩
    have he : (a + b, f + g) = (x, k) := he
    rw [Prod.mk.injEq] at he
    refine ⟨mem_univ _, Finset.mem_coe.2 (Finset.mem_add.2 ⟨f, ?_, g, ?_, he.2⟩)⟩
    · exact mem_sheets.2 ⟨a, ha⟩
    · exact mem_sheets.2 ⟨b, hb⟩
  rintro ⟨x, k⟩ ⟨-, hk⟩
  obtain ⟨f, hf, g, hg, rfl⟩ := Finset.mem_add.1 (Finset.mem_coe.1 hk)
  -- grid points on the sheets `f` of `X` and `g` of `Y`
  have hgrid : ∀ (Z : Set (AddCircle M × F)), IsSheetArcUnion M Z → ∀ e ∈ sheets Z,
      ∃ P : ℕ, ∀ p, P ≤ p → ∃ k : ZMod p, (gridHom M p k, e) ∈ Z := by
    intro Z hZ e he
    obtain ⟨m, c, ℓ, hℓ, hZe⟩ := hZ e
    have hne := mem_sheets.1 he
    rw [hZe] at hne
    obtain ⟨z, hz⟩ := hne
    obtain ⟨i, -⟩ := mem_iUnion.1 hz
    obtain ⟨P, hP⟩ := exists_grid_mem_arc (M := M) (c i) (ℓ i) (hℓ i)
    refine ⟨P, fun p hp => ?_⟩
    obtain ⟨k, hk⟩ := hP p hp
    refine ⟨k, ?_⟩
    show gridHom M p k ∈ slice Z e
    rw [hZe]
    exact mem_iUnion.2 ⟨i, hk⟩
  obtain ⟨Pf, hPf⟩ := hgrid X hX f hf
  obtain ⟨Pg, hPg⟩ := hgrid Y hY g hg
  obtain ⟨CX, hCX⟩ := mass_le_card_sampleP hX
  obtain ⟨CY, hCY⟩ := mass_le_card_sampleP hY
  obtain ⟨CU, hCU⟩ := card_sampleP_add_le hX hY
  set gap := mass X + mass Y - mass (X + Y)
  have hgap : 0 < gap := by simp only [gap]; linarith
  set C := |CX| + |CY| + |CU| + Fintype.card F
  set P0 := max (max Pf Pg) (max (Fintype.card F + 1) (⌈C * M / gap⌉₊ + 1))
  show x ∈ slice (X + Y) (f + g)
  rw [eq_univ_of_grid _ (isCompact_slice_add hX hY (f + g)).isClosed P0 ?_]
  · exact mem_univ x
  intro p hp hpp
  have : Fact p.Prime := ⟨hpp⟩
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hp1 : Pf ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp2 : Pg ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp3 : Fintype.card F + 1 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hp4 : ⌈C * M / gap⌉₊ + 1 ≤ p :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  obtain ⟨k1, hk1⟩ := hPf p hp1
  obtain ⟨k2, hk2⟩ := hPg p hp2
  set S := sampleP M p X + sampleP M p Y
  have hs1 : (k1, f) ∈ sampleP M p X := mem_sampleP.2 hk1
  have hs2 : (k2, g) ∈ sampleP M p Y := mem_sampleP.2 hk2
  have hS0 : ((k1, f) + (k2, g) : ZMod p × F) ∈ S := Finset.add_mem_add hs1 hs2
  have hSne : S.Nonempty := ⟨_, hS0⟩
  rcases stab_dichotomy (by omega) hSne with hst | hsmall
  · intro j
    have hj := (Finset.mem_addStab' hSne).1 (hst (j - (k1 + k2))) _ hS0
    rw [Prod.mk_add_mk, Prod.mk_add_mk, sub_add_cancel, zero_add] at hj
    have := sampleP_add_subset p X Y hj
    exact mem_sampleP.1 this
  · -- small stabilizer: contradiction with the mass deficit
    exfalso
    have hkn : #(sampleP M p X + S.addStab) + #(sampleP M p Y + S.addStab) ≤ #S + #S.addStab :=
      Finset.add_kneser _ _
    have hsub : #S ≤ #(sampleP M p (X + Y)) := Finset.card_le_card (sampleP_add_subset p X Y)
    have h0 : (0 : ZMod p × F) ∈ S.addStab := Finset.zero_mem_addStab hSne
    have hx1 := Finset.card_le_card (Finset.subset_add_of_zero_mem (X := sampleP M p X) h0)
    have hx2 := Finset.card_le_card (Finset.subset_add_of_zero_mem (X := sampleP M p Y) h0)
    have hnat : #(sampleP M p X) + #(sampleP M p Y) ≤
        #(sampleP M p (X + Y)) + Fintype.card F := by omega
    have hreal : (#(sampleP M p X) : ℝ) + #(sampleP M p Y) ≤
        #(sampleP M p (X + Y)) + Fintype.card F := by exact_mod_cast hnat
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hδ : 0 < M / p := div_pos hM.out hp0
    have hmul := mul_le_mul_of_nonneg_right hreal hδ.le
    have e1 := hCX p
    have e2 := hCY p
    have e3 := hCU p
    have hCδ : (CX + CY + CU + Fintype.card F) * (M / p) ≤ C * (M / p) := by
      apply mul_le_mul_of_nonneg_right _ hδ.le
      simp only [C]
      linarith [le_abs_self CX, le_abs_self CY, le_abs_self CU]
    have hgapδ : gap ≤ C * (M / p) := by
      simp only [gap]
      nlinarith
    have hlt : C * M / gap < p := by
      have := Nat.le_ceil (C * M / gap)
      have : (⌈C * M / gap⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp4
      linarith
    rw [div_lt_iff₀ hgap] at hlt
    rw [← mul_div_assoc, le_div_iff₀ hp0] at hgapδ
    linarith

/-- The mass of a deficient sum: whole sheets, counted by the sum of the occupied sheets. -/
theorem compact_kneser_mass {X Y : Set (AddCircle M × F)} (hX : IsSheetArcUnion M X)
    (hY : IsSheetArcUnion M Y) (h : mass (X + Y) < mass X + mass Y) :
    mass (X + Y) = M * #(sheets X + sheets Y) := by
  classical
  rw [mass, compact_kneser_sheets hX hY h]
  have : ∀ e, (volume (slice ((univ : Set (AddCircle M)) ×ˢ (↑(sheets X + sheets Y) : Set F))
      e)).toReal = if e ∈ sheets X + sheets Y then M else 0 := by
    intro e
    by_cases he : e ∈ sheets X + sheets Y
    · have : slice ((univ : Set (AddCircle M)) ×ˢ (↑(sheets X + sheets Y) : Set F)) e = univ :=
        eq_univ_of_forall fun x => ⟨mem_univ x, Finset.mem_coe.2 he⟩
      rw [this, ite_eq_left he, AddCircle.measure_univ, ENNReal.toReal_ofReal hM.out.le]
    · have : slice ((univ : Set (AddCircle M)) ×ˢ (↑(sheets X + sheets Y) : Set F)) e = ∅ :=
        eq_empty_of_forall_notMem fun x hx => he (Finset.mem_coe.1 hx.2)
      rw [this, ite_eq_right he, measure_empty, ENNReal.toReal_zero]
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]

end CirclePlan
