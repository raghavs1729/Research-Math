import P.Statement
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.MeasureTheory.Group.Action

/-!
# The circle sumset inequality (MISSING M1, BLUEPRINT B1.1)

For nonempty finite unions of closed arcs `X, Y ⊆ ℝ/Nℤ` (in the sense of `CirclePlan.IsArcUnion`):
`min N (μX + μY) ≤ μ(X + Y)` (`CirclePlan.volume_add_ge`; Raikov–Macbeath for arcs).

Proof by grid sampling. For a prime `p` and `δ = N/p`, sample on the grid `k ↦ k·δ`
(`gridHom : ZMod p →+ ℝ/Nℤ`). Then
* `δ·#X_p ≥ μX − mδ` (each arc of length `ℓ ≤ N` contains `⌊ℓ/δ⌋` consecutive grid points);
* `δ·#(X+Y)_p ≤ μ(X+Y) + mnδ` (the half-open grid cells `(kδ−δ, kδ]` of the sampled points are
  disjoint and lie in `(X+Y) + [−δ,0]`, which is `X+Y` plus `mn` arcs of length `δ`);
* `X_p + Y_p ⊆ (X+Y)_p` and `ZMod.cauchy_davenport`;
and `p → ∞`.
-/

open MeasureTheory Set Pointwise
open scoped Finset

noncomputable section

namespace CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)]

omit hN in
lemma arc_isCompact (c ℓ : ℝ) : IsCompact (arc N c ℓ) :=
  isCompact_Icc.image (AddCircle.continuous_mk' N)

omit hN in
lemma arc_measurableSet (c ℓ : ℝ) : MeasurableSet (arc N c ℓ) :=
  (arc_isCompact c ℓ).isClosed.measurableSet

lemma volume_arc_le (c ℓ : ℝ) (h0 : 0 ≤ ℓ) :
    volume (arc N c ℓ) ≤ ENNReal.ofReal (min ℓ N) := by
  rcases lt_or_ge ℓ N with h | h
  · rw [volume_arc c ℓ h0 h, min_eq_left h.le]
  · rw [min_eq_right h, ← AddCircle.measure_univ]
    exact measure_mono (subset_univ _)

omit hN in
lemma arc_mono {c ℓ ℓ' : ℝ} (h : ℓ' ≤ ℓ) : arc N c ℓ' ⊆ arc N c ℓ :=
  image_mono (Icc_subset_Icc_right (by linarith))

omit hN in
lemma coe_mem_arc {c ℓ x : ℝ} (h1 : c ≤ x) (h2 : x ≤ c + ℓ) : (x : AddCircle N) ∈ arc N c ℓ :=
  ⟨x, ⟨h1, h2⟩, rfl⟩

/-! ### The grid -/

/-- the grid `ZMod p → ℝ/Nℤ`, `k ↦ k·(N/p)` -/
def gridHom (N : ℝ) (p : ℕ) : ZMod p →+ AddCircle N :=
  ZMod.lift p ⟨zmultiplesHom (AddCircle N) ((N / p : ℝ) : AddCircle N), by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    · rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
        mul_div_cancel₀ _ (by exact_mod_cast hp.ne'), AddCircle.coe_period]⟩

omit hN in
lemma gridHom_intCast (p : ℕ) (z : ℤ) :
    gridHom N p (z : ZMod p) = ((z * (N / p) : ℝ) : AddCircle N) := by
  rw [gridHom, ZMod.lift_coe, zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul]

omit hN in
lemma gridHom_val (p : ℕ) [NeZero p] (k : ZMod p) :
    gridHom N p k = ((k.val * (N / p) : ℝ) : AddCircle N) := by
  have := gridHom_intCast (N := N) p (k.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at this
  exact this

open Classical in
/-- the grid points of `U` -/
def sample (N : ℝ) (p : ℕ) [NeZero p] (U : Set (AddCircle N)) : Finset (ZMod p) :=
  Finset.univ.filter fun k => gridHom N p k ∈ U

omit hN in
lemma mem_sample {p : ℕ} [NeZero p] {U : Set (AddCircle N)} {k : ZMod p} :
    k ∈ sample N p U ↔ gridHom N p k ∈ U := by
  classical
  simp [sample]

omit hN in
lemma sample_add_subset (p : ℕ) [NeZero p] (X Y : Set (AddCircle N)) :
    sample N p X + sample N p Y ⊆ sample N p (X + Y) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
  rw [mem_sample] at *
  rw [map_add]
  exact Set.add_mem_add hx hy

omit hN in
lemma sample_mono (p : ℕ) [NeZero p] {U V : Set (AddCircle N)} (h : U ⊆ V) :
    sample N p U ⊆ sample N p V := fun _ hk => mem_sample.2 (h (mem_sample.1 hk))

/-! ### Lower bound: grid points in an arc -/

lemma floor_le_card_sample_arc (p : ℕ) [NeZero p] (c ℓ : ℝ) (h0 : 0 ≤ ℓ) (hℓ : ℓ ≤ N) :
    ⌊ℓ / (N / p)⌋₊ ≤ #(sample N p (arc N c ℓ)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set δ := N / p with hδ
  have hδpos : 0 < δ := div_pos hN.out hp
  set k0 : ℤ := ⌈c / δ⌉
  set L := ⌊ℓ / δ⌋₊
  have hLp : L ≤ p := by
    apply Nat.floor_le_of_le
    rw [hδ, div_div_eq_mul_div, mul_div_assoc]
    have hNp : 0 ≤ (p : ℝ) / N := div_nonneg hp.le hN.out.le
    calc ℓ * (p / N) ≤ N * (p / N) := mul_le_mul_of_nonneg_right hℓ hNp
      _ = p := by rw [mul_div_cancel₀ _ hN.out.ne']
  let f : ℕ → ZMod p := fun j => ((k0 + j : ℤ) : ZMod p)
  have hinj : Set.InjOn f (Finset.range L) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [f, Int.cast_add, Int.cast_natCast, add_right_inj] at hij
    have := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hsub : (Finset.range L).image f ⊆ sample N p (arc N c ℓ) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hj
    rw [mem_sample, gridHom_intCast]
    have h1 : c / δ ≤ k0 := Int.le_ceil _
    have h2 : (k0 : ℝ) < c / δ + 1 := Int.ceil_lt_add_one _
    have h3 : ((j : ℝ) + 1) ≤ ℓ / δ := by
      have : (j + 1 : ℝ) ≤ L := by exact_mod_cast hj
      exact this.trans (Nat.floor_le (div_nonneg h0 hδpos.le))
    have e1 : c ≤ k0 * δ := by rwa [div_le_iff₀ hδpos] at h1
    have e2 : (k0 : ℝ) * δ < c + δ := by
      have := mul_lt_mul_of_pos_right h2 hδpos
      rwa [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at this
    have e3 : ((j : ℝ) + 1) * δ ≤ ℓ := by rwa [le_div_iff₀ hδpos] at h3
    apply coe_mem_arc <;> push_cast <;> nlinarith
  calc L = #((Finset.range L).image f) := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

lemma card_sample_arc_mul (p : ℕ) [NeZero p] (c ℓ : ℝ) (h0 : 0 ≤ ℓ) :
    min ℓ N - N / p ≤ #(sample N p (arc N c ℓ)) * (N / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hδpos : 0 < N / p := div_pos hN.out hp
  have h := floor_le_card_sample_arc p c (min ℓ N) (le_min h0 hN.out.le) (min_le_right _ _)
  have h' := (sample_mono (N := N) p (arc_mono (c := c) (min_le_left ℓ N)))
  have h2 : (⌊min ℓ N / (N / p)⌋₊ : ℝ) ≤ #(sample N p (arc N c ℓ)) := by
    exact_mod_cast h.trans (Finset.card_le_card h')
  have h3 := Nat.sub_one_lt_floor (min ℓ N / (N / p))
  have h4 : (min ℓ N / (N / p) - 1) * (N / p) ≤ #(sample N p (arc N c ℓ)) * (N / p) :=
    mul_le_mul_of_nonneg_right (h3.le.trans h2) hδpos.le
  rwa [sub_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h4

/-- Lower bound for a union of `m` disjoint arcs. -/
lemma volume_le_card_sample (p : ℕ) [NeZero p] {X : Set (AddCircle N)} {m : ℕ}
    (hX : IsArcUnion N X m) :
    (volume X).toReal - m * (N / p) ≤ #(sample N p X) * (N / p) := by
  classical
  obtain ⟨c, ℓ, hℓ, hdisj, rfl⟩ := hX
  have hvol : (volume (⋃ i, arc N (c i) (ℓ i))).toReal ≤ ∑ i, min (ℓ i) N := by
    apply ENNReal.toReal_le_of_le_ofReal
      (Finset.sum_nonneg fun i _ => le_min (hℓ i).1 hN.out.le)
    calc volume (⋃ i, arc N (c i) (ℓ i)) ≤ ∑ i, volume (arc N (c i) (ℓ i)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (min (ℓ i) N) :=
          Finset.sum_le_sum fun i _ => volume_arc_le _ _ (hℓ i).1
      _ = ENNReal.ofReal (∑ i, min (ℓ i) N) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => le_min (hℓ i).1 hN.out.le).symm
  have hcard : ∑ i, #(sample N p (arc N (c i) (ℓ i))) ≤ #(sample N p (⋃ i, arc N (c i) (ℓ i))) := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro k hk
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hk
      exact sample_mono p (subset_iUnion (fun i => arc N (c i) (ℓ i)) i) hi
    · intro i _ j _ hij
      exact Finset.disjoint_left.2 fun k hki hkj =>
        Set.disjoint_left.1 (hdisj hij) (mem_sample.1 hki) (mem_sample.1 hkj)
  have hsum : ∑ i : Fin m, (min (ℓ i) N - N / p) ≤
      ∑ i, (#(sample N p (arc N (c i) (ℓ i))) : ℝ) * (N / p) :=
    Finset.sum_le_sum fun i _ => card_sample_arc_mul p (c i) (ℓ i) (hℓ i).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at hsum
  have hcard' : (∑ i, (#(sample N p (arc N (c i) (ℓ i))) : ℝ)) * (N / p) ≤
      #(sample N p (⋃ i, arc N (c i) (ℓ i))) * (N / p) := by
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hN.out.le (Nat.cast_nonneg p))
    exact_mod_cast hcard
  linarith

/-! ### Upper bound: grid points of a set, against a neighbourhood of it -/

lemma card_sample_mul_le (p : ℕ) [NeZero p] (U W : Set (AddCircle N)) (hW : MeasurableSet W)
    (hUW : U + arc N (-(N / p)) (N / p) ⊆ W) :
    #(sample N p U) * (N / p) ≤ (volume W).toReal := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set δ := N / p with hδ
  have hδpos : 0 < δ := div_pos hN.out hp
  have hpδ : (p : ℝ) * δ = N := by rw [hδ, mul_div_cancel₀ _ hp.ne']
  rw [AddCircle.add_projection_respects_measure N (-δ) hW]
  let I : ZMod p → Set ℝ := fun k => Ioc ((k.val : ℝ) * δ - δ) ((k.val : ℝ) * δ)
  have hdisj : Set.PairwiseDisjoint (↑(sample N p U)) I := by
    intro k _ k' _ hne
    have hv : k.val ≠ k'.val := fun h => hne (ZMod.val_injective p h)
    rcases lt_or_gt_of_ne hv with h | h
    · apply Set.Ioc_disjoint_Ioc_of_le
      have : (k.val : ℝ) + 1 ≤ k'.val := by exact_mod_cast h
      nlinarith
    · apply Disjoint.symm
      apply Set.Ioc_disjoint_Ioc_of_le
      have : (k'.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
      nlinarith
  have hsub : (⋃ k ∈ sample N p U, I k) ⊆
      QuotientAddGroup.mk ⁻¹' W ∩ Ioc (-δ) (-δ + N) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨k, hk, hx1, hx2⟩ := hx
    have hkv : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast ZMod.val_lt k
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · show ((x : ℝ) : AddCircle N) ∈ W
      apply hUW
      have hx' : (x : AddCircle N) = gridHom N p k + ((x - k.val * δ : ℝ) : AddCircle N) := by
        rw [gridHom_val, ← AddCircle.coe_add]
        congr 1
        ring
      rw [hx']
      exact Set.add_mem_add (mem_sample.1 hk) (coe_mem_arc (by linarith) (by linarith))
    · nlinarith
    · nlinarith
  have hmeas : volume (⋃ k ∈ sample N p U, I k) = ∑ k ∈ sample N p U, ENNReal.ofReal δ := by
    rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_Ioc]
    congr 1
    ring
  have hle := measure_mono (μ := volume) hsub
  rw [hmeas, Finset.sum_const, nsmul_eq_mul] at hle
  have hfin : volume (QuotientAddGroup.mk ⁻¹' W ∩ Ioc (-δ) (-δ + N)) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  have := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδpos.le] at this

omit hN in
/-- `(X + Y) + [−δ, 0]` is covered by `X + Y` and `mn` arcs of length `δ`. -/
lemma add_arc_subset {m n : ℕ} (c ℓ : Fin m → ℝ) (d k : Fin n → ℝ) (δ : ℝ) :
    ((⋃ i, arc N (c i) (ℓ i)) + (⋃ j, arc N (d j) (k j))) + arc N (-δ) δ ⊆
      ((⋃ i, arc N (c i) (ℓ i)) + (⋃ j, arc N (d j) (k j))) ∪
        ⋃ ij : Fin m × Fin n, arc N (c ij.1 + d ij.2 - δ) δ := by
  rintro z ⟨w, ⟨x, hx, y, hy, rfl⟩, e, ⟨ε, hε, rfl⟩, rfl⟩
  rw [mem_iUnion] at hx hy
  obtain ⟨i, x', hx', rfl⟩ := hx
  obtain ⟨j, y', hy', rfl⟩ := hy
  obtain ⟨hx1, hx2⟩ := hx'
  obtain ⟨hy1, hy2⟩ := hy'
  obtain ⟨he1, he2⟩ := hε
  have hz : ((x' : ℝ) : AddCircle N) + (y' : AddCircle N) + (ε : AddCircle N) =
      ((x' + y' + ε : ℝ) : AddCircle N) := by
    rw [AddCircle.coe_add, AddCircle.coe_add]
  show ((x' : ℝ) : AddCircle N) + (y' : AddCircle N) + (ε : AddCircle N) ∈ _
  rw [hz]
  by_cases ht : c i + d j ≤ x' + y' + ε
  · left
    set t := x' + y' + ε
    set u := min (t - d j) (c i + ℓ i)
    have hu1 : u ≤ t - d j := min_le_left _ _
    have hu2 : u ≤ c i + ℓ i := min_le_right _ _
    have hu3 : u = t - d j ∨ u = c i + ℓ i := min_choice _ _
    refine ⟨(u : AddCircle N), mem_iUnion.2 ⟨i, coe_mem_arc ?_ hu2⟩,
      ((t - u : ℝ) : AddCircle N), mem_iUnion.2 ⟨j, coe_mem_arc (by linarith) ?_⟩, ?_⟩
    · rcases hu3 with h | h <;> linarith
    · rcases hu3 with h | h <;> linarith
    · show ((u : ℝ) : AddCircle N) + ((t - u : ℝ) : AddCircle N) = (t : AddCircle N)
      rw [← AddCircle.coe_add]
      congr 1
      ring
  · right
    exact mem_iUnion.2 ⟨(i, j), coe_mem_arc (by linarith) (by linarith)⟩

/-! ### The inequality -/

lemma volume_ne_top' (S : Set (AddCircle N)) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_ne_top)
    (measure_mono (subset_univ S))

lemma toReal_volume_union_arcs_le (S : Set (AddCircle N)) {ι : Type*} [Fintype ι] (e : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume (S ∪ ⋃ i, arc N (e i) δ)).toReal ≤ (volume S).toReal + Fintype.card ι * δ := by
  have h2 : volume (S ∪ ⋃ i, arc N (e i) δ) ≤ volume S + ENNReal.ofReal (Fintype.card ι * δ) := by
    refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
    calc volume (⋃ i, arc N (e i) δ) ≤ ∑ i, volume (arc N (e i) δ) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : ι, ENNReal.ofReal δ := by
          refine Finset.sum_le_sum fun i _ => (volume_arc_le _ _ hδ).trans ?_
          exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = ENNReal.ofReal (Fintype.card ι * δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
  have h3 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨volume_ne_top' _, ENNReal.ofReal_ne_top⟩) h2
  rwa [ENNReal.toReal_add (volume_ne_top' _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h3

/-- Lower bound for any finite union of closed arcs (not necessarily disjoint), by counting the
complement: near the complement, a point of the union is within `δ` of a right endpoint. -/
lemma volume_le_card_sample_cover (p : ℕ) [NeZero p] {m : ℕ} (c ℓ : Fin m → ℝ) :
    (volume (⋃ i, arc N (c i) (ℓ i))).toReal - m * (N / p) ≤
      #(sample N p (⋃ i, arc N (c i) (ℓ i))) * (N / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set δ := N / p with hδ
  have hδpos : 0 < δ := div_pos hN.out hp
  have hpδ : (p : ℝ) * δ = N := by rw [hδ, mul_div_cancel₀ _ hp.ne']
  set S := ⋃ i, arc N (c i) (ℓ i)
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun _ => arc_measurableSet _ _
  -- the complement
  set W := Sᶜ ∪ ⋃ i, arc N (c i + ℓ i - δ) δ
  have hWm : MeasurableSet W :=
    hSm.compl.union (MeasurableSet.iUnion fun _ => arc_measurableSet _ _)
  have hsub : Sᶜ + arc N (-δ) δ ⊆ W := by
    rintro z ⟨u, hu, e, ⟨ε, hε, rfl⟩, rfl⟩
    by_cases hz : u + (ε : AddCircle N) ∈ S
    · right
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨z', hz', hzz⟩ := hi
      have hu' : u = ((z' - ε : ℝ) : AddCircle N) := by
        rw [AddCircle.coe_sub, hzz, add_sub_cancel_right]
      refine mem_iUnion.2 ⟨i, ?_⟩
      show u + (ε : AddCircle N) ∈ _
      rw [← hzz]
      by_cases hle : z' - ε ≤ c i + ℓ i
      · exfalso
        apply hu
        rw [hu']
        exact mem_iUnion.2 ⟨i, coe_mem_arc (by linarith [hε.2, hz'.1]) hle⟩
      · exact coe_mem_arc (by linarith [hε.1]) (by linarith [hz'.2])
    · left; exact hz
  have h1 := card_sample_mul_le p Sᶜ W hWm hsub
  have h2 := toReal_volume_union_arcs_le (N := N) Sᶜ (fun i => c i + ℓ i - δ) hδpos.le
  rw [Fintype.card_fin] at h2
  -- counting and measure of the complement
  have hcard : #(sample N p S) + #(sample N p Sᶜ) = p := by
    have hd : Disjoint (sample N p S) (sample N p Sᶜ) :=
      Finset.disjoint_left.2 fun k h1 h2 => (mem_sample.1 h2) (mem_sample.1 h1)
    rw [← Finset.card_union_of_disjoint hd]
    have : sample N p S ∪ sample N p Sᶜ = Finset.univ := by
      ext k
      simp only [Finset.mem_union, mem_sample, Finset.mem_univ, iff_true, mem_compl_iff]
      exact em _
    rw [this, Finset.card_univ, ZMod.card]
  have hvol : (volume S).toReal + (volume Sᶜ).toReal = N := by
    rw [← ENNReal.toReal_add (volume_ne_top' _) (volume_ne_top' _), measure_add_measure_compl hSm,
      AddCircle.measure_univ, ENNReal.toReal_ofReal hN.out.le]
  have hcardR : (#(sample N p S) : ℝ) + #(sample N p Sᶜ) = p := by exact_mod_cast hcard
  have e : ((#(sample N p S) : ℝ) + #(sample N p Sᶜ)) * δ = p * δ := by rw [hcardR]
  rw [add_mul] at e
  linarith

omit hN in
lemma isCompact_of_isArcUnion {X : Set (AddCircle N)} {m : ℕ} (hX : IsArcUnion N X m) :
    IsCompact X := by
  obtain ⟨c, ℓ, -, -, rfl⟩ := hX
  exact isCompact_iUnion fun i => arc_isCompact _ _

lemma volume_le_volume_add_right {X Y : Set (AddCircle N)} (hX : X.Nonempty) :
    volume Y ≤ volume (X + Y) := by
  obtain ⟨x, hx⟩ := hX
  calc volume Y = volume (x +ᵥ Y) := (measure_vadd _ _ _).symm
    _ ≤ volume (X + Y) := measure_mono (Set.vadd_set_subset_add hx)

/-- The inequality at one prime. -/
lemma volume_add_ge_prime {X Y : Set (AddCircle N)} {m n : ℕ} (hX : IsArcUnion N X m)
    (hY : IsArcUnion N Y n) (hXne : X.Nonempty) (hYne : Y.Nonempty) (p : ℕ) (hp : p.Prime) :
    min N ((volume X).toReal + (volume Y).toReal) ≤
      (volume (X + Y)).toReal + (m * n + m + n + 1) * (N / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set δ := N / p with hδ
  have hδpos : 0 < δ := div_pos hN.out hp0
  have hpδ : (p : ℝ) * δ = N := by rw [hδ, mul_div_cancel₀ _ hp0.ne']
  have hXl := volume_le_card_sample p hX
  have hYl := volume_le_card_sample p hY
  -- the upper bound for `X + Y`
  have hUle : #(sample N p (X + Y)) * δ ≤ (volume (X + Y)).toReal + m * n * δ := by
    obtain ⟨c, ℓ, -, -, rfl⟩ := hX
    obtain ⟨d, k, -, -, rfl⟩ := hY
    set W := ((⋃ i, arc N (c i) (ℓ i)) + (⋃ j, arc N (d j) (k j))) ∪
        ⋃ ij : Fin m × Fin n, arc N (c ij.1 + d ij.2 - δ) δ
    have hXY : MeasurableSet ((⋃ i, arc N (c i) (ℓ i)) + (⋃ j, arc N (d j) (k j))) :=
      ((isCompact_iUnion fun i => arc_isCompact _ _).add
        (isCompact_iUnion fun j => arc_isCompact _ _)).isClosed.measurableSet
    have hWm : MeasurableSet W :=
      hXY.union (MeasurableSet.iUnion fun _ => arc_measurableSet _ _)
    have h1 := card_sample_mul_le p _ W hWm
      (add_arc_subset c ℓ d k δ)
    have h2 : volume W ≤ volume ((⋃ i, arc N (c i) (ℓ i)) + (⋃ j, arc N (d j) (k j))) +
        ENNReal.ofReal (m * n * δ) := by
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      calc volume (⋃ ij : Fin m × Fin n, arc N (c ij.1 + d ij.2 - δ) δ)
          ≤ ∑ ij : Fin m × Fin n, volume (arc N (c ij.1 + d ij.2 - δ) δ) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ij : Fin m × Fin n, ENNReal.ofReal δ := by
            refine Finset.sum_le_sum fun ij _ => (volume_arc_le _ _ hδpos.le).trans ?_
            exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = ENNReal.ofReal (m * n * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            push_cast
            ring_nf
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨volume_ne_top' _, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add (volume_ne_top' _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h3
    linarith
  have hXU := ENNReal.toReal_mono (volume_ne_top' _) (volume_le_volume_add_right (Y := X) hYne)
  rw [add_comm Y X] at hXU
  have hYU := ENNReal.toReal_mono (volume_ne_top' _) (volume_le_volume_add_right (Y := Y) hXne)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hmn : 0 ≤ (m : ℝ) * n * δ := by positivity
  by_cases ha : (sample N p X).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 ha, Finset.card_empty, Nat.cast_zero, zero_mul] at hXl
    have := min_le_right N ((volume X).toReal + (volume Y).toReal)
    nlinarith
  by_cases hb : (sample N p Y).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hb, Finset.card_empty, Nat.cast_zero, zero_mul] at hYl
    have := min_le_right N ((volume X).toReal + (volume Y).toReal)
    nlinarith
  have hcd := ZMod.cauchy_davenport hp ha hb
  have hsub := Finset.card_le_card (sample_add_subset p X Y)
  have ha1 : 1 ≤ #(sample N p X) := Finset.card_pos.2 ha
  rcases le_total p (#(sample N p X) + #(sample N p Y) - 1) with h | h
  · rw [min_eq_left h] at hcd
    have hpu : (p : ℝ) ≤ #(sample N p (X + Y)) := by exact_mod_cast hcd.trans hsub
    have := mul_le_mul_of_nonneg_right hpu hδpos.le
    have := min_le_left N ((volume X).toReal + (volume Y).toReal)
    nlinarith
  · rw [min_eq_right h] at hcd
    have hab : (#(sample N p X) : ℝ) + #(sample N p Y) ≤ #(sample N p (X + Y)) + 1 := by
      have : #(sample N p X) + #(sample N p Y) ≤ #(sample N p (X + Y)) + 1 := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hab hδpos.le
    have := min_le_right N ((volume X).toReal + (volume Y).toReal)
    nlinarith

/-- **Circle sumset inequality** (Raikov–Macbeath for finite unions of closed arcs):
`min N (μX + μY) ≤ μ(X + Y)` in `ℝ/Nℤ`. -/
theorem volume_add_ge {X Y : Set (AddCircle N)} {m n : ℕ} (hX : IsArcUnion N X m)
    (hY : IsArcUnion N Y n) (hXne : X.Nonempty) (hYne : Y.Nonempty) :
    min (ENNReal.ofReal N) (volume X + volume Y) ≤ volume (X + Y) := by
  set C : ℝ := m * n + m + n + 1
  have hC : 0 < C := by positivity
  have hreal : min N ((volume X).toReal + (volume Y).toReal) ≤ (volume (X + Y)).toReal := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (⌈C * N / ε⌉₊ + 1)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlt : C * N / ε < p := by
      have := Nat.le_ceil (C * N / ε)
      have : (⌈C * N / ε⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp1
      linarith
    have hCp : C * (N / p) < ε := by
      rw [div_lt_iff₀ hε] at hlt
      rw [← mul_div_assoc, div_lt_iff₀ hp0]
      linarith
    have := volume_add_ge_prime hX hY hXne hYne p hp
    linarith
  rcases min_le_iff.1 hreal with h | h
  · refine min_le_of_left_le ?_
    rw [← ENNReal.ofReal_toReal (volume_ne_top' (X + Y))]
    exact ENNReal.ofReal_le_ofReal h
  · refine min_le_of_right_le ?_
    rw [← ENNReal.ofReal_toReal (volume_ne_top' (X + Y)),
      ← ENNReal.ofReal_toReal (volume_ne_top' X), ← ENNReal.ofReal_toReal (volume_ne_top' Y),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal h

end CirclePlan
