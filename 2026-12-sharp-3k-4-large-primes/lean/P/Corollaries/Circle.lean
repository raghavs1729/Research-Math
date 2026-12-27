import P.LargePrimesFinal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Inverse theorems for compact sets on the circle

We go through the large-prime theorem, so both circle inputs enter via the bridge.
On a fine prime grid, sample all indices within one mesh of each compact set.
The two samples have a small sum and hence a common progression difference.
On inverting that difference and choosing its sign, each mesh interval between
consecutive sample points maps into the same short arc as its endpoints.
Steinhaus' theorem bounds the resulting positive integer frequencies, so compactness
recovers the exact width. The proof works on the unit circle, then scales to any
positive circumference. No regularity of the boundaries is needed.
-/

open MeasureTheory Set Pointwise
open scoped Topology

noncomputable section

namespace CirclePlan

/-- On a circle of circumference N, compact sets of equal mass whose sum has measure
strictly below both three times that mass and three quarters of the circle
map by a common positive integer dilation into closed arcs of length
the sum measure minus the common mass. -/
def EqualMass : Prop :=
  ∀ (N : ℝ) [Fact (0 < N)] (A B : Set (AddCircle N)), IsCompact A → IsCompact B →
    volume.real A = volume.real B →
    volume.real (A + B) < min (3 * volume.real A) (3 * N / 4) →
    ∃ h : ℕ, 0 < h ∧ InArc N (dil h A) (volume.real (A + B) - volume.real A) ∧
      InArc N (dil h B) (volume.real (A + B) - volume.real B)

/-- The Jing–Meng expectation on the unit circle, including density one quarter.
If A is compact and μ(A + A) < 3μ(A), some positive integer dilation maps A into
a closed arc of length μ(A + A) − μ(A). See arXiv:2609.27322, §1.2. -/
def JingMeng : Prop :=
  ∀ A : Set UnitAddCircle, IsCompact A → volume.real A ≤ 1 / 4 →
    volume.real (A + A) < 3 * volume.real A →
    ∃ h : ℕ, 0 < h ∧ InArc 1 (dil h A) (volume.real (A + A) - volume.real A)

namespace Sampling

local notation "𝕋" => UnitAddCircle

section Grid

variable {p : ℕ} [hp : Fact p.Prime]

private lemma prime_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private lemma prime_pos (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ) :=
  zero_lt_one.trans (prime_real (p := p))

private lemma locate (p : ℕ) [Fact p.Prime] (x : 𝕋) :
    ∃ (i : ZMod p) (r : ℝ), 0 ≤ r ∧ r ≤ 1 / p ∧ x = ZMod.toAddCircle i + (r : 𝕋) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hp0 := prime_pos p
  let n := ⌊y * p⌋
  have hn : (n : ℝ) ≤ y * p := Int.floor_le _
  have hn' : y * p < (n : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨(n : ZMod p), y - n / p, sub_nonneg.mpr ((div_le_iff₀ hp0).mpr hn), ?_, ?_⟩
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp0]
    linarith
  · rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, add_sub_cancel]

/-- The cell with left endpoint indexed by i. We keep both endpoints. -/
private def cell (i : ZMod p) : Set 𝕋 := arc 1 (i.val / (p : ℝ)) (1 / p)

private lemma mem_cell (x : 𝕋) (i : ZMod p) :
    x ∈ cell i ↔ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 / p ∧ x = ZMod.toAddCircle i + (r : 𝕋) := by
  rw [ZMod.toAddCircle_apply]
  constructor
  · rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
    refine ⟨z - i.val / (p : ℝ), by linarith, by linarith, ?_⟩
    rw [← AddCircle.coe_add, add_sub_cancel]
  · rintro ⟨r, hr, hr', rfl⟩
    exact ⟨i.val / (p : ℝ) + r, ⟨by linarith, by linarith⟩, AddCircle.coe_add _ _ _⟩

private lemma measure_cells (S : Finset (ZMod p)) :
    volume.real (⋃ i ∈ S, cell i) ≤ S.card / (p : ℝ) := by
  have hcell (i : ZMod p) : volume.real (cell i) = 1 / p := by
    have h := prime_real (p := p)
    rw [Measure.real, cell, volume_arc _ _ (by positivity) (by rw [div_lt_one (by linarith)]; exact h),
      ENNReal.toReal_ofReal (by positivity)]
  refine (measureReal_biUnion_finset_le S cell).trans ?_
  simp [hcell, div_eq_mul_inv]

/-- The reverse estimate follows by covering the rest of the circle with
the complementary cells. This also avoids having to delete endpoints. -/
private lemma card_bound (S : Finset (ZMod p)) (U : Set 𝕋) (h : ∀ i ∈ S, cell i ⊆ U) :
    (S.card : ℝ) ≤ volume.real U * p := by
  have hu : (univ : Set 𝕋) ⊆ U ∪ ⋃ i ∈ Sᶜ, cell i := by
    intro x _
    obtain ⟨i, r, hr, hr', hx⟩ := locate p x
    have hxi := (mem_cell x i).mpr ⟨r, hr, hr', hx⟩
    by_cases hi : i ∈ S
    · exact Or.inl (h i hi hxi)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr hi, hxi⟩)
  have aux : 1 ≤ volume.real U + Sᶜ.card / (p : ℝ) := calc
    _ = volume.real (univ : Set 𝕋) := by simp [Measure.real]
    _ ≤ _ := (measureReal_mono hu (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_right (measure_cells Sᶜ) _))
  have hc : (Sᶜ.card : ℝ) + S.card = p := by
    exact_mod_cast (Finset.card_compl_add_card S).trans (ZMod.card p)
  have hp0 := prime_pos p
  have := (le_div_iff₀ hp0).mp (sub_le_iff_le_add'.mpr aux)
  linarith

open Classical in
private def sample (p : ℕ) [Fact p.Prime] (A : Set 𝕋) : Finset (ZMod p) :=
  Finset.univ.filter fun i => ∃ a ∈ A, ∃ r : ℝ, |r| ≤ 1 / p ∧
    ZMod.toAddCircle i = a + (r : 𝕋)

private lemma mem_sample {A : Set 𝕋} {i : ZMod p} :
    i ∈ sample p A ↔ ∃ a ∈ A, ∃ r : ℝ, |r| ≤ 1 / p ∧ ZMod.toAddCircle i = a + (r : 𝕋) := by
  simp [sample]

private lemma sample_left {A : Set 𝕋} {i : ZMod p} {x : 𝕋} (hx : x ∈ A)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / p) (he : x = ZMod.toAddCircle i + (r : 𝕋)) :
    i ∈ sample p A := by
  exact mem_sample.mpr ⟨x, hx, -r, by simpa only [abs_neg, abs_of_nonneg hr] using hr', by simp [he]⟩

private lemma sample_size (p : ℕ) [Fact p.Prime] (A : Set 𝕋) :
    volume.real A * p ≤ (sample p A).card := by
  have ha : A ⊆ ⋃ i ∈ sample p A, cell i := by
    intro x hx
    obtain ⟨i, r, hr, hr', he⟩ := locate p x
    exact mem_iUnion₂.mpr ⟨i, sample_left hx hr hr' he, (mem_cell _ _).mpr ⟨r, hr, hr', he⟩⟩
  exact (le_div_iff₀ (prime_pos p)).mp
    ((measureReal_mono ha (measure_ne_top _ _)).trans (measure_cells _))

private lemma sample_sum (A B : Set 𝕋) {s : ℝ} (hc : IsCompact (A + B))
    (hs : volume.real (A + B) < s) :
    ∃ M : ℝ, ∀ (p : ℕ) [Fact p.Prime], M < p →
      ((sample p A + sample p B).card : ℝ) ≤ s * p := by
  obtain ⟨U, hU, ho, hu⟩ := hc.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal s)
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hs)
  have hU' : volume.real U < s := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hu
  let f : 𝕋 × ℝ → 𝕋 := fun z => z.1 + (z.2 : 𝕋)
  have hf : Continuous f := continuous_fst.add ((AddCircle.continuous_mk' 1).comp continuous_snd)
  have hsub : (A + B) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' U := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain rfl : b = 0 := hb
    simpa [f] using hU ha
  obtain ⟨V, W, _, hoW, hV, hW, hVW⟩ := generalized_tube_lemma hc isCompact_singleton
    (ho.preimage hf) hsub
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hoW.mem_nhds (hW (mem_singleton 0)))
  refine ⟨3 / δ, ?_⟩
  intro p hp hM
  have hp0 := prime_pos p
  -- The two sample errors and the length of the sum cell cost at most three meshes.
  have hd : 3 / (p : ℝ) < δ := (div_lt_iff₀ hp0).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hM)
  refine le_trans (card_bound _ U ?_) (mul_le_mul_of_nonneg_right hU'.le hp0.le)
  intro k hk x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hk
  obtain ⟨a, ha, r, hr, hi⟩ := mem_sample.mp hi
  obtain ⟨b, hb, t, ht, hj⟩ := mem_sample.mp hj
  obtain ⟨v, hv, hv', rfl⟩ := (mem_cell _ _).mp hx
  have hw : r + t + v ∈ W := by
    apply hδW
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    rw [abs_le] at hr ht
    rw [show 3 / (p : ℝ) = 3 * (1 / p) by ring] at hd
    constructor <;> linarith
  have h : a + b + ((r + t + v : ℝ) : 𝕋) ∈ U :=
    hVW (show (a + b, r + t + v) ∈ V ×ˢ W from ⟨hV (add_mem_add ha hb), hw⟩)
  rw [map_add, hi, hj]
  simpa only [AddCircle.coe_add, add_assoc, add_left_comm, add_comm] using h

end Grid

section Progressions

open LowDensity

variable {p : ℕ} [hp : Fact p.Prime]

/-- In either order, four spare points in each inequality suffice for both
correction terms. The lengths here are in the units of the finite group. -/
private lemma covers_sorted (hP : Conjecture12 p)
    (X Y : Finset (ZMod p)) (hXY : Y.card ≤ X.card)
    {T S : ℝ} (ht : 0 < T) (hx : T ≤ X.card) (hy : T ≤ Y.card)
    (hxy : ((X + Y).card : ℝ) ≤ S) (hs : S < p)
    (h₁ : S + 4 ≤ 3 * T) (h₂ : 2 * S + 4 ≤ p + 2 * T) :
    ∃ d : ZMod p, d ≠ 0 ∧ CoveredBy d ((X + Y).card - (Y.card : ℤ) + 1) X ∧
      CoveredBy d ((X + Y).card - (X.card : ℤ) + 1) Y := by
  have hne : X + Y ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, ZMod.card] at hxy
    exact hs.not_ge hxy
  have hX : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast ht.trans_le hx)
  have hY : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast ht.trans_le hy)
  have a : ((X + Y).card : ℤ) + 4 ≤ X.card + 2 * (Y.card : ℤ) := by
    exact_mod_cast (show ((X + Y).card : ℝ) + 4 ≤ X.card + 2 * (Y.card : ℝ) by linarith)
  have b : 2 * ((X + Y).card : ℤ) + 4 ≤ (p : ℤ) + X.card + Y.card := by
    exact_mod_cast (show 2 * ((X + Y).card : ℝ) + 4 ≤ (p : ℝ) + X.card + Y.card by linarith)
  have h : Hyp X Y := by
    refine ⟨hX, hY, hne, hXY, ?_, ?_⟩ <;> unfold delta excess <;> split <;> omega
  obtain ⟨d, hd, hx', hy', _⟩ := hP X Y h
  refine ⟨d, hd, ?_, ?_⟩
  · convert hx' using 1
    unfold excess
    ring
  · convert hy' using 1
    unfold excess
    ring

private lemma covers (hP : Conjecture12 p) (X Y : Finset (ZMod p))
    {T S : ℝ} (ht : 0 < T) (hx : T ≤ X.card) (hy : T ≤ Y.card)
    (hxy : ((X + Y).card : ℝ) ≤ S) (hs : S < p)
    (h₁ : S + 4 ≤ 3 * T) (h₂ : 2 * S + 4 ≤ p + 2 * T) :
    ∃ d : ZMod p, d ≠ 0 ∧ CoveredBy d ((X + Y).card - (Y.card : ℤ) + 1) X ∧
      CoveredBy d ((X + Y).card - (X.card : ℤ) + 1) Y := by
  rcases le_total Y.card X.card with h | h
  · exact covers_sorted hP X Y h ht hx hy hxy hs h₁ h₂
  · rw [add_comm X Y] at hxy ⊢
    obtain ⟨d, hd, hy', hx'⟩ := covers_sorted hP Y X h ht hy hx hxy hs h₁ h₂
    exact ⟨d, hd, hx', hy'⟩

private lemma frequency (d : ZMod p) (hd : d ≠ 0) :
    ∃ k : ZMod p, 0 < k.val ∧ 2 * k.val ≤ p ∧ (k = d⁻¹ ∨ k = -d⁻¹) := by
  have he : d⁻¹ ≠ 0 := inv_ne_zero hd
  have hn := (ZMod.val_ne_zero d⁻¹).mpr he
  by_cases h : 2 * (d⁻¹).val ≤ p
  · exact ⟨d⁻¹, Nat.pos_of_ne_zero hn, h, Or.inl rfl⟩
  · refine ⟨-d⁻¹, Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr he)), ?_, Or.inr rfl⟩
    rw [ZMod.neg_val, ite_eq_right he]
    omega

private lemma grid_arc {X : Finset (ZMod p)} {d k : ZMod p} {m n : ℕ} {w : ℝ}
    (hd : d ≠ 0) (hk : k = d⁻¹ ∨ k = -d⁻¹)
    (hcov : CoveredBy d ((m : ℤ) - n + 1) X)
    (hw : (m : ℝ) - n ≤ w * p) :
    ∃ c, ∀ i ∈ X, k.val • ZMod.toAddCircle i ∈ arc 1 c w := by
  obtain ⟨a, l, hl, hX⟩ := hcov
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ZMod.toAddCircle (d⁻¹ * a))
  have hplus : ∀ i ∈ X, ZMod.toAddCircle (d⁻¹ * i) ∈ arc 1 b w := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hX hi)
    have hj' := Finset.mem_range.mp hj
    have hjm : (j : ℝ) + n ≤ m := by
      exact_mod_cast (show (j : ℤ) + n ≤ m by omega)
    have hjw : j / (p : ℝ) ≤ w := (div_le_iff₀ (prime_pos p)).mpr (by linarith)
    refine ⟨b + j / (p : ℝ), ⟨le_add_of_nonneg_right (by positivity), add_le_add_right hjw b⟩, ?_⟩
    rw [mul_add, mul_comm (j : ZMod p) d, ← mul_assoc d⁻¹ d, inv_mul_cancel₀ hd, one_mul,
      map_add, ZMod.toAddCircle_natCast, AddCircle.coe_add, hb]
  have hval (i : ZMod p) : k.val • ZMod.toAddCircle i = ZMod.toAddCircle (k * i) := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rcases hk with rfl | rfl
  · exact ⟨b, fun i hi => (hval i).symm ▸ hplus i hi⟩
  · refine ⟨-b - w, ?_⟩
    intro i hi
    obtain ⟨y, ⟨hy, hy'⟩, he⟩ := hplus i hi
    refine ⟨-y, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hval, neg_mul, map_neg, AddCircle.coe_neg, he]

/-- Both endpoints are sampled. Their lifts into the short arc have difference
in (-1/2, 1/2), congruent to k/p in [0, 1/2]. Thus the intervening points also fit. -/
private lemma interpolate (A : Set 𝕋) {k : ℕ} (hk : 2 * k ≤ p)
    {w : ℝ} (hw : w < 1 / 2)
    (hg : ∃ c, ∀ i ∈ sample p A, k • ZMod.toAddCircle i ∈ arc 1 c w) :
    InArc 1 (dil k A) w := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, r, hr, hr', he⟩ := locate p x
  have hone : ZMod.toAddCircle (1 : ZMod p) = ((1 / p : ℝ) : 𝕋) := by
    simpa using (ZMod.toAddCircle_natCast (N := p) 1)
  have hi : i + 1 ∈ sample p A := by
    refine mem_sample.mpr ⟨x, hx, 1 / p - r, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [he, map_add, hone, add_assoc, ← AddCircle.coe_add, add_sub_cancel]
  obtain ⟨a, ⟨ha, ha'⟩, ea⟩ := hc i (sample_left hx hr hr' he)
  obtain ⟨b, ⟨hb, hb'⟩, eb⟩ := hc (i + 1) hi
  have step : b - a = k / (p : ℝ) := by
    have hp0 := prime_pos p
    have hkp : k / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by
      have : 2 * (k : ℝ) ≤ p := by exact_mod_cast hk
      linarith)
    have hk0 : (0 : ℝ) ≤ k / (p : ℝ) := by positivity
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
      (x := b - a) (y := k / (p : ℝ)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp
    rw [AddCircle.coe_sub, eb, ea, map_add, hone, smul_add, add_sub_cancel_left,
      ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
  have hm : k * r ≤ k / (p : ℝ) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) k)
  refine ⟨a + k * r, ⟨le_add_of_le_of_nonneg ha (by positivity), by linarith⟩, ?_⟩
  change _ = k • x
  rw [he, smul_add, AddCircle.coe_add, ea, ← AddCircle.coe_nsmul, nsmul_eq_mul]

end Progressions

/-- The conclusion for every strictly larger admissible sum measure. -/
private lemma approximate (hP : BridgePlan.LargePrimeTheorem) {A B : Set 𝕋}
    (hA : IsCompact A) (hB : IsCompact B) (heq : volume.real A = volume.real B)
    {s : ℝ} (hs : volume.real (A + B) < s) (hs' : s < min (3 * volume.real A) (3 / 4)) :
    ∃ k : ℕ, 0 < k ∧ InArc 1 (dil k A) (s - volume.real A) ∧
      InArc 1 (dil k B) (s - volume.real A) := by
  obtain ⟨P, hP⟩ := hP
  obtain ⟨M, hM⟩ := sample_sum A B (hA.add hB) hs
  let t := volume.real A
  obtain ⟨h₁, h₂⟩ : s < 3 * t ∧ s < 3 / 4 := lt_min_iff.mp hs'
  have hs0 := lt_of_le_of_lt measureReal_nonneg hs
  have ht0 : 0 < t := by linarith
  have hw : s - t < 1 / 2 := by linarith
  have hg : 0 < 3 * t - s := by linarith
  have hh : 0 < 1 + 2 * t - 2 * s := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max M (max (4 / (3 * t - s)) (4 / (1 + 2 * t - 2 * s))))
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (max P N)
  let _ : Fact p.Prime := ⟨hpr⟩
  obtain ⟨hpP, hpN⟩ := max_le_iff.mp hp
  have hp0 := prime_pos p
  obtain ⟨hpM, hg', hh'⟩ := (show M < p ∧ 4 / (3 * t - s) < p ∧ 4 / (1 + 2 * t - 2 * s) < p by
    simp only [← max_lt_iff]
    exact hN.trans_le (Nat.cast_le.mpr hpN))
  have hX : t * p ≤ (sample p A).card := sample_size p A
  have hY : t * p ≤ (sample p B).card := by
    rw [show t = volume.real B from heq]
    exact sample_size p B
  have hsum := hM p hpM
  have hsP : s * p < p := (mul_lt_of_lt_one_left hp0 (by linarith))
  obtain ⟨d, hd, hx, hy⟩ := covers (hP p hpr hpP) _ _
    (mul_pos ht0 hp0) hX hY hsum hsP
    (by linarith [(div_lt_iff₀ hg).mp hg']) (by linarith [(div_lt_iff₀ hh).mp hh'])
  obtain ⟨k, hk, hk', he⟩ := frequency d hd
  exact ⟨k.val, hk, interpolate A hk' hw (grid_arc hd he hx (by linarith)),
    interpolate B hk' hw (grid_arc hd he hy (by linarith))⟩

/-- For a set of positive measure a frequency that fits a short arc is bounded.
For every sufficiently large h, a difference in the set maps to the antipode. -/
private lemma bounded {A : Set 𝕋} (hA : IsCompact A) (hpos : 0 < volume.real A) :
    ∃ K : ℕ, ∀ k : ℕ, ∀ w : ℝ, w < 1 / 2 → InArc 1 (dil k A) w → k ≤ K := by
  have hA' : 0 < volume A := ENNReal.toReal_pos_iff.mp hpos |>.1
  have hdiff := Measure.sub_mem_nhds_zero_of_addHaar_pos volume A hA.measurableSet hA'
  have hn : ((↑) : ℝ → 𝕋) ⁻¹' (A - A) ∈ 𝓝 (0 : ℝ) :=
    (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.preimage_mem_nhds (by simpa using hdiff)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 / 2 : ℝ) / δ)
  refine ⟨K, ?_⟩
  rintro k w hw ⟨c, hc⟩
  by_contra! hk
  have hk' : (K : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk'
  have hsmall : (1 / 2 : ℝ) / k < δ := by
    rw [div_lt_iff₀ hk0, mul_comm]
    exact (div_lt_iff₀ hδ).mp (hK.trans hk')
  have hm : (((1 / 2 : ℝ) / (k : ℝ)) : 𝕋) ∈ A - A :=
    @hball ((1 / 2 : ℝ) / (k : ℝ)) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hsmall)
  obtain ⟨x, hx, y, hy, he⟩ := mem_sub.mp hm
  obtain ⟨u, ⟨hu, hu'⟩, eu⟩ := hc (show k • x ∈ dil k A from ⟨x, hx, rfl⟩)
  obtain ⟨v, ⟨hv, hv'⟩, ev⟩ := hc (show k • y ∈ dil k A from ⟨y, hy, rfl⟩)
  have antipode : ((u - v : ℝ) : 𝕋) = ((1 / 2 : ℝ) : 𝕋) := by
    rw [AddCircle.coe_sub, eu, ev, ← smul_sub, he, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ hk0.ne']
  have hvu := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
    (x := u - v) (y := 1 / 2) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩).mp antipode
  linarith

/-- Project a closed condition on a compact auxiliary parameter. -/
private lemma closed_exists {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (R : X → Y → Prop) (hc : IsClosed {q : X × Y | R q.1 q.2}) :
    IsClosed {x | ∃ y, R x y} := by
  have h := isClosedMap_fst_of_compactSpace _ hc
  convert h using 1
  ext x
  simp

/-- Closedness in the length parameter. The start ranges over the circle.
For each point the displacement from the start ranges over [0, 1]. -/
private lemma closed_width (X : Set 𝕋) : IsClosed {w | w ≤ 1 ∧ InArc 1 X w} := by
  let R (w : ℝ) (z : 𝕋) (x : 𝕋) := ∃ t : Icc (0 : ℝ) 1, t.val ≤ w ∧ z + (t.val : 𝕋) = x
  have hr (x : 𝕋) : IsClosed {q : ℝ × 𝕋 | R q.1 q.2 x} := by
    apply closed_exists (fun (q : ℝ × 𝕋) (t : Icc (0 : ℝ) 1) =>
      t.val ≤ q.1 ∧ q.2 + (t.val : 𝕋) = x)
    exact (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_fst.fst).inter
      (isClosed_eq (continuous_fst.snd.add
        ((AddCircle.continuous_mk' 1).comp (continuous_subtypeVal.comp continuous_snd))) continuous_const)
  have he : {w | w ≤ 1 ∧ InArc 1 X w} =
      {w | w ≤ 1} ∩ {w | ∃ z, ∀ x ∈ X, R w z x} := by
    ext w
    constructor
    · rintro ⟨hw, c, hc⟩
      refine ⟨hw, (c : 𝕋), ?_⟩
      intro x hx
      obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hc hx
      refine ⟨⟨a - c, by constructor <;> linarith⟩, by dsimp; linarith, ?_⟩
      change (c : 𝕋) + ((a - c : ℝ) : 𝕋) = a
      rw [← AddCircle.coe_add, add_sub_cancel]
    · rintro ⟨hw, z, hz⟩
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
      refine ⟨hw, c, ?_⟩
      intro x hx
      obtain ⟨t, ht, he⟩ := hz x hx
      exact ⟨c + t.val, ⟨le_add_of_nonneg_right t.property.1, add_le_add_right ht c⟩, he⟩
  rw [he]
  refine isClosed_Iic.inter (closed_exists (fun w z => ∀ x ∈ X, R w z x) ?_)
  convert isClosed_biInter (s := X) (f := fun x => {q : ℝ × 𝕋 | R q.1 q.2 x})
    (fun x _ => hr x) using 1
  ext q
  simp

/-- Let the trial width decrease to the sharp value. -/
private lemma exact_width {A B : Set 𝕋} {a b : ℝ} (hab : a < b) (hb : b ≤ 1 / 2)
    (hA : IsCompact A) (hpos : 0 < volume.real A)
    (h : ∀ w ∈ Ioo a b, ∃ k : ℕ, 0 < k ∧ InArc 1 (dil k A) w ∧ InArc 1 (dil k B) w) :
    ∃ k : ℕ, 0 < k ∧ InArc 1 (dil k A) a ∧ InArc 1 (dil k B) a := by
  obtain ⟨K, hK⟩ := bounded hA hpos
  let S (k : ℕ) := {w | w ≤ 1 ∧ InArc 1 (dil k A) w} ∩ {w | w ≤ 1 ∧ InArc 1 (dil k B) w}
  have hc : IsClosed (⋃ k ∈ Finset.Icc 1 K, S k) :=
    isClosed_biUnion_finset (fun k _ => (closed_width _).inter (closed_width _))
  have hsub : Ioo a b ⊆ ⋃ k ∈ Finset.Icc 1 K, S k := by
    intro w hw
    obtain ⟨k, hk, ha, hb'⟩ := h w hw
    have hw' := hw.2.trans_le hb
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hK k w hw' ha⟩,
      ⟨by linarith, ha⟩, ⟨by linarith, hb'⟩⟩
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le
  obtain ⟨k, hk, ⟨_, ha'⟩, _, hb'⟩ := mem_iUnion₂.mp (closure_minimal hsub hc ha)
  exact ⟨k, (Finset.mem_Icc.mp hk).1, ha', hb'⟩

end Sampling

/-- Equal-mass inverse theorem on the unit circle. -/
private lemma unitEqual (hP : BridgePlan.LargePrimeTheorem) :
  ∀ A B : Set UnitAddCircle, IsCompact A → IsCompact B →
    volume.real A = volume.real B →
    volume.real (A + B) < min (3 * volume.real A) (3 / 4) →
    ∃ h : ℕ, 0 < h ∧ InArc 1 (dil h A) (volume.real (A + B) - volume.real A) ∧
      InArc 1 (dil h B) (volume.real (A + B) - volume.real B) := by
  intro A B hA hB heq hs
  have h₁ := (lt_min_iff.mp hs).1
  have h0 : 0 < volume.real A := by linarith [measureReal_nonneg (μ := volume) (s := A + B)]
  rw [← heq]
  have hlim : min (3 * volume.real A) (3 / 4) - volume.real A ≤ 1 / 2 := by
    linarith [min_le_left (3 * volume.real A) (3 / 4), min_le_right (3 * volume.real A) (3 / 4)]
  refine Sampling.exact_width (by linarith only [hs]) hlim hA h0 ?_
  intro w hw
  have hw₁ := sub_lt_iff_lt_add.mp hw.1
  have hw₂ := lt_sub_iff_add_lt.mp hw.2
  simpa only [add_sub_cancel_right] using Sampling.approximate hP hA hB heq hw₁ hw₂

open BridgePlan

/-- Scaling preserves the integer dilation and multiplies the width by N. -/
private lemma transport {N : ℝ} (hN : 0 < N) {X : Set UnitAddCircle} {k : ℕ} {w : ℝ}
    (h : InArc 1 (dil k X) w) : InArc N (dil k (scaleTo N hN.ne' '' X)) (N * w) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * N, ?_⟩
  rw [mul_comm N w, ← scale_image_arc hN]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨k • x, hc ⟨x, hx, rfl⟩, map_nsmul _ _ _⟩

/-- Equal-mass inverse theorem at every circumference. -/
theorem equalMass : EqualMass := by
  intro N h A B hA hB heq hs
  have hN : 0 < N := h.out
  have rescale (X : Set (AddCircle N)) (hX : IsCompact X) :
      ∃ Y : Set UnitAddCircle, IsCompact Y ∧ scaleTo N hN.ne' '' Y = X := by
    refine ⟨(scaleHomeo hN).symm '' X, hX.image (scaleHomeo hN).symm.continuous, ?_⟩
    rw [← scaleHomeo_eq hN, Set.image_image]
    simp
  have mass (X : Set UnitAddCircle) :
      volume.real (scaleTo N hN.ne' '' X) = N * volume.real X := by
    simp only [Measure.real, volume_scale_image hN, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN.le]
  obtain ⟨U, hU, rfl⟩ := rescale A hA
  obtain ⟨V, hV, rfl⟩ := rescale B hB
  rw [mass, mass] at heq
  rw [← scale_image_add hN, mass, mass, lt_min_iff] at hs
  have h₁ : volume.real (U + V) < 3 * volume.real U :=
    (mul_lt_mul_iff_right₀ hN).mp (by linarith [hs.1])
  have h₂ : volume.real (U + V) < 3 / 4 :=
    (mul_lt_mul_iff_right₀ hN).mp (by linarith [hs.2])
  obtain ⟨k, hk, hu, hv⟩ := unitEqual BridgePlan.Assemble.largePrimeTheorem_final U V hU hV
    (mul_left_cancel₀ hN.ne' heq) (lt_min h₁ h₂)
  rw [← scale_image_add hN, mass, mass, mass, ← mul_sub, ← mul_sub]
  exact ⟨k, hk, transport hN hu, transport hN hv⟩

/-- Jing–Meng on the unit circle for every density up to and including one quarter. -/
theorem jingMeng : JingMeng := by
  intro A hA ha hs
  obtain ⟨k, hk, hc, _⟩ := equalMass 1 A A hA hA rfl (lt_min hs (by linarith))
  exact ⟨k, hk, hc⟩

end CirclePlan

#print axioms CirclePlan.equalMass
#print axioms CirclePlan.jingMeng
