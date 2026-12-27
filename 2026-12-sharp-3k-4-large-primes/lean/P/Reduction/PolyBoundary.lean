import P.Reduction.PolyAvoid
import P.Reduction.Enlarge
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# B1.6, the boundary detail: lemmas (trios.md l.51–53)

At a point `P` of the polytope with a zero width or gap:
* `exists_posPart`: each list's positive-length arcs, merged where they touch, form an arc list with
  the same mass, fewer arcs if the list is degenerate, whose set together with the isolated points
  `wpts` is the whole list, and whose open arcs lie in the open arcs of `P` up to the endpoints;
* `masses_pos`: the three masses are in `(0, 1)` (`F > 1`, avoidance, measure);
* `perturb`: moving a point of the closure of an open set into the open set, off finitely many points,
  while keeping a sum in another open set (used to transfer avoidance to the merged lists);
* `labels_top`: a multiplier putting two arc lists of masses `a, b` in windows shorter than `2a`, `2b`
  has generating labels (a proper subgroup would leave at most half of the window for the list).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

/-- strictly ordered endpoint arrays (positive widths and gaps) -/
def StrictArr {m : ℕ} (b e : Fin m → ℝ) : Prop :=
  (∀ i, b i < e i) ∧ (∀ i i', i < i' → e i < b i') ∧ (∀ i i', e i' < b i + 1)

/-- weakly ordered endpoint arrays -/
def WeakArr {m : ℕ} (b e : Fin m → ℝ) : Prop :=
  (∀ i, b i ≤ e i) ∧ (∀ i i', i < i' → e i ≤ b i') ∧ (∀ i i', e i' ≤ b i + 1)

/-- isolated points: arcs of zero width -/
def wpts {m : ℕ} (b e : Fin m → ℝ) : Finset 𝕋 :=
  (Finset.univ.filter fun i => b i = e i).image fun i => ((b i : ℝ) : 𝕋)

/-- all endpoints -/
def wends {m : ℕ} (b e : Fin m → ℝ) : Finset 𝕋 :=
  (Finset.univ.image fun i => ((b i : ℝ) : 𝕋)) ∪ Finset.univ.image fun i => ((e i : ℝ) : 𝕋)


/-- the open arcs of a weak list have measure at least its mass -/
lemma volume_wopen_ge {m : ℕ} {b e : Fin m → ℝ} (hw : WeakArr b e) :
    ENNReal.ofReal (∑ i, (e i - b i)) ≤ volume (wopen b e) := by
  have hdisj : ∀ {i j : Fin m}, i < j → Disjoint (((↑) : ℝ → 𝕋) '' Ioo (b i) (e i))
      (((↑) : ℝ → 𝕋) '' Ioo (b j) (e j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hxy
    have h1 := hw.2.1 i j hij
    have h2 := hw.2.2 i j
    have hk1 : (0 : ℝ) < k := by rw [← hk]; linarith [hx.2, hy.1]
    have hk2 : (k : ℝ) < 1 := by rw [← hk]; linarith [hx.1, hy.2]
    have : (0 : ℤ) < k := by exact_mod_cast hk1
    have : k < (1 : ℤ) := by exact_mod_cast hk2
    omega
  have hd : Pairwise (Function.onFun Disjoint fun i => ((↑) : ℝ → 𝕋) '' Ioo (b i) (e i)) :=
    fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj h
      · exact (hdisj h).symm
  rw [wopen, measure_iUnion hd (fun i => (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet),
    tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 (hw.1 i))]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : MeasurableSet (((↑) : ℝ → 𝕋) '' Ioo (b i) (e i)) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  rw [AddCircle.add_projection_respects_measure 1 (b i) hm, ← Real.volume_Ioo]
  refine measure_mono fun t ht => ⟨⟨t, ht, rfl⟩, ht.1, ?_⟩
  linarith [ht.2, hw.2.2 i i]

/-- two sets of total measure above one add up to the whole circle -/
lemma exists_add_eq_of_volume {U V : Set 𝕋} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : 1 < volume U + volume V) (w : 𝕋) : ∃ u ∈ U, ∃ v ∈ V, u + v = w := by
  by_contra hcon
  push Not at hcon
  set W := (fun x : 𝕋 => w - x) ⁻¹' V
  have hW : MeasurableSet W := hV.preimage (by fun_prop)
  have hvW : volume W = volume V := (Measure.measurePreserving_sub_left volume w).measure_preimage
    hV.nullMeasurableSet
  have hd : Disjoint U W := Set.disjoint_left.2 fun x hx hxW => hcon x hx (w - x) hxW (by abel)
  have : volume (U ∪ W) ≤ 1 := by
    calc volume (U ∪ W) ≤ volume (univ : Set 𝕋) := measure_mono (subset_univ _)
      _ = 1 := by simp [AddCircle.measure_univ]
  rw [measure_union hd hW, hvW] at this
  exact absurd h (not_lt.2 this)

theorem masses_pos {m₁ m₂ m₃ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ)
    (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ)
    (hA : WeakArr bA eA) (hB : WeakArr bB eB) (hC : WeakArr bC eC)
    (htri : ∀ i j k, (K i j k : ℝ) ≤ bA i + bB j + bC k ∧ eA i + eB j + eC k ≤ K i j k + 1)
    (hF : 1 < (∑ i, (eA i - bA i)) + (∑ j, (eB j - bB j)) + (∑ k, (eC k - bC k)) +
      min (∑ i, (eA i - bA i)) (min (∑ j, (eB j - bB j)) (∑ k, (eC k - bC k)))) :
    (0 < ∑ i, (eA i - bA i) ∧ ∑ i, (eA i - bA i) < 1) ∧
    (0 < ∑ j, (eB j - bB j) ∧ ∑ j, (eB j - bB j) < 1) ∧
    (0 < ∑ k, (eC k - bC k) ∧ ∑ k, (eC k - bC k) < 1) := by
  obtain ⟨v1, -, v3⟩ := avoid_of_tri K bA eA bB eB bC eC htri
  set a := ∑ i, (eA i - bA i)
  set b := ∑ j, (eB j - bB j)
  set c := ∑ k, (eC k - bC k)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => sub_nonneg.2 (hA.1 i)
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => sub_nonneg.2 (hB.1 i)
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => sub_nonneg.2 (hC.1 i)
  have hoc : ∀ {m : ℕ} (b e : Fin m → ℝ), wopen b e ⊆ warcs b e := fun b e =>
    iUnion_mono fun i => image_mono Ioo_subset_Icc_self
  have hmo : ∀ {m : ℕ} (b e : Fin m → ℝ), MeasurableSet (wopen b e) := fun b e =>
    MeasurableSet.iUnion fun i => (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  have hpt : ∀ {m : ℕ} (b e : Fin m → ℝ) (i : Fin m), b i ≤ e i →
      ((b i : ℝ) : 𝕋) ∈ warcs b e := fun b e i hle =>
    mem_iUnion.2 ⟨i, _, ⟨le_rfl, hle⟩, rfl⟩
  have big : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 1 < x + y →
      1 < ENNReal.ofReal x + ENNReal.ofReal y := fun x y hx hy hxy => by
    rw [← ENNReal.ofReal_add hx hy, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hxy
  have hab : a + b ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_add_eq_of_volume (hmo bA eA) (hmo bB eB)
      ((big a b ha0 hb0 h).trans_le (add_le_add (volume_wopen_ge hA) (volume_wopen_ge hB)))
      (-((bC ⟨0, hm₃⟩ : ℝ) : 𝕋))
    exact v3 ⟨_, ⟨x, hx, y, hoc _ _ hy, rfl⟩, _, hpt bC eC ⟨0, hm₃⟩ (hC.1 _), by beta_reduce; rw [hxy]; abel⟩
  have hac : a + c ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, z, hz, hxz⟩ := exists_add_eq_of_volume (hmo bA eA) (hmo bC eC)
      ((big a c ha0 hc0 h).trans_le (add_le_add (volume_wopen_ge hA) (volume_wopen_ge hC)))
      (-((bB ⟨0, hm₂⟩ : ℝ) : 𝕋))
    exact v3 ⟨_, ⟨x, hx, _, hpt bB eB ⟨0, hm₂⟩ (hB.1 _), rfl⟩, z, hoc _ _ hz, by
      beta_reduce; rw [add_right_comm, hxz]; abel⟩
  have hbc : b + c ≤ 1 := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, z, hz, hyz⟩ := exists_add_eq_of_volume (hmo bB eB) (hmo bC eC)
      ((big b c hb0 hc0 h).trans_le (add_le_add (volume_wopen_ge hB) (volume_wopen_ge hC)))
      (-((bA ⟨0, hm₁⟩ : ℝ) : 𝕋))
    exact v1 ⟨_, ⟨_, hpt bA eA ⟨0, hm₁⟩ (hA.1 _), y, hoc _ _ hy, rfl⟩, z, hz, by
      beta_reduce; rw [add_assoc, hyz]; abel⟩
  have m1 := min_le_left a (min b c)
  have m2 := (min_le_left b c).trans' (min_le_right a (min b c))
  have m3 := (min_le_right b c).trans' (min_le_right a (min b c))
  have hapos : 0 < a := by
    by_contra h; push Not at h; linarith
  have hbpos : 0 < b := by
    by_contra h; push Not at h; linarith
  have hcpos : 0 < c := by
    by_contra h; push Not at h; linarith
  exact ⟨⟨hapos, by linarith⟩, ⟨hbpos, by linarith⟩, ⟨hcpos, by linarith⟩⟩

/-- nonempty open sets of the circle are infinite -/
lemma open_infinite {U : Set 𝕋} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective w
  have hU' : IsOpen (((↑) : ℝ → 𝕋) ⁻¹' U) := hU.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU' t hw
  set ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hsub : ((↑) : ℝ → 𝕋) '' Ioo (t - ε') (t + ε') ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left ε (1 / 2)]
  refine Set.Infinite.mono hsub ((Set.Ioo_infinite (by linarith)).image ?_)
  intro a ha b hb hab
  exact coe_injOn_Ioc (t - 1 / 2) ⟨by linarith [ha.1, min_le_right ε (1 / 2)],
    by linarith [ha.2, min_le_right ε (1 / 2)]⟩ ⟨by linarith [hb.1, min_le_right ε (1 / 2)],
    by linarith [hb.2, min_le_right ε (1 / 2)]⟩ hab

theorem perturb {OA OC : Set 𝕋} (hOA : IsOpen OA) (hOC : IsOpen OC) {x z : 𝕋}
    (hx : x ∈ closure OA) (hz : z ∈ OC) (F G : Finset 𝕋) :
    ∃ x' ∈ OA, x' ∉ F ∧ x + z - x' ∈ OC ∧ x + z - x' ∉ G := by
  classical
  set V := (fun w : 𝕋 => x + z - w) ⁻¹' OC
  have hV : IsOpen V := hOC.preimage (by fun_prop)
  have hxV : x ∈ V := by show x + z - x ∈ OC; rwa [add_sub_cancel_left]
  have hne : (V ∩ OA).Nonempty := mem_closure_iff.1 hx V hV hxV
  have hinf := open_infinite (hV.inter hOA) hne
  obtain ⟨x', hx', hx'F⟩ := (hinf.diff ((F ∪ G.image fun g => x + z - g : Finset 𝕋).finite_toSet)).nonempty
  refine ⟨x', hx'.2, fun h => hx'F (by simp [h]), hx'.1, fun h => hx'F ?_⟩
  simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe]
  exact Or.inr ⟨_, h, by abel⟩

theorem _root_.Circle.ArcList.subset_closure_interiorSet {m : ℕ} (X : ArcList m) :
    X.toSet ⊆ closure X.interiorSet := by
  refine iUnion_subset fun i => ?_
  rw [← closure_Ioo (X.pos i).ne]
  exact (image_closure_subset_closure_image (AddCircle.continuous_mk' 1)).trans
    (closure_mono (subset_iUnion (fun i => ((↑) : ℝ → 𝕋) '' Ioo (X.b i) (X.e i)) i))

/-! ### Copies (from `P/Kneser/RectLeast.lean`, `P/Kneser/Bridge.lean`), kept off the Kneser chain -/

lemma exists_divisor_of_ne_top' {h : ℕ} (hh : 0 < h) (H : AddSubgroup (ZMod h)) (hH : H ≠ ⊤) :
    ∃ g : ℕ, 1 < g ∧ g ∣ h ∧ ∀ y ∈ H, g ∣ y.val := by
  have : NeZero h := ⟨hh.ne'⟩
  classical
  have hex : ∃ k, 0 < k ∧ ((k : ℕ) : ZMod h) ∈ H := ⟨h, hh, by simp [H.zero_mem]⟩
  set g := Nat.find hex with hg
  have hg0 : 0 < g := (Nat.find_spec hex).1
  have hgH : ((g : ℕ) : ZMod h) ∈ H := (Nat.find_spec hex).2
  have key : ∀ n : ℕ, ((n : ℕ) : ZMod h) ∈ H → g ∣ n := by
    intro n hn
    by_contra hnd
    have hr : 0 < n % g := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hrH : ((n % g : ℕ) : ZMod h) ∈ H := by
      have : ((n % g : ℕ) : ZMod h) = (n : ZMod h) - (n / g) • ((g : ℕ) : ZMod h) := by
        have := Nat.mod_add_div n g
        rw [nsmul_eq_mul, eq_sub_iff_add_eq, mul_comm, ← Nat.cast_mul, ← Nat.cast_add, this]
      rw [this]; exact H.sub_mem hn (H.nsmul_mem hgH _)
    exact Nat.find_min hex (Nat.mod_lt n hg0) ⟨hr, hrH⟩
  refine ⟨g, ?_, key h (by simp [H.zero_mem]), fun y hy => key _ (by rwa [ZMod.natCast_zmod_val])⟩
  by_contra hle
  have hg1 : g = 1 := by omega
  apply hH
  rw [eq_top_iff]
  intro y _
  rw [← ZMod.natCast_zmod_val y, ← nsmul_one]
  have h1 : ((1 : ℕ) : ZMod h) ∈ H := hg1 ▸ hgH
  exact H.nsmul_mem (by simpa using h1) _

/-- every point of `X` gives a label -/
lemma exists_label' {h : ℕ} (_hh : 0 < h) {X : Set 𝕋} {c u t : ℝ} (ht : (t : 𝕋) ∈ X)
    (hw : dil h X ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * c) (h * c + u)) :
    ∃ k : ℤ, h * t - h * c - k ∈ Icc 0 u := by
  obtain ⟨s, hs, hst⟩ := hw (dil_coe h ht)
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hst.symm
  refine ⟨k, ?_, ?_⟩ <;> linarith [hs.1, hs.2]

/-- dividing the multiplier by a common divisor of the label differences -/
lemma dil_div_window' {h g : ℕ} (hh : 0 < h) (hg : 0 < g) (hgh : g ∣ h) {X : Set 𝕋} {c u : ℝ}
    (hw : dil h X ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * c) (h * c + u)) (k₀ : ℤ)
    (hdiv : ∀ j ∈ labels h c u X, g ∣ (j - (k₀ : ZMod h)).val) :
    dil (h / g) X ⊆ ((↑) : ℝ → 𝕋) ''
      Icc ((h / g : ℕ) * (c + k₀ / h)) ((h / g : ℕ) * (c + k₀ / h) + u / g) := by
  have : NeZero h := ⟨hh.ne'⟩
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : ((h / g : ℕ) : ℝ) = h / g := Nat.cast_div hgh hgr.ne'
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ((t : ℝ) : 𝕋) ∈ X at hx
  obtain ⟨k, hk⟩ := exists_label' hh hx hw
  have hlab : ((k : ℤ) : ZMod h) ∈ labels h c u X := ⟨t, hx, k, rfl, hk⟩
  have hd := hdiv _ hlab
  rw [← Int.cast_sub] at hd
  have hd' : (g : ℤ) ∣ k - k₀ := by
    have h1 : (g : ℤ) ∣ (((k - k₀ : ℤ) : ZMod h).val : ℤ) := Int.natCast_dvd_natCast.2 hd
    rw [ZMod.val_intCast] at h1
    have h2 : (g : ℤ) ∣ (h : ℤ) := by exact_mod_cast hgh
    have := Int.emod_add_mul_ediv (k - k₀) h
    rw [← this]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  obtain ⟨q, hq⟩ := hd'
  have hqr : (k : ℝ) - k₀ = g * q := by exact_mod_cast hq
  refine ⟨(h / g : ℕ) * (c + k₀ / h) + (h * t - h * c - k) / g, ⟨?_, ?_⟩, ?_⟩
  · have := div_nonneg hk.1 hgr.le; linarith
  · have := div_le_div_of_nonneg_right hk.2 hgr.le; linarith
  · show _ = (h / g) • ((t : ℝ) : 𝕋)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    apply (coe_eq_coe_iff_int).2
    refine ⟨-q, ?_⟩
    rw [hn]
    have hk0 : (k₀ : ℝ) = k - g * q := by linarith
    rw [hk0]; push_cast; field_simp; ring

lemma _root_.CirclePlan.arc_measurableSet'' (c ℓ : ℝ) : MeasurableSet (CirclePlan.arc 1 c ℓ) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet

lemma _root_.Circle.ArcList.disjoint_arcs' {m : ℕ} (X : ArcList m) {i j : Fin m} (hij : i < j) :
    Disjoint (((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) (((↑) : ℝ → 𝕋) '' Icc (X.b j) (X.e j)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 hxy
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 := X.ordered i j hij
  have h2 := X.wrap i j
  have hk1 : (k : ℝ) < 0 := by rw [hk]; linarith [hx.2, hy.1]
  have hk2 : (-1 : ℝ) < k := by rw [hk]; linarith [hx.1, hy.2]
  have : k < (0 : ℤ) := by exact_mod_cast hk1
  have : (-1 : ℤ) < k := by exact_mod_cast hk2
  omega

lemma _root_.Circle.ArcList.volume_toSet' {m : ℕ} (X : ArcList m) : volume X.toSet = ENNReal.ofReal X.mass := by
  have hd : Pairwise (Function.onFun Disjoint fun i => ((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) :=
    fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact X.disjoint_arcs' h
      · exact (X.disjoint_arcs' h).symm
  have hm : ∀ i, MeasurableSet (((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i)) := fun i => by
    have := CirclePlan.arc_measurableSet'' (X.b i) (X.e i - X.b i)
    simpa [CirclePlan.arc] using this
  rw [ArcList.toSet, measure_iUnion hd hm, tsum_fintype, ArcList.mass,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 (X.pos i).le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := CirclePlan.volume_arc (N := 1) (X.b i) (X.e i - X.b i) (X.width_pos i).le
    (by linarith [X.wrap i i])
  simpa [CirclePlan.arc] using this

lemma volume_image_Icc_le' {q δ : ℝ} (hδ0 : 0 ≤ δ) :
    volume (((↑) : ℝ → 𝕋) '' Icc q (q + δ)) ≤ ENNReal.ofReal δ := by
  rcases lt_or_ge δ 1 with h | h
  · exact volume_image_Icc_le hδ0 h
  · calc volume (((↑) : ℝ → 𝕋) '' Icc q (q + δ)) ≤ volume (univ : Set 𝕋) := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [AddCircle.measure_univ]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h

theorem labels_top {m₁ m₂ : ℕ} (X : ArcList m₁) (Y : ArcList m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {h : ℕ} (hh : 0 < h) {cA cB u v : ℝ} (hu : u < 2 * X.mass) (hv : v < 2 * Y.mass)
    (hwA : dil h X.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cA) (h * cA + u))
    (hwB : dil h Y.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cB) (h * cB + v)) :
    AddSubgroup.closure
      ({x | ∃ j ∈ labels h cA u X.toSet, ∃ j' ∈ labels h cA u X.toSet, x = j - j'} ∪
       {x | ∃ j ∈ labels h cB v Y.toSet, ∃ j' ∈ labels h cB v Y.toSet, x = j - j'}) = ⊤ := by
  classical
  by_contra hH
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨g, hg1, hgh, hgH⟩ := exists_divisor_of_ne_top' hh _ hH
  have hx0 : ((X.b ⟨0, hm₁⟩ : ℝ) : 𝕋) ∈ X.toSet :=
    mem_iUnion.2 ⟨_, _, ⟨le_rfl, (X.pos _).le⟩, rfl⟩
  obtain ⟨k₀, hk₀⟩ := exists_label' hh hx0 hwA
  have hdiv : ∀ j ∈ labels h cA u X.toSet, g ∣ (j - (k₀ : ZMod h)).val := fun j hj =>
    hgH _ (AddSubgroup.subset_closure (Or.inl ⟨j, hj, _, ⟨_, hx0, k₀, rfl, hk₀⟩, rfl⟩))
  have hw' := dil_div_window' hh (by omega) hgh hwA k₀ hdiv
  have hu0 : 0 ≤ u := hk₀.1.trans hk₀.2
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg1
  set h' := h / g
  set S := ((↑) : ℝ → 𝕋) '' Icc ((h' : ℝ) * (cA + k₀ / h)) ((h' : ℝ) * (cA + k₀ / h) + u / g)
  have hmp : MeasurePreserving (fun y : 𝕋 => h' • y) volume volume := by
    rcases Nat.lt_or_ge 1 h' with h1 | h1
    · exact (AddCircle.ergodic_nsmul h1).toMeasurePreserving
    · have hpos : 0 < h' := Nat.div_pos (Nat.le_of_dvd hh hgh) (by omega)
      have : h' = 1 := by omega
      rw [this]
      simp only [one_nsmul]
      exact MeasurePreserving.id volume
  have hSm : MeasurableSet S := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  have hvol : volume X.toSet ≤ ENNReal.ofReal (u / g) :=
    calc volume X.toSet ≤ volume ((fun y : 𝕋 => h' • y) ⁻¹' S) :=
          measure_mono fun x hx => hw' ⟨x, hx, rfl⟩
      _ = volume S := hmp.measure_preimage hSm.nullMeasurableSet
      _ ≤ ENNReal.ofReal (u / g) := volume_image_Icc_le' (by positivity)
  rw [X.volume_toSet', ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have : u / g ≤ u / 2 := div_le_div_of_nonneg_left hu0 (by norm_num) hgr
  linarith

theorem exists_posPart {m : ℕ} (b e : Fin m → ℝ) (hw : WeakArr b e)
    (hpos : 0 < ∑ i, (e i - b i)) (hlt : ∑ i, (e i - b i) < 1) :
    ∃ (m' : ℕ) (X : ArcList m'), 0 < m' ∧ m' ≤ m ∧ (¬ StrictArr b e → m' < m) ∧
      warcs b e = X.toSet ∪ ↑(wpts b e) ∧ X.mass = ∑ i, (e i - b i) ∧
      X.interiorSet ⊆ wopen b e ∪ ↑(wends b e) := by
  classical
  obtain ⟨hle, hord, hwrap⟩ := hw
  set I := Finset.univ.filter (fun i => b i < e i)
  set Ap := ⋃ i ∈ I, ((↑) : ℝ → 𝕋) '' Icc (b i) (e i)
  have hsumI : ∑ i ∈ I, (e i - b i) = ∑ i, (e i - b i) := by
    rw [Finset.sum_filter_of_ne]
    intro i _ hne
    exact lt_of_le_of_ne (hle i) (fun h => hne (by rw [h, sub_self]))
  have hvAp : volume Ap ≤ ENNReal.ofReal (∑ i, (e i - b i)) := by
    calc volume Ap ≤ ∑ i ∈ I, volume (((↑) : ℝ → 𝕋) '' Icc (b i) (e i)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ I, ENNReal.ofReal (e i - b i) := Finset.sum_le_sum fun i _ => by
          have := volume_image_Icc_le' (q := b i) (sub_nonneg.2 (hle i))
          rwa [add_sub_cancel] at this
      _ = ENNReal.ofReal (∑ i, (e i - b i)) := by
          rw [← hsumI, ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (hle i)]
  have hwAp : wopen b e ⊆ Ap := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.1.trans ht.2⟩)
      ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have hvAp' : volume Ap = ENNReal.ofReal (∑ i, (e i - b i)) :=
    le_antisymm hvAp ((volume_wopen_ge ⟨hle, hord, hwrap⟩).trans (measure_mono hwAp))
  obtain ⟨x, hx⟩ : ∃ x : 𝕋, x ∉ Ap := by
    by_contra hc
    push Not at hc
    have : volume (univ : Set 𝕋) ≤ volume Ap := measure_mono fun x _ => hc x
    rw [hvAp', AddCircle.measure_univ, ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
    linarith
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hk : ∀ i, ∃ k : ℤ, i ∈ I → x₀ < b i + k ∧ e i + k < x₀ + 1 := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨k, hk⟩ := exists_lift (p := b i) (q := e i) (x₀ := x₀)
        fun h => hx (mem_biUnion hi h)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hk
  set y : Fin m → ℝ × ℝ := fun i => (b i + k i, e i + k i)
  have hyimg : ∀ i, ((↑) : ℝ → 𝕋) '' Icc (y i).1 (y i).2 = ((↑) : ℝ → 𝕋) '' Icc (b i) (e i) :=
    fun i => image_Icc_add_int _ _ (k i)
  have hIpos : ∀ i ∈ I, b i < e i := fun i hi => (Finset.mem_filter.1 hi).2
  set s := I.image y
  have hs : ∀ z ∈ s, z.1 ≤ z.2 := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    show b i + k i ≤ e i + k i; linarith [hle i]
  have hspos : ∀ z ∈ s, z.1 < z.2 := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    show b i + k i < e i + k i; linarith [hIpos i hi]
  have hswin : ∀ z ∈ s, x₀ < z.1 ∧ z.2 < x₀ + 1 := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz; exact hk i hi
  obtain ⟨R, hR⟩ := exists_merged s hs
  have hRwin : ∀ z ∈ R, x₀ < z.1 ∧ z.2 < x₀ + 1 := by
    intro z hz
    constructor
    · have h1 : z.1 ∈ ⋃ w ∈ R, Icc w.1 w.2 := mem_iUnion₂.2 ⟨z, hz, le_rfl, hR.le z hz⟩
      rw [hR.union] at h1
      obtain ⟨w, hw, hw1⟩ := mem_iUnion₂.1 h1
      linarith [(hswin w hw).1, hw1.1]
    · obtain ⟨w, hw, hwz⟩ := hR.right z hz
      linarith [(hswin w hw).2]
  have hRpos : ∀ z ∈ R, z.1 < z.2 := by
    intro z hz
    have h1 : z.1 ∈ ⋃ w ∈ R, Icc w.1 w.2 := mem_iUnion₂.2 ⟨z, hz, le_rfl, hR.le z hz⟩
    rw [hR.union] at h1
    obtain ⟨w, hw, hw1⟩ := mem_iUnion₂.1 h1
    obtain ⟨c1, c2, c3⟩ := hR.cov_spec hw
    have := hR.eq_of_mem c1 hz (t := z.1) ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
      ⟨le_rfl, hR.le z hz⟩
    rw [this] at c2 c3
    linarith [hspos w hw, hw1.1, hw1.2]
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_pos_le (ι := R × R)
    (fun z => if z.1.1.2 < z.2.1.1 then z.2.1.1 - z.1.1.2 else z.1.1.1 - z.2.1.2)
    (fun z => z.1 ≠ z.2) (by
      rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ huw
      have hne : u ≠ w := fun h => huw (by simp only [h])
      show 0 < (if u.2 < w.1 then w.1 - u.2 else u.1 - w.2)
      split_ifs with h
      · linarith
      · rcases hR.sep u hu w hw hne with h' | h'
        · exact absurd h' h
        · linarith)
  have hRsep : ∀ u ∈ R, ∀ w ∈ R, u ≠ w → u.2 + δ₁ < w.1 ∨ w.2 + δ₁ < u.1 := by
    intro u hu w hw huw
    have := hδ₁' ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ (fun h => huw (congrArg Subtype.val h))
    simp only at this
    split_ifs at this with h
    · left; linarith
    · right; linarith
  have hIne : I.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [← hsumI, hc, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨i₀, hi₀⟩ := hIne
  have hRne : R.Nonempty := by
    obtain ⟨z, hz, -⟩ := hR.cover _ (Finset.mem_image_of_mem y hi₀)
    exact ⟨z, hz⟩
  obtain ⟨l, E, hE⟩ := exists_sorted R hRne δ₁ hR.le hRsep hδ₁
  have hRcard : R.card = l + 1 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr E, Fintype.card_fin]
  have hsI : s.card ≤ I.card := Finset.card_image_le
  have hIm : I.card ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => b i < e i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  let X : ArcList (l + 1) :=
    { b := fun q => (E q).1.1, e := fun q => (E q).1.2
      pos := fun q => hRpos _ (E q).2
      ordered := fun q q' h => by linarith [hE q q' h]
      wrap := fun q q' => by linarith [(hRwin _ (E q).2).1, (hRwin _ (E q').2).2] }
  have hXset : X.toSet = Ap := by
    show (⋃ q, ((↑) : ℝ → 𝕋) '' Icc (E q).1.1 (E q).1.2) = _
    rw [E.surjective.iUnion_comp (fun z : R => ((↑) : ℝ → 𝕋) '' Icc z.1.1 z.1.2)]
    have h1 : (⋃ z : R, ((↑) : ℝ → 𝕋) '' Icc z.1.1 z.1.2) =
        ((↑) : ℝ → 𝕋) '' ⋃ z ∈ R, Icc z.1 z.2 := by
      rw [image_iUnion₂]; ext w; simp only [mem_iUnion, Subtype.exists, exists_prop]
    rw [h1, hR.union, image_iUnion₂, Finset.set_biUnion_finset_image]
    exact iUnion₂_congr fun i _ => hyimg i
  have hcount : l + 1 ≤ m := by rw [← hRcard]; exact hR.card_le.trans (hsI.trans hIm)
  refine ⟨l + 1, X, Nat.succ_pos l, hcount, fun hns => ?_, ?_, ?_, ?_⟩
  · -- a degenerate list loses an arc
    rw [← hRcard]
    have hlt_I : ∀ i, i ∉ I → I.card < m := fun i hi => by
      have : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
        fun h => hi (h ▸ Finset.mem_univ i)⟩
      have := Finset.card_lt_card this
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have htouch : ∀ i ∈ I, ∀ i' ∈ I, y i ≠ y i' → ∀ t, t ∈ Icc (y i).1 (y i).2 →
        t ∈ Icc (y i').1 (y i').2 → R.card < m := fun i hi i' hi' hne t ht ht' =>
      (hR.card_lt (Finset.mem_image_of_mem y hi) (Finset.mem_image_of_mem y hi') hne ht ht').trans_le
        (hsI.trans hIm)
    unfold StrictArr at hns
    push Not at hns
    have hns' : (∃ i, e i ≤ b i) ∨ (∃ i i', i < i' ∧ b i' ≤ e i) ∨ (∃ i i', b i + 1 ≤ e i') := by
      by_cases c1 : ∀ i, b i < e i
      · by_cases c2 : ∀ i i', i < i' → e i < b i'
        · exact Or.inr (Or.inr (hns c1 c2))
        · push Not at c2; exact Or.inr (Or.inl c2)
      · push Not at c1; exact Or.inl c1
    rcases hns' with ⟨i, hi⟩ | ⟨i, i', hii', hi⟩ | ⟨i, i', hi⟩
    · exact hR.card_le.trans_lt (hsI.trans_lt (hlt_I i (fun h => absurd (hIpos i h) (not_lt.2 hi))))
    · have heq : e i = b i' := le_antisymm (hord i i' hii') hi
      by_cases hiI : i ∈ I
      · by_cases hi'I : i' ∈ I
        · have hmi := Finset.mem_image_of_mem y hiI
          have hmi' := Finset.mem_image_of_mem y hi'I
          have hpt : (y i).2 = (y i').1 := coe_injOn_Ioc x₀
            ⟨(hswin _ hmi).1.trans (hspos _ hmi), (hswin _ hmi).2.le⟩
            ⟨(hswin _ hmi').1, ((hspos _ hmi').trans (hswin _ hmi').2).le⟩
            (by show ((e i + k i : ℝ) : 𝕋) = ((b i' + k i' : ℝ) : 𝕋)
                rw [heq, coe_eq_coe_iff_int]
                exact ⟨k i - k i', by push_cast; ring⟩)
          have hne : y i ≠ y i' := by
            intro h
            have h1 := hspos _ hmi'
            rw [← h] at hpt h1
            linarith
          exact htouch i hiI i' hi'I hne (y i).2 ⟨hs _ hmi, le_rfl⟩
            ⟨by rw [hpt], by rw [hpt]; exact hs _ hmi'⟩
        · exact hR.card_le.trans_lt (hsI.trans_lt (hlt_I i' hi'I))
      · exact hR.card_le.trans_lt (hsI.trans_lt (hlt_I i hiI))
    · have heq : e i' = b i + 1 := le_antisymm (hwrap i i') hi
      by_cases hii : i = i'
      · subst hii
        have h1 : e i - b i ≤ ∑ j, (e j - b j) :=
          Finset.single_le_sum (f := fun j => e j - b j) (fun j _ => sub_nonneg.2 (hle j))
            (Finset.mem_univ i)
        linarith
      by_cases hiI : i ∈ I
      · by_cases hi'I : i' ∈ I
        · have hmi := Finset.mem_image_of_mem y hiI
          have hmi' := Finset.mem_image_of_mem y hi'I
          have hpt : (y i').2 = (y i).1 := coe_injOn_Ioc x₀
            ⟨(hswin _ hmi').1.trans (hspos _ hmi'), (hswin _ hmi').2.le⟩
            ⟨(hswin _ hmi).1, ((hspos _ hmi).trans (hswin _ hmi).2).le⟩
            (by show ((e i' + k i' : ℝ) : 𝕋) = ((b i + k i : ℝ) : 𝕋)
                rw [heq, coe_eq_coe_iff_int]
                exact ⟨k i' - k i + 1, by push_cast; ring⟩)
          have hne : y i ≠ y i' := by
            intro h
            have h1 := hspos _ hmi
            rw [h] at hpt h1
            linarith
          exact htouch i hiI i' hi'I hne (y i).1 ⟨le_rfl, hs _ hmi⟩
            ⟨by rw [← hpt]; exact hs _ hmi', by rw [← hpt]⟩
        · exact hR.card_le.trans_lt (hsI.trans_lt (hlt_I i' hi'I))
      · exact hR.card_le.trans_lt (hsI.trans_lt (hlt_I i hiI))
  · -- the list is the positive part plus the isolated points
    rw [hXset]
    ext w
    simp only [warcs, mem_iUnion, mem_union, Finset.coe_image, Finset.coe_filter, mem_image,
      Finset.mem_univ, true_and, Ap, wpts, Finset.mem_coe, Finset.mem_filter, I, exists_prop]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      by_cases hi : b i < e i
      · exact Or.inl ⟨i, hi, t, ht, rfl⟩
      · have hbe : b i = e i := le_antisymm (hle i) (not_lt.1 hi)
        have : t = b i := le_antisymm (hbe ▸ ht.2) ht.1
        exact Or.inr ⟨i, hbe, by rw [this]⟩
    · rintro (⟨i, -, t, ht, rfl⟩ | ⟨i, hbe, rfl⟩)
      · exact ⟨i, t, ht, rfl⟩
      · exact ⟨i, b i, ⟨le_rfl, hle i⟩, rfl⟩
  · -- the mass
    have hv := X.volume_toSet'
    rw [hXset, hvAp'] at hv
    exact ((ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun q _ => (sub_pos.2 (X.pos q)).le)
      (Finset.sum_nonneg fun i _ => sub_nonneg.2 (hle i))).1 hv.symm)
  · -- the open arcs
    show (⋃ q, ((↑) : ℝ → 𝕋) '' Ioo (E q).1.1 (E q).1.2) ⊆ _
    refine iUnion_subset fun q => ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 : t ∈ ⋃ z ∈ R, Icc z.1 z.2 := mem_iUnion₂.2 ⟨_, (E q).2, Ioo_subset_Icc_self ht⟩
    rw [hR.union, Finset.set_biUnion_finset_image] at h1
    obtain ⟨i, -, hti⟩ := mem_iUnion₂.1 h1
    rcases eq_or_lt_of_le hti.1 with h | h
    · right
      simp only [wends, Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe,
        Finset.mem_univ, true_and]
      refine Or.inl ⟨i, ?_⟩
      rw [← h]
      show ((b i : ℝ) : 𝕋) = ((b i + k i : ℝ) : 𝕋)
      rw [coe_eq_coe_iff_int]; exact ⟨-k i, by push_cast; ring⟩
    rcases eq_or_lt_of_le hti.2 with h' | h'
    · right
      simp only [wends, Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe,
        Finset.mem_univ, true_and]
      refine Or.inr ⟨i, ?_⟩
      rw [h']
      show ((e i : ℝ) : 𝕋) = ((e i + k i : ℝ) : 𝕋)
      rw [coe_eq_coe_iff_int]; exact ⟨-k i, by push_cast; ring⟩
    · left
      refine mem_iUnion.2 ⟨i, t - k i, ⟨?_, ?_⟩, ?_⟩
      · have : b i + k i < t := h; linarith
      · have : t < e i + k i := h'; linarith
      · rw [coe_eq_coe_iff_int]; exact ⟨-k i, by push_cast; ring⟩

end Reduction
