import P.Bridge.Windows.ArcCount

/-!
# Arithmetic of closed arcs on `ℝ/ℤ` (infrastructure for 4.3 "One full band", w5 Step C4)

Arcs are `CirclePlan.arc 1 b L = coe '' [b, b + L]`. Everything is reduced to `Int.fract`:

* `mem_arc_iff`: `(t : 𝕋) ∈ arc b L ↔ fract (t − b) ≤ L` (`0 ≤ L`);
* `arc_congr`, `arc_add_arc`, `neg_arc`, `coe_add_arc`;
* `fract_add_le_of_arc_subset`: `arc e L ⊆ arc w N` (`N < 1`) gives `fract (e − w) + L ≤ N`;
* `disjoint_arcs`, `arc_subset_or` (a connected set in two disjoint closed arcs lies in one);
* `arc_structure`: a closed `S = K + arc c ℓ` of volume `3ℓ` with a component longer than `ℓ` is one
  arc of length `3ℓ` or two separated arcs of lengths `≥ ℓ` (w5 "One full band", first paragraph);
* `closure_compl_one`, `closure_compl_two`: the closed gaps of one or two arcs.
-/

open Set MeasureTheory Topology
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

/-! ### Integers and fractional parts -/

lemma int_eq_of_abs_lt {k m : ℤ} (h : |(k : ℝ) - m| < 1) : k = m := by
  have h' : |((k - m : ℤ) : ℝ)| < 1 := by push_cast; exact h
  rw [← Int.cast_abs] at h'
  have : |k - m| < 1 := by exact_mod_cast h'
  have := abs_lt.1 this
  omega

lemma fract_eq_of {x y : ℝ} (n : ℤ) (h : x = n + y) (h0 : 0 ≤ y) (h1 : y < 1) :
    Int.fract x = y :=
  Int.fract_eq_iff.2 ⟨h0, h1, n, by rw [h]; ring⟩

lemma coe_eq_coe_iff (s t : ℝ) : (s : 𝕋) = t ↔ ∃ n : ℤ, s - t = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩

lemma coe_fract_sub (t b : ℝ) : ((b + Int.fract (t - b) : ℝ) : 𝕋) = t := by
  rw [coe_eq_coe_iff]
  exact ⟨-⌊t - b⌋, by rw [Int.fract]; push_cast; ring⟩

/-! ### Membership -/

theorem mem_arc_iff {t b L : ℝ} (hL : 0 ≤ L) : (t : 𝕋) ∈ arc b L ↔ Int.fract (t - b) ≤ L := by
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, hs⟩
    obtain ⟨n, hn⟩ := (coe_eq_coe_iff t s).1 hs.symm
    have : t - b = (s - b) + n := by linarith
    rw [this, Int.fract_add_intCast]
    have h0 : 0 ≤ s - b := by linarith
    have : Int.fract (s - b) ≤ s - b := by
      rw [Int.fract]; have := Int.floor_nonneg.2 h0; have : (0:ℝ) ≤ ⌊s - b⌋ := by exact_mod_cast this
      linarith
    linarith
  · intro h
    exact ⟨b + Int.fract (t - b), ⟨by linarith [Int.fract_nonneg (t - b)], by linarith⟩,
      coe_fract_sub t b⟩

lemma arc_ext {A B : Set 𝕋} (h : ∀ t : ℝ, (t : 𝕋) ∈ A ↔ (t : 𝕋) ∈ B) : A = B := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h t

lemma arc_congr {b b' L : ℝ} (hL : 0 ≤ L) (h : (b : 𝕋) = b') : arc b L = arc b' L := by
  obtain ⟨n, hn⟩ := (coe_eq_coe_iff b b').1 h
  apply arc_ext
  intro t
  rw [mem_arc_iff hL, mem_arc_iff hL]
  have : t - b = (t - b') + (-n : ℤ) := by push_cast; linarith
  rw [this, Int.fract_add_intCast]

lemma arc_add_one {b L : ℝ} (hL : 0 ≤ L) : arc (b + 1) L = arc b L :=
  arc_congr hL ((coe_eq_coe_iff _ _).2 ⟨1, by push_cast; ring⟩)

lemma arc_sub_one {b L : ℝ} (hL : 0 ≤ L) : arc (b - 1) L = arc b L :=
  arc_congr hL ((coe_eq_coe_iff _ _).2 ⟨-1, by push_cast; ring⟩)

lemma mem_arc_self (b L : ℝ) (hL : 0 ≤ L) : ((b : ℝ) : 𝕋) ∈ arc b L :=
  ⟨b, ⟨le_rfl, by linarith⟩, rfl⟩

lemma isClosed_arc (b L : ℝ) : IsClosed (arc b L) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed

lemma isPreconnected_arc (b L : ℝ) : IsPreconnected (arc b L) :=
  isPreconnected_Icc.image _ (AddCircle.continuous_mk' 1).continuousOn

lemma volume_arc' (b L : ℝ) (h0 : 0 ≤ L) (h1 : L < 1) : volume (arc b L) = ENNReal.ofReal L := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact CirclePlan.volume_arc b L h0 h1

/-! ### Sums, negatives, translates -/

theorem arc_add_arc (b L b' L' : ℝ) (hL : 0 ≤ L) (hL' : 0 ≤ L') :
    arc b L + arc b' L' = arc (b + b') (L + L') := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, ⟨h1, h2⟩, rfl⟩, _, ⟨s', ⟨h1', h2'⟩, rfl⟩, rfl⟩
    exact ⟨s + s', ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_add]⟩
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨((b + min L (t - b - b') : ℝ) : 𝕋), ⟨_, ⟨?_, ?_⟩, rfl⟩,
      ((t - b - min L (t - b - b') : ℝ) : 𝕋), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have : 0 ≤ min L (t - b - b') := le_min hL (by linarith)
      linarith
    · linarith [min_le_left L (t - b - b')]
    · rcases min_cases L (t - b - b') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    · rcases min_cases L (t - b - b') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    · show ((b + min L (t - b - b') : ℝ) : 𝕋) + ((t - b - min L (t - b - b') : ℝ) : 𝕋) = t
      rw [← AddCircle.coe_add]; congr 1; ring

theorem neg_arc (b L : ℝ) : -arc b L = arc (-b - L) L := by
  ext x
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, hs⟩
    refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_neg, hs, neg_neg]
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨-s, ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_neg]⟩

theorem coe_add_arc (u b L : ℝ) : {(u : 𝕋)} + arc b L = arc (u + b) L := by
  ext x
  constructor
  · rintro ⟨_, rfl, _, ⟨s, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨u + s, ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_add]⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, rfl, _, ⟨s - u, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    show (u : 𝕋) + ((s - u : ℝ) : 𝕋) = s
    rw [← AddCircle.coe_add]; ring_nf

lemma add_mem_arc_iff {u t b L : ℝ} (hL : 0 ≤ L) :
    ((u : 𝕋) + t) ∈ arc b L ↔ (t : 𝕋) ∈ arc (b - u) L := by
  rw [← AddCircle.coe_add, mem_arc_iff hL, mem_arc_iff hL]
  congr! 2; ring

/-! ### Inclusions of arcs -/

/-- **An arc inside an arc of length `N < 1`**: `fract (e − w) + L ≤ N`. -/
theorem fract_add_le_of_arc_subset {e L w N : ℝ} (hL : 0 ≤ L) (hN0 : 0 ≤ N) (hN : N < 1)
    (h : arc e L ⊆ arc w N) : Int.fract (e - w) + L ≤ N := by
  set u := Int.fract (e - w) with hu
  have hu0 : u ≤ N := (mem_arc_iff hN0).1 (h (mem_arc_self e L hL))
  by_contra hcon
  push Not at hcon
  set δ := min (u + L - N) (1 - N) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min (by linarith) (by linarith))
  have hδ1 : δ < u + L - N := by
    have := min_le_left (u + L - N) (1 - N); rw [hδ]; linarith
  have hδ2 : δ < 1 - N := by
    have := min_le_right (u + L - N) (1 - N); rw [hδ]; linarith
  set τ := N - u + δ
  have hmem : ((e + τ : ℝ) : 𝕋) ∈ arc e L := ⟨e + τ, ⟨by linarith, by linarith⟩, rfl⟩
  have := (mem_arc_iff hN0).1 (h hmem)
  have hf : Int.fract (e + τ - w) = N + δ := by
    apply fract_eq_of ⌊e - w⌋ _ (by linarith [Int.fract_nonneg (e - w)]) (by linarith)
    have := Int.floor_add_fract (e - w)
    simp only [τ]; rw [← hu] at this; linarith
  linarith

/-- A translate `y + arc c ℓ` inside `arc w N` puts `y` in `arc (w − c) (N − ℓ)`. -/
theorem mem_arc_of_add_subset {y c ℓ w N : ℝ} (hℓ : 0 ≤ ℓ) (hN : N < 1) (hℓN : ℓ ≤ N)
    (h : {(y : 𝕋)} + arc c ℓ ⊆ arc w N) : (y : 𝕋) ∈ arc (w - c) (N - ℓ) := by
  rw [coe_add_arc] at h
  have := fract_add_le_of_arc_subset hℓ (by linarith) hN h
  rw [mem_arc_iff (by linarith)]
  rw [show y - (w - c) = y + c - w by ring]
  linarith

/-- Equal lengths: equal arcs. -/
theorem arc_eq_of_subset {e w N : ℝ} (hN0 : 0 ≤ N) (hN : N < 1) (h : arc e N ⊆ arc w N) :
    arc e N = arc w N := by
  have := fract_add_le_of_arc_subset hN0 hN0 hN h
  have h0 : Int.fract (e - w) = 0 := le_antisymm (by linarith) (Int.fract_nonneg _)
  apply arc_congr hN0
  rw [coe_eq_coe_iff]
  refine ⟨⌊e - w⌋, ?_⟩
  have := Int.floor_add_fract (e - w)
  rw [h0] at this; linarith

/-- Two arcs in cyclic order with positive gaps are disjoint. -/
theorem disjoint_arcs {b₁ M₁ b₂ M₂ : ℝ} (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂) (h12 : b₁ + M₁ < b₂)
    (h21 : b₂ + M₂ < b₁ + 1) : Disjoint (arc b₁ M₁) (arc b₂ M₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e1 := (mem_arc_iff h₁).1 hx1
  have e2 := (mem_arc_iff h₂).1 hx2
  have f1 := Int.floor_add_fract (t - b₁)
  have f2 := Int.floor_add_fract (t - b₂)
  have g1 := Int.fract_nonneg (t - b₁)
  have g2 := Int.fract_nonneg (t - b₂)
  have hk : (⌊t - b₁⌋ - ⌊t - b₂⌋ : ℤ) = 0 := by
    have h1 : (0 : ℝ) < ((⌊t - b₁⌋ - ⌊t - b₂⌋ : ℤ) : ℝ) := by push_cast; linarith
    have h2 : ((⌊t - b₁⌋ - ⌊t - b₂⌋ : ℤ) : ℝ) < 1 := by push_cast; linarith
    have := int_eq_of_abs_lt (k := ⌊t - b₁⌋ - ⌊t - b₂⌋) (m := 1)
      (by rw [abs_lt]; push_cast at h1 h2 ⊢; constructor <;> linarith)
    rw [this] at h2; norm_num at h2
  have : (⌊t - b₁⌋ : ℝ) = ⌊t - b₂⌋ := by exact_mod_cast (sub_eq_zero.1 hk)
  linarith

/-- A preconnected set inside the union of two disjoint closed sets lies in one of them. -/
theorem subset_or_of_closed {X : Type*} [TopologicalSpace X] {s u v : Set X}
    (hs : IsPreconnected s) (hu : IsClosed u) (hv : IsClosed v) (huv : Disjoint u v)
    (h : s ⊆ u ∪ v) : s ⊆ u ∨ s ⊆ v := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hs u v hu hv h
    (by rw [huv.inter_eq, inter_empty]) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

/-! ### Structure: one arc or two arcs -/

lemma arc_eq_image (b c : ℝ) : ((↑) : ℝ → 𝕋) '' Icc b c = arc b (c - b) := by
  simp only [CirclePlan.arc, add_sub_cancel]

/-- A set of volume `< 1` misses a point. -/
lemma exists_not_mem {S : Set 𝕋} (hvol : volume S < 1) : ∃ a : ℝ, (a : 𝕋) ∉ S := by
  by_contra h
  push Not at h
  have : S = univ := by
    ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simpa using h t
  rw [this] at hvol
  simp [AddCircle.measure_univ] at hvol

/-- Every point of `K + arc c ℓ` lies on an arc of length `ℓ` inside it. -/
lemma arcs_of_sum (K : Set 𝕋) (c ℓ : ℝ) :
    ∀ x ∈ K + arc c ℓ, ∃ c', x ∈ CirclePlan.arc 1 c' ℓ ∧ CirclePlan.arc 1 c' ℓ ⊆ K + arc c ℓ := by
  rintro _ ⟨k, hk, _, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨κ, rfl⟩ := QuotientAddGroup.mk_surjective k
  refine ⟨κ + c, ⟨κ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
    show ((κ + s : ℝ) : 𝕋) = (κ : 𝕋) + (s : 𝕋); rw [AddCircle.coe_add]⟩, ?_⟩
  rw [← coe_add_arc]
  exact Set.add_subset_add_right (Set.singleton_subset_iff.2 hk)

/-- **One arc or two arcs** (w5 "One full band": the components of `𝕋 ∖ int W = K_Y + X`). -/
theorem arc_structure {S K : Set 𝕋} (hS : IsClosed S) {c ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ3 : 3 * ℓ < 1)
    (hSK : S = K + arc c ℓ) (hvol : volume S = ENNReal.ofReal (3 * ℓ)) {x₀ : 𝕋} (hx₀ : x₀ ∈ S)
    (hbig : ENNReal.ofReal ℓ < volume (connectedComponentIn S x₀)) :
    (∃ b, S = arc b (3 * ℓ)) ∨ ∃ b₁ M₁ b₂ M₂ : ℝ, ℓ ≤ M₁ ∧ ℓ ≤ M₂ ∧ M₁ + M₂ = 3 * ℓ ∧
      b₁ + M₁ < b₂ ∧ b₂ + M₂ < b₁ + 1 ∧ S = arc b₁ M₁ ∪ arc b₂ M₂ := by
  have harc : ∀ x ∈ S, ∃ c', x ∈ CirclePlan.arc 1 c' ℓ ∧ CirclePlan.arc 1 c' ℓ ⊆ S := by
    rw [hSK]; exact arcs_of_sum K c ℓ
  obtain ⟨a, ha⟩ := exists_not_mem (S := S) (by
    rw [hvol]; exact ENNReal.ofReal_lt_one.2 hℓ3)
  have hℓ1 : ℓ < 1 := by linarith
  have hvol' : volume S ≤ ENNReal.ofReal (3 * ℓ) := hvol.le
  obtain ⟨b, c₁, hab, hbc, hca, hC₁⟩ := component_eq_arc hS a ha hx₀
  rw [arc_eq_image] at hC₁
  have vC₁ : volume (connectedComponentIn S x₀) = ENNReal.ofReal (c₁ - b) := by
    rw [hC₁]; exact volume_arc' b _ (by linarith) (by linarith)
  by_cases hall : ∀ z ∈ S, z ∈ connectedComponentIn S x₀
  · left
    have hSC : S = connectedComponentIn S x₀ :=
      Subset.antisymm hall (connectedComponentIn_subset S x₀)
    have : c₁ - b = 3 * ℓ := by
      have h := hvol; rw [hSC, vC₁] at h
      exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).1 h
    exact ⟨b, by rw [hSC, hC₁, this]⟩
  · right
    push Not at hall
    obtain ⟨y, hy, hyC⟩ := hall
    obtain ⟨b', c₂, hab', hbc', hca', hC₂⟩ := component_eq_arc hS a ha hy
    rw [arc_eq_image] at hC₂
    have vC₂ : volume (connectedComponentIn S y) = ENNReal.ofReal (c₂ - b') := by
      rw [hC₂]; exact volume_arc' b' _ (by linarith) (by linarith)
    have hdisj := disjoint_components hyC
    have hord : c₁ < b' ∨ c₂ < b := by
      by_contra hcon
      push Not at hcon
      have hs1 : ((max b b' : ℝ) : 𝕋) ∈ connectedComponentIn S x₀ := by
        rw [hC₁, ← arc_eq_image]
        exact ⟨max b b', ⟨le_max_left _ _, max_le hbc hcon.1⟩, rfl⟩
      have hs2 : ((max b b' : ℝ) : 𝕋) ∈ connectedComponentIn S y := by
        rw [hC₂, ← arc_eq_image]
        exact ⟨max b b', ⟨le_max_right _ _, max_le hcon.2 hbc'⟩, rfl⟩
      exact Set.disjoint_left.1 hdisj hs1 hs2
    have hSU : S = connectedComponentIn S x₀ ∪ connectedComponentIn S y := by
      apply Subset.antisymm
      · intro z hz
        rcases three_points_two_components hS ℓ hℓ.le hℓ1 harc hvol' hx₀ hy hz hbig with
          h | h | h
        · exact absurd h hyC
        · exact Or.inl h
        · exact Or.inr h
      · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
    have hsum : c₁ - b + (c₂ - b') = 3 * ℓ := by
      have h := hvol
      rw [hSU, measure_union hdisj (isClosed_connectedComponentIn hS y).measurableSet, vC₁, vC₂,
        ← ENNReal.ofReal_add (by linarith) (by linarith)] at h
      exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).1 h
    have l1 : ℓ ≤ c₁ - b := by
      have := volume_component_ge ℓ hℓ.le hℓ1 harc hx₀
      rw [vC₁] at this; exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 this
    have l2 : ℓ ≤ c₂ - b' := by
      have := volume_component_ge ℓ hℓ.le hℓ1 harc hy
      rw [vC₂] at this; exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 this
    rw [hSU, hC₁, hC₂]
    rcases hord with h | h
    · refine ⟨b, c₁ - b, b', c₂ - b', l1, l2, hsum, by linarith, by linarith, ?_⟩
      simp only [CirclePlan.arc, add_sub_cancel]
    · refine ⟨b', c₂ - b', b, c₁ - b, l2, l1, by linarith, by linarith, by linarith, ?_⟩
      simp only [CirclePlan.arc, add_sub_cancel]; exact union_comm _ _

/-- A set with nonempty interior contains an arc of every small positive length. -/
lemma exists_arc_subset_of_interior {Y : Set 𝕋} (h : (interior Y).Nonempty) :
    ∃ u : ℝ, ∀ ε > 0, ∃ ε' ∈ Ioc 0 ε, arc u ε' ⊆ Y := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have ho : IsOpen (((↑) : ℝ → 𝕋) ⁻¹' interior Y) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho u hx
  refine ⟨u, fun ε hε => ⟨min ε (r / 2), ⟨lt_min hε (by linarith), min_le_left _ _⟩, ?_⟩⟩
  rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
  apply interior_subset
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_right ε (r / 2)]

/-- **A component longer than `ℓ`**: if `K` has nonempty interior, the component of `K + arc c ℓ`
through a suitable point is longer than `ℓ`. -/
lemma big_component {K : Set 𝕋} (hK : (interior K).Nonempty) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    ∃ x₀ ∈ K + arc c ℓ, ENNReal.ofReal ℓ < volume (connectedComponentIn (K + arc c ℓ) x₀) := by
  obtain ⟨u, hu⟩ := exists_arc_subset_of_interior hK
  obtain ⟨ε, ⟨hε0, hε1⟩, hsub⟩ := hu ((1 - ℓ) / 2) (by linarith)
  have hA : arc (u + c) (ε + ℓ) ⊆ K + arc c ℓ := by
    rw [← arc_add_arc u ε c ℓ hε0.le hℓ]; exact Set.add_subset_add_right hsub
  have hx : ((u + c : ℝ) : 𝕋) ∈ arc (u + c) (ε + ℓ) := mem_arc_self _ _ (by linarith)
  refine ⟨_, hA hx, ?_⟩
  calc ENNReal.ofReal ℓ < ENNReal.ofReal (ε + ℓ) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
        (by linarith)
    _ = volume (arc (u + c) (ε + ℓ)) := (volume_arc' _ _ (by linarith) (by linarith)).symm
    _ ≤ _ := measure_mono ((isPreconnected_arc _ _).subset_connectedComponentIn hx hA)

/-! ### Gaps -/

lemma closure_image_Ioo {s g : ℝ} (hg : 0 < g) :
    arc s g ⊆ closure (((↑) : ℝ → 𝕋) '' Ioo s (s + g)) := by
  have := image_closure_subset_closure_image (f := ((↑) : ℝ → 𝕋)) (s := Ioo s (s + g))
    (AddCircle.continuous_mk' 1)
  rwa [closure_Ioo (by linarith)] at this

/-- **The closed gap of one arc.** -/
theorem closure_compl_one {v M : ℝ} (h0 : 0 ≤ M) (h1 : M < 1) :
    closure (arc v M)ᶜ = arc (v + M) (1 - M) := by
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_arc _ _)
    intro x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hu : M < Int.fract (t - v) := by
      by_contra h; push Not at h; exact hx ((mem_arc_iff h0).2 h)
    rw [mem_arc_iff (by linarith)]
    have := Int.fract_lt_one (t - v)
    rw [fract_eq_of ⌊t - v⌋ (y := Int.fract (t - v) - M)
      (by linarith [Int.floor_add_fract (t - v)]) (by linarith) (by linarith)]
    linarith
  · refine (closure_image_Ioo (by linarith)).trans (closure_mono ?_)
    rintro _ ⟨t, ⟨h1', h2'⟩, rfl⟩ hmem
    rw [mem_arc_iff h0, fract_eq_of 0 (y := t - v) (by simp) (by linarith) (by linarith)] at hmem
    linarith

/-- **The closed gaps of two arcs.** -/
theorem closure_compl_two {b₁ M₁ b₂ M₂ : ℝ} (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂) (h12 : b₁ + M₁ < b₂)
    (h21 : b₂ + M₂ < b₁ + 1) :
    closure (arc b₁ M₁ ∪ arc b₂ M₂)ᶜ =
      arc (b₁ + M₁) (b₂ - b₁ - M₁) ∪ arc (b₂ + M₂) (b₁ + 1 - b₂ - M₂) := by
  apply Subset.antisymm
  · apply closure_minimal _ ((isClosed_arc _ _).union (isClosed_arc _ _))
    intro x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [mem_compl_iff, mem_union, not_or] at hx
    have hu : M₁ < Int.fract (t - b₁) := by
      by_contra h; push Not at h; exact hx.1 ((mem_arc_iff h₁).2 h)
    have f1 := Int.floor_add_fract (t - b₁)
    have f2 := Int.fract_lt_one (t - b₁)
    by_cases hc : Int.fract (t - b₁) ≤ b₂ - b₁
    · left
      rw [mem_arc_iff (by linarith), fract_eq_of ⌊t - b₁⌋ (y := Int.fract (t - b₁) - M₁)
        (by linarith) (by linarith) (by linarith)]
      linarith
    · right
      push Not at hc
      have e2 : Int.fract (t - b₂) = Int.fract (t - b₁) - (b₂ - b₁) :=
        fract_eq_of ⌊t - b₁⌋ (by linarith) (by linarith) (by linarith)
      have hu2 : M₂ < Int.fract (t - b₂) := by
        by_contra h; push Not at h; exact hx.2 ((mem_arc_iff h₂).2 h)
      rw [mem_arc_iff (by linarith), fract_eq_of ⌊t - b₁⌋ (y := Int.fract (t - b₂) - M₂)
        (by linarith) (by linarith) (by linarith)]
      linarith
  · apply union_subset
    · refine (closure_image_Ioo (by linarith)).trans (closure_mono ?_)
      rintro _ ⟨t, ⟨h1', h2'⟩, rfl⟩ hmem
      rcases hmem with hm | hm
      · rw [mem_arc_iff h₁, fract_eq_of 0 (y := t - b₁) (by simp) (by linarith) (by linarith)] at hm
        linarith
      · rw [mem_arc_iff h₂, fract_eq_of (-1) (y := t - b₂ + 1) (by push_cast; ring) (by linarith)
          (by linarith)] at hm
        linarith
    · refine (closure_image_Ioo (by linarith)).trans (closure_mono ?_)
      rintro _ ⟨t, ⟨h1', h2'⟩, rfl⟩ hmem
      rcases hmem with hm | hm
      · rw [mem_arc_iff h₁, fract_eq_of 0 (y := t - b₁) (by simp) (by linarith) (by linarith)] at hm
        linarith
      · rw [mem_arc_iff h₂, fract_eq_of 0 (y := t - b₂) (by simp) (by linarith) (by linarith)] at hm
        linarith

/-- **A regular closed set from its open complement.** If `S = (−int Q)ᶜ` and `Q` is regular
closed, then `Q = −closure Sᶜ`. -/
theorem eq_neg_closure_compl {Q S : Set 𝕋} (hreg : closure (interior Q) = Q)
    (hS : S = (-interior Q)ᶜ) : Q = -closure Sᶜ := by
  have : interior Q = -Sᶜ := by rw [hS, compl_compl, neg_neg]
  rw [neg_closure, ← this, hreg]

end BridgePlan.Windows
