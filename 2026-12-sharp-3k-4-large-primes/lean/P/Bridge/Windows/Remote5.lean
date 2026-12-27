import P.Bridge.Windows.Remote4
import P.Bridge.Windows.FullBandGrid

/-!
# Remote points, grid part 1: one prime (w5 4.7, "Grid set-up")

`grid_step`: at a prime `p`, a multiplier `k ≠ 0` and three sides `X i ⊆ ℤ/p` avoiding `0`, such that every
point `x ∈ X i` has `k x / p + ℓ_i` (mod 1) within `η` of the common shape
`[0, a/4] ∪ [(1+a)/4, 1/2] ∪ {(1+a)/2}` (`2/3 < a < 1`; `ℓ_0 + ℓ_1 + ℓ_2 ≡ (1+a)/2`), and some point is
near the remote anchor `(1+a)/2`. If the sides are admissible (`|X i| ≥ r + 3`), two of them are
translates and one of these has size `r + 3` (by `Remote.fin_remote`).

Units: the circle `ℝ/ℤ` of the grid coordinate, i.e. w5's `T_4` divided by `4`; w5's `M = p/4`, anchors
`0, 𝖠, M + 𝖠, 2M, Q` become `0, a p/4, (1+a)p/4, p/2, Q ≈ (1+a)p/2`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

open LowDensity Remote

/-- The three real windows of the shape, of width `η`. -/
noncomputable def win (a η : ℝ) : Set ℝ :=
  Ioo (-η) (a / 4 + η) ∪ Ioo ((1 + a) / 4 - η) (1 / 2 + η) ∪ Ioo ((1 + a) / 2 - η) ((1 + a) / 2 + η)

/-- The open neighbourhood of the shape in `𝕋`. -/
noncomputable def Enb (a η : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' win a η

/-- The common shape with its remote anchor. -/
noncomputable def Esh (a : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' (Icc 0 (a / 4) ∪ Icc ((1 + a) / 4) (1 / 2) ∪ {(1 + a) / 2})

/-- The open neighbourhood of the remote anchor. -/
noncomputable def Erem (a η : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Ioo ((1 + a) / 2 - η) ((1 + a) / 2 + η)

lemma isOpen_coe_image {U : Set ℝ} (hU : IsOpen U) : IsOpen (((↑) : ℝ → 𝕋) '' U) :=
  QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ hU

lemma isOpen_Enb (a η : ℝ) : IsOpen (Enb a η) :=
  isOpen_coe_image ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo)

lemma isOpen_Erem (a η : ℝ) : IsOpen (Erem a η) := isOpen_coe_image isOpen_Ioo

lemma Esh_sub {a η : ℝ} (hη : 0 < η) : Esh a ⊆ Enb a η := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨s, ?_, rfl⟩
  rcases hs with (h | h) | h
  · exact Or.inl (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
  · exact Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
  · rw [mem_singleton_iff] at h; subst h
    exact Or.inr ⟨by linarith, by linarith⟩

lemma int_le_of_real {x y : ℤ} (h : (x : ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
lemma int_lt_of_real {x y : ℤ} (h : (x : ℝ) < y) : x < y := by exact_mod_cast h

/-- **One prime.** -/
theorem grid_step {p : ℕ} [hp : Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) (X : Fin 3 → Finset (ZMod p))
    (hav : ∀ x ∈ X 0, ∀ y ∈ X 1, ∀ z ∈ X 2, x + y + z ≠ 0)
    (hadm : ∀ i, (p : ℤ) - ((X 0).card + (X 1).card + (X 2).card) + 3 ≤ (X i).card)
    {a η : ℝ} (ha1 : 2 / 3 < a) (ha2 : a < 1) (hη0 : 0 < η) (hη1 : 200 * η ≤ 1 - a)
    (hη2 : 200 * η ≤ 3 * a - 2) (hpη : 10 ≤ η * p)
    (ℓ : Fin 3 → ℝ) (m : ℤ) (hsum : ℓ 0 + ℓ 1 + ℓ 2 = (1 + a) / 2 + m)
    (hX : ∀ i, ∀ x ∈ X i, ZMod.toAddCircle (k * x) + (ℓ i : 𝕋) ∈ Enb a η)
    (hR : ∃ i, ∃ x ∈ X i, ZMod.toAddCircle (k * x) + (ℓ i : 𝕋) ∈ Erem a η) :
    ∃ i j, i ≠ j ∧ ((X i).card : ℤ) = p - ((X 0).card + (X 1).card + (X 2).card) + 3 ∧
      ∃ t : ZMod p, X i = (X j).image (· + t) := by
  set P : ℝ := (p : ℝ) with hP
  have hP0 : (0 : ℝ) < P := by rw [hP]; exact_mod_cast hp.out.pos
  set u : ℝ := η * P with hu
  set A : ℝ := a * P with hA
  have k1 : 200 * u ≤ P - A := by rw [hu, hA]; nlinarith
  have k2 : 200 * u ≤ 3 * A - 2 * P := by rw [hu, hA]; nlinarith
  have k3 : (10 : ℝ) ≤ u := hpη
  have hinvP : 1 / P ≤ η / 10 := by
    rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
  -- approximants of the offsets
  set cI : Fin 3 → ℤ := fun i => ⌊ℓ i * P⌋ with hcI
  set c : Fin 3 → ZMod p := fun i => ((cI i : ℤ) : ZMod p) with hc
  set δ : Fin 3 → ℝ := fun i => ℓ i - (cI i : ℝ) / P with hδ
  have hδ0 : ∀ i, 0 ≤ δ i := by
    intro i; simp only [hδ, hcI]
    have := Int.floor_le (ℓ i * P)
    rw [sub_nonneg, div_le_iff₀ hP0]; linarith
  have hδ1 : ∀ i, δ i < 1 / P := by
    intro i; simp only [hδ, hcI]
    have := Int.lt_floor_add_one (ℓ i * P)
    have e : ℓ i - (⌊ℓ i * P⌋ : ℝ) / P = (ℓ i * P - ⌊ℓ i * P⌋) / P := by field_simp
    rw [e, div_lt_div_iff_of_pos_right hP0]; linarith
  have hcirc : ∀ i (x : ZMod p), ZMod.toAddCircle (k * x + c i) =
      ZMod.toAddCircle (k * x) + (ℓ i : 𝕋) - ((δ i : ℝ) : 𝕋) := by
    intro i x
    rw [map_add, hc, ZMod.toAddCircle_intCast, hδ]
    simp only [AddCircle.coe_sub]
    abel
  -- the second window set (widened by `1/p`)
  set W1 : Set ℝ := Ioo (-2 * η) (a / 4 + η) with hW1
  set W2 : Set ℝ := Ioo ((1 + a) / 4 - 2 * η) (1 / 2 + η) with hW2
  set W3 : Set ℝ := Ioo ((1 + a) / 2 - 2 * η) ((1 + a) / 2 + η) with hW3
  have hwide : ∀ i, ∀ s ∈ win a η, s - δ i ∈ W1 ∪ W2 ∪ W3 := by
    intro i s hs
    have h0 := hδ0 i; have h1 := hδ1 i
    rcases hs with (h | h) | h
    · exact Or.inl (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hfund : ∀ s ∈ W1 ∪ W2 ∪ W3, s ∈ Ico (-2 * η) (-2 * η + 1) := by
    rintro s ((h | h) | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- integer lifts
  have hlift : ∀ i, ∀ x ∈ X i, ∃ I : ℤ, (I : ZMod p) = k * x + c i ∧ (I : ℝ) / P ∈ W1 ∪ W2 ∪ W3 := by
    intro i x hx
    obtain ⟨s, hs, hse⟩ := hX i x hx
    obtain ⟨I, hI, hIs⟩ := exists_lift (k * x + c i) (s - δ i) (by
      rw [hcirc, ← hse]; simp only [hδ, AddCircle.coe_sub])
    exact ⟨I, hI, by rw [hIs]; exact hwide i s hs⟩
  choose! lam hlamc hlamw using hlift
  have hcongr : ∀ i, ∀ x ∈ X i, ((lam i x : ℝ) / P : 𝕋) = ZMod.toAddCircle (k * x + c i) := by
    intro i x hx
    rw [← hlamc i x hx, ZMod.toAddCircle_intCast]
  -- the integer parts
  set S0 : Fin 3 → Finset ℤ := fun i => (X i).image (lam i) with hS0
  set A' : Fin 3 → Finset ℤ := fun i => (S0 i).filter (fun I => (I : ℝ) / P ∈ W1) with hA'
  set B' : Fin 3 → Finset ℤ := fun i => (S0 i).filter (fun I => (I : ℝ) / P ∈ W2) with hB'
  set R' : Fin 3 → Finset ℤ := fun i => (S0 i).filter (fun I => (I : ℝ) / P ∈ W3) with hR'
  have hinj : ∀ i, Set.InjOn (lam i) (X i) := by
    intro i x hx y hy h
    have := congrArg (fun z : ℤ => (z : ZMod p)) h
    simp only [hlamc i x hx, hlamc i y hy, add_left_inj] at this
    exact mul_left_cancel₀ hk this
  have hS : ∀ i, S A' B' R' i = S0 i := by
    intro i
    ext I
    simp only [S, hA', hB', hR', Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      rcases hlamw i x hx with (h' | h') | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr ⟨h, h'⟩
  have hd12 : Disjoint W1 W2 := by
    rw [Set.disjoint_left]; intro s h1 h2; have := h1.2; have := h2.1; linarith
  have hd13 : Disjoint W1 W3 := by
    rw [Set.disjoint_left]; intro s h1 h2; have := h1.2; have := h2.1; linarith
  have hd23 : Disjoint W2 W3 := by
    rw [Set.disjoint_left]; intro s h1 h2; have := h1.2; have := h2.1; linarith
  have hcard : ∀ i, ((X i).card : ℤ) = (A' i).card + (B' i).card + (R' i).card := by
    intro i
    have e1 : Disjoint (A' i) (B' i) := by
      rw [Finset.disjoint_left]; intro I h1 h2
      exact Set.disjoint_left.1 hd12 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have e2 : Disjoint (A' i ∪ B' i) (R' i) := by
      rw [Finset.disjoint_left]; intro I h1 h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact Set.disjoint_left.1 hd13 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      · exact Set.disjoint_left.1 hd23 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have := Finset.card_union_of_disjoint e2
    rw [Finset.card_union_of_disjoint e1] at this
    have h2 : (S A' B' R' i).card = (X i).card := by
      rw [hS, hS0, Finset.card_image_of_injOn (hinj i)]
    unfold S at h2
    rw [this] at h2
    push_cast [← h2]; ring
  -- the forbidden value
  set Q : ℤ := cI 0 + cI 1 + cI 2 - m * p with hQ
  have hQc : (Q : ZMod p) = c 0 + c 1 + c 2 := by
    rw [hQ, hc]; push_cast; rw [ZMod.natCast_self]; ring
  have hQr : (Q : ℝ) = ((1 + a) / 2 - (δ 0 + δ 1 + δ 2)) * P := by
    rw [hQ]; simp only [hδ]; push_cast
    rw [show (1 + a) / 2 = ℓ 0 + ℓ 1 + ℓ 2 - m by linarith]
    field_simp
    ring
  have hQ1 : (Q : ℝ) ≤ (1 + a) / 2 * P := by
    rw [hQr]; have := hδ0 0; have := hδ0 1; have := hδ0 2; nlinarith
  have hQ2 : (1 + a) / 2 * P - 3 < Q := by
    rw [hQr]
    have h0 := hδ1 0; have h1 := hδ1 1; have h2 := hδ1 2
    have : (δ 0 + δ 1 + δ 2) * P < 3 := by
      have := mul_lt_mul_of_pos_right (show δ 0 + δ 1 + δ 2 < 3 / P by
        rw [show (3 : ℝ) / P = 1 / P + 1 / P + 1 / P by ring]; linarith) hP0
      rwa [div_mul_cancel₀ _ hP0.ne'] at this
    nlinarith
  -- walls and bounds
  set lo₁ : ℤ := ⌊-2 * u⌋
  set hi₁ : ℤ := ⌈A / 4 + u⌉
  set lo₂ : ℤ := ⌊(P + A) / 4 - 2 * u⌋
  set hi₂ : ℤ := ⌈P / 2 + u⌉
  set loR : ℤ := ⌊(P + A) / 2 - 2 * u⌋
  set hiR : ℤ := ⌈(P + A) / 2 + u⌉
  set N₁ : ℤ := ⌊10 * u⌋
  set N₁' : ℤ := ⌊A / 4 - 10 * u⌋
  set N₂ : ℤ := ⌊(P + A) / 4 + 10 * u⌋
  set N₂' : ℤ := ⌊P / 2 - 10 * u⌋
  have b1 := Int.floor_le (-2 * u); have b1' := Int.lt_floor_add_one (-2 * u)
  have b2 := Int.le_ceil (A / 4 + u); have b2' := Int.ceil_lt_add_one (A / 4 + u)
  have b3 := Int.floor_le ((P + A) / 4 - 2 * u); have b3' := Int.lt_floor_add_one ((P + A) / 4 - 2 * u)
  have b4 := Int.le_ceil (P / 2 + u); have b4' := Int.ceil_lt_add_one (P / 2 + u)
  have b5 := Int.floor_le ((P + A) / 2 - 2 * u); have b5' := Int.lt_floor_add_one ((P + A) / 2 - 2 * u)
  have b6 := Int.le_ceil ((P + A) / 2 + u); have b6' := Int.ceil_lt_add_one ((P + A) / 2 + u)
  have b7 := Int.floor_le (10 * u); have b7' := Int.lt_floor_add_one (10 * u)
  have b8 := Int.floor_le (A / 4 - 10 * u); have b8' := Int.lt_floor_add_one (A / 4 - 10 * u)
  have b9 := Int.floor_le ((P + A) / 4 + 10 * u)
  have b9' := Int.lt_floor_add_one ((P + A) / 4 + 10 * u)
  have b10 := Int.floor_le (P / 2 - 10 * u); have b10' := Int.lt_floor_add_one (P / 2 - 10 * u)
  have hQ1' : (Q : ℝ) ≤ (P + A) / 2 := by rw [hA] at *; linarith
  have hQ2' : (P + A) / 2 - 3 < Q := by rw [hA] at *; linarith
  have g : Geom p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (apply int_le_of_real; push_cast; linarith)
      | (apply int_lt_of_real; push_cast; linarith)
  -- membership of the parts in the windows
  have mem_win : ∀ {I : ℤ} {lo' hi' : ℝ}, (I : ℝ) / P ∈ Ioo lo' hi' → lo' * P < I ∧ (I : ℝ) < hi' * P :=
    fun {I lo' hi'} h => ⟨(lt_div_iff₀ hP0).1 h.1, (div_lt_iff₀ hP0).1 h.2⟩
  have hAw : ∀ i, InW (A' i) lo₁ hi₁ := by
    intro i I hI
    have := mem_win (Finset.mem_filter.1 hI).2
    have e1 : -2 * η * P = -2 * u := by rw [hu]; ring
    have e2 : (a / 4 + η) * P = A / 4 + u := by rw [hu, hA]; ring
    rw [e1, e2] at this
    exact ⟨int_le_of_real (by linarith), int_le_of_real (by linarith)⟩
  have hBw : ∀ i, InW (B' i) lo₂ hi₂ := by
    intro i I hI
    have := mem_win (Finset.mem_filter.1 hI).2
    have e1 : ((1 + a) / 4 - 2 * η) * P = (P + A) / 4 - 2 * u := by rw [hu, hA]; ring
    have e2 : (1 / 2 + η) * P = P / 2 + u := by rw [hu]; ring
    rw [e1, e2] at this
    exact ⟨int_le_of_real (by linarith), int_le_of_real (by linarith)⟩
  have hRw : ∀ i, InW (R' i) loR hiR := by
    intro i I hI
    have := mem_win (Finset.mem_filter.1 hI).2
    have e1 : ((1 + a) / 2 - 2 * η) * P = (P + A) / 2 - 2 * u := by rw [hu, hA]; ring
    have e2 : ((1 + a) / 2 + η) * P = (P + A) / 2 + u := by rw [hu, hA]; ring
    rw [e1, e2] at this
    exact ⟨int_le_of_real (by linarith), int_le_of_real (by linarith)⟩
  -- avoidance
  have hmemS : ∀ i, ∀ I ∈ S A' B' R' i, ∃ x ∈ X i, lam i x = I := by
    intro i I hI; rw [hS] at hI; exact Finset.mem_image.1 hI
  have havI : ∀ x ∈ S A' B' R' 0, ∀ y ∈ S A' B' R' 1, ∀ z ∈ S A' B' R' 2,
      x + y + z ≠ Q ∧ x + y + z ≠ Q + p := by
    intro I₀ h₀ I₁ h₁ I₂ h₂
    obtain ⟨x₀, hx₀, rfl⟩ := hmemS 0 I₀ h₀
    obtain ⟨x₁, hx₁, rfl⟩ := hmemS 1 I₁ h₁
    obtain ⟨x₂, hx₂, rfl⟩ := hmemS 2 I₂ h₂
    have key : ∀ e : ℤ, (e : ZMod p) = 0 → lam 0 x₀ + lam 1 x₁ + lam 2 x₂ ≠ Q + e := by
      intro e he h
      have := congrArg (fun z : ℤ => (z : ZMod p)) h
      simp only [Int.cast_add, hlamc 0 x₀ hx₀, hlamc 1 x₁ hx₁, hlamc 2 x₂ hx₂, hQc, he] at this
      have h' : k * (x₀ + x₁ + x₂) = 0 := by linear_combination this
      exact hav x₀ hx₀ x₁ hx₁ x₂ hx₂ ((mul_eq_zero.1 h').resolve_left hk)
    exact ⟨fun h => key 0 (by simp) (by rw [h]; ring), key p (by simp) ⟩
  -- the remote point
  have hrem : ∃ i, (R' i).Nonempty := by
    obtain ⟨i, x, hx, hxR⟩ := hR
    obtain ⟨s, hs, hse⟩ := hxR
    refine ⟨i, lam i x, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hx, ?_⟩⟩
    have h0 := hδ0 i; have h1 := hδ1 i
    have hsW : s - δ i ∈ W3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq : (((lam i x : ℝ) / P : ℝ) : 𝕋) = ((s - δ i : ℝ) : 𝕋) := by
      rw [hcongr i x hx, hcirc, ← hse]; simp only [hδ, AddCircle.coe_sub]
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hfund _ (hlamw i x hx))
      (hfund _ (Or.inr hsW))).1 heq
    rw [this]; exact hsW
  -- the finite theorem
  obtain ⟨i, j, hij, hn, d, hd⟩ := fin_remote g A' B' R' (fun i => ((X i).card : ℤ)) hAw hBw hRw havI
    hcard (fun i => hadm i) hrem
  refine ⟨i, j, hij, hn, k⁻¹ * ((d : ZMod p) + c j - c i), ?_⟩
  -- back to the residues
  rw [hS, hS] at hd
  have hsub : X i ⊆ (X j).image (· + k⁻¹ * ((d : ZMod p) + c j - c i)) := by
    intro x hx
    have : lam i x ∈ (S0 j).map (addRightEmbedding d) := by rw [← hd]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨I, hI, hIe⟩ := Finset.mem_map.1 this
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hI
    refine Finset.mem_image.2 ⟨y, hy, ?_⟩
    have h1 := congrArg (fun z : ℤ => (z : ZMod p)) hIe
    simp only [addRightEmbedding_apply, Int.cast_add, hlamc i x hx, hlamc j y hy] at h1
    have hk' : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
    linear_combination k⁻¹ * h1 + (x - y) * hk'
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ (add_left_injective _)]
  have e1 : (X i).card = (S0 i).card := (Finset.card_image_of_injOn (hinj i)).symm
  have e2 : (X j).card = (S0 j).card := (Finset.card_image_of_injOn (hinj j)).symm
  rw [e1, e2, hd, Finset.card_map]

end BridgePlan.Windows
