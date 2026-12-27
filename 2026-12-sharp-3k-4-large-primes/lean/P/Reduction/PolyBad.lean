import P.Reduction.PolyBoundary
import P.Linalg.MatchedMin

/-!
# B1.6 `polytope_bad` (trios.md l.40–53; UNCLEAR U3, U4, U5)

`polytope_bad_proof` has the statement of `Circle.polytope_bad` (= the linalg hypothesis
`PolytopeBad`), with B1.4 taken as the hypotheses `RectLeastH` (least form) and `RectPrescribedH`
(prescribed multiplier, used only at a degenerate endpoint). Proof:
* along the segment from `T₀` to the point `P`, every point before `P` has positive widths and gaps
  and is a strict trio (`F` is concave; `avoid_of_tri`);
* goodness is open (`good_of_close`) and closed (`good_of_approx`) along the segment and fails at
  `T₀`, so it fails at every point before `P`;
* `boundary_sord`: `P` itself has positive widths and gaps (trios.md l.51–53, boundary detail);
* if `P` were good, openness at `P` would make points just before `P` good.
-/

open Set Pointwise MeasureTheory Filter Topology

noncomputable section

namespace Reduction

open Circle

/-- B1.4, prescribed form, as a hypothesis (the corrected statement of `rectification_prescribed`) -/
def RectPrescribedH : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), 0 < m₁ → 0 < m₂ → ∀ (pts : Finset 𝕋),
    (0 : 𝕋) ∉ T.A.interiorSet + T.B.interiorSet + (T.C.toSet ∪ pts) →
    (T.deficit < T.A.mass ∧ T.deficit < T.B.mass ∧ T.deficit < T.C.mass) →
    ∀ (h : ℕ), 0 < h → ∀ (cA cB u v : ℝ), u + v < 1 →
    dil h T.A.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cA) (h * cA + u) →
    dil h T.B.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cB) (h * cB + v) →
    AddSubgroup.closure
      ({x | ∃ j ∈ labels h cA u T.A.toSet, ∃ j' ∈ labels h cA u T.A.toSet, x = j - j'} ∪
       {x | ∃ j ∈ labels h cB v T.B.toSet, ∃ j' ∈ labels h cB v T.B.toSet, x = j - j'}) = ⊤ →
    InArc (dil h T.A.toSet) (T.A.mass + T.deficit) ∧
    InArc (dil h T.B.toSet) (T.B.mass + T.deficit) ∧
    InArc (dil h (T.C.toSet ∪ pts)) (T.C.mass + T.deficit)

/-- the hypotheses of `polytope_bad` on a point `P` -/
structure PolyHyp {m₁ m₂ m₃ : ℕ} (T₀ : Trio m₁ m₂ m₃)
    (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ) : Prop where
  ord : (∀ i, bA i ≤ eA i) ∧ (∀ j, bB j ≤ eB j) ∧ (∀ k, bC k ≤ eC k) ∧
      (∀ i i', i < i' → eA i ≤ bA i') ∧ (∀ j j', j < j' → eB j ≤ bB j') ∧
      (∀ k k', k < k' → eC k ≤ bC k') ∧
      (∀ i i', eA i' ≤ bA i + 1) ∧ (∀ j j', eB j' ≤ bB j + 1) ∧ (∀ k k', eC k' ≤ bC k + 1)
  tri : ∀ i j k, (T₀.K i j k : ℝ) ≤ bA i + bB j + bC k ∧ eA i + eB j + eC k ≤ T₀.K i j k + 1
  big : 1 < (∑ i, (eA i - bA i)) + (∑ j, (eB j - bB j)) + (∑ k, (eC k - bC k)) +
      min (∑ i, (eA i - bA i)) (min (∑ j, (eB j - bB j)) (∑ k, (eC k - bC k)))

/-- `T` has the endpoints of the point `(1 − τ) T₀ + τ P` of the segment -/
def SegArr {m₁ m₂ m₃ : ℕ} (T₀ : Trio m₁ m₂ m₃) (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ)
    (bC eC : Fin m₃ → ℝ) (τ : ℝ) (T : Trio m₁ m₂ m₃) : Prop :=
  T.A.b = (fun i => (1 - τ) * T₀.A.b i + τ * bA i) ∧ T.A.e = (fun i => (1 - τ) * T₀.A.e i + τ * eA i) ∧
  T.B.b = (fun j => (1 - τ) * T₀.B.b j + τ * bB j) ∧ T.B.e = (fun j => (1 - τ) * T₀.B.e j + τ * eB j) ∧
  T.C.b = (fun k => (1 - τ) * T₀.C.b k + τ * bC k) ∧ T.C.e = (fun k => (1 - τ) * T₀.C.e k + τ * eC k)

/-- **boundary detail** (trios.md l.51–53): the point has positive widths and gaps -/
theorem boundary_sord (hpres : RectPrescribedH) {m₁ m₂ m₃ : ℕ}
    (T₀ : Trio m₁ m₂ m₃) (h₀ : MinimalBad T₀)
    (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ)
    (hP : PolyHyp T₀ bA eA bB eB bC eC)
    (hnear : ∀ h : ℕ, 0 < h →
      InArc (dil h (warcs bA eA)) (1 - (∑ j, (eB j - bB j)) - (∑ k, (eC k - bC k))) →
      InArc (dil h (warcs bB eB)) (1 - (∑ i, (eA i - bA i)) - (∑ k, (eC k - bC k))) → False) :
    (∀ i, bA i < eA i) ∧ (∀ j, bB j < eB j) ∧ (∀ k, bC k < eC k) ∧
      (∀ i i', i < i' → eA i < bA i') ∧ (∀ j j', j < j' → eB j < bB j') ∧
      (∀ k k', k < k' → eC k < bC k') ∧
      (∀ i i', eA i' < bA i + 1) ∧ (∀ j j', eB j' < bB j + 1) ∧ (∀ k k', eC k' < bC k + 1) := by
  classical
  obtain ⟨hm₁, hm₂, hm₃, -, -, hmin⟩ := h₀
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩, htri, hF⟩ := hP
  have wA : WeakArr bA eA := ⟨o1, o4, o7⟩
  have wB : WeakArr bB eB := ⟨o2, o5, o8⟩
  have wC : WeakArr bC eC := ⟨o3, o6, o9⟩
  obtain ⟨⟨haP, haP1⟩, ⟨hbP, hbP1⟩, ⟨hcP, hcP1⟩⟩ :=
    masses_pos hm₁ hm₂ hm₃ T₀.K bA eA bB eB bC eC wA wB wC htri hF
  by_cases hs : StrictArr bA eA ∧ StrictArr bB eB ∧ StrictArr bC eC
  · obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := hs
    exact ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3⟩
  exfalso
  set aP := ∑ i, (eA i - bA i)
  set bP := ∑ j, (eB j - bB j)
  set cP := ∑ k, (eC k - bC k)
  obtain ⟨n₁, A₀, hn₁, hn₁m, hn₁s, hAset, hAm, hAint⟩ := exists_posPart bA eA wA haP haP1
  obtain ⟨n₂, B₀, hn₂, hn₂m, hn₂s, hBset, hBm, hBint⟩ := exists_posPart bB eB wB hbP hbP1
  obtain ⟨n₃, C₀, hn₃, hn₃m, hn₃s, hCset, hCm, hCint⟩ := exists_posPart bC eC wC hcP hcP1
  have hcount : n₁ + n₂ + n₃ < m₁ + m₂ + m₃ := by
    rcases not_and_or.1 hs with h | h
    · have := hn₁s h; omega
    · rcases not_and_or.1 h with h | h
      · have := hn₂s h; omega
      · have := hn₃s h; omega
  have hdP : 1 - aP - bP - cP < aP ∧ 1 - aP - bP - cP < bP ∧ 1 - aP - bP - cP < cP := by
    have h1 := min_le_left aP (min bP cP)
    have h2 := (min_le_left bP cP).trans' (min_le_right aP (min bP cP))
    have h3 := (min_le_right bP cP).trans' (min_le_right aP (min bP cP))
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  -- avoidance of `P` with open arcs, transferred to the merged lists by perturbation
  obtain ⟨v1, v2, v3⟩ := avoid_of_tri T₀.K bA eA bB eB bC eC htri
  have hoc : ∀ {m : ℕ} (b e : Fin m → ℝ), wopen b e ⊆ warcs b e := fun b e =>
    iUnion_mono fun i => image_mono Ioo_subset_Icc_self
  have hopen : ∀ {m : ℕ} (X : ArcList m), IsOpen X.interiorSet := fun X =>
    isOpen_iUnion fun i => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hsubw : ∀ {m m' : ℕ} (b e : Fin m → ℝ) (X : ArcList m'),
      warcs b e = X.toSet ∪ ↑(wpts b e) → X.toSet ⊆ warcs b e := fun b e X h => h ▸ subset_union_left
  have gen : ∀ (OA OC SA SB SC : Set 𝕋) (EA EC : Finset 𝕋), IsOpen OA → IsOpen OC →
      OA ⊆ SA ∪ ↑EA → OC ⊆ SC ∪ ↑EC → (∀ a ∈ SA, ∀ b ∈ SB, ∀ c ∈ SC, a + b + c ≠ 0) →
      ∀ x ∈ closure OA, ∀ y ∈ SB, ∀ z ∈ OC, x + y + z ≠ 0 := by
    intro OA OC SA SB SC EA EC hOA hOC hA hC hnot x hx y hy z hz h0
    obtain ⟨x', hx', hxF, hz', hzG⟩ := perturb hOA hOC hx hz EA EC
    have ha : x' ∈ SA := (hA hx').resolve_right hxF
    have hc : x + z - x' ∈ SC := (hC hz').resolve_right hzG
    apply hnot x' ha y hy _ hc
    rw [show x' + y + (x + z - x') = x + y + z by abel, h0]
  have n1 : ∀ a ∈ warcs bA eA, ∀ b ∈ warcs bB eB, ∀ c ∈ wopen bC eC, a + b + c ≠ 0 :=
    fun a ha b hb c hc h => v1 ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, h⟩
  have n3 : ∀ a ∈ wopen bA eA, ∀ b ∈ warcs bB eB, ∀ c ∈ warcs bC eC, a + b + c ≠ 0 :=
    fun a ha b hb c hc h => v3 ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, h⟩
  -- the merged trio is strict
  set T' : Trio n₁ n₂ n₃ := ⟨A₀, B₀, C₀⟩
  have hdef' : T'.deficit = 1 - aP - bP - cP := by
    show 1 - A₀.mass - B₀.mass - C₀.mass = _
    rw [hAm, hBm, hCm]
  have hT' : T'.Strict := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h0⟩
      exact gen _ _ _ _ _ _ _ (hopen A₀) (hopen C₀) hAint hCint
        (fun a ha b hb c hc => n3 a ha b hb c (hoc _ _ hc))
        x (A₀.subset_closure_interiorSet hx) y (hsubw _ _ _ hBset hy) z hz h0
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h0⟩
      refine gen _ _ _ _ _ _ _ (hopen A₀) (hopen B₀) hAint hBint
        (fun a ha c hc b hb h => n3 a ha b (hoc _ _ hb) c hc (by rw [← h]; abel))
        x (A₀.subset_closure_interiorSet hx) z (hsubw _ _ _ hCset hz) y hy ?_
      beta_reduce at h0
      rw [← h0]; abel
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h0⟩
      refine gen _ _ _ _ _ _ _ (hopen B₀) (hopen A₀) hBint hAint
        (fun b hb c hc a ha h => n3 a ha b (hoc _ _ hb) c hc (by rw [← h]; abel))
        y (B₀.subset_closure_interiorSet hy) z (hsubw _ _ _ hCset hz) x hx ?_
      beta_reduce at h0
      rw [← h0]; abel
    · rw [hdef']; show _ < A₀.mass; rw [hAm]; exact hdP.1
    · rw [hdef']; show _ < B₀.mass; rw [hBm]; exact hdP.2.1
    · rw [hdef']; show _ < C₀.mass; rw [hCm]; exact hdP.2.2
  -- by minimality it is good
  have hgood : T'.Good := by
    by_contra hng
    have := hmin n₁ n₂ n₃ T' hn₁ hn₂ hn₃ hT' hng
    omega
  obtain ⟨h, hh, gA, gB, gC⟩ := hgood
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have win : ∀ {X : Set 𝕋} {ℓ : ℝ}, InArc (dil h X) ℓ →
      ∃ c : ℝ, dil h X ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * c) (h * c + ℓ) := fun ⟨c, hc⟩ =>
    ⟨c / h, by rwa [mul_div_cancel₀ c hhr.ne']⟩
  rw [hdef'] at gA gB gC
  change InArc (dil h A₀.toSet) (A₀.mass + _) at gA
  change InArc (dil h B₀.toSet) (B₀.mass + _) at gB
  change InArc (dil h C₀.toSet) (C₀.mass + _) at gC
  rw [hAm] at gA
  rw [hBm] at gB
  rw [hCm] at gC
  obtain ⟨cA, hcA⟩ := win gA
  obtain ⟨cB, hcB⟩ := win gB
  obtain ⟨cC, hcC⟩ := win gC
  have hstr : ∀ {k₁ k₂ k₃ : ℕ} (T : Trio k₁ k₂ k₃), T.deficit = 1 - aP - bP - cP →
      T.A.mass + T.B.mass + T.C.mass = aP + bP + cP →
      (T.A.mass = aP ∨ T.A.mass = bP ∨ T.A.mass = cP) →
      (T.B.mass = aP ∨ T.B.mass = bP ∨ T.B.mass = cP) →
      (T.C.mass = aP ∨ T.C.mass = bP ∨ T.C.mass = cP) →
      T.deficit < T.A.mass ∧ T.deficit < T.B.mass ∧ T.deficit < T.C.mass := by
    intro k₁ k₂ k₃ T hd _ h1 h2 h3
    rw [hd]
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> linarith [hdP.1, hdP.2.1, hdP.2.2]
    · rcases h2 with h2 | h2 | h2 <;> rw [h2] <;> linarith [hdP.1, hdP.2.1, hdP.2.2]
    · rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> linarith [hdP.1, hdP.2.1, hdP.2.2]
  -- (B₀, C₀; A) restores `A`
  set T₂ : Trio n₂ n₃ n₁ := ⟨B₀, C₀, A₀⟩
  have hd₂ : T₂.deficit = 1 - aP - bP - cP := by
    show 1 - B₀.mass - C₀.mass - A₀.mass = _; rw [hAm, hBm, hCm]; ring
  have rA := hpres T₂ hn₂ hn₃ (wpts bA eA) (by
      rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, x, hx, h0⟩
      have hx' : x ∈ warcs bA eA := by rw [hAset]; exact hx
      refine gen _ _ _ _ _ _ _ (hopen B₀) (hopen C₀) hBint hCint
        (fun b hb a ha c hc h => n1 a ha b (hoc _ _ hb) c hc (by rw [← h]; abel))
        y (subset_closure hy) x hx' z hz ?_
      beta_reduce at h0
      rw [← h0]; abel)
    (hstr T₂ hd₂ (by show B₀.mass + C₀.mass + A₀.mass = _; rw [hAm, hBm, hCm]; ring)
      (Or.inr (Or.inl hBm)) (Or.inr (Or.inr hCm)) (Or.inl hAm))
    h hh cB cC (bP + (1 - aP - bP - cP)) (cP + (1 - aP - bP - cP)) (by linarith [hdP.1]) hcB hcC
    (labels_top B₀ C₀ hn₂ hn₃ hh (by rw [hBm]; linarith [hdP.2.1])
      (by rw [hCm]; linarith [hdP.2.2]) hcB hcC)
  -- (C₀, A₀; B) restores `B`
  set T₃ : Trio n₃ n₁ n₂ := ⟨C₀, A₀, B₀⟩
  have hd₃ : T₃.deficit = 1 - aP - bP - cP := by
    show 1 - C₀.mass - A₀.mass - B₀.mass = _; rw [hAm, hBm, hCm]; ring
  have rB := hpres T₃ hn₃ hn₁ (wpts bB eB) (by
      rintro ⟨_, ⟨z, hz, x, hx, rfl⟩, y, hy, h0⟩
      have hy' : y ∈ warcs bB eB := by rw [hBset]; exact hy
      refine gen _ _ _ _ _ _ _ (hopen A₀) (hopen C₀) hAint hCint
        (fun a ha b hb c hc h => n3 a ha b hb c (hoc _ _ hc) h)
        x (subset_closure hx) y hy' z hz ?_
      beta_reduce at h0
      rw [← h0]; abel)
    (hstr T₃ hd₃ (by show C₀.mass + A₀.mass + B₀.mass = _; rw [hAm, hBm, hCm]; ring)
      (Or.inr (Or.inr hCm)) (Or.inl hAm) (Or.inr (Or.inl hBm)))
    h hh cC cA (cP + (1 - aP - bP - cP)) (aP + (1 - aP - bP - cP)) (by linarith [hdP.2.1]) hcC hcA
    (labels_top C₀ A₀ hn₃ hn₁ hh (by rw [hCm]; linarith [hdP.2.2])
      (by rw [hAm]; linarith [hdP.1]) hcC hcA)
  have eA' : A₀.toSet ∪ ↑(wpts bA eA) = warcs bA eA := hAset.symm
  have eB' : B₀.toSet ∪ ↑(wpts bB eB) = warcs bB eB := hBset.symm
  have fA := rA.2.2
  have fB := rB.2.2
  change InArc (dil h (A₀.toSet ∪ ↑(wpts bA eA))) (A₀.mass + T₂.deficit) at fA
  change InArc (dil h (B₀.toSet ∪ ↑(wpts bB eB))) (B₀.mass + T₃.deficit) at fB
  rw [eA', hAm, hd₂] at fA
  rw [eB', hBm, hd₃] at fB
  exact hnear h hh (by convert fA using 1; ring) (by convert fB using 1; ring)

lemma arcList_ext {m : ℕ} {X Y : ArcList m} (hb : X.b = Y.b) (he : X.e = Y.e) : X = Y := by
  cases X; cases Y; cases hb; cases he; rfl

lemma trio_ext {m₁ m₂ m₃ : ℕ} {T T' : Trio m₁ m₂ m₃} (hA : T.A = T'.A) (hB : T.B = T'.B)
    (hC : T.C = T'.C) : T = T' := by
  cases T; cases T'; simp only at hA hB hC; subst hA hB hC; rfl

lemma TrioClose.mono {m₁ m₂ m₃ : ℕ} {T T' : Trio m₁ m₂ m₃} {ε ε' : ℝ} (h : TrioClose T T' ε)
    (hle : ε ≤ ε') : TrioClose T T' ε' :=
  ⟨fun i => ⟨(h.1 i).1.trans hle, (h.1 i).2.trans hle⟩,
    fun j => ⟨(h.2.1 j).1.trans hle, (h.2.1 j).2.trans hle⟩,
    fun k => ⟨(h.2.2 k).1.trans hle, (h.2.2 k).2.trans hle⟩⟩

/-- **B1.6** -/
theorem polytope_bad_proof (hrect : RectLeastH) (hpres : RectPrescribedH) {m₁ m₂ m₃ : ℕ}
    (T₀ : Trio m₁ m₂ m₃) (h₀ : MinimalBad T₀)
    (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ)
    (hord : (∀ i, bA i ≤ eA i) ∧ (∀ j, bB j ≤ eB j) ∧ (∀ k, bC k ≤ eC k) ∧
      (∀ i i', i < i' → eA i ≤ bA i') ∧ (∀ j j', j < j' → eB j ≤ bB j') ∧
      (∀ k k', k < k' → eC k ≤ bC k') ∧
      (∀ i i', eA i' ≤ bA i + 1) ∧ (∀ j j', eB j' ≤ bB j + 1) ∧ (∀ k k', eC k' ≤ bC k + 1))
    (htriple : ∀ i j k, (T₀.K i j k : ℝ) ≤ bA i + bB j + bC k ∧ eA i + eB j + eC k ≤ T₀.K i j k + 1)
    (hF : 1 < (∑ i, (eA i - bA i)) + (∑ j, (eB j - bB j)) + (∑ k, (eC k - bC k)) +
      min (∑ i, (eA i - bA i)) (min (∑ j, (eB j - bB j)) (∑ k, (eC k - bC k)))) :
    ∃ T : Trio m₁ m₂ m₃, T.A.b = bA ∧ T.A.e = eA ∧ T.B.b = bB ∧ T.B.e = eB ∧ T.C.b = bC ∧
      T.C.e = eC ∧ T.Strict ∧ ¬ T.Good := by
  classical
  have h₀' := h₀
  obtain ⟨hm₁, hm₂, hm₃, hS₀, hbad₀, -⟩ := h₀'
  have hord' := hord
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hord'
  set X := SegArr T₀ bA eA bB eB bC eC with hXdef
  set aP := ∑ i, (eA i - bA i)
  set bP := ∑ j, (eB j - bB j)
  set cP := ∑ k, (eC k - bC k)
  have hT0 : ∀ i j k, (T₀.K i j k : ℝ) ≤ T₀.A.b i + T₀.B.b j + T₀.C.b k ∧
      T₀.A.e i + T₀.B.e j + T₀.C.e k ≤ T₀.K i j k + 1 := fun i j k =>
    ⟨(T₀.carry_bounds hS₀.1.lift i j k).1, (T₀.carry_bounds hS₀.1.lift i j k).2.2⟩
  -- the points of the segment before `P` are trios
  have mk : ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∃ T : Trio m₁ m₂ m₃, X τ T := by
    intro τ h0 h1
    have hp : 0 < 1 - τ := by linarith
    refine ⟨⟨⟨fun i => (1 - τ) * T₀.A.b i + τ * bA i, fun i => (1 - τ) * T₀.A.e i + τ * eA i,
      fun i => ?_, fun i i' h => ?_, fun i i' => ?_⟩,
      ⟨fun j => (1 - τ) * T₀.B.b j + τ * bB j, fun j => (1 - τ) * T₀.B.e j + τ * eB j,
      fun j => ?_, fun j j' h => ?_, fun j j' => ?_⟩,
      ⟨fun k => (1 - τ) * T₀.C.b k + τ * bC k, fun k => (1 - τ) * T₀.C.e k + τ * eC k,
      fun k => ?_, fun k k' h => ?_, fun k k' => ?_⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.A.pos i)), mul_nonneg h0 (sub_nonneg.2 (o1 i))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.A.ordered i i' h)), mul_nonneg h0 (sub_nonneg.2 (o4 i i' h))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.A.wrap i i')), mul_nonneg h0 (sub_nonneg.2 (o7 i i'))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.B.pos j)), mul_nonneg h0 (sub_nonneg.2 (o2 j))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.B.ordered j j' h)), mul_nonneg h0 (sub_nonneg.2 (o5 j j' h))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.B.wrap j j')), mul_nonneg h0 (sub_nonneg.2 (o8 j j'))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.C.pos k)), mul_nonneg h0 (sub_nonneg.2 (o3 k))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.C.ordered k k' h)), mul_nonneg h0 (sub_nonneg.2 (o6 k k' h))]
    · nlinarith [mul_pos hp (sub_pos.2 (T₀.C.wrap k k')), mul_nonneg h0 (sub_nonneg.2 (o9 k k'))]
  -- masses along the segment
  have hmass : ∀ τ T, X τ T → T.A.mass = (1 - τ) * T₀.A.mass + τ * aP ∧
      T.B.mass = (1 - τ) * T₀.B.mass + τ * bP ∧ T.C.mass = (1 - τ) * T₀.C.mass + τ * cP := by
    rintro τ T ⟨x1, x2, x3, x4, x5, x6⟩
    refine ⟨?_, ?_, ?_⟩ <;> unfold ArcList.mass <;> simp only [x1, x2, x3, x4, x5, x6, aP, bP, cP] <;>
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      exact Finset.sum_congr rfl fun i _ => by ring
  -- the inequalities at `P`
  have hdP : 1 - aP - bP - cP < aP ∧ 1 - aP - bP - cP < bP ∧ 1 - aP - bP - cP < cP := by
    have h1 := min_le_left aP (min bP cP)
    have h2 := (min_le_left bP cP).trans' (min_le_right aP (min bP cP))
    have h3 := (min_le_right bP cP).trans' (min_le_right aP (min bP cP))
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  -- every point of the segment is a strict trio
  have hstrict : ∀ τ T, 0 ≤ τ → τ ≤ 1 → X τ T → T.Strict := by
    intro τ T h0 h1 hX
    obtain ⟨hma, hmb, hmc⟩ := hmass τ T hX
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hX
    have h1' : 0 ≤ 1 - τ := by linarith
    have htri : ∀ i j k, (T₀.K i j k : ℝ) ≤ T.A.b i + T.B.b j + T.C.b k ∧
        T.A.e i + T.B.e j + T.C.e k ≤ T₀.K i j k + 1 := by
      intro i j k
      rw [x1, x2, x3, x4, x5, x6]
      have q1 := hT0 i j k
      have q2 := htriple i j k
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left q1.1 h1', mul_le_mul_of_nonneg_left q2.1 h0]
      · nlinarith [mul_le_mul_of_nonneg_left q1.2 h1', mul_le_mul_of_nonneg_left q2.2 h0]
    obtain ⟨c1, c2, c3⟩ := avoid_of_tri T₀.K T.A.b T.A.e T.B.b T.B.e T.C.b T.C.e htri
    have hd0 := hS₀.2
    unfold Trio.deficit at hd0
    refine ⟨⟨c1, c2, c3⟩, ?_, ?_, ?_⟩ <;> unfold Trio.deficit <;> rw [hma, hmb, hmc] <;>
      rcases eq_or_lt_of_le h0 with hτ | hτ
    all_goals first
      | (subst hτ; linarith [hd0.1, hd0.2.1, hd0.2.2])
      | nlinarith [mul_pos hτ (sub_pos.2 hdP.1), mul_pos hτ (sub_pos.2 hdP.2.1),
          mul_pos hτ (sub_pos.2 hdP.2.2), mul_nonneg h1' (sub_pos.2 hd0.1).le,
          mul_nonneg h1' (sub_pos.2 hd0.2.1).le, mul_nonneg h1' (sub_pos.2 hd0.2.2).le]
  -- distances along the segment
  set D : ℝ := (∑ i, (|bA i - T₀.A.b i| + |eA i - T₀.A.e i|)) +
    (∑ j, (|bB j - T₀.B.b j| + |eB j - T₀.B.e j|)) + (∑ k, (|bC k - T₀.C.b k| + |eC k - T₀.C.e k|))
  have hSA : 0 ≤ ∑ i, (|bA i - T₀.A.b i| + |eA i - T₀.A.e i|) := by positivity
  have hSB : 0 ≤ ∑ j, (|bB j - T₀.B.b j| + |eB j - T₀.B.e j|) := by positivity
  have hSC : 0 ≤ ∑ k, (|bC k - T₀.C.b k| + |eC k - T₀.C.e k|) := by positivity
  have hD0 : 0 ≤ D := by positivity
  have bdA : ∀ i, |bA i - T₀.A.b i| ≤ D ∧ |eA i - T₀.A.e i| ≤ D := fun i => by
    have := Finset.single_le_sum (f := fun i => |bA i - T₀.A.b i| + |eA i - T₀.A.e i|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    constructor <;> linarith [abs_nonneg (bA i - T₀.A.b i), abs_nonneg (eA i - T₀.A.e i)]
  have bdB : ∀ j, |bB j - T₀.B.b j| ≤ D ∧ |eB j - T₀.B.e j| ≤ D := fun j => by
    have := Finset.single_le_sum (f := fun j => |bB j - T₀.B.b j| + |eB j - T₀.B.e j|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
    constructor <;> linarith [abs_nonneg (bB j - T₀.B.b j), abs_nonneg (eB j - T₀.B.e j)]
  have bdC : ∀ k, |bC k - T₀.C.b k| ≤ D ∧ |eC k - T₀.C.e k| ≤ D := fun k => by
    have := Finset.single_le_sum (f := fun k => |bC k - T₀.C.b k| + |eC k - T₀.C.e k|)
      (fun _ _ => by positivity) (Finset.mem_univ k)
    constructor <;> linarith [abs_nonneg (bC k - T₀.C.b k), abs_nonneg (eC k - T₀.C.e k)]
  have hdiff : ∀ (τ σ x y : ℝ), |y - x| ≤ D →
      |((1 - τ) * x + τ * y) - ((1 - σ) * x + σ * y)| ≤ |τ - σ| * D := fun τ σ x y h => by
    rw [show ((1 - τ) * x + τ * y) - ((1 - σ) * x + σ * y) = (τ - σ) * (y - x) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hclose : ∀ τ σ T T', X τ T → X σ T' → TrioClose T T' (|τ - σ| * D) := by
    rintro τ σ T T' ⟨x1, x2, x3, x4, x5, x6⟩ ⟨y1, y2, y3, y4, y5, y6⟩
    refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩ <;>
      simp only [x1, x2, x3, x4, x5, x6, y1, y2, y3, y4, y5, y6]
    · exact ⟨hdiff τ σ _ _ (bdA i).1, hdiff τ σ _ _ (bdA i).2⟩
    · exact ⟨hdiff τ σ _ _ (bdB j).1, hdiff τ σ _ _ (bdB j).2⟩
    · exact ⟨hdiff τ σ _ _ (bdC k).1, hdiff τ σ _ _ (bdC k).2⟩
  -- openness along the segment
  have open_at : ∀ σ Y, 0 ≤ σ → σ ≤ 1 → X σ Y → Y.Good →
      ∃ η > 0, ∀ τ T, 0 ≤ τ → τ ≤ 1 → |τ - σ| < η → X τ T → T.Good := by
    intro σ Y hσ0 hσ1 hY hg
    obtain ⟨h, hh, hgA, hgB, -⟩ := hg
    have hYs := hstrict σ Y hσ0 hσ1 hY
    have hgap : 0 < Y.C.mass - Y.deficit := sub_pos.2 hYs.2.2.2
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    refine ⟨(Y.C.mass - Y.deficit) / (4 * h * D + 1), by positivity, fun τ T h0 h1 hτ hX => ?_⟩
    have hδ : 4 * h * (|τ - σ| * D) < Y.C.mass - Y.deficit := by
      rw [lt_div_iff₀ (by positivity)] at hτ
      nlinarith [abs_nonneg (τ - σ)]
    have hcl := hclose τ σ T Y hX hY
    refine good_of_close hrect T hm₁ hm₂ (hstrict τ T h0 h1 hX) Y.A.b Y.A.e Y.B.b Y.B.e
      (fun i => (Y.A.pos i).le) (fun j => (Y.B.pos j).le) hh hcl.1 hcl.2.1 hgA hgB ?_
    unfold Trio.deficit at hδ ⊢
    linarith
  -- goodness fails before `P`
  have hbadseg : ∀ τ ∈ Ico (0 : ℝ) 1, ∀ T, X τ T → ¬ T.Good := by
    rintro τ₁ ⟨h0, h1⟩ T₁ hX₁ hg₁
    set S := {τ : ℝ | 0 ≤ τ ∧ τ ≤ τ₁ ∧ ∃ T, X τ T ∧ T.Good}
    have hSne : S.Nonempty := ⟨τ₁, h0, le_rfl, T₁, hX₁, hg₁⟩
    have hSbdd : BddBelow S := ⟨0, fun τ hτ => hτ.1⟩
    set s := sInf S
    have hs0 : 0 ≤ s := le_csInf hSne fun τ hτ => hτ.1
    have hs1 : s ≤ τ₁ := csInf_le hSbdd ⟨h0, le_rfl, T₁, hX₁, hg₁⟩
    obtain ⟨Ts, hXs⟩ := mk s hs0 (lt_of_le_of_lt hs1 h1)
    have hgs : Ts.Good := good_of_approx Ts hm₁ hm₂ fun ε hε => by
      obtain ⟨τ, hτS, hτlt⟩ := exists_lt_of_csInf_lt hSne
        (show s < s + ε / (D + 1) by have : 0 < ε / (D + 1) := by positivity
                                     linarith)
      have hsτ : s ≤ τ := csInf_le hSbdd hτS
      obtain ⟨-, -, T, hX, hg⟩ := hτS
      refine ⟨T, hg, (hclose s τ Ts T hXs hX).mono ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have : (τ - s) * (D + 1) ≤ ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).1 (by linarith : τ - s < ε / (D + 1))
        linarith
      nlinarith
    have hspos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with h | h
      · exfalso
        apply hbad₀
        have hT : Ts = T₀ := by
          obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hXs
          rw [← h] at x1 x2 x3 x4 x5 x6
          refine trio_ext (arcList_ext ?_ ?_) (arcList_ext ?_ ?_) (arcList_ext ?_ ?_) <;>
            [rw [x1]; rw [x2]; rw [x3]; rw [x4]; rw [x5]; rw [x6]] <;> funext i <;> simp
        rw [← hT]; exact hgs
      · exact h
    obtain ⟨η, hη, hopen⟩ := open_at s Ts hs0 (by linarith) hXs hgs
    set τ := max 0 (s - η / 2)
    have hτs : τ < s := max_lt hspos (by linarith)
    have hτ0 : 0 ≤ τ := le_max_left _ _
    obtain ⟨T, hX⟩ := mk τ hτ0 (by linarith)
    have hτη : |τ - s| < η := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      have : s - η / 2 ≤ τ := le_max_right _ _
      linarith
    have hg := hopen τ T hτ0 (by linarith) hτη hX
    have : s ≤ τ := csInf_le hSbdd ⟨hτ0, by linarith, T, hX, hg⟩
    linarith
  -- full windows at `P` are impossible (openness at `P`)
  have hnear : ∀ h : ℕ, 0 < h → InArc (dil h (warcs bA eA)) (1 - bP - cP) →
      InArc (dil h (warcs bB eB)) (1 - aP - cP) → False := by
    intro h hh hA hB
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    have hgap : 0 < cP - (1 - aP - bP - cP) := by linarith [hdP.2.2]
    set η := (cP - (1 - aP - bP - cP)) / (4 * h * D + 1)
    have hη : 0 < η := by positivity
    set τ := max 0 (1 - η / 2)
    have hτ1 : τ < 1 := max_lt one_pos (by linarith)
    have hτ0 : 0 ≤ τ := le_max_left _ _
    have hτη : 1 - τ < η := by have : 1 - η / 2 ≤ τ := le_max_right _ _; linarith
    obtain ⟨T, hX⟩ := mk τ hτ0 hτ1
    have hdP1 : ∀ x y : ℝ, |y - x| ≤ D → |((1 - τ) * x + τ * y) - y| ≤ (1 - τ) * D := by
      intro x y hxy
      rw [show (1 - τ) * x + τ * y - y = (1 - τ) * (x - y) by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hxy (by linarith)
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hX
    have hδ : 4 * h * ((1 - τ) * D) < cP - (1 - aP - bP - cP) := by
      have : (1 - τ) * (4 * h * D + 1) < cP - (1 - aP - bP - cP) := by
        rwa [lt_div_iff₀ (by positivity)] at hτη
      nlinarith [hD0]
    refine hbadseg τ ⟨hτ0, hτ1⟩ T ⟨x1, x2, x3, x4, x5, x6⟩
      (good_of_close hrect T hm₁ hm₂ (hstrict τ T hτ0 hτ1.le ⟨x1, x2, x3, x4, x5, x6⟩)
        bA eA bB eB o1 o2 hh (δ := (1 - τ) * D) (fun i => ?_) (fun j => ?_) hA hB (by linarith))
    · rw [x1, x2]; exact ⟨hdP1 _ _ (bdA i).1, hdP1 _ _ (bdA i).2⟩
    · rw [x3, x4]; exact ⟨hdP1 _ _ (bdB j).1, hdP1 _ _ (bdB j).2⟩
  -- the endpoint
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ :=
    boundary_sord hpres T₀ h₀ bA eA bB eB bC eC ⟨hord, htriple, hF⟩ hnear
  let TP : Trio m₁ m₂ m₃ := ⟨⟨bA, eA, s1, s4, s7⟩, ⟨bB, eB, s2, s5, s8⟩, ⟨bC, eC, s3, s6, s9⟩⟩
  have hXP : X 1 TP := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> simp [TP]
  refine ⟨TP, rfl, rfl, rfl, rfl, rfl, rfl, hstrict 1 TP zero_le_one le_rfl hXP, fun hg => ?_⟩
  obtain ⟨η, hη, hopen⟩ := open_at 1 TP zero_le_one le_rfl hXP hg
  set τ := max 0 (1 - η / 2)
  have hτ1 : τ < 1 := max_lt one_pos (by linarith)
  have hτ0 : 0 ≤ τ := le_max_left _ _
  obtain ⟨T, hX⟩ := mk τ hτ0 hτ1
  have hτη : |τ - 1| < η := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have : 1 - η / 2 ≤ τ := le_max_right _ _
    linarith
  exact hbadseg τ ⟨hτ0, hτ1⟩ T hX (hopen τ T hτ0 hτ1.le hτη hX)

end Reduction
