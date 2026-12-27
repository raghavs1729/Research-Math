import P.S45.CoverScalar
import P.S45.HomogFactor

/-!
# S45/CoverSource — `ScalarData` with the list and homogeneity fields derived

`ScalarSource T f` is `ScalarData T f` without `F_list`, `F_hom` (derived: `F_l ∣ f_l(w^d, x)` and `f_l`
lies in list `l` and is homogeneous in `x`, so every factor does, `HF.homS_of_dvd`) and with `fac_hom`
replaced by "`A'`, `B` homogeneous in `x`" (factors of homogeneous polynomials are homogeneous; the source's
"all are multihomogeneous"). `ScalarSource.toScalarData` takes the properties of the projected equations
(`S3Data.hf`: list, homogeneity, irreducibility).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the variables of the lists other than `l` -/
def otherVars (l : Fin 3) : Finset (ZX m₁ m₂ m₃) :=
  (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a ≠ l).map ⟨some, Option.some_injective _⟩

/-- the `x`-variables -/
def xVars : Finset (ZX m₁ m₂ m₃) := Finset.univ.map ⟨some, Option.some_injective _⟩

theorem onlyList_iff_homS (l : Fin 3) (p : Pwx m₁ m₂ m₃) :
    OnlyList l p ↔ HF.HomS (otherVars l) 0 p := by
  simp only [OnlyList, HF.HomS, otherVars, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.sum_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h c hc a ha
    by_contra h0; exact ha (h c hc a h0)
  · intro h c hc a ha
    by_contra h0; exact ha (h c hc a h0)

theorem homogX_iff_homS (p : Pwx m₁ m₂ m₃) : HomogX p ↔ ∃ δ, HF.HomS xVars δ p := by
  simp only [HomogX, HF.HomS, xVars, Finset.sum_map, Function.Embedding.coeFn_mk]

theorem homS_coverSubst {d : ℕ} (hd : 0 < d) {S : Finset (ZX m₁ m₂ m₃)} (hS : none ∉ S) {δ : ℕ}
    {f : Pwx m₁ m₂ m₃} (h : HF.HomS S δ f) : HF.HomS S δ (coverSubst d f) := by
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := (coverSubst_support hd f s).1 hs
  rw [← h s₀ hs₀]
  refine Finset.sum_congr rfl fun o ho => ?_
  rcases o with _ | a
  · exact absurd ho hS
  · simp [expandExp]

theorem coverSubst_ne_zero {d : ℕ} (hd : 0 < d) {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) :
    coverSubst d f ≠ 0 :=
  ne_zero_of_support (coverSubst_support hd f) hf

theorem onlyList_of_dvd_cover {d : ℕ} (hd : 0 < d) {l : Fin 3} {f F : Pwx m₁ m₂ m₃} (hf0 : f ≠ 0)
    (hf : OnlyList l f) (hF : F ∣ coverSubst d f) : OnlyList l F := by
  rw [onlyList_iff_homS] at hf ⊢
  obtain ⟨δ', hδ', h⟩ := HF.homS_of_dvd (coverSubst_ne_zero hd hf0)
    (homS_coverSubst hd (by simp [otherVars]) hf) hF
  rwa [Nat.le_zero.1 hδ'] at h

theorem homogX_of_dvd_cover {d : ℕ} (hd : 0 < d) {f F : Pwx m₁ m₂ m₃} (hf0 : f ≠ 0)
    (hf : HomogX f) (hF : F ∣ coverSubst d f) : HomogX F := by
  rw [homogX_iff_homS] at hf ⊢
  obtain ⟨δ, hδ⟩ := hf
  obtain ⟨δ', -, h⟩ := HF.homS_of_dvd (coverSubst_ne_zero hd hf0)
    (homS_coverSubst hd (by simp [xVars]) hδ) hF
  exact ⟨δ', h⟩

theorem homogX_of_dvd {p r : Pwx m₁ m₂ m₃} (hr : r ≠ 0) (hrh : HomogX r) (h : p ∣ r) : HomogX p := by
  rw [homogX_iff_homS] at hrh ⊢
  obtain ⟨δ, hδ⟩ := hrh
  obtain ⟨δ', -, h'⟩ := HF.homS_of_dvd hr hδ h
  exact ⟨δ', h'⟩

theorem homogX_mul {p q : Pwx m₁ m₂ m₃} (hp : HomogX p) (hq : HomogX q) : HomogX (p * q) := by
  rw [homogX_iff_homS] at hp hq ⊢
  obtain ⟨δ, hδ⟩ := hp
  obtain ⟨δ', hδ'⟩ := hq
  exact ⟨_, HF.homS_mul hδ hδ'⟩

/-- **the source-level data of the distinguished scalar** (see `ScalarData`; list and homogeneity fields
derived) -/
structure ScalarSource (T : Trio m₁ m₂ m₃) (f : Fin 3 → Pwx m₁ m₂ m₃) where
  d : ℕ
  hd : 0 < d
  F : Fin 3 → Pwx m₁ m₂ m₃
  F_irr : ∀ l, Irreducible (F l)
  F_prim : ∀ l, LaurentPrimitive (F l)
  F_dvd : ∀ l, F l ∣ coverSubst d (f l)
  F_conj : ∀ l, ∀ i < d, ∀ j < d, i ≠ j →
    ¬ Associated (rot (zetaPow d i) (F l)) (rot (zetaPow d j) (F l))
  F_graph : ∀ l, uPoly l ∣ atOne (F l)
  A' : Pwx m₁ m₂ m₃
  B : Pwx m₁ m₂ m₃
  A'_ne : A' ≠ 0
  B_ne : B ≠ 0
  A'_hom : HomogX A'
  B_hom : HomogX B
  fac_x : ∀ p, Irreducible p → p ∣ A' * B → InvolvesX p
  B_one : atOne B ≠ 0
  at_one : ∃ c : ℂ, c ≠ 0 ∧ atOne ((∏ l, F l) * A') = C c * (∏ l, uPoly l) * atOne B

/-- `ScalarSource → ScalarData`, given the properties of the projected equations -/
def ScalarSource.toScalarData {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃} (ss : ScalarSource T f)
    (hf : ∀ l, OnlyList l (f l) ∧ f l ≠ 0 ∧ HomogX (f l)) : ScalarData T f where
  d := ss.d
  hd := ss.hd
  F := ss.F
  F_list := fun l => onlyList_of_dvd_cover ss.hd (hf l).2.1 (hf l).1 (ss.F_dvd l)
  F_irr := ss.F_irr
  F_prim := ss.F_prim
  F_hom := fun l => homogX_of_dvd_cover ss.hd (hf l).2.1 (hf l).2.2 (ss.F_dvd l)
  F_dvd := ss.F_dvd
  F_conj := ss.F_conj
  F_graph := ss.F_graph
  A' := ss.A'
  B := ss.B
  A'_ne := ss.A'_ne
  B_ne := ss.B_ne
  fac_x := ss.fac_x
  fac_hom := fun p _ hp => homogX_of_dvd (mul_ne_zero ss.A'_ne ss.B_ne) (homogX_mul ss.A'_hom ss.B_hom) hp
  B_one := ss.B_one
  at_one := ss.at_one

/-- the hypothesis of `toScalarData` from the §3 data -/
theorem s3_hf {T : Trio m₁ m₂ m₃} (S3 : S3Data T) :
    ∀ l, OnlyList l (S3.f l) ∧ S3.f l ≠ 0 ∧ HomogX (S3.f l) := fun l =>
  ⟨(S3.hf l).1.1, (S3.hf l).2.1.ne_zero, (S3.hf l).2.2.2⟩

/-- **B4.13–B4.15, source level (named input)**: the source-level scalar data and the norm count
`𝒲(𝒟) < a` for every matched minimum -/
def ScalarSourceInput : Prop :=
  UnitaryRankBound → StripTheorem → ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T),
    ∃ ss : ScalarSource MM.T S3.f, (ss.toScalarData (s3_hf S3)).WidthBy (· < MM.T.A.mass)

theorem scalarInput_of_source (h : ScalarSourceInput) : ScalarInput := fun hU hstrip _ _ _ MM S3 => by
  obtain ⟨ss, hW⟩ := h hU hstrip MM S3
  exact ⟨_, hW⟩

/-- the main theorem's `CoverInput` from the source-level input -/
theorem coverInput_of_source (h : ScalarSourceInput) : CoverInput :=
  coverInput_of_scalar (scalarInput_of_source h)

/-- the quarter: from source-level scalar data with `𝒲(𝒟) ≤ 1/4`, the fields of `QB.QCoverData` -/
theorem quarterCover_of_source {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (ss : ScalarSource T S3.f)
    (hW : (ss.toScalarData (s3_hf S3)).WidthBy (· ≤ 1 / 4)) :
    ∃ cd : CoverData T (1 / 2) S3.f, width T cd.d (∏ j, cd.D j) ≤ 1 / 4 :=
  (ss.toScalarData (s3_hf S3)).coverData_le (by norm_num) hW

end S45

end Circle
