import P.QD.QD3Section

/-!
# QD/QD3Q29 — Q29 (`lem:w3-section`) split along the source, and the generic combination of (c)

Source: `w3-norm.tex` l.62–109, `lem:w3-section` and its proof. The norm count needs Q29 only in the form
`QD3.Q29InputSome` (nonvanishing for some lift `ι`). Here it is reduced to two named inputs along the proof:

* **`QuarterSectionY0`** (`lem:w3-section` (a), (b), l.66–67, proof l.80–100): for `0 < ε < η` and large admissible `Q`
  a section `Y₀` of form (coefficients of degree `≤ C` in `p`, powers in `[⌈Qb_a⌉, ⌊Qe_a⌋ + ⌊εQ⌋ + C]`)
  with values in `𝒰_Q`, on which, for every lift `ι`, some member of `Δ` is nonzero ((b): some member has a pole on
  `Y₀` at a point of `𝒮`, in particular is nonzero). Its proof in the source uses `lem:w3-degU` (`QD2.QuarterDegU`),
  the splitting of `𝒰_Q` on `ℙ¹` (bundle library), `lem:w3-polar` (b) (`QC2.QuarterPolarB`) and Q22
  (`QC.quarter_shortTest_of`).
* **`QuarterTranslates`** (first half of (c), l.101–107): from such a `Y₀`, finitely many sections of the same form
  (with a larger constant `C'`, depending on `ε`, `C` and the model) detect every member of `Δ`, for every lift: the
  translates `π_j(T) σ^j Y₀`, `σ : T ↦ qT, p ↦ M(T)^{-t} p`, `j < |Δ|`.

Proved here: **`exists_generic_comb`** (the second half of (c), l.107–108: "let `Y` be a generic constant combination"):
finitely many nonzero linear forms with coefficients in `K̄` do not all vanish at a common point of the moment curve
`(1, t, t², …)`, `t ∈ ℂ`; **`q29Some_of_split : QuarterSectionY0 → QuarterTranslates → Q29InputSome`**.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃
local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-! ### the generic combination -/

/-- **finitely many nonzero vectors `a_s ∈ K̄^k` have a common non-orthogonal point `(t^j)_j`, `t ∈ ℂ`** -/
theorem exists_moment_avoid {ι' : Type*} (S : Finset ι') {k : ℕ} (a : ι' → Fin k → 𝕂)
    (ha : ∀ s ∈ S, ∃ j, a s j ≠ 0) :
    ∃ t : ℂ, ∀ s ∈ S, ∑ j : Fin k, algebraMap ℂ 𝕂 (t ^ (j : ℕ)) * a s j ≠ 0 := by
  classical
  -- the polynomial `P_s = Σ_j a_s j X^j`
  let P : ι' → Polynomial 𝕂 := fun s => ∑ j : Fin k, Polynomial.C (a s j) * Polynomial.X ^ (j : ℕ)
  have hP : ∀ s ∈ S, P s ≠ 0 := by
    intro s hs h0
    obtain ⟨j, hj⟩ := ha s hs
    apply hj
    have := congrArg (fun p : Polynomial 𝕂 => p.coeff (j : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h).symm
    · intro h; exact absurd (Finset.mem_univ j) h
  have hfin : ∀ s ∈ S, {t : ℂ | (P s).eval (algebraMap ℂ 𝕂 t) = 0}.Finite := by
    intro s hs
    refine Set.Finite.subset (((P s).roots.toFinset.finite_toSet).preimage
      ((algebraMap ℂ 𝕂).injective.injOn)) ?_
    intro t ht
    simp only [Set.mem_setOf_eq] at ht
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots (hP s hs)).2 ht
  have hU : (⋃ s ∈ S, {t : ℂ | (P s).eval (algebraMap ℂ 𝕂 t) = 0}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun s hs => hfin s hs
  obtain ⟨t, ht⟩ := (Set.infinite_univ (α := ℂ)).diff hU |>.nonempty
  refine ⟨t, fun s hs h0 => ht.2 (Set.mem_biUnion hs ?_)⟩
  simp only [Set.mem_setOf_eq, P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, mul_comm]

theorem fieldXRange_comb (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (lo hi : Idx m₁ m₂ m₃ → ℤ) {k : ℕ}
    (cs : Fin k → Idx m₁ m₂ m₃ → ℤ → R₀) (γ : Fin k → ℂ) :
    fieldXRange T Q lo hi (fun a u => ∑ j, MvPolynomial.C (γ j) * cs j a u) =
      ∑ j, algebraMap ℂ Kf (γ j) • fieldXRange T Q lo hi (cs j) := by
  ext a
  simp only [fieldXRange, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, aeval_C,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
  ring

theorem toBar_sum_smul {k : ℕ} (Y : Fin k → Idx m₁ m₂ m₃ → Kf) (γ : Fin k → ℂ) :
    toBar (∑ j, algebraMap ℂ Kf (γ j) • Y j) = ∑ j, algebraMap ℂ 𝕂 (γ j) • toBar (Y j) := by
  ext a
  simp only [toBar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← IsScalarTower.algebraMap_apply]

/-- **a generic constant combination of a detecting family detects every member of `Δ`** -/
theorem exists_generic_comb (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (lo hi : Idx m₁ m₂ m₃ → ℤ) {k : ℕ} (cs : Fin k → Idx m₁ m₂ m₃ → ℤ → R₀) (ι : 𝕂 →+* 𝕂)
    (hdet : ∀ s ∈ Δ, ∃ j, lamT ED ι s (toBar (fieldXRange T Q lo hi (cs j))) ≠ 0) :
    ∃ γ : Fin k → ℂ, ∀ s ∈ Δ,
      lamT ED ι s (toBar (fieldXRange T Q lo hi (fun a u => ∑ j, MvPolynomial.C (γ j) * cs j a u))) ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_moment_avoid Δ (fun s j => lamT ED ι s (toBar (fieldXRange T Q lo hi (cs j)))) hdet
  refine ⟨fun j => t ^ (j : ℕ), fun s hs => ?_⟩
  rw [fieldXRange_comb, toBar_sum_smul, lamT_sum]
  simp only [lamT_smul]
  exact ht s hs

theorem totalDegree_comb {k : ℕ} (cs : Fin k → Idx m₁ m₂ m₃ → ℤ → R₀) (γ : Fin k → ℂ) {C : ℕ}
    (h : ∀ j a u, (cs j a u).totalDegree ≤ C) (a : Idx m₁ m₂ m₃) (u : ℤ) :
    (∑ j, MvPolynomial.C (γ j) * cs j a u).totalDegree ≤ C := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h j a u)

/-! ### the two named inputs -/

/-- **named input: `lem:w3-section` (a), (b)** (`w3-norm.tex` l.66–67, proof l.80–100) -/
def QuarterSectionY0 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c₀ : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c₀ a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c₀ ∈ quarterUQ ED Δ Q ∧
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
          ∃ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c₀)) ≠ 0

/-- **named input: the translates of `lem:w3-section` (c)** (`w3-norm.tex` l.101–107): a section `Y₀` of
form with values in `𝒰_Q` seen, for every lift, by some member of `Δ`, has finitely many companions of the same form
(constant `C'` depending on `ε`, `C` and the model) which together detect every member of `Δ` for every lift -/
def QuarterTranslates : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ ε : ℝ, 0 < ε → ∀ C : ℕ, ∃ C' : ℕ, ∀ Q : ℕ, ∀ [NeZero Q], (∀ l, ListGrid QM Q l) →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : ℕ → Idx m₁ m₂ m₃ → ℤ := fun C a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∀ c₀ : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c₀ a u).totalDegree ≤ C) →
        fieldXRange QM.T Q lo (hi C) c₀ ∈ quarterUQ ED Δ Q →
        (∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
          ∃ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo (hi C) c₀)) ≠ 0) →
        ∃ (k : ℕ) (cs : Fin k → Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
          (∀ j a u, (cs j a u).totalDegree ≤ C') ∧
          (∀ j, fieldXRange QM.T Q lo (hi C') (cs j) ∈ quarterUQ ED Δ Q) ∧
          ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
            ∀ s ∈ Δ, ∃ j, lamT ED ι s (toBar (fieldXRange QM.T Q lo (hi C') (cs j))) ≠ 0

/-- **Q29 (some lift) from (a)+(b) and the translates** -/
theorem q29Some_of_split (hY0 : QuarterSectionY0) (hTr : QuarterTranslates) : Q29InputSome := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨η, hη, H⟩ := hY0 QM S3 ED Δ hΔ
  obtain ⟨q₁, hq₁, Hg⟩ := exists_listGrid QM
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₀, Q₀, hq₀, HC⟩ := H ε hε hεη
  obtain ⟨C', HT⟩ := hTr QM S3 ED Δ hΔ ε hε C
  refine ⟨C', q₀ * q₁, Q₀, Nat.mul_pos hq₀ hq₁, fun Q _ hadm hQ₀ => ?_⟩
  have hadm0 : Admissible q₀ Q := ⟨hadm.1, (dvd_mul_right q₀ q₁).trans hadm.2⟩
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, (dvd_mul_left q₁ q₀).trans hadm.2⟩
  obtain ⟨c₀, h1, h2, h3⟩ := HC Q hadm0 hQ₀
  obtain ⟨k, cs, hdeg, hU, hdet⟩ := HT Q (Hg Q hadm1) c₀ h1 h2 h3
  obtain ⟨ι, hι⟩ := exists_substLift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hadm.1
  obtain ⟨γ, hγ⟩ := exists_generic_comb QM.T Q ED Δ _ _ cs ι (hdet ι hι)
  refine ⟨fun a u => ∑ j, MvPolynomial.C (γ j) * cs j a u, totalDegree_comb cs γ hdeg, ?_, ι, hι, hγ⟩
  rw [fieldXRange_comb]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hU j)

end Circle.QD3
