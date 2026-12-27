import P.S45.SepHHomog
import P.S45.FieldGen

/-!
# S45/SepHCover — the power cover as a root of `z` in the field of `ℓ`

Source: w2-a7.tex l.632–640 (end of the proof of `prop:w2-mixed`: "The field `𝕃` generated over `ℂ(z)` by the
coefficients of these polynomials has the same stabilizer as `λ` …, so `[𝕃 : ℂ(z)] = |Δ| = d`") and `prop:w2-cover`
(l.645–647: "`C ≅ ℙ¹_w` with `z = w^d`, and the distinguished sheet (`ℓ`) lies over `w = 1`").

Row (1) of the cover inputs (`SepCoverPre`: `d`, `w`, `hw : w^d = z`, `hcard : |Δ| = d`,
`hstab : σ w = w → σ` fixes `ℓ`) is reduced here to the single statement

  **`w ∈ eigenField ED s₀` and `w^{|Δ|} = z`**

(the field `𝕂(ℓ)` generated over `𝕂 = ℂ(z,x)` by the values of `ℓ` on `H` contains a `|Δ|`-th root of `z`; in the
paper `w ∈ 𝕃 ⊆ 𝕂(ℓ)` by `prop:w2-cover`). Proof: `[𝕂(w) : 𝕂] = d` (`finrank_adjoin_root`: `1, w, …, w^{d-1}` are
independent over `𝕂`, since `f ↦ f(w,x)` is injective on `ℂ[w,x]` and the `w`-exponents of `f(w^d,x)·w^j` are
`≡ j mod d`), `[𝕂(ℓ) : 𝕂] = |Δ|` (B4.12 (iii), `eigenform_finrank'`), so `𝕂(w) = 𝕂(ℓ)`, and an automorphism fixing
`𝕂(ℓ)` fixes `ℓ` on `H` (`conj_ext`).

* `stab_of_root`: `hstab` from `w ∈ eigenField ED s₀`, `w^{|Δ|} = z`.
* `SepCoverPreE`: `SepCoverPre` with `d`, `hd`, `hcard`, `hstab` replaced by `hw : w^{|Δ|} = z` and
  `hwE : w ∈ eigenField ED s₀`; `SepCoverPreE.toPre`; **`cover_field_preE`** (with `SepExtraH`).
The normalization "`ℓ` lies over `w = 1`" (statement finding of the admission test) is not a field: it is carried
by the chart clauses of `SepExtraH.low` for the same `w`, which must therefore be supplied with this `w`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### `1, w, …, w^{d-1}` are independent over `ℂ(z,x)` -/

theorem coeff_coverSubst_expand {d : ℕ} (hd : 0 < d) (c : Pwx m₁ m₂ m₃) (s : ZX m₁ m₂ m₃ →₀ ℕ) :
    (coverSubst d c).coeff (expandExp d s) = c.coeff s := by
  classical
  conv_lhs => rw [c.as_sum]
  rw [← coverHom_apply, map_sum, coeff_sum]
  simp only [coverHom_apply, coverSubst_monomial, one_mul, coeff_monomial]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts; rw [if_neg]; exact fun h => hts (expandExp_injective hd h).symm
  · intro hs; rw [if_pos rfl]; exact notMem_support_iff.1 hs

theorem coeff_cover_mul {d : ℕ} (hd : 0 < d) (c : Pwx m₁ m₂ m₃) {i j : ℕ} (hi : i < d) (hj : j < d)
    (s₀ : ZX m₁ m₂ m₃ →₀ ℕ) :
    (coverSubst d c * X none ^ j).coeff (expandExp d s₀ + Finsupp.single none i) =
      if j = i then c.coeff s₀ else 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_mul_monomial']
  split_ifs with hle hji hji
  · subst hji; rw [add_tsub_cancel_right, coeff_coverSubst_expand hd, mul_one]
  · rw [mul_one]
    refine notMem_support_iff.1 fun hm => hji ?_
    obtain ⟨s, -, hs⟩ := (coverSubst_support hd c _).1 hm
    have h1 := congrArg (fun f => f none) hs
    have h2 : (Finsupp.single none j : ZX m₁ m₂ m₃ →₀ ℕ) none ≤
        (expandExp d s₀ + Finsupp.single none i : ZX m₁ m₂ m₃ →₀ ℕ) none := hle none
    simp only [expandExp, Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, Finsupp.coe_tsub,
      Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same] at h1 h2
    -- `d * s none = d * s₀ none + i - j`
    have h3 : d * s none + j = d * s₀ none + i := by omega
    have h4 := congrArg (· % d) h3
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h4
    exact h4
  · exfalso; subst hji
    exact hle (le_add_left le_rfl)
  · rfl

/-- **the `w`-grading modulo `d`**: `Σ_{j<d} c_j(w^d,x) w^j = 0` forces every `c_j = 0` -/
theorem cover_sum_eq_zero {d : ℕ} (hd : 0 < d) (c : ℕ → Pwx m₁ m₂ m₃)
    (h : ∑ j ∈ Finset.range d, coverSubst d (c j) * X none ^ j = 0) : ∀ i < d, c i = 0 := by
  classical
  intro i hi
  by_contra hci
  obtain ⟨s₀, hs₀⟩ := ne_zero_iff.1 hci
  have := congrArg (fun f : Pwx m₁ m₂ m₃ => f.coeff (expandExp d s₀ + Finsupp.single none i)) h
  simp only [coeff_sum, MvPolynomial.coeff_zero] at this
  rw [Finset.sum_congr rfl fun j hj => coeff_cover_mul hd (c j) hi (Finset.mem_range.1 hj) s₀,
    Finset.sum_ite_eq' (Finset.range d) i, if_pos (Finset.mem_range.2 hi)] at this
  exact hs₀ this


/-- a nonzero polynomial over `ℂ(z,x)` killing a `d`-th root of `z` has degree `≥ d` -/
theorem le_natDegree_of_root {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) {q : Polynomial (Kzx m₁ m₂ m₃)}
    (hq : q ≠ 0) (hqw : Polynomial.aeval w q = 0) : d ≤ q.natDegree := by
  classical
  by_contra hlt
  push_neg at hlt
  set q' := IsLocalization.integerNormalization (nonZeroDivisors (Pwx m₁ m₂ m₃)) q
  have hq'0 : q' ≠ 0 := fun h => hq ((IsFractionRing.integerNormalization_eq_zero_iff).1 h)
  have hq'w : Polynomial.aeval w q' = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ q hqw
  have hdeg : q'.natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) hlt
    have h1 : j ∉ q.support := by
      rw [Polynomial.mem_support_iff, not_not]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
    have h2 : j ∉ q'.support := fun h => h1 (IsLocalization.integerNormalization_support _ q h)
    rwa [Polynomial.mem_support_iff, not_not] at h2
  rw [Polynomial.aeval_eq_sum_range' hdeg] at hq'w
  set P : Pwx m₁ m₂ m₃ := ∑ j ∈ Finset.range d, coverSubst d (q'.coeff j) * X none ^ j
  have hP : evw w P = 0 := by
    rw [← hq'w, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, evw_X_none, evw_coverSubst hw, Algebra.smul_def]
    rfl
  have hP0 : P = 0 := by
    by_contra hne; exact evw_ne_zero hd hw hne hP
  have hc := cover_sum_eq_zero hd _ hP0
  apply hq'0
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  by_cases hj : j < d
  · exact hc j hj
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **`[ℂ(z,x)(w) : ℂ(z,x)] = d`** for `w^d = z` -/
theorem finrank_adjoin_root {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) :
    Module.finrank (Kzx m₁ m₂ m₃) (IntermediateField.adjoin (Kzx m₁ m₂ m₃) {w}) = d := by
  have hint : IsIntegral (Kzx m₁ m₂ m₃) w := Algebra.IsIntegral.isIntegral w
  rw [IntermediateField.adjoin.finrank hint]
  refine le_antisymm ?_ (le_natDegree_of_root hd hw (minpoly.ne_zero hint) (minpoly.aeval _ _))
  set z : Kzx m₁ m₂ m₃ := algebraMap _ _ (X none : Pwx m₁ m₂ m₃)
  have hp0 : (Polynomial.X ^ d - Polynomial.C z : Polynomial (Kzx m₁ m₂ m₃)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hd z
  have hpw : Polynomial.aeval w (Polynomial.X ^ d - Polynomial.C z) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hw, sub_eq_zero]; rfl
  have := minpoly.degree_le_of_ne_zero (Kzx m₁ m₂ m₃) w hp0 hpw
  rw [Polynomial.degree_X_pow_sub_C hd] at this
  exact Polynomial.natDegree_le_of_degree_le this

/-! ### `hstab` from a root of `z` in the field of `ℓ` -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}

/-- an automorphism fixing the field of `ℓ_s` fixes `ℓ_s` on `H` -/
theorem conj_self_of_fix {σ : Gal m₁ m₂ m₃} {s : Fin ED.n} (h : ∀ x ∈ eigenField ED s, σ x = x) :
    Conj ED σ s s :=
  conj_ext σ _ _ fun k hk => (h _ (IntermediateField.subset_adjoin _ _ ⟨k, hk, rfl⟩)).symm

/-- **`hstab` from `w ∈ 𝕂(ℓ)`, `w^{|Δ|} = z`** -/
theorem stab_of_root {w : 𝕂} {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hcl : GalClosed ED Δ) {s₀ : Fin ED.n}
    (hs₀ : s₀ ∈ Δ) (hd1 : ED.d s₀ ≠ 0) (hw : w ^ Δ.card = polyBar (X none)) (hwE : w ∈ eigenField ED s₀) :
    ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀ := by
  intro σ hσ
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀⟩
  have hle : IntermediateField.adjoin (Kzx m₁ m₂ m₃) {w} ≤ eigenField ED s₀ :=
    (IntermediateField.adjoin_simple_le_iff).2 hwE
  have _ := eigenField_finiteDimensional ED s₀
  have heq : IntermediateField.adjoin (Kzx m₁ m₂ m₃) {w} = eigenField ED s₀ :=
    IntermediateField.eq_of_le_of_finrank_eq hle
      (by rw [finrank_adjoin_root hpos hw, eigenform_finrank' horb hcl hs₀ hd1])
  refine conj_self_of_fix fun x hx => ?_
  rw [← heq] at hx
  have hfix : σ ∈ (IntermediateField.adjoin (Kzx m₁ m₂ m₃) {w}).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    refine IntermediateField.adjoin_induction (F := Kzx m₁ m₂ m₃) (s := {w})
      (motive := fun y _ => σ y = y) (fun y hy => ?_) (fun c => σ.commutes c)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy])
      (fun x _ hx => by rw [map_inv₀, hx]) (fun x y _ _ hx hy => by rw [map_mul, hx, hy]) hy
    rw [Set.mem_singleton_iff.1 hy]; exact hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix x hx

/-! ### FROZEN: the power cover with the normalization (row (1), for another argument) -/

/-- **`prop:w2-cover` in the `K̄` form (w2-a7.tex l.645–647, with l.632–640)**: the field `𝕂(ℓ)` of `ℓ = λ_{s₀}`
(B4.12 (iii)) contains a `|Δ|`-th root of `z`. (In the paper: `𝕃 = ℂ(w) ⊆ 𝕂(ℓ)`, `z = w^d`, `d = |Δ|`.) No
normalization: with `w`, every `ζ^j w` is again such a root (`powerRoot_rot`). -/
def PowerRootIn {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (s₀ : Fin ED.n) : Prop :=
  ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none)

/-- the chart at `w = 1` for the root `w` (w2-a7.tex l.798–799, "`S_*(1,x) = ∏ u_i` is finite and nonzero"):
in every lowest-terms representation `S_* = Num(w,x)/Den(w,x)`, `Den(1,x) ≠ 0`, `Num(1,x) ≠ 0` and
`Num(1,x) = c ∏ u_l · Den(1,x)`. For the right root among the `ζ^j w` this is the normalization of `prop:w2-cover`
("the distinguished sheet (`ℓ`) lies over `w = 1`", l.647): replacing `w` by `ζ w` replaces `Num(1,x)` by
`Num(ζ^{-1},x)` -/
def ChartAtOne {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    atOne Den ≠ 0 ∧ atOne Num ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ atOne Num = C c * (∏ l, uPoly l) * atOne Den

/-- **FROZEN STATEMENT (row (1)): the power cover with the normalization `w(P_*) = 1`**
(w2-a7.tex `prop:w2-cover` l.645–647 with l.632–640; the normalization "the distinguished sheet (`ℓ`) lies over
`w = 1`" in the form of the chart at `w = 1`, l.798–799). Not proved here. -/
def PowerCoverNorm {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s₀) : Prop :=
  ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none) ∧ ChartAtOne AF w

/-- with a root `w`, every `ζ^j w` is a root in `𝕂(ℓ)` -/
theorem powerRoot_rot {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s₀ : Fin ED.n} {w : 𝕂}
    (hwE : w ∈ eigenField ED s₀) (hw : w ^ Δ.card = polyBar (X none)) (j : ℕ) :
    algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w ∈ eigenField ED s₀ ∧
      (algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w) ^ Δ.card = polyBar (X none) := by
  refine ⟨mul_mem ?_ hwE, ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂]
    exact IntermediateField.algebraMap_mem _ _
  · by_cases hd : Δ.card = 0
    · rw [hd, pow_zero] at hw ⊢; exact hw
    have h1 : zetaPow Δ.card j ^ Δ.card = 1 := by
      rw [zetaPow_eq, ← pow_mul, mul_comm, pow_mul, (zetaPow_primitive (Nat.pos_of_ne_zero hd)).pow_eq_one,
        one_pow]
    rw [mul_pow, ← map_pow, h1, map_one, one_mul, hw]

/-- **decoupling of the normalization**: `PowerCoverNorm` from `PowerRootIn` and the chart statement "for every root
`w` in `𝕂(ℓ)`, the chart at `w = 1` holds for some `ζ^j w`" -/
theorem powerCoverNorm_of {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s₀) (hR : PowerRootIn ED Δ s₀)
    (hC : ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) →
      ∃ j, ChartAtOne AF (algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w)) :
    PowerCoverNorm AF := by
  obtain ⟨w, hwE, hw⟩ := hR
  obtain ⟨j, hj⟩ := hC w hwE hw
  obtain ⟨h1, h2⟩ := powerRoot_rot hwE hw j
  exact ⟨_, h1, h2, hj⟩

/-! ### Consumer form -/

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `SepCoverPre` with the power cover in the form "`w ∈ 𝕂(ℓ)`, `w^{|Δ|} = z`" -/
structure SepCoverPreE (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 MM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 MM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = ED.lam s₀ g
  hU : ConormalUnique ED s₀
  hsub : Submersive AF
  /-- `prop:w2-cover` with the end of `prop:w2-mixed`: a `|Δ|`-th root of `z` in the field of `ℓ` -/
  w : 𝕂
  hw : w ^ Δ.card = polyBar (X none)
  hwE : w ∈ eigenField ED s₀
  F : Fin 3 → Pwx m₁ m₂ m₃
  hvan : ∀ i, ∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → aeval (ptY w i y) (F i) = 0

/-- `SepCoverPre` from `SepCoverPreE` -/
def SepCoverPreE.toPre (hΔ : IsPositiveActive MM S3 ED Δ) (pre : SepCoverPreE MM S3 ED Δ Dx) :
    SepCoverPre MM S3 ED Δ Dx where
  s₀ := pre.s₀
  hs₀ := pre.hs₀
  AF := pre.AF
  hS := pre.hS
  hi := pre.hi
  hii := pre.hii
  hiii := pre.hiii
  hU := pre.hU
  hsub := pre.hsub
  d := Δ.card
  hd := Finset.card_pos.2 ⟨pre.s₀, pre.hs₀⟩
  w := pre.w
  hw := pre.hw
  hcard := rfl
  hstab := by
    have hcl := galClosed_of_positive hΔ
    obtain ⟨-, -, -, -, -, -, -, horb, hd1, -⟩ := hΔ
    exact stab_of_root horb hcl pre.hs₀ (by rw [hd1 _ pre.hs₀]; exact one_ne_zero) pre.hw pre.hwE
  F := pre.F
  hvan := pre.hvan

/-- **the field `cover`** as `cover_field_preH`, with the power cover in the form `SepCoverPreE` -/
theorem cover_field_preE (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ),
      ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
        (pre : SepCoverPreE MM S3 ED Δ Dx), Nonempty (SepExtraH ((pre.toPre hΔ).toIn hDx))) :
    CoverFieldStmt :=
  cover_field_preH hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, pre, hex⟩ := hC MM S3 ED Δ hΔ
    exact ⟨Dx, hDx, pre.toPre hΔ, hex⟩

end Sep

end S45

end Circle
