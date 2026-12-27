import P.S45.SepHCover

/-!
# S45/SepHFactor — the factors `F_i` (rows (2), (3)): one definition, the frozen analytic statements, the consumer

Source: w2-a7.tex l.756–758 ("Let `F_i(w,x_i)` be the primitive irreducible equation over `ℂ(w)` of the closure of the
projected distinguished graph"), `prop:w2-sep` (a) l.759–761 with proof l.767–769 ("`F_i(w,·)` vanishes on
`L_i ∩ ker n_i`"), (d) l.762–765 with proof l.783–790 ("the `d` polynomials `F_i(ζ^s w, x_i)` are pairwise
non-associate", "`f_i(w^d,·)` vanishes on the projected graph, so `F_i` and all its conjugates divide it").

**The definition.** `IsSepFactor S3 AF w d i p`: `p` is an irreducible factor of `f_i(w^d,x)` vanishing on
`L_i ∩ ker n_i` (`HvanAt`). In the paper `F_i` is such a factor, and the only one up to associates (the union of the
`L_i ∩ ker n_i` is dense in the irreducible hypersurface `{F_i = 0}`). `sepF` chooses one. Its fields `F_irr`,
`F_dvd`, `hvan` hold by construction (`sepF_spec`).

**Frozen (statements only, for another argument; analytic):**
* `SepFactorExists S3 AF w` (paper l.756–758, l.767–769, l.785–786): every list has such a factor.
* `SepConjAt S3 d` (paper l.762–765, l.783–785): for every irreducible factor `p` of `f_i(w^d,x)` the rotations
  `p(ζ^j w, x)`, `j < d`, are pairwise non-associate. (All irreducible factors of `f_i(w^d,x)` are conjugates up to
  units, `f_i` being irreducible and Laurent-primitive. So this is (d) for `F_i`, and it is independent of the
  choice.)

**Consumer.** `SepInputs`: at one active orbit, the base data of `SepCoverPre` (log equations, `hU`, `hsub`), the
power cover with the normalization (`PowerCoverNorm`, frozen in `SepHCover`), the two frozen statements above, and
the rows of other owners stated for EVERY choice of the factors: `hgraph` (`u_i ∣ p(1,x)`), `hmult` (the multiplicity argument:
multiplicity one in the numerator). **`cover_field_sepF`**: the field `cover` from `NormGridHyp`, the two graph
inputs, `PolarE` and `SepInputs` at every active orbit.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- `p(w,·)` vanishes on `L_i ∩ ker n_i` (w2-a7.tex l.767–769) -/
def HvanAt (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (i : Fin 3) (p : Pwx m₁ m₂ m₃) : Prop :=
  ∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → aeval (ptY w i y) p = 0

/-- **the definition of `F_i`**: an irreducible factor of `f_i(w^d, x)` vanishing on `L_i ∩ ker n_i` -/
def IsSepFactor (S3 : S3Data MM.T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (d : ℕ) (i : Fin 3)
    (p : Pwx m₁ m₂ m₃) : Prop :=
  Irreducible p ∧ p ∣ coverSubst d (S3.f i) ∧ HvanAt AF w i p

/-- **FROZEN STATEMENT (rows (2)/(3), existence and `hvan`)**: on every list an irreducible factor of
`f_i(w^{|Δ|}, x)` vanishing on `L_i ∩ ker n_i` (w2-a7.tex l.756–758, l.767–769, l.785–786). Not proved here. -/
def SepFactorExists (S3 : S3Data MM.T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) : Prop :=
  ∀ i : Fin 3, ∃ p, IsSepFactor S3 AF w Δ.card i p

/-- **FROZEN STATEMENT (row (2), `F_conj`)**: the rotations of every irreducible factor of `f_i(w^d,x)` are pairwise
non-associate (w2-a7.tex `prop:w2-sep` (d) l.762–765, proof l.783–785, by `lem:w2-polar`). Not proved here. -/
def SepConjAt (S3 : S3Data MM.T) (d : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ p : Pwx m₁ m₂ m₃, Irreducible p → p ∣ coverSubst d (S3.f i) →
    ∀ j < d, ∀ k < d, j ≠ k → ¬ Associated (rot (zetaPow d j) p) (rot (zetaPow d k) p)

open Classical in
/-- the chosen `F_i` -/
def sepF (S3 : S3Data MM.T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (i : Fin 3) : Pwx m₁ m₂ m₃ :=
  if h : ∃ p, IsSepFactor S3 AF w Δ.card i p then h.choose else 1

theorem sepF_spec {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂} (h : SepFactorExists S3 AF w) (i : Fin 3) :
    IsSepFactor S3 AF w Δ.card i (sepF S3 AF w i) := by
  classical
  unfold sepF
  rw [dif_pos (h i)]
  exact (h i).choose_spec

/-- **the inputs at one active orbit** -/
structure SepInputs (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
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
  /-- row (1), frozen: the power cover with the normalization -/
  hcover : PowerCoverNorm AF
  /-- rows (2)/(3), frozen: the factors exist, with `hvan`, for every normalized root -/
  hfac : ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) → ChartAtOne AF w →
    SepFactorExists S3 AF w
  /-- row (2), frozen: `F_conj` -/
  hconj : SepConjAt S3 Δ.card
  /-- the chart argument: `u_i ∣ F_i(1,x)`, for every choice of the factors -/
  hgraph : ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) → ChartAtOne AF w →
    ∀ i p, IsSepFactor S3 AF w Δ.card i p → uPoly i ∣ atOne p
  /-- the multiplicity argument: multiplicity one in the numerator of `S_*`, for every choice of the factors -/
  hmult : ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) → ChartAtOne AF w →
    ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, IsSepFactor S3 AF w Δ.card i (F i)) →
    ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T AF.ρ AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
      ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁

/-- the normalized root of `SepInputs` -/
def SepInputs.w (inp : SepInputs MM S3 ED Δ Dx) : 𝕂 := inp.hcover.choose

theorem SepInputs.w_spec (inp : SepInputs MM S3 ED Δ Dx) :
    inp.w ∈ eigenField ED inp.s₀ ∧ inp.w ^ Δ.card = polyBar (X none) ∧ ChartAtOne inp.AF inp.w :=
  inp.hcover.choose_spec

/-- `SepCoverPreE` from `SepInputs` (`F := sepF`) -/
def SepInputs.toPreE (inp : SepInputs MM S3 ED Δ Dx) : SepCoverPreE MM S3 ED Δ Dx where
  s₀ := inp.s₀
  hs₀ := inp.hs₀
  AF := inp.AF
  hS := inp.hS
  hi := inp.hi
  hii := inp.hii
  hiii := inp.hiii
  hU := inp.hU
  hsub := inp.hsub
  w := inp.w
  hw := inp.w_spec.2.1
  hwE := inp.w_spec.1
  F := sepF S3 inp.AF inp.w
  hvan := fun i => (sepF_spec (inp.hfac _ inp.w_spec.1 inp.w_spec.2.1 inp.w_spec.2.2) i).2.2

/-- `SepExtraH` from `SepInputs` -/
theorem SepInputs.extra (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepInputs MM S3 ED Δ Dx) :
    Nonempty (SepExtraH ((inp.toPreE.toPre hΔ).toIn hDx)) := by
  obtain ⟨hwE, hw, hch⟩ := inp.w_spec
  have hF := sepF_spec (inp.hfac _ hwE hw hch)
  exact ⟨⟨fun l => (hF l).1, fun l => (hF l).2.1,
    fun l => inp.hconj l _ (hF l).1 (hF l).2.1,
    fun l => inp.hgraph _ hwE hw hch l _ (hF l),
    fun Num Den hDen hrat hcop => ⟨inp.hmult _ hwE hw hch _ hF Num Den hDen hrat hcop,
      hch Num Den hDen hrat hcop⟩⟩⟩

/-- **the field `cover`** from `NormGridHyp`, the two graph inputs, `PolarE`, and `SepInputs` at every active orbit -/
theorem cover_field_sepF (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx ∧
        Nonempty (SepInputs MM S3 ED Δ Dx)) :
    CoverFieldStmt :=
  cover_field_preE hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, ⟨inp⟩⟩ := hC MM S3 ED Δ hΔ
    exact ⟨Dx, hDx, inp.toPreE, inp.extra hΔ hDx⟩

end Sep

end S45

end Circle
