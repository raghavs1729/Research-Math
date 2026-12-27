import P.S45.SepA
import P.QD.QGScalar

/-!
# QD/QGScalarPre — the preferred form of the separation inputs (`SepCoverIn`, `SepCoverPre`) at the quarter

the cover argument (`P/S45/SepCover.lean`, `P/S45/SepA.lean`, copied unchanged) derives `SepSource`
from the power cover in the paper's form (`w^d = z`, `|Δ| = d`, `Stab(w) ⊆ Stab(ℓ)`, `ConormalUnique`), deriving the
Galois action `e`, `τ`, the lowest-terms `S_* = Num/Den` and `pol`; `SepCoverPre` further replaces the identity (a)
by the chart's submersion and the vanishing of `F_i(w,·)` on `L_i ∩ ker n_i` (`w2-a7.tex` l.767–769, `sepA_of`).
Here the same with `MM.T ↦ QM.T`, `𝒰 = quarterU ED Δ`, and the orbit facts from `IsQuarterActive` (script
substitution; hand edits: `horb := hΔ.1`, `d_s = 1` from `hΔ.2.1`, Galois-closedness from `galClosed_active`).
At the quarter: `prop:w3-cover` (`w3-norm.tex` l.169–173), `prop:w3-sep` l.201–229 (its proof of absolute
irreducibility repeats the vanishing on `L_i ∩ ker n_i`, l.215–218).

* `q_src_of_cover : … → QSepCoverIn → QSepExtraIn → ∃ src : QSepSource, Nonempty (QSepExtra src)`;
* `quarterScalarT_of_pre` — **`QuarterScalarTInput`** from, at every active quarter orbit,
  `∃ Dx (hDx : PdExt Dx) (pre : QSepCoverPre …), Nonempty (QSepExtraIn (pre.toIn hDx))` (`cover_field_pre`
  hypothesis at the quarter).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the source statements, with the power cover in the paper's form** (see the module doc) -/
structure QSepCoverIn (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  hS : Sval 𝕂 QM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 QM.T AF.nv i a * Sval 𝕂 QM.T AF.ρ AF.nv = Dx a (Sval 𝕂 QM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 QM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 QM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 QM.T, ∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a = ED.lam s₀ g
  /-- B4.3: the conormals of `ℓ` are unique up to scalars -/
  hU : ConormalUnique ED s₀
  /-- `prop:w2-cover`: `z = w^d`, `d = |Δ|` -/
  d : ℕ
  hd : 0 < d
  w : 𝕂
  hw : w ^ d = polyBar (X none)
  hcard : Δ.card = d
  /-- every automorphism fixing `w` fixes `ℓ` (`𝕃 ⊆ ℂ(w)`: "`𝕃` has the same stabilizer as `λ`") -/
  hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀
  /-- `prop:w2-sep` (a) -/
  F : Fin 3 → Pwx m₁ m₂ m₃
  sepA : ∀ i, ∀ g ∈ Gsp ED Δ, ∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a ≠ 0 →
    aeval (subPt w i g (∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a)) (F i) = 0

/-- the bijection `Fin d ≃ Δ` and the automorphisms `τ_j` with `τ_j w = ζ^j w` -/
theorem q_exists_e_tau (hΔ : IsQuarterActive QM S3 ED Δ) (inp : QSepCoverIn QM S3 ED Δ Dx) :
    ∃ (e : Fin inp.d ≃ Δ) (τ : Fin inp.d → Gal m₁ m₂ m₃),
      (∀ j, τ j inp.w = algebraMap ℂ 𝕂 (zetaPow inp.d j) * inp.w) ∧ ∀ j, Conj ED (τ j) inp.s₀ (e j) := by
  classical
  have horb := hΔ.1
  choose σ hσ using fun t : Δ => conj_of_orbit horb inp.hs₀ t.2
  choose k hk hkσ using fun t : Δ => gal_w_root inp.hd inp.hw (σ t)
  set kf : Δ → Fin inp.d := fun t => ⟨k t, hk t⟩
  have hinj : Function.Injective kf := by
    intro t t' htt
    have hkk : k t = k t' := congrArg Fin.val htt
    have hww : σ t inp.w = σ t' inp.w := by rw [hkσ, hkσ, hkk]
    set ρ := (σ t).trans (σ t').symm
    have hρ : ρ inp.w = inp.w := by
      show (σ t').symm (σ t inp.w) = inp.w
      rw [hww, AlgEquiv.symm_apply_apply]
    have h1 := conj_comp (inp.hstab ρ hρ) (hσ t')
    have e : ρ.trans (σ t') = σ t := by
      ext x; show (σ t') ((σ t').symm (σ t x)) = σ t x; rw [AlgEquiv.apply_symm_apply]
    rw [e] at h1
    exact Subtype.ext (Conj.unique (hσ t) h1)
  have hbij : Function.Bijective kf :=
    (Fintype.bijective_iff_injective_and_card kf).2 ⟨hinj, by simp [inp.hcard]⟩
  set e := (Equiv.ofBijective kf hbij).symm
  refine ⟨e, fun j => σ (e j), fun j => ?_, fun j => hσ (e j)⟩
  have hkj : k (e j) = j := by
    have := (Equiv.ofBijective kf hbij).apply_symm_apply j
    exact congrArg Fin.val this
  rw [hkσ, hkj]

/-- **`S_*` and `ℓ(Y)` lie in `ℂ(z,x)(w)`**: elements fixed by every automorphism fixing `ℓ` -/
theorem q_mem_adjoin_w (inp : QSepCoverIn QM S3 ED Δ Dx) {y : 𝕂}
    (hy : ∀ σ : Gal m₁ m₂ m₃, Conj ED σ inp.s₀ inp.s₀ → σ y = y) :
    ∃ r s : Polynomial (Kzx m₁ m₂ m₃), y = Polynomial.aeval inp.w r / Polynomial.aeval inp.w s := by
  have h : y ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {inp.w} := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin (Kzx m₁ m₂ m₃) {inp.w}),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    refine hy σ (inp.hstab σ ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self _ _)
  exact (IntermediateField.mem_adjoin_simple_iff (F := Kzx m₁ m₂ m₃) (α := inp.w) y).1 h

/-- a quotient `r(w)/s(w)` as a quotient of polynomials in `(w, x)` -/
theorem q_rat_of_adjoin (inp : QSepCoverIn QM S3 ED Δ Dx) {y : 𝕂} {r s : Polynomial (Kzx m₁ m₂ m₃)}
    (hy : y = Polynomial.aeval inp.w r / Polynomial.aeval inp.w s) (hs : Polynomial.aeval inp.w s ≠ 0) :
    ∃ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 ∧ y * evw inp.w Den = evw inp.w Num := by
  obtain ⟨br, Pr, hbr, hPr⟩ := clear_denom inp.hw r
  obtain ⟨bs, Ps, hbs, hPs⟩ := clear_denom inp.hw s
  have hbr' : polyBar br ≠ 0 := fun h => hbr (polyBar_injective (by rw [h, polyBar_zero']))
  have hbs' : polyBar bs ≠ 0 := fun h => hbs (polyBar_injective (by rw [h, polyBar_zero']))
  refine ⟨Pr * coverSubst inp.d bs, Ps * coverSubst inp.d br, ?_, ?_⟩
  · intro h0
    have := congrArg (evw inp.w) h0
    rw [map_mul, map_zero, evw_coverSubst inp.hw, ← hPs] at this
    exact mul_ne_zero (mul_ne_zero hbs' hs) hbr' this
  · rw [map_mul, map_mul, evw_coverSubst inp.hw, evw_coverSubst inp.hw, ← hPr, ← hPs, hy]
    field_simp

/-- `S_*` is fixed by every automorphism fixing `ℓ` (B4.3 uniqueness) -/
theorem q_sval_fixed (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (inp : QSepCoverIn QM S3 ED Δ Dx)
    (σ : Gal m₁ m₂ m₃) (hσ : Conj ED σ inp.s₀ inp.s₀) :
    σ (Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv) = Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv := by
  have hcl := galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1
  have hd1 : ED.d inp.s₀ ≠ 0 := by
    rw [hΔ.2.1 _ inp.hs₀]; exact one_ne_zero
  have hσS : σ (Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv) =
      Sval 𝕂 QM.T (inp.AF.conj hDx hcl σ hσ).ρ (inp.AF.conj hDx hcl σ hσ).nv := by
    simp only [Sval, map_mul, map_prod, map_sum, ActiveForm.conj, act, xF, AlgEquiv.commutes]
  rw [hσS]
  exact sval_unique inp.hU (tau_nondeg hd1) _ _

/-- **`ℓ(Y) ∈ ℂ[w,x]`** for positive fields -/
theorem q_pol_of (hΔ : IsQuarterActive QM S3 ED Δ) (inp : QSepCoverIn QM S3 ED Δ Dx) :
    ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ →
      ∃ P : Pwx m₁ m₂ m₃, ED.lam inp.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw inp.w P := by
  intro Y hY
  have hle := quarterU_le_Hgen ED Δ
  have hYH := hle hY
  have hker := toBar_mem_kerF hYH
  obtain ⟨r, s, hrs⟩ := q_mem_adjoin_w inp
    (y := ED.lam inp.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) fun σ hσ => conj_toBar hσ hker
  by_cases hs : Polynomial.aeval inp.w s = 0
  · exact ⟨0, by rw [map_zero, hrs, hs, div_zero]⟩
  obtain ⟨Num, Den, hDen, hrat⟩ := q_rat_of_adjoin inp hrs hs
  have hd1 : ∀ s ∈ Δ, ED.d s = 1 := hΔ.2.1
  exact poly_of_integral inp.hd inp.hw hDen hrat (hint_of ED hd1 hYH ⟨inp.s₀, inp.hs₀⟩)

/-- **`S_*` is rational in `(w,x)`**, in lowest terms -/
theorem q_exists_rep_sval (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (inp : QSepCoverIn QM S3 ED Δ Dx) :
    ∃ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 ∧ Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num ∧
      ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den := by
  obtain ⟨r, s, hrs⟩ := q_mem_adjoin_w inp (q_sval_fixed hΔ hDx inp)
  have hs : Polynomial.aeval inp.w s ≠ 0 := fun h => inp.hS (by rw [hrs, h, div_zero])
  obtain ⟨Num, Den, hDen, hrat⟩ := q_rat_of_adjoin inp hrs hs
  exact exists_coprime inp.hd inp.hw _ Den hDen Num hrat

/-- **the remaining source statements, for the lowest-terms representation of `S_*`** (as `SepExtra`, but
stated for every representation `S_* = Num(w,x)/Den(w,x)` in lowest terms; these are unique up to a constant) -/
structure QSepExtraIn (inp : QSepCoverIn QM S3 ED Δ Dx) where
  F_irr : ∀ l, Irreducible (inp.F l)
  F_dvd : ∀ l, inp.F l ∣ coverSubst inp.d (S3.f l)
  F_conj : ∀ l, ∀ i < inp.d, ∀ j < inp.d, i ≠ j →
    ¬ Associated (rot (zetaPow inp.d i) (inp.F l)) (rot (zetaPow inp.d j) (inp.F l))
  F_graph : ∀ l, uPoly l ∣ atOne (inp.F l)
  low : ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 →
    Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    (∃ Num₁, Num = (∏ l, inp.F l) * Num₁ ∧ ∀ l, ¬ inp.F l ∣ Num₁) ∧ HomogX Num ∧ HomogX Den ∧
      atOne Den ≠ 0 ∧ atOne Num ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ atOne Num = C c * (∏ l, uPoly l) * atOne Den

/-- the quarter source statements (`QSepSource`, `QSepExtra`) from the power cover in the paper's form -/
theorem q_src_of_cover (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (inp : QSepCoverIn QM S3 ED Δ Dx) (ex : QSepExtraIn inp) :
    ∃ src : QSepSource QM S3 ED Δ Dx, Nonempty (QSepExtra src) := by
  obtain ⟨e, τ, hτw, hτc⟩ := q_exists_e_tau hΔ inp
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := q_exists_rep_sval hΔ hDx inp
  let src : QSepSource QM S3 ED Δ Dx := ⟨inp.s₀, inp.hs₀, inp.AF, inp.hS, inp.hi, inp.hii, inp.hiii,
    inp.d, inp.hd, inp.w, inp.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, q_pol_of hΔ inp, inp.F,
    inp.sepA⟩
  obtain ⟨⟨Num₁, hmult, hmult1⟩, hhN, hhD, hcD, hcN, hch⟩ := ex.low Num Den hDen hrat hcop
  exact ⟨src, ⟨ex.F_irr, Num₁, hmult, hmult1, ex.F_dvd, ex.F_conj, ex.F_graph, hhN, hhD, hcD, hcN, hch⟩⟩

/-- `SepCoverIn` with the identity (a) replaced by the chart's submersion and the vanishing of `F_i(w,·)` on
`L_i ∩ ker n_i` -/
structure QSepCoverPre (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  hS : Sval 𝕂 QM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 QM.T AF.nv i a * Sval 𝕂 QM.T AF.ρ AF.nv = Dx a (Sval 𝕂 QM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 QM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 QM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 QM.T, ∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a = ED.lam s₀ g
  hU : ConormalUnique ED s₀
  /-- the conormal map is a submersion (B4.3 chart input) -/
  hsub : Submersive AF
  d : ℕ
  hd : 0 < d
  w : 𝕂
  hw : w ^ d = polyBar (X none)
  hcard : Δ.card = d
  hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀
  F : Fin 3 → Pwx m₁ m₂ m₃
  /-- `F_i(w,·)` vanishes on `L_i ∩ ker n_i` -/
  hvan : ∀ i, ∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → aeval (ptY w i y) (F i) = 0

/-- `SepCoverIn` from `SepCoverPre` -/
def QSepCoverPre.toIn (hDx : PdExt Dx) (pre : QSepCoverPre QM S3 ED Δ Dx) : QSepCoverIn QM S3 ED Δ Dx :=
  ⟨pre.s₀, pre.hs₀, pre.AF, pre.hS, pre.hi, pre.hii, pre.hiii, pre.hU, pre.d, pre.hd, pre.w, pre.hw,
    pre.hcard, pre.hstab, pre.F, sepA_of hDx pre.AF pre.hS pre.hi pre.hsub pre.w pre.F pre.hvan⟩


/-- **`QuarterScalarTInput`** from the preferred separation inputs at the quarter -/
theorem quarterScalarT_of_pre
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
      ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
        (pre : QSepCoverPre QM S3 ED Δ Dx), Nonempty (QSepExtraIn (pre.toIn hDx))) :
    QuarterScalarTInput :=
  quarterScalarT_of fun QM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, pre, ⟨ex⟩⟩ := hC QM S3 ED Δ hΔ
    exact ⟨Dx, hDx, q_src_of_cover hΔ hDx (pre.toIn hDx) ex⟩

end Circle.QD
