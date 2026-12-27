import P.S45.SepScalar
import P.QD.CoverTangent
import P.QD.QGTangentE

/-!
# QD/QGScalar — `QuarterScalarTInput` from the quarter form of the source statements of `prop:w2-sep`

Source: `w3-norm.tex` l.201–211 (`prop:w3-sep`), l.231–239 (proof of Step B:cover), via `w2-a7.tex` l.645–805
(`prop:w2-cover`, `prop:w2-sep` (a), (b), (d)); the positive fields replaced by polynomial kernel fields with values in
`𝒰` by `lem:w3-Zprops` (`w3-norm.tex` l.21–41: in `prop:w2-sep` only (a), (b), (c) of that lemma, `lem:w2-ram`,
`lem:w2-tangdiv`, the norm count and the polar calculation are used).

Main case: the cover argument (/): `Sep.sepBQ_of`, `Sep.scalarSource_of` from `SepSource`,
`SepExtra` (files `SepCenter`, `SepLocal`, `SepB`, `SepScalar` and the cover files they import copied unchanged).
Here, by script substitution and four hand edits:

* `QSepSource QM S3 ED Δ Dx`, `QSepExtra src` — `SepSource`, `SepExtra` with `MM.T ↦ QM.T`; the field `pol`
  (`ℓ(Y) ∈ ℂ[w,x]`) quantifies over polynomial `Y` with values in `𝒰 = quarterU ED Δ` instead of the fields of
  every positive plane (`prop:w2-mixed` l.590–594, 632–640, at the quarter by `lem:w3-Zprops` (a)).
* `q_posField_facts` — the positive-plane facts (`𝒰 ≤ H`, `active 𝒰 = Δ`, `Δ ≠ ∅`, Galois-closedness of `Δ`)
  from `IsQuarterActive` (`quarterU_le_Hgen`, `galClosed_active`).
* `q_sepBQ_of` — `prop:w2-sep` (b) at the quarter: the proof verbatim, conclusion `L ∣ N(Y)` for every quarter
  field `Y` (exponent `1`, no grid order: the quarter's `𝒰` does not depend on `Q`).
* `q_scalarSource_of` — `scalarSource_of` verbatim.
* `quarterScalarT_of` — **`QuarterScalarTInput`, exactly the form `QD.cover_final` consumes**, from: at every active
  quarter orbit, `∃ Dx, PdExt Dx ∧ ∃ src : QSepSource …, Nonempty (QSepExtra src)`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **the source statements used by the proof of `prop:w2-sep` (b)** (see the module doc) -/
structure QSepSource (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) where
  /-- the distinguished active eigenform `ℓ = λ_{s₀}` and its active form (B4.3) -/
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  /-- (eq:w2-log): B4.4 for `AF` -/
  hS : Sval 𝕂 QM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 QM.T AF.nv i a * Sval 𝕂 QM.T AF.ρ AF.nv = Dx a (Sval 𝕂 QM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 QM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 QM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 QM.T, ∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a = ED.lam s₀ g
  /-- `prop:w2-cover`: `z = w^d`, the Galois action `w ↦ ζ^j w` matching `Δ` -/
  d : ℕ
  hd : 0 < d
  w : 𝕂
  hw : w ^ d = polyBar (X none)
  e : Fin d ≃ Δ
  τ : Fin d → Gal m₁ m₂ m₃
  τw : ∀ j, τ j w = algebraMap ℂ 𝕂 (zetaPow d j) * w
  τc : ∀ j, Conj ED (τ j) s₀ (e j)
  /-- `S_*` is rational in `(w, x)`, in lowest terms -/
  Num : Pwx m₁ m₂ m₃
  Den : Pwx m₁ m₂ m₃
  Den_ne : Den ≠ 0
  rat : Sval 𝕂 QM.T AF.ρ AF.nv * evw w Den = evw w Num
  cop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den
  /-- `prop:w2-mixed`: `ℓ(Y)` is a polynomial in `(w, x)` for positive fields `Y` -/
  pol : ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
    (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ →
    ∃ P : Pwx m₁ m₂ m₃, ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw w P
  /-- `prop:w2-sep` (a): `F_i(w, x_i − g_i/γ_i) = 0` -/
  F : Fin 3 → Pwx m₁ m₂ m₃
  sepA : ∀ i, ∀ g ∈ Gsp ED Δ, ∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a ≠ 0 →
    aeval (subPt w i g (∑ a, alphaLog 𝕂 QM.T AF.nv i a * g a)) (F i) = 0

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-! ### The norms -/

theorem q_polyBar_normDown (src : QSepSource QM S3 ED Δ Dx) (𝒟 : Pwx m₁ m₂ m₃) :
    polyBar (normDown src.d 𝒟) = ∏ j : Fin src.d, src.τ j (evw src.w 𝒟) := by
  rw [← evw_coverSubst src.hw, coverSubst_normDown src.hd, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [evw_rot, gal_evw, src.τw]

theorem q_norm_eq_prod (src : QSepSource QM S3 ED Δ Dx) {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃}
    (hY : toBar Y ∈ kerF 𝕂 QM.T) :
    ∏ s ∈ Δ, ED.lam s (toBar Y) = ∏ j : Fin src.d, src.τ j (ED.lam src.s₀ (toBar Y)) := by
  rw [← Finset.prod_coe_sort Δ, ← src.e.prod_comp]
  exact Finset.prod_congr rfl fun j _ => (conj_toBar (src.τc j) hY).symm

/-! ### The main argument -/

/-- the facts about a positive field used below -/
theorem q_posField_facts (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hY : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ) :
    let Yb := toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
    Yb ∈ Gsp ED Δ ∧ Yb ∈ kerF 𝕂 QM.T ∧ (∀ {p : Pwx m₁ m₂ m₃}, Irreducible p →
      ∀ v : Valuation 𝕂 Γq, IsPadicExt p v → (∀ a c, v (Dx c (Yb a)) ≤ 1) ∧
      ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v (c a) ≤ 1) →
        (∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1) →
        ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a => Dx b (Yb a)) ^ N).mulVec c b) < 1) := by
  intro Yb
  have hle := quarterU_le_Hgen ED Δ
  have hact := hΔ.2.2.2.1
  have hYH := hle hY
  have hker : Yb ∈ kerF 𝕂 QM.T := toBar_mem_kerF hYH
  have hne : Δ.Nonempty := by
    obtain ⟨s, hs⟩ := hΔ.1.1
    exact ⟨s, hs⟩
  refine ⟨kerF_le_Gsp hne hker, hker, fun {p} hp v hv => ⟨fun a c => ?_, ?_⟩⟩
  · show v (Dx c (polyBar (Y a))) ≤ 1
    rw [polyBar_pderiv Dx hDx]; exact v_polyBar_le_one hp hv _
  · exact hnil_of (fun σ _ hg => act_Gsp (galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1) σ hg) hDx hp Y
      (hJN_of ED hDx hne hYH fun t ht => lam_eq_zero_of_active ED hact hY t ht) v hv

/-- **`prop:w2-sep` (b)**: `SepBQ` from the source statements (`SepSource`) -/
theorem q_sepBQ_of (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (src : QSepSource QM S3 ED Δ Dx)
    (A' B : Pwx m₁ m₂ m₃) (hAB : A' * B ≠ 0)
    (hfac : ∀ p, Irreducible p → p ∣ A' * B →
      p ∣ src.Num * src.Den ∧ InvolvesX p ∧ ∀ i, ¬ p ∣ src.F i) :
    ∃ 𝒟 : Pwx m₁ m₂ m₃, 𝒟 ≠ 0 ∧ (∀ p, Irreducible p → p ∣ A' * B → p ∣ 𝒟) ∧
      LaurentPrimitive (normDown src.d 𝒟) ∧ (∀ p, Irreducible p → p ∣ normDown src.d 𝒟 → Tangent ED Δ p) ∧
      ∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        normDown src.d 𝒟 ∣ P := by
  classical
  obtain ⟨𝒟, h𝒟0, h𝒟s, h𝒟⟩ := exists_rad hAB
  have hx𝒟 : ∀ q, Irreducible q → q ∣ 𝒟 → InvolvesX q := fun q hq hqd =>
    (hfac q hq ((h𝒟 q hq).1 hqd)).2.1
  have hprim := normDown_prim src.hd h𝒟0 hx𝒟
  set L := normDown src.d 𝒟
  have hL0 : L ≠ 0 := (isNormOf_normDown src.hd 𝒟).ne_zero src.hd h𝒟0
  have hcl := galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1
  -- the local argument at the center of an extension `v` of the `p`-adic order
  have local_at : ∀ {p : Pwx m₁ m₂ m₃}, Irreducible p → ∀ v : Valuation 𝕂 Γq, IsPadicExt p v →
      ∀ D' : Pwx m₁ m₂ m₃, Irreducible D' → (∀ f, v (evw src.w f) < 1 ↔ D' ∣ f) → D' ∣ 𝒟 →
      (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListW src.w D' i g) < 1) ∧
      ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ → ∀ P : Pwx m₁ m₂ m₃,
        ED.lam src.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw src.w P → D' ∣ P := by
    intro p hp v hv D' hD' hcen hD'𝒟
    obtain ⟨hND, hxD, hFD⟩ := hfac D' hD' ((h𝒟 D' hD').1 hD'𝒟)
    have hC : ∀ c : ℂ, v (algebraMap ℂ 𝕂 c) ≤ 1 := fun c => by
      rw [← polyBar_C']; exact v_polyBar_le_one hp hv _
    have hle := v_evw_le_one hp hv src.hd src.hw
    have key := sep_local hDx src.AF src.hS src.hi src.hii src.hiii src.hd src.hw src.Den_ne src.rat
      src.F src.sepA hC hle hD' hcen hxD hND (fun h => src.cop D' hD' h.1 h.2) hFD
    refine ⟨key.1, fun Y hY P hP => ?_⟩
    obtain ⟨hYG, hYk, hYv⟩ := q_posField_facts hΔ hDx hY
    exact key.2 _ hYG hYk (hYv hp v hv).1 P hP ((hYv hp v hv).2)
  -- squarefree: `v(𝒟) = v(D')`
  have hsq : ∀ D' : Pwx m₁ m₂ m₃, Irreducible D' → D' ∣ 𝒟 → ∃ R, 𝒟 = D' * R ∧ ¬ D' ∣ R := by
    intro D' hD' ⟨R, hR⟩
    refine ⟨R, hR, fun ⟨R', hR'⟩ => hD'.not_isUnit (h𝒟s D' ⟨R', by rw [hR, hR', mul_assoc]⟩)⟩
  -- **the key inequality**: `v(ℓ(Y)) ≤ v(𝒟(w,x))` at every extension
  have keyv : ∀ {p : Pwx m₁ m₂ m₃}, Irreducible p → ∀ v : Valuation 𝕂 Γq, IsPadicExt p v →
      ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ → ∀ P : Pwx m₁ m₂ m₃,
        ED.lam src.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw src.w P →
        v (evw src.w P) ≤ v (evw src.w 𝒟) := by
    intro p hp v hv Y hY P hP
    obtain ⟨D', hD', -, hcen⟩ := exists_center hp hv src.hd src.hw
    have hle := v_evw_le_one hp hv src.hd src.hw
    by_cases hD'𝒟 : D' ∣ 𝒟
    · have hDP := (local_at hp v hv D' hD' hcen hD'𝒟).2 Y hY P hP
      obtain ⟨R, hR, hDR⟩ := hsq D' hD' hD'𝒟
      have hR1 : v (evw src.w R) = 1 :=
        le_antisymm (hle R) (not_lt.1 fun h => hDR ((hcen R).1 h))
      obtain ⟨P', rfl⟩ := hDP
      rw [hR, map_mul, map_mul, map_mul, map_mul, hR1, mul_one]
      exact mul_le_of_le_one_right' (hle P')
    · have h1 : v (evw src.w 𝒟) = 1 :=
        le_antisymm (hle 𝒟) (not_lt.1 fun h => hD'𝒟 ((hcen 𝒟).1 h))
      rw [h1]; exact hle P
  refine ⟨𝒟, h𝒟0, fun p hp h => (h𝒟 p hp).2 h, hprim, ?_, ?_⟩
  · -- **tangency** of the factors of `Λ`
    intro p hp hpL
    obtain ⟨v₀, hv₀⟩ := exists_padicExt_D hp (involvesX_of_dvd_prim hp hprim hpL)
    have hlt : v₀ (polyBar L) < 1 :=
      lt_of_le_of_lt (v_le_expNeg_of_pow_dvd hp hv₀ (n := 1) (by simpa using hpL)) expNeg_one_lt_one
    rw [q_polyBar_normDown, map_prod] at hlt
    obtain ⟨j, hj⟩ : ∃ j, v₀ (src.τ j (evw src.w 𝒟)) < 1 := by
      by_contra hne
      push_neg at hne
      have : ∏ j : Fin src.d, v₀ (src.τ j (evw src.w 𝒟)) = 1 := Finset.prod_eq_one fun j _ =>
        le_antisymm (by
          have := v_evw_le_one hp (isPadicExt_comap hv₀ (src.τ j)) src.hd src.hw 𝒟
          rwa [Valuation.comap_apply] at this) (hne j)
      rw [this] at hlt; exact lt_irrefl _ hlt
    set v₁ := v₀.comap (src.τ j : 𝕂 →+* 𝕂)
    have hv₁ : IsPadicExt p v₁ := isPadicExt_comap hv₀ (src.τ j)
    obtain ⟨D', hD', hD'p, hcen⟩ := exists_center hp hv₁ src.hd src.hw
    have hD'𝒟 : D' ∣ 𝒟 := (hcen 𝒟).1 (by rw [Valuation.comap_apply]; exact hj)
    have hloc := (local_at hp v₁ hv₁ D' hD' hcen hD'𝒟).1
    obtain ⟨R, hR⟩ := hD'p
    have hle := v_evw_le_one hp hv₁ src.hd src.hw
    refine fun v hv i => kills_transfer hcl hp hv₁ hv i fun g hg hgr => ?_
    -- `d_i p(g) = R(w,x) d_iD'(g) + D'(w,x) d_iR(g)`
    have e : dListApply p i g = evw src.w R * dListW src.w D' i g +
        evw src.w D' * dListW src.w R i g := by
      simp only [dListApply, dListW, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← evw_coverSubst src.hw, ← pderiv_coverSubst, hR, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [mul_comm]; exact IF.mul_lt_one_of_lt_le v₁ (hloc i g hg hgr) (hle R)
    · refine IF.mul_lt_one_of_lt_le v₁ ((hcen D').2 dvd_rfl) ?_
      exact Valuation.map_sum_le _ fun a _ => IF.mul_le_one_v v₁ (hle _) (hgr a)
  · -- **divisibility** `Λ ∣ N(Y)` at every order
    intro Y hYQ P hPN
    have hY := hYQ.2
    obtain ⟨-, hYk, -⟩ := q_posField_facts hΔ hDx hY
    obtain ⟨PY, hPY⟩ := src.pol Y hY
    refine dvd_of_val hprim hL0 fun p hp hpL v hv => ?_
    rw [hPN, q_norm_eq_prod src hYk, q_polyBar_normDown, map_prod, map_prod]
    refine Finset.prod_le_prod' fun j _ => ?_
    have hvj := isPadicExt_comap hv (src.τ j)
    have := keyv hp _ hvj Y hY PY hPY
    rw [Valuation.comap_apply, Valuation.comap_apply, ← hPY] at this
    exact this


/-- **the source statements of `prop:w2-sep` (a), (d), the graph and the chart used besides `SepSource`** -/
structure QSepExtra (src : QSepSource QM S3 ED Δ Dx) where
  F_irr : ∀ l, Irreducible (src.F l)
  /-- (a): `F_l` occurs once in the numerator -/
  Num₁ : Pwx m₁ m₂ m₃
  mult : src.Num = (∏ l, src.F l) * Num₁
  mult_one : ∀ l, ¬ src.F l ∣ Num₁
  /-- (d) -/
  F_dvd : ∀ l, src.F l ∣ coverSubst src.d (S3.f l)
  F_conj : ∀ l, ∀ i < src.d, ∀ j < src.d, i ≠ j →
    ¬ Associated (rot (zetaPow src.d i) (src.F l)) (rot (zetaPow src.d j) (src.F l))
  /-- the graph -/
  F_graph : ∀ l, uPoly l ∣ atOne (src.F l)
  /-- multihomogeneity -/
  hom_num : HomogX src.Num
  hom_den : HomogX src.Den
  /-- `S_*(1, x) = ∏ u_l` (up to a nonzero constant), finite and nonzero -/
  chart_den : atOne src.Den ≠ 0
  chart_num : atOne src.Num ≠ 0
  chart : ∃ c : ℂ, c ≠ 0 ∧ atOne src.Num = C c * (∏ l, uPoly l) * atOne src.Den

/-- the parts of `Num₁`, `Den` whose factors involve `x` -/
theorem q_exists_AB (src : QSepSource QM S3 ED Δ Dx) (ex : QSepExtra src) :
    ∃ A' B g₁ g₂ : Pwx m₁ m₂ m₃, ex.Num₁ = g₁ * A' ∧ src.Den = g₂ * B ∧ g₁.vars ⊆ {none} ∧
      g₂.vars ⊆ {none} ∧ (∀ q, Irreducible q → q ∣ A' → InvolvesX q) ∧
      (∀ q, Irreducible q → q ∣ B → InvolvesX q) := by
  have hNum0 : src.Num ≠ 0 := fun h => ex.chart_num (by rw [h, atOne_zero_s])
  have hN1 : ex.Num₁ ≠ 0 := fun h => hNum0 (by rw [ex.mult, h, mul_zero])
  obtain ⟨g₁, A', h1, hg₁, hA'⟩ := split_x hN1
  obtain ⟨g₂, B, h2, hg₂, hB⟩ := split_x src.Den_ne
  exact ⟨A', B, g₁, g₂, h1, h2, hg₁, hg₂, hA', hB⟩

/-- **`ScalarSource'`** from the source statements -/
theorem q_scalarSource_of (src : QSepSource QM S3 ED Δ Dx) (ex : QSepExtra src) :
    ∃ ss : ScalarSource' QM.T S3.f, ss.d = src.d ∧
      (∀ p, Irreducible p → p ∣ ss.A' * ss.B →
        p ∣ src.Num * src.Den ∧ InvolvesX p ∧ ∀ i, ¬ p ∣ src.F i) ∧ ss.A' * ss.B ≠ 0 := by
  obtain ⟨A', B, g₁, g₂, h1, h2, hg₁, hg₂, hA', hB⟩ := q_exists_AB src ex
  have hNum0 : src.Num ≠ 0 := fun h => ex.chart_num (by rw [h, atOne_zero_s])
  have hN1 : ex.Num₁ ≠ 0 := fun h => hNum0 (by rw [ex.mult, h, mul_zero])
  have hA'0 : A' ≠ 0 := fun h => hN1 (by rw [h1, h, mul_zero])
  have hB0 : B ≠ 0 := fun h => src.Den_ne (by rw [h2, h, mul_zero])
  obtain ⟨c₁, hc₁⟩ := atOne_of_vars hg₁
  obtain ⟨c₂, hc₂⟩ := atOne_of_vars hg₂
  have hB1 : atOne B ≠ 0 := by rw [atOne_eq_atVal]; exact atVal_ne_of_factors hB0 hB 1
  -- the chart at `w = 1`
  obtain ⟨c₀, hc₀, hch⟩ := ex.chart
  rw [ex.mult, h1, h2] at hch
  simp only [atOne_mul_s] at hch
  rw [hc₁, hc₂] at hch
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    apply ex.chart_num
    rw [ex.mult, h1]; simp only [atOne_mul_s]; rw [hc₁, C_0, zero_mul, mul_zero]
  have hc₂0 : c₂ ≠ 0 := by
    rintro rfl
    apply ex.chart_den
    rw [h2]; simp only [atOne_mul_s]; rw [hc₂, C_0, zero_mul]
  have hat : atOne ((∏ l, src.F l) * A') = C (c₀ * c₂ / c₁) * (∏ l, uPoly l) * atOne B := by
    rw [atOne_mul_s]
    have hC1 : (C c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := C_ne_zero.2 hc₁0
    apply mul_left_cancel₀ hC1
    have e : (C c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * C (c₀ * c₂ / c₁) = C c₀ * C c₂ := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    calc C c₁ * (atOne (∏ l, src.F l) * atOne A')
        = atOne (∏ l, src.F l) * (C c₁ * atOne A') := by ring
      _ = C c₀ * (∏ l, uPoly l) * (C c₂ * atOne B) := hch
      _ = (C c₁ * C (c₀ * c₂ / c₁)) * ((∏ l, uPoly l) * atOne B) := by rw [e]; ring
      _ = C c₁ * (C (c₀ * c₂ / c₁) * (∏ l, uPoly l) * atOne B) := by ring
  refine ⟨⟨src.d, src.hd, src.F, ex.F_irr, ex.F_dvd, ex.F_conj, ex.F_graph, A', B, hA'0, hB0,
    homogX_of_dvd hNum0 ex.hom_num (by rw [ex.mult, h1]; exact ⟨(∏ l, src.F l) * g₁, by ring⟩),
    homogX_of_dvd src.Den_ne ex.hom_den (by rw [h2]; exact dvd_mul_left _ _),
    fun p hp hpd => (hp.prime.dvd_or_dvd hpd).elim (hA' p hp) (hB p hp), hB1,
    ⟨c₀ * c₂ / c₁, div_ne_zero (mul_ne_zero hc₀ hc₂0) hc₁0, hat⟩⟩, rfl, fun p hp hpd => ?_, mul_ne_zero hA'0 hB0⟩
  have hNumF : ∀ i, src.F i ∣ src.Num := fun i => by
    rw [ex.mult]; exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  rcases hp.prime.dvd_or_dvd hpd with hpA | hpB
  · have hpN : p ∣ src.Num := by rw [ex.mult, h1]; exact (hpA.mul_left _).mul_left _
    refine ⟨hpN.mul_right _, hA' p hp hpA, fun i hpF => ?_⟩
    have hass := hp.associated_of_dvd (ex.F_irr i) hpF
    exact ex.mult_one i (by rw [h1]; exact hass.symm.dvd.trans (hpA.mul_left _))
  · have hpD : p ∣ src.Den := by rw [h2]; exact hpB.mul_left _
    refine ⟨hpD.mul_left _, hB p hp hpB, fun i hpF => ?_⟩
    have hass := hp.associated_of_dvd (ex.F_irr i) hpF
    exact src.cop (src.F i) (ex.F_irr i) (hNumF i) (hass.symm.dvd.trans hpD)



/-- **`QuarterScalarTInput`** from the quarter source statements of `prop:w2-sep` at every active orbit -/
theorem quarterScalarT_of
    (hS : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
      ∃ Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃), PdExt Dx ∧
        ∃ src : QSepSource QM S3 ED Δ Dx, Nonempty (QSepExtra src)) :
    QuarterScalarTInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨Dx, hDx, src, ⟨ex⟩⟩ := hS QM S3 ED Δ hΔ
  obtain ⟨ss, hd, hfac, h0⟩ := q_scalarSource_of src ex
  obtain ⟨𝒟, h𝒟0, h𝒟f, hprim, htan, hdiv⟩ := q_sepBQ_of hΔ hDx src ss.A' ss.B h0 hfac
  refine ⟨⟨ss.toSource fun l => (S3.hf l).2.2.1, 𝒟, h𝒟0, h𝒟f, normDown ss.d 𝒟, ?_, ?_, ?_⟩⟩
  · exact coverSubst_normDown ss.hd 𝒟
  · intro p hp hpL
    rw [hd] at hpL
    exact ⟨involvesX_of_dvd_prim hp hprim hpL, htan p hp hpL⟩
  · intro Y hY P hP
    rw [hd]
    exact hdiv Y hY P hP

end Circle.QD
