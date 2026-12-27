import P.QD.QGScalarPre
import P.QD.QGTangentE
import P.S45.SepHPinned
import P.S45.SepFactorT
import P.S45.SepFacMain

/-!
# QD/QSepPinned — (P1) at the quarter: `λ_{s₀}(Y)·F_i(w,x) = d_i F_i(w,x)(Y)` on the quarter fields

Port of `S45/SepHPinned.lean` (and `logDer_of_split`, `S45/SepHLogDer.lean`) to the quarter model.
Paper: w2-a7.tex `prop:w2-sep` (c) l.771–778, (d) l.779–780, (P1) l.781–782; at the quarter `prop:w3-sep`
(w3-norm.tex l.201–211: "(c) … the window is now of width at most `2W(𝒟)/d ≤ 1/(2d) < 1/d`, still enough. In (b), …
`lem:w3-norm` with `b = 1` gives `d w(𝒟) = w(Λ) ≤ a`").

Script substitution (`MM.T ↦ QM.T`, `SepInputsNC ↦ QSepInputsNC`, `sepF S3 inp.AF inp.w ↦ inp.F`, the cover argument's
`exists_e_tau`, `pol_of`, `exists_rep_sval`, `sepBQ_of` ↦ the quarter copies `q_…` (QD/QGScalar, QGScalarPre)),
the positive plane `𝒰` ↦ `quarterU ED Δ`, and three hand edits:
* (d): section 4's `tangent_b_planner` + `TangentGraphInput`/`ActiveGraphInput` ↦ `quarter_tangent_b` with
  `QTangentGraph`/`QActiveGraph` (proved at polar orbits: `q_tangentGraph_polar`, `q_activeGraphInput_proof`);
* (c), the width: section 4's `NormGridHyp` count `W(𝒟) < a` ↦ `q_width_lt_third`: `W(𝒟) ≤ a = 1/4 < 1/3` from
  the quarter norm count with `b = 1` (`QNormCount1`, the body of `NormEstimateCP` at `b = 1`, proved at polar
  orbits) and the quarter B4.7 (d) (`QTangentEAt`, the body of `QuarterTangentEInputPD`, proved); the split data
  are then taken at the level `1/3` (`SplitData QM.T (1/3)`; `SplitData.exists_list` needs only `1/3 ≤ 1/2`): this is
  the paper's "≤ in place of <";
* `QSepInputsNC`: `SepInputsNC` with `F` and `hF : ∀ i, TP.IsSepFactor …` in place of `hfac`/`sepF` (any
  choice of the separation factors, e.g. `qSepFAt`), `hstab` in place of `hwE`, `hmult` for that `F`.
Named inputs left (as in the circle): `hchart` (the value at `w = 1`: the pin of the one-pole cover), `hmult`
(the multiplicity one).
-/

open MvPolynomial
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth UniqueFactorizationMonoid

noncomputable section

namespace Circle.QD

open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the inputs at one active quarter orbit, with the root and the factors as data (`SepInputsNC`) -/
structure QSepInputsNC (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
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
  hsub : Submersive AF
  w : 𝕂
  hw : w ^ Δ.card = polyBar (X none)
  hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀
  /-- the value at `w = 1` (in the circle: the pin `RootAtChart` of the one-pole cover) -/
  hchart : ChartAtOne AF w
  F : Fin 3 → Pwx m₁ m₂ m₃
  hF : ∀ i, TP.IsSepFactor S3 AF w Δ.card i (F i)
  /-- the multiplicity argument: multiplicity one in the numerator of `S_*` -/
  hmult : ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 QM.T AF.ρ AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
      ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁

/-- `QSepCoverPre` from `QSepInputsNC` (`d = |Δ|`) -/
def QSepInputsNC.toPre (inp : QSepInputsNC QM S3 ED Δ Dx) : QSepCoverPre QM S3 ED Δ Dx where
  s₀ := inp.s₀
  hs₀ := inp.hs₀
  AF := inp.AF
  hS := inp.hS
  hi := inp.hi
  hii := inp.hii
  hiii := inp.hiii
  hU := inp.hU
  hsub := inp.hsub
  d := Δ.card
  hd := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  w := inp.w
  hw := inp.hw
  hcard := rfl
  hstab := inp.hstab
  F := inp.F
  hvan := fun i => (inp.hF i).2.2

/-- quarter B4.7 (d) at one orbit (the body of `QuarterTangentEInputPD`) -/
def QTangentEAt (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
    Tangent ED Δ D → aeval genE (atOne D) ≠ 0

/-- the quarter norm count with `b = 1` at one orbit (`lem:w3-norm`; the body of `NormEstimateCP` at `b = 1`) -/
def QNormCount1 (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) :
    Prop :=
  ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ 1) →
    width QM.T 1 L ≤ (1 : ℕ) * QM.T.A.mass

/-- **`W(𝒟) ≤ 1/4 < 1/3`** (w3-norm.tex l.212–213, `lem:w3-norm` with `b = 1`), from the data of `q_sepBQ_of` -/
theorem q_width_lt_third (hE : QTangentEAt ED Δ) (hW : QNormCount1 QM S3 ED Δ) {d : ℕ} (hd : 0 < d)
    {𝒟 : Pwx m₁ m₂ m₃} (h𝒟0 : 𝒟 ≠ 0) (hprim : LaurentPrimitive (normDown d 𝒟))
    (htan : ∀ p, Irreducible p → p ∣ normDown d 𝒟 → Tangent ED Δ p)
    (hdiv : ∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → normDown d 𝒟 ∣ P) :
    width QM.T d 𝒟 < 1 / 3 := by
  have hN := isNormOf_normDown hd 𝒟
  have hΛ := hN.ne_zero hd h𝒟0
  have hLE : aeval genE (atOne (normDown d 𝒟)) ≠ 0 := aeval_genE_atOne_ne hΛ fun p hp hpd =>
    hE p hp (prim_of_dvd_prim hprim hpd) (involvesX_of_dvd_prim hp hprim hpd) (htan p hp hpd)
  have h := hW (normDown d 𝒟) hprim hLE fun Y hY P hP => by rw [pow_one]; exact hdiv Y hY P hP
  rw [width_of_isNormOf QM.T hd h𝒟0 hN]
  rw [QM.massA] at h
  push_cast at h
  linarith

/-- **(P1)** `λ_{s₀}(Y)·p(w,x) = d_i p(w,x)(Y)` for `Y ∈ 𝒴`, from the split `Num = p·R` with `d_i R = d_i Den = 0`
along `𝒴` (`LogDerOn ED inp.s₀ inp.w i p 𝒴`, body written out) -/
theorem q_logDer_of_split (hDx : PdExt Dx) (inp : QSepCoverIn QM S3 ED Δ Dx) (i : Fin 3)
    {Num Den p R : Pwx m₁ m₂ m₃}
    (hrat : Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num) (hNum : Num = p * R) (hR : R ≠ 0)
    (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen QM.T)
    (hRY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) R) * polyBar (Y a) = 0)
    (hDY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Den) * polyBar (Y a) = 0) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) * evw inp.w p =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) p) * polyBar (Y a) := by
  classical
  intro Y hY
  set S := Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv
  set Li := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)
  set y : Idx m₁ m₂ m₃ → 𝕂 := toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))
  have hy : ∀ a, y a = polyBar (Y a) := fun a => rfl
  set L := ED.lam inp.s₀ y
  have hD : ∀ q : Pwx m₁ m₂ m₃, ∀ a, Dx a (evw inp.w q) = evw inp.w (pderiv (some a) q) :=
    fun q a => Dx_evw hDx inp.hd inp.hw a q
  -- `Σ_{a∈i} α_{i,a} y_a = ℓ(Y)`
  have hα : ∑ a ∈ Li, alphaLog 𝕂 QM.T inp.AF.nv i a * y a = L := by
    show _ = ED.lam inp.s₀ y
    rw [← inp.hiii i y (toBar_mem (h𝒴 Y hY)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · rw [alphaLog, nv_off inp.AF i a h, zero_div, zero_mul]
  -- `d_i Num(Y) = ℓ(Y)·Num`
  have h1 : ∑ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) = L * evw inp.w Num := by
    have e : ∀ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) =
        alphaLog 𝕂 QM.T inp.AF.nv i a * y a * (S * evw inp.w Den) +
          S * (evw inp.w (pderiv (some a) Den) * polyBar (Y a)) := by
      intro a ha
      have hai : listOf a = i := (Finset.mem_filter.1 ha).2
      rw [← hD, ← hrat, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← inp.hi i a hai, hD, hy]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_mul, hα, ← Finset.mul_sum, hDY Y hY,
      mul_zero, add_zero, hrat]
  -- product rule
  have h2 : ∑ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) =
      (∑ a ∈ Li, evw inp.w (pderiv (some a) p) * polyBar (Y a)) * evw inp.w R := by
    have e : ∀ a ∈ Li, evw inp.w (pderiv (some a) Num) * polyBar (Y a) =
        evw inp.w (pderiv (some a) p) * polyBar (Y a) * evw inp.w R +
          evw inp.w p * (evw inp.w (pderiv (some a) R) * polyBar (Y a)) := by
      intro a _
      rw [hNum, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, hRY Y hY, mul_zero, add_zero,
      Finset.sum_mul]
  have hRw : evw inp.w R ≠ 0 := evw_ne_zero inp.hd inp.hw hR
  have h3 := h1.symm.trans h2
  rw [hNum, map_mul, ← mul_assoc] at h3
  exact mul_right_cancel₀ hRw h3

/-- **(c)** every irreducible factor of `Num·Den` lies on one list (w2-a7.tex l.771–778) -/
def QSingleListAtP (inp : QSepInputsNC QM S3 ED Δ Dx) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    ∀ q, Irreducible q → q ∣ Num * Den → ∃ l, OnlyList l q

/-- **(d)**, first-order form: the factors of `Num·Den` other than the `F_l` are invariant along `𝒴`
(w2-a7.tex l.779–780) -/
def QInvAlongAtP (inp : QSepInputsNC QM S3 ED Δ Dx) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    ∀ q, Irreducible q → q ∣ Num * Den → (∀ l, ¬ Associated q (inp.F l)) →
    ∀ Y ∈ 𝒴, dSet inp.w Finset.univ q Y = 0

/-- **(P1) for `p = sepF`**: `λ_{s₀}(Y)·F_i(w,x) = d_i F_i(w,x)(Y)` along `𝒴`, from `hmult` and the two inputs
of prop:w2-sep (c)+(d) (`d_i Num₁ = d_i Den = 0` along `𝒴`) -/
theorem q_logDer_sepFP (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (inp : QSepInputsNC QM S3 ED Δ Dx)
    (i : Fin 3) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen QM.T)
    {Num Den Num₁ : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hNum : Num = (∏ l, inp.F l) * Num₁)
    (hN1 : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Num₁) * polyBar (Y a) = 0)
    (hDY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Den) * polyBar (Y a) = 0) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (inp.F i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (inp.F i)) * polyBar (Y a) := by
  classical
  set F := inp.F
  set inq := inp.toPre.toIn hDx
  have hw := inp.hw
  have hch := inp.hchart
  have hF := inp.hF
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  -- the other factors involve only their own list
  have hFk : ∀ k, k ≠ i → ∀ a, listOf a = i → pderiv (some a) (F k) = 0 := by
    intro k hk a ha
    have hfk := S3.hf k
    exact pderiv_onlyList (onlyList_of_dvd_cover hpos hfk.2.1.ne_zero hfk.1.1 (hF k).2.1)
      (by rw [ha]; exact Ne.symm hk)
  set P := ∏ k ∈ Finset.univ.erase i, F k
  have hP : ∀ a, listOf a = i → pderiv (some a) P = 0 := by
    intro a ha
    refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.1 (vars_prod _ hv)
    have := hFk k (Finset.ne_of_mem_erase hk) a ha
    obtain ⟨c, hc, hca⟩ := (mem_vars_iff_mem_support _).1 hvk
    have hon := onlyList_of_dvd_cover hpos (S3.hf k).2.1.ne_zero (S3.hf k).1.1 (hF k).2.1
    exact Finset.ne_of_mem_erase hk (by rw [← hon c hc a (Finsupp.mem_support_iff.1 hca), ha])
  set R := P * Num₁
  have hsplit : Num = F i * R := by
    rw [hNum, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i), mul_assoc]
  have hNum0 : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inq.hS (evw_ne_zero inq.hd inq.hw hDen) hrat
  have hR : R ≠ 0 := fun h0 => hNum0 (by rw [hsplit, h0, mul_zero])
  have hRY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) R) * polyBar (Y a) = 0 := by
    intro Y hY
    have e : ∀ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) R) * polyBar (Y a) =
          evw inp.w P * (evw inp.w (pderiv (some a) Num₁) * polyBar (Y a)) := by
      intro a ha
      rw [Derivation.leibniz, hP a (Finset.mem_filter.1 ha).2, smul_zero, add_zero, smul_eq_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hN1 Y hY, mul_zero]
  exact q_logDer_of_split hDx inq i hrat hsplit hR 𝒴 h𝒴 hRY hDY
/-- **(P1) for `p = sepF` from (c) and (d)** -/
theorem q_logDer_sepF_cdP (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (inp : QSepInputsNC QM S3 ED Δ Dx)
    (i : Fin 3) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen QM.T)
    (hc : QSingleListAtP inp) (hd : QInvAlongAtP inp 𝒴)
    {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (inp.F i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (inp.F i)) * polyBar (Y a) := by
  classical
  have hw := inp.hw
  have hch := inp.hchart
  have hF := inp.hF
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult Num Den hDen hrat hcop
  set Li := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hNum0 : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inp.hS (evw_ne_zero hpos hw hDen) hrat
  have hND : Num * Den ≠ 0 := mul_ne_zero hNum0 hDen
  -- `d_i q = 0` along `𝒴` for every factor `q` of `Num·Den` that is not an `F_l`
  have hqz : ∀ q, Irreducible q → q ∣ Num * Den → (∀ l, ¬ Associated q (inp.F l)) →
      ∀ Y ∈ 𝒴, dSet inp.w Li q Y = 0 := by
    intro q hq hqd hqF Y hY
    obtain ⟨l, hl⟩ := hc Num Den hDen hrat hcop q hq hqd
    by_cases hli : l = i
    · have h0 := hd Num Den hDen hrat hcop q hq hqd hqF Y hY
      unfold dSet at h0 ⊢
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
      split_ifs with ha
      · rfl
      · rw [pderiv_onlyList hl (by rw [hli]; exact ha), map_zero, zero_mul]
    · refine Finset.sum_eq_zero fun a ha => ?_
      rw [pderiv_onlyList hl (by rw [(Finset.mem_filter.1 ha).2]; exact Ne.symm hli), map_zero, zero_mul]
  -- the factors of `Num₁` and `Den` are not `F_l`
  have hnotF : ∀ q, Irreducible q → (q ∣ Num₁ ∨ q ∣ Den) → ∀ l, ¬ Associated q (inp.F l) := by
    intro q _ hqd l hass
    rcases hqd with h | h
    · exact hN1 l (hass.symm.dvd.trans h)
    · have hFN : inp.F l ∣ Num := by
        rw [hNum]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
      exact hcop _ (hF l).1 hFN (hass.symm.dvd.trans h)
  have hN1d : Num₁ ∣ Num * Den := dvd_mul_of_dvd_left (by rw [hNum]; exact dvd_mul_left _ _) _
  have hDd : Den ∣ Num * Den := dvd_mul_left _ _
  refine q_logDer_sepFP hΔ hDx inp i 𝒴 h𝒴 hDen hrat hNum (fun Y hY => ?_) (fun Y hY => ?_)
  · have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
    exact dList_prod_zero inp.w Li Y hN10 (fun q hq hqd =>
      hqz q hq (hqd.trans hN1d) (hnotF q hq (Or.inl hqd)) Y hY) Num₁ dvd_rfl
  · exact dList_prod_zero inp.w Li Y hDen (fun q hq hqd =>
      hqz q hq (hqd.trans hDd) (hnotF q hq (Or.inr hqd)) Y hY) Den dvd_rfl
/-- **(d)**: `InvAlongAt` on the polynomial fields of every positive plane -/
theorem q_invAlongAt_ofP (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ)
    (inp : QSepInputsNC QM S3 ED Δ Dx) : QInvAlongAtP inp (posFields (quarterU ED Δ)) := by
  classical
  intro Num Den hDen hrat hcop q hq hqd hqF Y hY
  set 𝒰 := quarterU ED Δ with h𝒰def
  have h𝒰H : 𝒰 ≤ Hgen QM.T := quarterU_le_Hgen ED Δ
  have hact : ED.active 𝒰 = ↑Δ := hΔ.2.2.2.1
  set inq := inp.toPre.toIn hDx
  have hw := inp.hw
  have hch := inp.hchart
  have hFs := inp.hF
  -- a factor free of `x` has `dq = 0`
  by_cases hqx : InvolvesX q
  swap
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [pderiv_eq_zero_of_notMem_vars fun hv => hqx ⟨a, hv⟩, map_zero, zero_mul]
  -- step 1: `𝒟` with tangent factors
  obtain ⟨e, τ, hτw, hτc⟩ := q_exists_e_tau hΔ inq
  let src : QSepSource QM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, q_pol_of hΔ inq, inq.F,
    inq.sepA⟩
  have hq1 : q * 1 ≠ 0 := by rw [mul_one]; exact hq.ne_zero
  obtain ⟨𝒟, h𝒟0, h𝒟f, hprim𝒟, htan𝒟, -⟩ := q_sepBQ_of hΔ hDx src q 1 hq1 fun p hp hpq => by
    rw [mul_one] at hpq
    have hass := hp.associated_of_dvd hq hpq
    refine ⟨hass.dvd.trans hqd, ?_, fun i hpF => ?_⟩
    · obtain ⟨a, ha⟩ := hqx
      obtain ⟨u, hu⟩ := hass
      exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
    · exact hqF i (hass.symm.trans (hp.associated_of_dvd (hFs i).1 hpF))
  have hd : 0 < inq.d := inq.hd
  have hq𝒟 : q ∣ 𝒟 := h𝒟f q hq (by rw [mul_one])
  set Λ := normDown inq.d 𝒟 with hΛdef
  have hΛ0 : Λ ≠ 0 := (isNormOf_normDown hd 𝒟).ne_zero hd h𝒟0
  -- step 2: the factors of `Λ`, hence `Λ`, are invariant on `x + 𝒰`
  have hfac : ∀ p, Irreducible p → p ∣ Λ → ∀ h ∈ 𝒰,
      evalAtVec p (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) p := by
    intro p hp hpd h hh
    have htan := htan𝒟 p hp hpd
    have hprim := prim_of_dvd_prim hprim𝒟 hpd
    have hpx := involvesX_of_dvd_prim hp hprim𝒟 hpd
    obtain ⟨n, hnΔ, hn⟩ := quarter_tangent_b QM S3 ED Δ hΔ hA hL p hp hprim hpx htan
    exact evalAt_add_eq ED Δ 𝒰 h𝒰H hact (x_mem_Hgen QM.T) p n hn hnΔ h hh
  have hΛinv : ∀ c : Kzx m₁ m₂ m₃, evalAtVec Λ (xK + c • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) =
      algebraMap _ (Kzx m₁ m₂ m₃) Λ := fun c =>
    evalAt_dvd_eq hΛ0 _ (fun p hp hpd => hfac p hp hpd _ (𝒰.smul_mem c hY)) Λ dvd_rfl
  -- step 3: constancy in `c`, after `z = w^d`
  have hψΛ := psi_const Λ Y hΛinv
  set Y' : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃ := fun a => coverSubst inq.d (Y a)
  have hcov := map_cover_psiY inq.d Y Λ
  rw [hψΛ, Polynomial.map_C] at hcov
  have hCne : Polynomial.C ((coverHom inq.d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom Λ) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact coverSubst_ne_zero hd hΛ0
  have h𝒟cov : 𝒟 ∣ coverSubst inq.d Λ := by
    rw [hΛdef, coverSubst_normDown hd]
    have h1 : rot (zetaPow inq.d ((⟨0, hd⟩ : Fin inq.d) : ℕ)) 𝒟 = 𝒟 := by
      simp only [zetaPow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
      exact rot_one' _
    exact (dvd_of_eq h1.symm).trans
      (Finset.dvd_prod_of_mem (fun j : Fin inq.d => rot (zetaPow inq.d j) 𝒟) (Finset.mem_univ (⟨0, hd⟩ : Fin inq.d)))
  have hdvd : psiY Y' q ∣ Polynomial.C ((coverHom inq.d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom Λ) := by
    rw [hcov]
    exact map_dvd _ (hq𝒟.trans h𝒟cov)
  have hdeg : (psiY Y' q).natDegree = 0 := by
    have := Polynomial.natDegree_le_of_dvd hdvd hCne
    rwa [Polynomial.natDegree_C, Nat.le_zero] at this
  -- step 4: the coefficient of `c`
  have h1 : ∑ a, pderiv (some a) q * Y' a = 0 := by
    rw [← psiY_coeff_one]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact Nat.one_pos)
  have h2 := congrArg (evw inp.w) h1
  rw [map_sum, map_zero] at h2
  unfold dSet
  rw [← h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, show Y' a = coverSubst inq.d (Y a) from rfl]
  exact congrArg _ (evw_coverSubst (w := inp.w) inq.hw (Y a)).symm
/-- **(c)**: `SingleListAt` -/
theorem q_singleListAt_ofP (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (hE : QTangentEAt ED Δ)
    (hW : QNormCount1 QM S3 ED Δ)
    (inp : QSepInputsNC QM S3 ED Δ Dx) : QSingleListAtP inp := by
  classical
  letI : NormalizationMonoid (Pwx m₁ m₂ m₃) := Classical.choice inferInstance
  intro Num Den hDen hrat hcop q hq hqd
  by_cases hqx : InvolvesX q
  swap
  · exact ⟨0, onlyList_of_not_involvesX hqx 0⟩
  have hw := inp.hw
  have hch := inp.hchart
  have hF := inp.hF
  set F := inp.F with hFdef
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hFl : ∀ l, OnlyList l (F l) := fun l =>
    onlyList_of_dvd_cover hpos (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (hF l).2.1
  by_cases hqF : ∃ l, Associated q (F l)
  · obtain ⟨l, hl⟩ := hqF
    exact ⟨l, onlyList_of_assoc hl.symm (hFl l)⟩
  push_neg at hqF
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult Num Den hDen hrat hcop
  have hNum0 : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inp.hS (evw_ne_zero hpos hw hDen) hrat
  have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
  have hND : Num₁ * Den ≠ 0 := mul_ne_zero hN10 hDen
  have hN1Num : Num₁ ∣ Num := by rw [hNum]; exact dvd_mul_left _ _
  have hFNum : ∀ l, F l ∣ Num := fun l => by
    rw [hNum]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
  have hqND : q ∣ Num₁ * Den := by
    have hprime := hq.prime
    rw [hNum, mul_assoc] at hqd
    rcases hprime.dvd_or_dvd hqd with h | h
    · exfalso
      obtain ⟨l, -, hl⟩ := hprime.exists_mem_finset_dvd h
      exact hqF l (hq.associated_of_dvd (hF l).1 hl)
    · exact h
  set N1 := normalizedFactors Num₁
  set ND := normalizedFactors Den
  set S : Finset (Pwx m₁ m₂ m₃) := ((N1 + ND).toFinset).filter InvolvesX with hSdef
  have hmemS : ∀ r ∈ S, r ∈ N1 ∨ r ∈ ND := fun r hr =>
    Multiset.mem_add.1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hr).1)
  have hirrS : ∀ r ∈ S, Irreducible r := fun r hr => by
    rcases hmemS r hr with h | h <;> exact irreducible_of_normalized_factor r h
  have hnormS : ∀ r ∈ S, normalize r = r := fun r hr => by
    rcases hmemS r hr with h | h <;> exact normalize_normalized_factor r h
  have hxS : ∀ r ∈ S, InvolvesX r := fun r hr => (Finset.mem_filter.1 hr).2
  have hdvdS : ∀ r ∈ S, r ∣ Num * Den := fun r hr => by
    rcases hmemS r hr with h | h
    · exact (dvd_of_mem_normalizedFactors h).trans (hN1Num.trans (dvd_mul_right _ _))
    · exact (dvd_of_mem_normalizedFactors h).trans (dvd_mul_left _ _)
  have hdisj : ∀ r ∈ S, N1.count r = 0 ∨ ND.count r = 0 := by
    intro r hr
    by_contra h
    push_neg at h
    have h1 : r ∣ Num₁ := dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.1 h.1)
    have h2 : r ∣ Den := dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.1 h.2)
    exact hcop r (hirrS r hr) (h1.trans hN1Num) h2
  set e : Pwx m₁ m₂ m₃ → ℤ := fun r => (N1.count r : ℤ) - ND.count r with hedef
  have he : ∀ r ∈ S, e r ≠ 0 := by
    intro r hr
    have hpos' : 0 < N1.count r ∨ 0 < ND.count r := by
      rcases hmemS r hr with h | h
      · exact Or.inl (Multiset.count_pos.2 h)
      · exact Or.inr (Multiset.count_pos.2 h)
    rcases hdisj r hr with h | h <;> rcases hpos' with h' | h' <;> simp only [hedef] <;> omega
  have hetn : ∀ r ∈ S, (e r).toNat = N1.count r ∧ (-e r).toNat = ND.count r := by
    intro r hr
    rcases hdisj r hr with h | h <;> simp only [hedef, h] <;> omega
  -- the parts in `x`
  have hsplit : ∀ (P : Pwx m₁ m₂ m₃), P ≠ 0 → (normalizedFactors P).toFinset.filter InvolvesX ⊆ S →
      ∃ k : ℂ, atOne P = atOne (∏ r ∈ S, r ^ (normalizedFactors P).count r) * C k := by
    intro P hP hsub
    obtain ⟨u, hu⟩ := prod_normalizedFactors hP
    rw [← Multiset.prod_filter_mul_prod_filter_not InvolvesX] at hu
    have h1 : ((normalizedFactors P).filter InvolvesX).prod =
        ∏ r ∈ S, r ^ (normalizedFactors P).count r := by
      rw [Finset.prod_multiset_count_of_subset _ S (by
        intro r hr
        rw [Multiset.toFinset_filter] at hr
        exact hsub hr)]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Multiset.count_filter_of_pos (hxS r hr)]
    obtain ⟨k, hk⟩ := atOne_const
      (K := ((normalizedFactors P).filter (fun r => ¬ InvolvesX r)).prod * (u : Pwx m₁ m₂ m₃))
      (by
        intro o ho
        obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
        rcases Finset.mem_union.1 (vars_mul _ _ ho) with h | h
        · exact vars_prod_xfree _ (fun r hr => (Multiset.mem_filter.1 hr).2) o h
        · rw [hc, vars_C] at h; simp at h)
    refine ⟨k, ?_⟩
    conv_lhs => rw [← hu, mul_assoc]
    rw [atOne_eq, map_mul, ← hk, h1, atOne_eq, atOne_eq]
  have hsubN1 : N1.toFinset.filter InvolvesX ⊆ S := fun r hr => by
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl (Multiset.mem_toFinset.1 hr.1))), hr.2⟩
  have hsubND : ND.toFinset.filter InvolvesX ⊆ S := fun r hr => by
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr (Multiset.mem_toFinset.1 hr.1))), hr.2⟩
  obtain ⟨k₁, hk₁⟩ := hsplit Num₁ hN10 hsubN1
  obtain ⟨k₂, hk₂⟩ := hsplit Den hDen hsubND
  obtain ⟨hD1, hN1', c, hc, hchart⟩ := hch Num Den hDen hrat hcop
  have hk₁0 : k₁ ≠ 0 := by
    intro h0
    apply hN1'
    rw [hNum, atOne_eq, map_mul]
    simp only [← atOne_eq]
    rw [hk₁, h0, C_0, mul_zero, mul_zero]
  have hk₂0 : k₂ ≠ 0 := by
    intro h0
    apply hD1
    rw [hk₂, h0, C_0, mul_zero]
  -- the width
  set inq := inp.toPre.toIn hDx
  obtain ⟨eτ, τ, hτw, hτc⟩ := q_exists_e_tau hΔ inq
  let src : QSepSource QM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, eτ, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, q_pol_of hΔ inq, inq.F,
    inq.sepA⟩
  set A' := ∏ r ∈ S, r with hA'
  have hA'0 : A' * 1 ≠ 0 := by
    rw [mul_one]; exact Finset.prod_ne_zero_iff.2 fun r hr => (hirrS r hr).ne_zero
  obtain ⟨𝒟, h𝒟0, h𝒟f, hprim𝒟, htan𝒟, hdiv𝒟⟩ := q_sepBQ_of hΔ hDx src A' 1 hA'0 fun p hp hpd => by
    rw [mul_one] at hpd
    obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hpd
    have hass := hp.associated_of_dvd (hirrS r hr) hpr
    refine ⟨hpr.trans (hdvdS r hr), ?_, fun i hpF => ?_⟩
    · obtain ⟨a, ha⟩ := hxS r hr
      obtain ⟨u, hu⟩ := hass
      exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
    · have hFr : F i ∣ r := ((hp.associated_of_dvd (hF i).1 hpF).symm.trans hass).dvd
      rcases hmemS r hr with h | h
      · exact hN1 i (hFr.trans (dvd_of_mem_normalizedFactors h))
      · exact hcop _ (hF i).1 (hFNum i) (hFr.trans (dvd_of_mem_normalizedFactors h))
  have hw𝒟 : width QM.T Δ.card 𝒟 < 1 / 3 := q_width_lt_third hE hW hpos h𝒟0 hprim𝒟 htan𝒟 hdiv𝒟
  have hA'𝒟 : A' ∣ 𝒟 := prod_dvd_of_primes (fun r hr => (hirrS r hr).prime)
    (fun r hr r' hr' hne hass => hne (hass.eq_of_normalized (hnormS r hr) (hnormS r' hr')))
    (fun r hr => h𝒟f r (hirrS r hr) (by rw [mul_one]; exact Finset.dvd_prod_of_mem _ hr))
  have hwA : width QM.T Δ.card A' < 1 / 3 :=
    lt_of_le_of_lt (width_le_of_dvd QM.T Δ.card h𝒟0 hA'𝒟) hw𝒟
  -- `SplitData`
  have hspec : ∃ c' : ℂ, c' ≠ 0 ∧ (∏ l, atOne (F l)) *
      ∏ j : Fin S.card, atOne (S.equivFin.symm j : Pwx m₁ m₂ m₃) ^ (e (S.equivFin.symm j)).toNat =
      C c' * (∏ l, uPoly l) *
        ∏ j : Fin S.card, atOne (S.equivFin.symm j : Pwx m₁ m₂ m₃) ^ (-e (S.equivFin.symm j)).toNat := by
    have hr1 := prod_reindex S (fun r => atOne r ^ (e r).toNat)
    have hr2 := prod_reindex S (fun r => atOne r ^ (-e r).toNat)
    have hp1 : ∏ r ∈ S, atOne r ^ (e r).toNat = ∏ r ∈ S, atOne r ^ N1.count r :=
      Finset.prod_congr rfl fun r hr => by rw [(hetn r hr).1]
    have hp2 : ∏ r ∈ S, atOne r ^ (-e r).toNat = ∏ r ∈ S, atOne r ^ ND.count r :=
      Finset.prod_congr rfl fun r hr => by rw [(hetn r hr).2]
    rw [hr1, hr2, hp1, hp2]
    refine ⟨c * k₂ / k₁, div_ne_zero (mul_ne_zero hc hk₂0) hk₁0, ?_⟩
    have hat : ∀ (n : Pwx m₁ m₂ m₃ → ℕ), atOne (∏ r ∈ S, r ^ n r) = ∏ r ∈ S, atOne r ^ n r := by
      intro n; simp only [atOne_eq, map_prod, map_pow]
    rw [hNum, atOne_eq, map_mul] at hchart
    simp only [← atOne_eq] at hchart
    rw [hk₁, hk₂, hat, hat] at hchart
    have hk₁C : (C k₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * C k₁⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hk₁0, C_1]
    rw [show (C (c * k₂ / k₁) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = C c * C k₂ * C k₁⁻¹ by
      rw [div_eq_mul_inv, C_mul, C_mul]]
    have hFp : atOne (∏ l, F l) = ∏ l, atOne (F l) := by simp only [atOne_eq, map_prod]
    rw [hFp] at hchart
    linear_combination (C k₁⁻¹ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * hchart -
      ((∏ l, atOne (F l)) * ∏ r ∈ S, atOne r ^ N1.count r) * hk₁C
  let sd : SplitData QM.T (1 / 3) :=
    { d := Δ.card
      F := F
      F_list := hFl
      F_prim := fun l => prim_of_dvd_cover hpos (S3.hf l).2.2.1 (hF l).1 (hF l).2.1
      n := S.card
      D := fun j => (S.equivFin.symm j : Pwx m₁ m₂ m₃)
      e := fun j => e (S.equivFin.symm j)
      e_ne := fun j => he _ (S.equivFin.symm j).2
      D_irr := fun j => hirrS _ (S.equivFin.symm j).2
      D_prim := fun j => laurentPrimitive_of_irreducible (hirrS _ (S.equivFin.symm j).2)
        (hxS _ (S.equivFin.symm j).2)
      D_ne := fun j j' hjj hass => hjj (S.equivFin.symm.injective (Subtype.ext
        (hass.eq_of_normalized (hnormS _ (S.equivFin.symm j).2) (hnormS _ (S.equivFin.symm j').2))))
      spec := hspec
      D_width := by
        show width QM.T Δ.card (∏ j : Fin S.card, (S.equivFin.symm j : Pwx m₁ m₂ m₃)) < 1 / 3
        have hr3 := prod_reindex S (fun r : Pwx m₁ m₂ m₃ => r)
        rw [hr3]; exact hwA }
  -- `q` is a `D_j`
  obtain ⟨r, hrN, hqr⟩ := exists_mem_normalizedFactors_of_dvd hND hq hqND
  rw [normalizedFactors_mul hN10 hDen] at hrN
  have hrx : InvolvesX r := by
    obtain ⟨a, ha⟩ := hqx
    obtain ⟨u, hu⟩ := hqr.symm
    exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
  have hrS : r ∈ S := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hrN, hrx⟩
  have ha : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨h₁, h₂, h₃⟩ := QM.counts
  obtain ⟨l, hl⟩ := sd.exists_list ha (by omega) (by omega) (by omega) (S.equivFin ⟨r, hrS⟩)
  refine ⟨l, onlyList_of_assoc hqr.symm ?_⟩
  have : (S.equivFin.symm (S.equivFin ⟨r, hrS⟩) : Pwx m₁ m₂ m₃) = r := by
    rw [Equiv.symm_apply_apply]
  rw [← this]; exact hl
/-- **(P1) at the quarter, discharged**: `LogDerOn ED s₀ w i (F i) (posFields (quarterU ED Δ))` (body
written out) for every lowest-terms representation, from `QSepInputsNC` and the quarter inputs of (c), (d) -/
theorem q_logDer_sepF_fullP (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ) (hE : QTangentEAt ED Δ)
    (hW : QNormCount1 QM S3 ED Δ) (inp : QSepInputsNC QM S3 ED Δ Dx) (i : Fin 3) {Num Den : Pwx m₁ m₂ m₃}
    (hDen : Den ≠ 0) (hrat : Sval (Kbar m₁ m₂ m₃) QM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    ∀ Y ∈ posFields (quarterU ED Δ), ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (inp.F i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (inp.F i)) * polyBar (Y a) :=
  q_logDer_sepF_cdP hΔ hDx inp i (posFields (quarterU ED Δ)) (fun Y hY => quarterU_le_Hgen ED Δ hY)
    (q_singleListAt_ofP hΔ hDx hE hW inp) (q_invAlongAt_ofP hΔ hDx hA hL inp) hDen hrat hcop

/-- **(P1) at the quarter, no representation argument**: `LogDerOn ED s₀ w i (F i) (posFields (quarterU ED Δ))` -/
theorem q_logDerOn_pinned (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ) (hE : QTangentEAt ED Δ)
    (hW : QNormCount1 QM S3 ED Δ) (inp : QSepInputsNC QM S3 ED Δ Dx) (i : Fin 3) :
    LogDerOn ED inp.s₀ inp.w i (inp.F i) (posFields (quarterU ED Δ)) := by
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := q_exists_rep_sval hΔ hDx (inp.toPre.toIn hDx)
  exact q_logDer_sepF_fullP hΔ hDx hA hL hE hW inp i hDen hrat hcop

end Circle.QD
