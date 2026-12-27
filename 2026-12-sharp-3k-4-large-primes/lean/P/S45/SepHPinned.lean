import P.S45.SepHSingle

/-!
# S45/SepHPinned — (P1) for `sepF` at ONE root given as data (no `∀ w` fields, no `hconj`)

For the join (`P/S45/SepFacInputs.lean`): `logDer_sepF_full` takes the old
`SepInputs` (`PowerCoverNorm` and fields asked at every root with `ChartAtOne`), which cannot be built from pinned
data. **`SepInputsNC`** carries the root `w` as data, with `hwE`, `hw`, the chart at one `hchart : ChartAtOne AF w`
(from the pin by `chartAtOne_of_rootAtChart`), `hfac` and `hmult` at this `w`. It has no `hconj` and no
`hgraph`, so the result can feed `SepInputsAt.hconj` via `hconj_of_logDer` without circularity.

The proofs of `SepHSplit`, `SepHCD`, `SepHInv`, `SepHSingle` are repeated verbatim for `SepInputsNC` (suffix `P`).
**`logDerOn_pinned`**: for every positive plane `𝒰` and every `i`, `LogDerOn ED s₀ w i (sepF S3 AF w i)
(posFields 𝒰)` (body written out). It needs no representation argument: one is chosen (`exists_rep_sval`). The old
theorems are kept unchanged.
-/

open MvPolynomial
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth UniqueFactorizationMonoid

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the inputs at one active orbit with the root as data, without `hconj` and `hgraph` -/
structure SepInputsNC (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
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
  w : 𝕂
  hwE : w ∈ eigenField ED s₀
  hw : w ^ Δ.card = polyBar (X none)
  hchart : ChartAtOne AF w
  hfac : SepFactorExists S3 AF w
  hmult : ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, IsSepFactor S3 AF w Δ.card i (F i)) →
    ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T AF.ρ AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
      ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁

/-- `SepCoverPreE` from `SepInputsNC` (`F := sepF`) -/
def SepInputsNC.toPreE (inp : SepInputsNC MM S3 ED Δ Dx) : SepCoverPreE MM S3 ED Δ Dx where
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
  hw := inp.hw
  hwE := inp.hwE
  F := sepF S3 inp.AF inp.w
  hvan := fun i => (sepF_spec inp.hfac i).2.2

/-- **(c)** every irreducible factor of `Num·Den` lies on one list (w2-a7.tex l.771–778) -/
def SingleListAtP (inp : SepInputsNC MM S3 ED Δ Dx) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    ∀ q, Irreducible q → q ∣ Num * Den → ∃ l, OnlyList l q

/-- **(d)**, first-order form: the factors of `Num·Den` other than the `F_l` are invariant along `𝒴`
(w2-a7.tex l.779–780) -/
def InvAlongAtP (inp : SepInputsNC MM S3 ED Δ Dx) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    ∀ q, Irreducible q → q ∣ Num * Den → (∀ l, ¬ Associated q (sepF S3 inp.AF inp.w l)) →
    ∀ Y ∈ 𝒴, dSet inp.w Finset.univ q Y = 0

/-- **(P1) for `p = sepF`**: `λ_{s₀}(Y)·F_i(w,x) = d_i F_i(w,x)(Y)` along `𝒴`, from `hmult` and the two inputs
of prop:w2-sep (c)+(d) (`d_i Num₁ = d_i Den = 0` along `𝒴`) -/
theorem logDer_sepFP (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepInputsNC MM S3 ED Δ Dx)
    (i : Fin 3) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T)
    {Num Den Num₁ : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hNum : Num = (∏ l, sepF S3 inp.AF inp.w l) * Num₁)
    (hN1 : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Num₁) * polyBar (Y a) = 0)
    (hDY : ∀ Y ∈ 𝒴, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      evw inp.w (pderiv (some a) Den) * polyBar (Y a) = 0) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  classical
  set F := sepF S3 inp.AF inp.w
  set inq := (inp.toPreE.toPre hΔ).toIn hDx
  have hwE := inp.hwE
  have hw := inp.hw
  have hch := inp.hchart
  have hF := sepF_spec (inp.hfac)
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
  exact logDer_of_split hDx inq i hrat hsplit hR 𝒴 h𝒴 hRY hDY
/-- **(P1) for `p = sepF` from (c) and (d)** -/
theorem logDer_sepF_cdP (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepInputsNC MM S3 ED Δ Dx)
    (i : Fin 3) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T)
    (hc : SingleListAtP inp) (hd : InvAlongAtP inp 𝒴)
    {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  classical
  have hwE := inp.hwE
  have hw := inp.hw
  have hch := inp.hchart
  have hF := sepF_spec (inp.hfac)
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult _ hF Num Den hDen hrat hcop
  set Li := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hNum0 : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inp.hS (evw_ne_zero hpos hw hDen) hrat
  have hND : Num * Den ≠ 0 := mul_ne_zero hNum0 hDen
  -- `d_i q = 0` along `𝒴` for every factor `q` of `Num·Den` that is not an `F_l`
  have hqz : ∀ q, Irreducible q → q ∣ Num * Den → (∀ l, ¬ Associated q (sepF S3 inp.AF inp.w l)) →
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
  have hnotF : ∀ q, Irreducible q → (q ∣ Num₁ ∨ q ∣ Den) → ∀ l, ¬ Associated q (sepF S3 inp.AF inp.w l) := by
    intro q _ hqd l hass
    rcases hqd with h | h
    · exact hN1 l (hass.symm.dvd.trans h)
    · have hFN : sepF S3 inp.AF inp.w l ∣ Num := by
        rw [hNum]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
      exact hcop _ (hF l).1 hFN (hass.symm.dvd.trans h)
  have hN1d : Num₁ ∣ Num * Den := dvd_mul_of_dvd_left (by rw [hNum]; exact dvd_mul_left _ _) _
  have hDd : Den ∣ Num * Den := dvd_mul_left _ _
  refine logDer_sepFP hΔ hDx inp i 𝒴 h𝒴 hDen hrat hNum (fun Y hY => ?_) (fun Y hY => ?_)
  · have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
    exact dList_prod_zero inp.w Li Y hN10 (fun q hq hqd =>
      hqz q hq (hqd.trans hN1d) (hnotF q hq (Or.inl hqd)) Y hY) Num₁ dvd_rfl
  · exact dList_prod_zero inp.w Li Y hDen (fun q hq hqd =>
      hqz q hq (hqd.trans hDd) (hnotF q hq (Or.inr hqd)) Y hY) Den dvd_rfl
/-- **(d)**: `InvAlongAt` on the polynomial fields of every positive plane -/
theorem invAlongAt_ofP (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ)
    (inp : SepInputsNC MM S3 ED Δ Dx) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰) : InvAlongAtP inp (posFields 𝒰) := by
  classical
  intro Num Den hDen hrat hcop q hq hqd hqF Y hY
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h𝒰H, hact⟩ := h𝒰
  set inq := (inp.toPreE.toPre hΔ).toIn hDx
  have hwE := inp.hwE
  have hw := inp.hw
  have hch := inp.hchart
  have hFs := sepF_spec (inp.hfac)
  -- a factor free of `x` has `dq = 0`
  by_cases hqx : InvolvesX q
  swap
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [pderiv_eq_zero_of_notMem_vars fun hv => hqx ⟨a, hv⟩, map_zero, zero_mul]
  -- step 1: `𝒟` with tangent factors
  obtain ⟨e, τ, hτw, hτc⟩ := exists_e_tau hΔ inq
  let src : SepSource MM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, pol_of hΔ inq, inq.F,
    inq.sepA⟩
  have hq1 : q * 1 ≠ 0 := by rw [mul_one]; exact hq.ne_zero
  obtain ⟨sb⟩ := sepBQ_of hΔ hDx src q 1 hq1 fun p hp hpq => by
    rw [mul_one] at hpq
    have hass := hp.associated_of_dvd hq hpq
    refine ⟨hass.dvd.trans hqd, ?_, fun i hpF => ?_⟩
    · obtain ⟨a, ha⟩ := hqx
      obtain ⟨u, hu⟩ := hass
      exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
    · exact hqF i (hass.symm.trans (hp.associated_of_dvd (hFs i).1 hpF))
  have hd : 0 < inq.d := inq.hd
  have hq𝒟 : q ∣ sb.𝒟 := sb.𝒟_fac q hq (by rw [mul_one])
  set Λ := normDown inq.d sb.𝒟 with hΛdef
  have hΛ0 : Λ ≠ 0 := (isNormOf_normDown hd sb.𝒟).ne_zero hd sb.𝒟_ne
  -- step 2: the factors of `Λ`, hence `Λ`, are invariant on `x + 𝒰`
  have hfac : ∀ p, Irreducible p → p ∣ Λ → ∀ h ∈ 𝒰,
      evalAtVec p (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) p := by
    intro p hp hpd h hh
    have htan := sb.tangent p hp hpd
    have hprim := prim_of_dvd_prim sb.prim hpd
    have hpx := involvesX_of_dvd_prim hp sb.prim hpd
    obtain ⟨-, n, hn⟩ := tangent_b_planner MM S3 ED Δ hΔ p hp hpx htan
    have hnΔ : ∀ s ∈ Δ, n s = 0 := by
      by_contra hc
      push_neg at hc
      obtain ⟨pt, hpt, hne⟩ := hA p hp hprim hpx htan
      exact hne (hL p n hn hc pt hpt)
    exact evalAt_add_eq ED Δ 𝒰 h𝒰H hact (x_mem_Hgen MM.T) p n hn hnΔ h hh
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
  have h𝒟cov : sb.𝒟 ∣ coverSubst inq.d Λ := by
    rw [hΛdef, coverSubst_normDown hd]
    have h1 : rot (zetaPow inq.d ((⟨0, hd⟩ : Fin inq.d) : ℕ)) sb.𝒟 = sb.𝒟 := by
      simp only [zetaPow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
      exact rot_one' _
    exact (dvd_of_eq h1.symm).trans
      (Finset.dvd_prod_of_mem (fun j : Fin inq.d => rot (zetaPow inq.d j) sb.𝒟) (Finset.mem_univ (⟨0, hd⟩ : Fin inq.d)))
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
theorem singleListAt_ofP (hG : NormGridHyp) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (inp : SepInputsNC MM S3 ED Δ Dx) : SingleListAtP inp := by
  classical
  letI : NormalizationMonoid (Pwx m₁ m₂ m₃) := Classical.choice inferInstance
  intro Num Den hDen hrat hcop q hq hqd
  by_cases hqx : InvolvesX q
  swap
  · exact ⟨0, onlyList_of_not_involvesX hqx 0⟩
  have hwE := inp.hwE
  have hw := inp.hw
  have hch := inp.hchart
  have hF := sepF_spec (inp.hfac)
  set F := sepF S3 inp.AF inp.w with hFdef
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hFl : ∀ l, OnlyList l (F l) := fun l =>
    onlyList_of_dvd_cover hpos (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (hF l).2.1
  by_cases hqF : ∃ l, Associated q (F l)
  · obtain ⟨l, hl⟩ := hqF
    exact ⟨l, onlyList_of_assoc hl.symm (hFl l)⟩
  push_neg at hqF
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult _ hF Num Den hDen hrat hcop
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
  set inq := (inp.toPreE.toPre hΔ).toIn hDx
  obtain ⟨eτ, τ, hτw, hτc⟩ := exists_e_tau hΔ inq
  let src : SepSource MM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, eτ, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, pol_of hΔ inq, inq.F,
    inq.sepA⟩
  set A' := ∏ r ∈ S, r with hA'
  have hA'0 : A' * 1 ≠ 0 := by
    rw [mul_one]; exact Finset.prod_ne_zero_iff.2 fun r hr => (hirrS r hr).ne_zero
  obtain ⟨sb⟩ := sepBQ_of hΔ hDx src A' 1 hA'0 fun p hp hpd => by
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
  have hE := tangentE_of MM S3 ED Δ hΔ hA hL hP
  have hw𝒟 := width_lt_of_sepBQ hG hΔ hE hpos sb
  have hA'𝒟 : A' ∣ sb.𝒟 := prod_dvd_of_primes (fun r hr => (hirrS r hr).prime)
    (fun r hr r' hr' hne hass => hne (hass.eq_of_normalized (hnormS r hr) (hnormS r' hr')))
    (fun r hr => sb.𝒟_fac r (hirrS r hr) (by rw [mul_one]; exact Finset.dvd_prod_of_mem _ hr))
  have hwA : width MM.T Δ.card A' < MM.T.A.mass :=
    lt_of_le_of_lt (width_le_of_dvd MM.T Δ.card sb.𝒟_ne hA'𝒟) hw𝒟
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
  let sd : SplitData MM.T MM.T.A.mass :=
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
        show width MM.T Δ.card (∏ j : Fin S.card, (S.equivFin.symm j : Pwx m₁ m₂ m₃)) < MM.T.A.mass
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
  have ha : MM.T.A.mass ≤ 1 / 2 := by have := MM.le_third; linarith
  obtain ⟨h₁, h₂, h₃⟩ := MM.counts
  obtain ⟨l, hl⟩ := sd.exists_list ha (by omega) (by omega) (by omega) (S.equivFin ⟨r, hrS⟩)
  refine ⟨l, onlyList_of_assoc hqr.symm ?_⟩
  have : (S.equivFin.symm (S.equivFin ⟨r, hrS⟩) : Pwx m₁ m₂ m₃) = r := by
    rw [Equiv.symm_apply_apply]
  rw [← this]; exact hl
/-- **(P1) for `p = sepF`, discharged**: `LogDerOn ED s₀ w i (sepF …) (posFields 𝒰)` (body written out) for
every positive plane `𝒰` and every lowest-terms representation, from `SepInputs`, `NormGridHyp` and the section-4
inputs `TangentGraphInput`, `ActiveGraphInput`, `PolarE` (via (c) `singleListAt_of` and (d) `invAlongAt_of`) -/
theorem logDer_sepF_fullP (hG : NormGridHyp) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (inp : SepInputsNC MM S3 ED Δ Dx) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰) (i : Fin 3) {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval (Kbar m₁ m₂ m₃) MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    ∀ Y ∈ posFields 𝒰, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  have h𝒰H : 𝒰 ≤ Hgen MM.T := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h𝒰; exact h
  exact logDer_sepF_cdP hΔ hDx inp i (posFields 𝒰) (fun Y hY => h𝒰H hY)
    (singleListAt_ofP hG hΔ hDx hA hL hP inp) (invAlongAt_ofP hΔ hDx hA hL inp 𝒰 h𝒰) hDen hrat hcop

/-- **(P1) at the pinned root, no representation argument**: `LogDerOn ED s₀ w i (sepF S3 AF w i)
(posFields 𝒰)` (body written out), for every positive plane `𝒰` and every `i` -/
theorem logDerOn_pinned (hG : NormGridHyp) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (inp : SepInputsNC MM S3 ED Δ Dx) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰) (i : Fin 3) :
    ∀ Y ∈ posFields 𝒰, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := exists_rep_sval hΔ hDx ((inp.toPreE.toPre hΔ).toIn hDx)
  exact logDer_sepF_fullP hG hΔ hDx hA hL hP inp 𝒰 h𝒰 i hDen hrat hcop

end Sep

end S45

end Circle
