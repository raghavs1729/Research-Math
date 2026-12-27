import P.S45.SepHPinned
import P.S45.SepFacInputs
import P.S45.DistNorm
import P.S3.Chart5SepP2
import P.Circle.Assemble.CircleGlue

/-!
# Circle/Assemble/SepConjGlue — row (2) `F_conj` (`SepConjAt`) at one orbit with the band bound

the P1 (`logDerOn_pinned`, P/S45/SepHPinned.lean) takes the global `NormGridHyp`, used once, in `width_lt_of_sepBQ`
(l.429). Here `singleListAt_ofP`, `logDer_sepF_fullP`, `logDerOn_pinned` are copied verbatim with that one hypothesis
replaced by the grid fact for `k = 1` at this orbit (`CirclePlan.Assemble.width_lt_of_sepBQ_at`; supplied by
`normGrid_at`), names `…_atP`, `logDerOn_at`. `sepConj_at`: `SepConjAt` from P1 at one positive plane with a polar pair
(B3.14's `PolarGap` at a large admissible order) and P2 (`S3.P2.sepOn_of_polarAt`), by the separation argument's
`hconj_of_logDer`. Input: `SepInputsNC` (which carries `hmult`).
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

/-- **(c)**: `SingleListAt` -/
theorem singleListAt_atP (hG : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 1 ε κ Q) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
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
  have hw𝒟 := CirclePlan.Assemble.width_lt_of_sepBQ_at hΔ hG hE hpos sb
  have hA'𝒟 : A' ∣ sb.𝒟 := prod_dvd_of_primes (fun r hr => (hirrS r hr).prime)
    (fun r hr r' hr' hne hass => hne (hass.eq_of_normalized (hnormS r hr) (hnormS r' hr')))
    (fun r hr => sb.𝒟_fac r (hirrS r hr) (by rw [mul_one]; exact Finset.dvd_prod_of_mem _ hr))
  have hwA : width MM.T Δ.card A' < MM.T.A.mass :=
    lt_of_le_of_lt (width_le_of_dvd MM.T Δ.card sb.𝒟_ne hA'𝒟) hw𝒟
  -- `SplitData`
  have hspec : ∃ c' : ℂ, c' ≠ 0 ∧ (∏ l, atOne (F l)) *
      ∏ j : Fin S.card, atOne (S.equivFin.symm j : Pwx m₁ m₂ m₃) ^ (e (S.equivFin.symm j)).toNat =
      C c' * (∏ l, Circle.uPoly l) *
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
theorem logDer_sepF_atP (hG : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 1 ε κ Q) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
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
    (singleListAt_atP hG hΔ hDx hA hL hP inp) (invAlongAt_ofP hΔ hDx hA hL inp 𝒰 h𝒰) hDen hrat hcop

/-- **(P1) at the pinned root, no representation argument**: `LogDerOn ED s₀ w i (sepF S3 AF w i)
(posFields 𝒰)` (body written out), for every positive plane `𝒰` and every `i` -/
theorem logDerOn_at (hG : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 1 ε κ Q) (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (inp : SepInputsNC MM S3 ED Δ Dx) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰) (i : Fin 3) :
    ∀ Y ∈ posFields 𝒰, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := exists_rep_sval hΔ hDx ((inp.toPreE.toPre hΔ).toIn hDx)
  exact logDer_sepF_atP hG hΔ hDx hA hL hP inp 𝒰 h𝒰 i hDen hrat hcop

/-- **row (2) `F_conj` at an orbit with the band bound**: P1 (`logDerOn_at`, grid fact at this orbit) and P2
(`S3.P2.sepOn_of_polarAt`) at one positive plane with a polar pair, by `hconj_of_logDer` -/
theorem sepConj_at (hd : ∀ s, 1 ≤ ED.d s) (hΔL : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ) (hDx : PdExt Dx)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (hG : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 1 ε κ Q)
    (inp : SepInputsNC MM S3 ED Δ Dx) : SepConjAt S3 Δ.card := by
  have hΔ := _root_.S3.O15.isPositiveActive_of_L hΔL
  obtain ⟨dF, Lb, q₀, Q₀, η, hLb, hη, hq, horb, -, hQ⟩ := hΔL
  obtain ⟨D, hD0, hDQ⟩ := _root_.S3.exists_denom MM
  obtain ⟨Q₁, hQ₁⟩ := (CirclePlan.Assemble.polar_A MM S3).1 dF Lb q₀ hq hLb η hη
  set Q := q₀ * D * (Q₀ + Q₁ + 1) with hQdef
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq hD0) (by omega)
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hQge : Q₀ + Q₁ + 1 ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hq hD0)
  have hAd : Admissible q₀ Q := ⟨hQpos, (dvd_mul_right q₀ D).mul_right _⟩
  obtain ⟨k, hk, h⟩ := hQ Q (by omega) hAd
  dsimp only at h
  obtain ⟨hgap, hne, hle, hact, -⟩ := h
  have hpol := hQ₁ Q (by omega) hAd (hDQ Q ((dvd_mul_left D q₀).mul_right _)) k hk hgap hne
  have h𝒰 : PosPlaneAt MM S3 ED Δ (MM.T.posPlane S3.Rsp Q ![true, true, false] Lb dF k) :=
    PosPlaneAtQ.posPlaneAt ⟨dF, Lb, q₀, k, η, hη, hq, hAd, hk, rfl, hgap, hne, hle, hact⟩
  refine hconj_of_logDer hDx horb inp.hs₀ inp.hw inp.hfac fun i =>
    ⟨posFields (MM.T.posPlane S3.Rsp Q ![true, true, false] Lb dF k), fun Y hY => hle hY, ?_, ?_⟩
  · exact logDerOn_at hG hΔ hDx hA hL hP inp _ h𝒰 i
  · exact _root_.S3.P2.sepOn_of_polarAt hd hle hact horb hpol

end Sep

end S45

end Circle
