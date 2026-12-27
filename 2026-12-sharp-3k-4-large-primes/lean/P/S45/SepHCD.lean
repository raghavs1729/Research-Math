import P.S45.SepHSplit

/-!
# S45/SepHCD — prop:w2-sep (c) and (d) as named statements, and (P1) for `sepF` from them

Source: w2-a7.tex `prop:w2-sep` (c) l.771–778 ("no factor involves two lists") and (d) l.779–780 ("Each factor `D_0`
satisfies `D_0(x+cY) = D_0(x)`", from `lem:w2-tangdiv`(b)).

* `SingleListAt inp` ((c)): in every lowest-terms representation `S_* = Num(w,x)/Den(w,x)`, every irreducible factor
  of `Num·Den` involves the variables of at most one list.
* `InvAlongAt inp 𝒴` ((d), first-order form): every irreducible factor `q` of `Num·Den` other than the `F_l` has
  `dq(Y) = Σ_a ∂_a q(w,x)·Y_a = 0` for `Y ∈ 𝒴`.
* **`logDer_sepF_cd`**: (P1) for `p = sepF` (`LogDerOn`, body written out) from `SingleListAt`,
  `InvAlongAt` and `SepInputs` (with `hmult`). The step: `d_i` vanishes along `𝒴` on each factor of `Num₁` and of
  `Den`. A factor on list `i` has `d_i q = dq = 0`, a factor on another list has `d_i q = 0`. Hence `d_i` vanishes on
  their products (`dList_prod_zero`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `Σ_{a ∈ A} ∂_a q(w,x)·Y_a` -/
def dSet (w : 𝕂) (A : Finset (Idx m₁ m₂ m₃)) (q : Pwx m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) : 𝕂 :=
  ∑ a ∈ A, evw w (pderiv (some a) q) * polyBar (Y a)

/-- **(c)** every irreducible factor of `Num·Den` lies on one list (w2-a7.tex l.771–778) -/
def SingleListAt (inp : SepInputs MM S3 ED Δ Dx) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    ∀ q, Irreducible q → q ∣ Num * Den → ∃ l, OnlyList l q

/-- **(d)**, first-order form: the factors of `Num·Den` other than the `F_l` are invariant along `𝒴`
(w2-a7.tex l.779–780) -/
def InvAlongAt (inp : SepInputs MM S3 ED Δ Dx) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)) : Prop :=
  ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    ∀ q, Irreducible q → q ∣ Num * Den → (∀ l, ¬ Associated q (sepF S3 inp.AF inp.w l)) →
    ∀ Y ∈ 𝒴, dSet inp.w Finset.univ q Y = 0

theorem dSet_mul (w : 𝕂) (A : Finset (Idx m₁ m₂ m₃)) (p q : Pwx m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) :
    dSet w A (p * q) Y = evw w p * dSet w A q Y + evw w q * dSet w A p Y := by
  simp only [dSet, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem dSet_unit (w : 𝕂) (A : Finset (Idx m₁ m₂ m₃)) {u : Pwx m₁ m₂ m₃} (hu : IsUnit u)
    (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃) : dSet w A u Y = 0 := by
  obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
  simp [dSet]

/-- `d_A` vanishes on every divisor of `N` if it vanishes on its prime factors -/
theorem dList_prod_zero (w : 𝕂) (A : Finset (Idx m₁ m₂ m₃)) (Y : Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)
    {N : Pwx m₁ m₂ m₃} (hN : N ≠ 0) (h : ∀ q, Irreducible q → q ∣ N → dSet w A q Y = 0) :
    ∀ P, P ∣ N → dSet w A P Y = 0 := by
  intro P
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd (zero_dvd_iff.1 h0) hN
  | h₂ u hu => intro _; exact dSet_unit w A hu Y
  | h₃ a p _ hp ih =>
    intro hpa
    rw [dSet_mul, h p hp.irreducible (dvd_trans (dvd_mul_right p a) hpa),
      ih (dvd_trans (dvd_mul_left a p) hpa), mul_zero, mul_zero, add_zero]

/-- **(P1) for `p = sepF` from (c) and (d)** -/
theorem logDer_sepF_cd (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepInputs MM S3 ED Δ Dx)
    (i : Fin 3) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃))
    (h𝒴 : ∀ Y ∈ 𝒴, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T)
    (hc : SingleListAt inp) (hd : InvAlongAt inp 𝒴)
    {Num Den : Pwx m₁ m₂ m₃} (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) :
    ∀ Y ∈ 𝒴, ED.lam inp.s₀ (toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) *
        evw inp.w (sepF S3 inp.AF inp.w i) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
        evw inp.w (pderiv (some a) (sepF S3 inp.AF inp.w i)) * polyBar (Y a) := by
  classical
  obtain ⟨hwE, hw, hch⟩ := inp.w_spec
  have hF := sepF_spec (inp.hfac _ hwE hw hch)
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult _ hwE hw hch _ hF Num Den hDen hrat hcop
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
  refine logDer_sepF hΔ hDx inp i 𝒴 h𝒴 hDen hrat hNum (fun Y hY => ?_) (fun Y hY => ?_)
  · have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
    exact dList_prod_zero inp.w Li Y hN10 (fun q hq hqd =>
      hqz q hq (hqd.trans hN1d) (hnotF q hq (Or.inl hqd)) Y hY) Num₁ dvd_rfl
  · exact dList_prod_zero inp.w Li Y hDen (fun q hq hqd =>
      hqz q hq (hqd.trans hDd) (hnotF q hq (Or.inr hqd)) Y hY) Den dvd_rfl

end Sep

end S45

end Circle
