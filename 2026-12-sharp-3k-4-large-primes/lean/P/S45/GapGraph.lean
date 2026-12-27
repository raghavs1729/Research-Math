import P.S45.SepHPinned
import P.S45.CoverWidth

/-!
# S45/GapGraph — `u_i ∣ F_i(1, x)` (the skeleton's `gap_graph`), algebraically

Paper: w2-a7.tex proof of Step A:cover (l.794–806): "`F_i(1,x_i) = u_i(x_i) C_i ∏_j D_j(1,x_i)^{m_j}` … (the right side
is a polynomial because `F_i(1,·)` vanishes on `u_i = 0`)". Proof here, without the graph: on the distinguished chart
`S_*(1,x) = c ∏_l u_l(x_l)` (`ChartAtOne`), `Num = (∏_l F_l)·Num₁` (multiplicity one, the row), and every factor
of `Num₁` involving `x` divides some `𝒟` of prop:w2-sep (b) (`sepBQ_of`) whose norm does not vanish at the generic
point `genE` of `E` (B4.7 (d), `TangentEInput`). As `genE` has all list sums zero, the projection `projU i`
(`x ↦ x − (u_i/m_i) 1_{list i}`, which kills `u_i`) does not kill `atOne Num₁`, nor `atOne F_l` (`l ≠ i`, list `l` only);
it kills `atOne Num` (divisible by `u_i`); hence it kills `atOne F_i`, and `u_i ∣ atOne F_i − projU i (atOne F_i)`.

* **`graph_of_NC`**: for `inp : SepInputsNC` at a positive active orbit with B4.7 (d), every separation factor `p` of
  list `i` at `inp.w` has `uPoly i ∣ atOne p`. (The skeleton's `gap_graph` with `inp := inpNC`, which carries
  `gap_mult`; no other gap.)
-/

open MvPolynomial UniqueFactorizationMonoid

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the indices of list `i` -/
abbrev listI (m₁ m₂ m₃ : ℕ) (i : Fin 3) : Finset (Idx m₁ m₂ m₃) := Finset.univ.filter fun a => listOf a = i

/-- `x ↦ x − (u_i(x)/m_i) 1_{list i}` -/
def projU (i : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval fun a => if listOf a = i then X a - C ((listI m₁ m₂ m₃ i).card : ℂ)⁻¹ * uPoly i else X a

theorem uPoly_eq_sum (i : Fin 3) : (uPoly i : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = ∑ a ∈ listI m₁ m₂ m₃ i, X a := rfl

theorem projU_uPoly (i : Fin 3) (hne : (listI m₁ m₂ m₃ i).Nonempty) :
    projU i (uPoly i : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = 0 := by
  have h1 : ∀ a ∈ listI m₁ m₂ m₃ i, projU i (X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ) =
      X a - C ((listI m₁ m₂ m₃ i).card : ℂ)⁻¹ * uPoly i := fun a ha => by
    simp [projU, (Finset.mem_filter.1 ha).2]
  have hc : ((listI m₁ m₂ m₃ i).card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  conv_lhs => rw [uPoly_eq_sum, map_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ← map_natCast (C : ℂ →+* MvPolynomial (Idx m₁ m₂ m₃) ℂ), ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul,
    ← uPoly_eq_sum, sub_self]

theorem dvd_sub_projU (i : Fin 3) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : uPoly i ∣ B - projU i B := by
  let I := Ideal.span {uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) i}
  have hu : Ideal.Quotient.mk I (uPoly i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  have : (Ideal.Quotient.mkₐ ℂ I).comp (projU i) = Ideal.Quotient.mkₐ ℂ I := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, projU, aeval_X]
    split_ifs
    · rw [map_sub, map_mul, Ideal.Quotient.mkₐ_eq_mk, hu, mul_zero, sub_zero]
    · rfl
  have h := congrArg (fun F => F B) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact h.symm

theorem aeval_genE_uPoly (i : Fin 3) : aeval genE (uPoly i : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = 0 := by
  classical
  rw [uPoly_eq_sum, map_sum]
  simp only [aeval_X]
  set S := ∑ w ∈ listI m₁ m₂ m₃ i, (genPt w : Kx m₁ m₂ m₃)
  have h1 : ∀ a ∈ listI m₁ m₂ m₃ i, (genE a : Kx m₁ m₂ m₃) = genPt a - S / ((listI m₁ m₂ m₃ i).card : Kx m₁ m₂ m₃) :=
    fun a ha => by
      have hai := (Finset.mem_filter.1 ha).2
      simp only [genE, hai, S]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : (listI m₁ m₂ m₃ i).card = 0
  · rw [Finset.card_eq_zero.1 hc]; simp
  · have hc' : ((listI m₁ m₂ m₃ i).card : Kx m₁ m₂ m₃) ≠ 0 := by exact_mod_cast hc
    rw [mul_div_cancel₀ _ hc', sub_self]

theorem aeval_genE_projU (i : Fin 3) (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    aeval genE (projU i P) = aeval genE P := by
  have : (aeval (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃)).comp (projU i) = aeval genE := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, projU, aeval_X]
    split_ifs
    · rw [map_sub, map_mul, aeval_X, aeval_genE_uPoly, mul_zero, sub_zero]
    · rw [aeval_X]
  exact congrArg (fun F => F P) this

theorem vars_atOne {f : Pwx m₁ m₂ m₃} {a : Idx m₁ m₂ m₃} (ha : a ∈ (atOne f).vars) : some a ∈ f.vars := by
  classical
  unfold atOne at ha
  obtain ⟨o, ho, hao⟩ := Finset.mem_biUnion.1 (vars_aeval _ _ ha)
  cases o with
  | none => simp at hao
  | some b =>
    simp only [Option.elim, vars_X, Finset.mem_singleton] at hao
    rw [hao]; exact ho

theorem projU_atOne_of_onlyList {i l : Fin 3} (hli : l ≠ i) {f : Pwx m₁ m₂ m₃} (hf : OnlyList l f) :
    projU i (atOne f) = atOne f := by
  have h := MvPolynomial.hom_congr_vars (f₁ := (projU i : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] _).toRingHom)
    (f₂ := RingHom.id _) (p₁ := atOne f) (p₂ := atOne f) (by ext c; simp [projU]) (fun a ha _ => by
      obtain ⟨c, hc, hca⟩ := (mem_vars_iff_mem_support _).1 (vars_atOne ha)
      have hla : listOf a = l := hf c hc a (Finsupp.mem_support_iff.1 hca)
      have : ¬ listOf a = i := by rw [hla]; exact hli
      simp [projU, this]) rfl
  exact h

theorem atOne_coverSubst (d : ℕ) (f : Pwx m₁ m₂ m₃) : atOne (coverSubst d f) = atOne f := by
  unfold atOne coverSubst
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext o
  cases o <;> simp

theorem atOne_dvd_atOne_normDown {d : ℕ} (hd : 0 < d) (𝒟 : Pwx m₁ m₂ m₃) :
    atOne 𝒟 ∣ atOne (normDown d 𝒟) := by
  rw [← atOne_coverSubst d (normDown d 𝒟), coverSubst_normDown hd]
  have h1 : rot (zetaPow d ((⟨0, hd⟩ : Fin d) : ℕ)) 𝒟 = 𝒟 := by
    simp only [zetaPow, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
    exact rot_one' _
  have h2 : 𝒟 ∣ ∏ j : Fin d, rot (zetaPow d j) 𝒟 := (dvd_of_eq h1.symm).trans
    (Finset.dvd_prod_of_mem (fun j : Fin d => rot (zetaPow d j) 𝒟) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
  unfold atOne
  exact map_dvd _ h2

section main

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem listI_nonempty (MM : MatchedMinimum m₁ m₂ m₃) (i : Fin 3) : (listI m₁ m₂ m₃ i).Nonempty := by
  obtain ⟨h₁, h₂, h₃⟩ := MM.counts
  fin_cases i
  · exact ⟨Sum.inl ⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- **`gap_graph`**: `u_i ∣ p(1, x)` for every separation factor `p` of list `i` at the root of `inp` -/
theorem graph_of_NC (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (hE : TangentEInput MM S3 ED Δ)
    (inp : SepInputsNC MM S3 ED Δ Dx) (i : Fin 3) (p : Pwx m₁ m₂ m₃)
    (hp : IsSepFactor S3 inp.AF inp.w Δ.card i p) : uPoly i ∣ atOne p := by
  classical
  have hFs := sepF_spec inp.hfac
  set F : Fin 3 → Pwx m₁ m₂ m₃ := Function.update (sepF S3 inp.AF inp.w) i p with hFdef
  have hF : ∀ l, IsSepFactor S3 inp.AF inp.w Δ.card l (F l) := fun l => by
    by_cases hl : l = i
    · subst hl; simpa [hFdef] using hp
    · simpa [hFdef, Function.update_of_ne hl] using hFs l
  have hFi : F i = p := by simp [hFdef]
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hFl : ∀ l, OnlyList l (F l) := fun l =>
    onlyList_of_dvd_cover hpos (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (hF l).2.1
  let pre : SepCoverPreE MM S3 ED Δ Dx := { inp.toPreE with F := F, hvan := fun l => (hF l).2.2 }
  set inq := (pre.toPre hΔ).toIn hDx with hinq
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := exists_rep_sval hΔ hDx inq
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult F hF Num Den hDen hrat hcop
  obtain ⟨hD1, hN1', c, hc, hchart⟩ := inp.hchart Num Den hDen hrat hcop
  have hNum0 : Num ≠ 0 := fun h0 => hN1' (by rw [h0]; simp [atOne])
  have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
  have hN1Num : Num₁ ∣ Num * Den := by rw [hNum]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  -- `genE` does not kill `atOne Num₁`
  have hgen : aeval genE (atOne Num₁) ≠ 0 := by
    apply aeval_genE_atOne_ne hN10
    intro q hq hqd
    by_cases hqx : InvolvesX q
    · obtain ⟨eτ, τ, hτw, hτc⟩ := exists_e_tau hΔ inq
      let src : SepSource MM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
        inq.d, inq.hd, inq.w, inq.hw, eτ, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, pol_of hΔ inq, inq.F,
        inq.sepA⟩
      have hq1 : q * 1 ≠ 0 := by rw [mul_one]; exact hq.ne_zero
      obtain ⟨sb⟩ := sepBQ_of hΔ hDx src q 1 hq1 fun r hr hrq => by
        rw [mul_one] at hrq
        have hass := hr.associated_of_dvd hq hrq
        refine ⟨hrq.trans (hqd.trans hN1Num), ?_, fun l hrF => ?_⟩
        · obtain ⟨a, ha⟩ := hqx
          obtain ⟨u, hu⟩ := hass
          exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
        · have hFq : F l ∣ q := ((hr.associated_of_dvd (hF l).1 hrF).symm.trans hass).dvd
          exact hN1 l (hFq.trans hqd)
      have hd : 0 < inq.d := inq.hd
      have hN := isNormOf_normDown hd sb.𝒟
      have hΛ := hN.ne_zero hd sb.𝒟_ne
      have hLE : aeval genE (atOne (normDown inq.d sb.𝒟)) ≠ 0 := aeval_genE_atOne_ne hΛ fun r hr hrd =>
        hE r hr (prim_of_dvd_prim sb.prim hrd) (involvesX_of_dvd_prim hr sb.prim hrd) (sb.tangent r hr hrd)
      have hq𝒟 : q ∣ sb.𝒟 := sb.𝒟_fac q hq (by rw [mul_one])
      have hq𝒟' : atOne q ∣ atOne sb.𝒟 := by unfold atOne; exact map_dvd _ hq𝒟
      obtain ⟨g, hg⟩ := hq𝒟'.trans (atOne_dvd_atOne_normDown hd sb.𝒟)
      intro h0
      apply hLE
      rw [hg, map_mul, h0, zero_mul]
    · obtain ⟨k, hk⟩ := atOne_const (K := q) fun o ho => by
        cases o with
        | none => rfl
        | some a => exact absurd ⟨a, ho⟩ hqx
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hN1'
        obtain ⟨r, hr⟩ := hqd
        rw [hNum, hr]
        have e : atOne ((∏ l, F l) * (q * r)) = atOne (∏ l, F l) * (atOne q * atOne r) := by
          unfold atOne; rw [map_mul, map_mul]
        rw [e, hk, C_0, zero_mul, mul_zero]
      rw [hk, aeval_C]
      exact (map_ne_zero _).2 hk0
  -- `u_i ∣ atOne Num`
  have hu : uPoly i ∣ atOne Num := by
    rw [hchart, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact ⟨C c * (∏ l ∈ Finset.univ.erase i, uPoly l) * atOne Den, by ring⟩
  have hproj0 : projU i (atOne Num) = 0 := by
    obtain ⟨g, hg⟩ := hu
    rw [hg, map_mul, projU_uPoly i (listI_nonempty MM i), zero_mul]
  have hsplit : atOne Num = atOne p * ((∏ l ∈ Finset.univ.erase i, atOne (F l)) * atOne Num₁) := by
    rw [hNum, ← hFi]
    have e : atOne ((∏ l, F l) * Num₁) = (∏ l, atOne (F l)) * atOne Num₁ := by
      unfold atOne; rw [map_mul, map_prod]
    rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring
  have hrest : projU i ((∏ l ∈ Finset.univ.erase i, atOne (F l)) * atOne Num₁) ≠ 0 := by
    rw [map_mul, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l hl => ?_) ?_
    · rw [projU_atOne_of_onlyList (Finset.ne_of_mem_erase hl) (hFl l)]
      intro h0
      apply hN1'
      rw [hsplit, Finset.prod_eq_zero hl h0, zero_mul, mul_zero]
    · intro h0
      apply hgen
      rw [← aeval_genE_projU i, h0, map_zero]
  rw [hsplit, map_mul] at hproj0
  have hpz : projU i (atOne p) = 0 := (mul_eq_zero.1 hproj0).resolve_right hrest
  have h := dvd_sub_projU i (atOne p)
  rwa [hpz, sub_zero] at h

end main

end Sep

end S45

end Circle
