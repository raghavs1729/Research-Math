import P.S45.PoleTNFinal

/-!
# S45/PoleTNB — the one-pole grid for band-bounded positive active orbits

`PoleAtS0TB`, `OnePoleValMMB`, `OnePoleGridMMB` (new names) are `PoleAtS0T`, `OnePoleValMM`, `OnePoleGridMM` with the
antecedent `IsPositiveActiveB` (`IsPositiveActive` with the band bound `2m₃ + 1 ≤ L` on its witness, PoleTNFinal.lean);
the frozen statements are unchanged. The proofs are those of PoleTN.lean, reading `IsPositiveActive` from
`IsPositiveActiveB.toIsPositiveActive`.

Proved here: `poleAtS0TNB_of`, `onePoleValMM_ofTNB`, `onePoleGridMM_ofTNB`, and
**`onePoleGridMMB_of : (∀ MM, MM.T.ScalarTest) → OnePoleGridMMB`** (with `polarPairVal0TNB_of`).
-/

open MvPolynomial Finset

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

/-- `PoleAtS0T` for band-bounded orbits -/
def PoleAtS0TB : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActiveB MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧
      KernelT MM.T Q (MM.T.fieldX Q clA c) ∧
      (∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
        ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) →
        w (ψb (lamT ED s₀ κ (MM.T.fieldX Q clA c))) ≤ 1) ∧
      ∃ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (_ : IsRootEmb Q κ)
        (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
        (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
        CompatT MM.T Q κ ι ψb ∧
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧
        (∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) ∧
        1 < w (ψb (lamT ED s₀ κ (MM.T.fieldX Q clA c)))

/-- `OnePoleGridMM` for band-bounded orbits -/
def OnePoleGridMMB : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActiveB MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    OnePoleGrid ED s₀

/-- `OnePoleValMM` for band-bounded orbits -/
def OnePoleValMMB : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActiveB MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    OnePoleVal ED s₀

/-- **Block P in the T-form, band-bounded orbits**, from the polar pair with a rational polar link and the nondegenerate grid -/
theorem poleAtS0TNB_of (hG : GridNondeg) (hP : PolarPairVal0TNB) : PoleAtS0TB := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ _
  obtain ⟨L, dF, q₁, Q₁, hq₁, hP'⟩ := hP MM S3 ED Δ hΔ
  obtain ⟨q₂, Q₂, hq₂, hG'⟩ := hG MM
  obtain ⟨dF', L', q₃, Q₃, η, hη, hq₃, horb, hd1, hact⟩ := hΔ.toIsPositiveActive
  have hcl : GalClosed ED Δ := by
    have hQpos : 0 < q₃ * (Q₃ + 1) := Nat.mul_pos hq₃ (Nat.succ_pos _)
    have : NeZero (q₃ * (Q₃ + 1)) := ⟨hQpos.ne'⟩
    obtain ⟨k, -, h⟩ := hact (q₃ * (Q₃ + 1))
      (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hq₃)) ⟨hQpos, dvd_mul_right _ _⟩
    exact galClosed_active h.2.2.1 h.2.2.2.1
  have hdall : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hd : ED.d s₀ ≠ 0 := hdall s₀ hs₀
  refine ⟨L, dF, q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hQ hadm => ?_⟩
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, (dvd_mul_right _ _).trans hadm.2⟩
  have hadm2 : Admissible q₂ Q := ⟨hadm.1, (dvd_mul_left _ _).trans hadm.2⟩
  obtain ⟨hCC, k, c, hc1, hc2, hK, Y, hY, n₀, h1S, hb⟩ := hP' Q (le_of_max_le_left hQ) hadm1
  obtain ⟨-, hinj⟩ := hG' Q (le_of_max_le_right hQ) hadm2
  obtain ⟨Ω₀, _, ι₀, ψ₀, Γ₀, _, w₀, hc₀, ht₀, hn₀⟩ := exists_datum MM.T Q hinj n₀
  obtain ⟨κ₀, hκ₀, hT₀⟩ := exists_compatT MM.T Q hinj ι₀ ψ₀ hc₀
  obtain ⟨s, hsΔ, hpole, hoth, -, -⟩ := hb κ₀ hκ₀ Ω₀ ι₀ ψ₀ hT₀ Γ₀ w₀ ht₀ ⟨n₀, h1S, hn₀⟩
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hsΔ
  -- compose with `σ`: now `s₀` is the polar index
  let ψ₁ : Kbar m₁ m₂ m₃ →+* Ω₀ := ψ₀.comp (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃)
  have hc₁ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψ₁ (polyBar f) = ι₀ (substA MM.T Q clA f) := fun f => by
    rw [← hc₀]
    show ψ₀ (σ (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f))) = _
    rw [σ.commutes]; rfl
  let κ₁ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃ := (σ.symm : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃).comp κ₀
  have hκ₁ : IsRootEmb Q κ₁ := fun y => by
    show σ.symm (κ₀ _) = _
    rw [hκ₀]; exact σ.symm.commutes y
  have hT₁ : CompatT MM.T Q κ₁ ι₀ ψ₁ := fun f => by
    show ψ₀ (σ (σ.symm (κ₀ _))) = _
    rw [AlgEquiv.apply_symm_apply]; exact hT₀ f
  have hlam : ∀ t t', Conj ED σ t t' → ψ₁ (ED.lam t (toBar Y)) = ψ₀ (ED.lam t' (toBar Y)) := fun t t' h =>
    congrArg ψ₀ (conj_apply_toBar h hY)
  have hpole₁ : w₀ (ψ₁ (ED.lam s₀ (toBar Y))) * w₀ (ι₀ (TF ^ Q - 1)) = 1 := by rw [hlam _ _ hσ]; exact hpole
  have hoth₁ : ∀ s' ∈ Δ, s' ≠ s₀ → w₀ (ψ₁ (ED.lam s' (toBar Y))) ≤ 1 := fun s' hs' hne => by
    obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED s' (hdall s' hs')
    obtain ⟨t', ht'⟩ := exists_conj σ s' hz hz0
    rw [hlam _ _ ht']
    exact hoth t' (hcl σ s' t' hs' ht') fun h => hne (Conj.inj (h ▸ ht') hσ)
  have hg₀ := goodValH hcl hs₀ hd hY hc₁ ht₀ hn₀ hpole₁ hoth₁
  have hπ0lt : w₀ (ι₀ (TF ^ Q - 1)) < 1 := by rw [val_pi ht₀ hn₀]; exact hn₀
  -- a pole of `λ_{s'}` excludes integrality
  have hnot : ∀ {Ω : Type} [Field Ω] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
      (a b : Ω), w b < 1 → w a * w b = 1 → ¬ w a ≤ 1 := by
    intro Ω _ Γ _ w a b hb hab ha
    have := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha hb zero_le zero_lt_one
    rw [hab, one_mul] at this
    exact lt_irrefl _ this
  -- the section's field has its pole on `s₀` at `(κ₁, ψ₁)`
  obtain ⟨s₁, hs₁Δ, hpY, hoY, hpμ, -⟩ := hb κ₁ hκ₁ Ω₀ ι₀ ψ₁ hT₁ Γ₀ w₀ ht₀ ⟨n₀, h1S, hn₀⟩
  have hs₁ : s₁ = s₀ := by
    by_contra hne
    exact hnot w₀ _ _ hπ0lt hpole₁ (hoY s₀ hs₀ (Ne.symm hne))
  replace hpμ := hpμ hn₀
  rw [hs₁] at hpμ
  -- the place
  let uL : Valuation (LField ED s₀) Γ₀ := (w₀.comap ψ₁).comap (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃))
  have hπe : algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃) (zL ED s₀ - 1) =
      algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none - 1) := by
    rw [map_sub, map_sub, map_one, map_one]; rfl
  have huπ : uL (zL ED s₀ - 1) = (w₀.comap ψ₁) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none - 1)) :=
    congrArg (w₀.comap ψ₁) hπe
  have hπlt : uL (zL ED s₀ - 1) < 1 := huπ ▸ hg₀.pi_lt
  have hπne : uL (zL ED s₀ - 1) ≠ 0 := huπ ▸ hg₀.pi_ne
  have hπ0 : zL ED s₀ - 1 ≠ 0 := fun h => hπne (by rw [h, map_zero])
  obtain ⟨v, hvs, hvO, hvπ⟩ := exists_int_valuation uL (zL ED s₀ - 1) hπ0 hπlt fun x hx0 => by
    obtain ⟨m, hm⟩ := good_value hg₀ x.2 (fun h => hx0 (Subtype.ext h))
    exact ⟨m, by rw [huπ]; exact hm⟩
  let Ps : CirclePlan.Curve.Place (LField ED s₀) := ⟨uL.valuationSubring, fun c =>
      (Valuation.mem_valuationSubring_iff _ _).2
        (val_Rz_le hc₁ ht₀ hn₀ _ (Subalgebra.algebraMap_mem (Rz m₁ m₂ m₃) c)),
    fun h => by
      have : (zL ED s₀ - 1)⁻¹ ∈ uL.valuationSubring := h ▸ ValuationSubring.mem_top _
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 hπne)] at this
      exact absurd hπlt (not_lt.2 this)⟩
  have hord : Ps.ord (zL ED s₀ - 1) = 1 := by
    rw [CirclePlan.Curve.Place.ord_eq Ps hvs hvO, hvπ, WithZero.log_exp]; norm_num
  have hpol : 1 < w₀ (ψ₁ (lamT ED s₀ κ₁ (MM.T.fieldX Q clA c))) :=
    not_le.1 (hnot w₀ _ _ hπ0lt hpμ)
  refine ⟨Ps, hord, k, c, hc1, hc2, hK, ?_, κ₁, hκ₁, Ω₀, inferInstance, ι₀, ψ₁, Γ₀, inferInstance, w₀, hT₁,
    ht₀, fun x hx => (Valuation.mem_valuationSubring_iff _ _).1 hx, hpol⟩
  intro κ hκ Ω _ ι ψb hT Γ _ w ht hnex hxex
  obtain ⟨n, hnS, hn⟩ := hnex
  obtain ⟨x, hxP, hx1⟩ := hxex
  by_contra hcon
  obtain ⟨s', hs'Δ, hpY', hoY', -, hoμ'⟩ := hb κ hκ Ω ι ψb hT Γ w ht ⟨n, hnS, hn⟩
  have hs' : s' = s₀ := by
    by_contra hne
    exact hcon (hoμ' s₀ hs₀ (Ne.symm hne))
  rw [hs'] at hpY' hoY'
  have hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f) :=
    compat_of_compatT hκ hT
  have hg := goodValH hcl hs₀ hd hY hc ht hn hpY' hoY'
  have hK' : ∀ y : Kzx m₁ m₂ m₃, (w₀.comap ψ₁) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 ↔
      (w.comap ψb) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 := fun y =>
    hCC Ω₀ ι₀ ψ₁ hc₁ Γ₀ w₀ ht₀ ⟨n₀, h1S, hn₀⟩ Ω ι ψb hc Γ w ht ⟨n, hnS, hn⟩ y
  have hx2 : (w.comap ψb) (x : Kbar m₁ m₂ m₃) ≤ 1 :=
    (good_compare hg₀ hg hK' x.2).1 ((Valuation.mem_valuationSubring_iff _ _).1 hxP)
  exact absurd hx1 (not_lt.2 hx2)

/-- **block A in the T-form, band-bounded orbits**: the one-pole grid in valuation form from the polar pair with the polar link -/
theorem onePoleValMM_ofTNB (hPP : PolarPairVal0TNB) : OnePoleValMMB := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ hii
  obtain ⟨L, dF, q₁, Q₁, hq₁, HP⟩ := poleAtS0TNB_of gridNondeg hPP MM S3 ED Δ hΔ s₀ hs₀ hii
  obtain ⟨q₂, Q₂, hq₂, HG⟩ := gridNondeg MM
  obtain ⟨q₃, Q₃, hq₃, HI⟩ := integralOffS0T MM S3 ED L dF
  obtain ⟨q₄, Q₄, hq₄, HS⟩ := simplePoleS0T MM S3 ED L dF
  have hd : ED.d s₀ ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, hd1, _⟩ := hΔ.toIsPositiveActive
    rw [hd1 s₀ hs₀]; exact one_ne_zero
  refine ⟨5 / 12, by norm_num, fun Q₀ => ?_⟩
  have hq : 0 < q₁ * q₂ * q₃ * q₄ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₁ hq₂) hq₃) hq₄
  set Q : ℕ := q₁ * q₂ * q₃ * q₄ * (Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + 12) with hQdef
  have hQge : Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + 12 ≤ Q := Nat.le_mul_of_pos_left _ hq
  have hQpos : 0 < Q := by omega
  haveI : NeZero Q := ⟨by omega⟩
  have hadm : ∀ qi, qi ∣ q₁ * q₂ * q₃ * q₄ → Admissible qi Q := fun qi hqi =>
    ⟨hQpos, Dvd.dvd.mul_right hqi _⟩
  have ha1 := hadm q₁ ⟨q₂ * q₃ * q₄, by ring⟩
  have ha2 := hadm q₂ ⟨q₁ * q₃ * q₄, by ring⟩
  have ha3 := hadm q₃ ⟨q₁ * q₂ * q₄, by ring⟩
  have ha4 := hadm q₄ ⟨q₁ * q₂ * q₃, by ring⟩
  obtain ⟨Ps, hPs, k, c, hc, hband, hK, HP1, κ', hκ', Ω', iΩ, ι', ψb', Γ', iΓ, w', hT', hw', hPsw, hpole⟩ :=
    HP Q (by omega) ha1
  obtain ⟨hdet, hinj⟩ := HG Q (by omega) ha2
  have hdetG := det_Gmat_ne hT' hdet
  let Mu : ∀ (Ω : Type) [Field Ω], (FTA m₁ m₂ m₃ →+* Ω) → (Kbar m₁ m₂ m₃ →+* Ω) → Ω :=
    fun Ω _ ι ψb => PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))
  obtain ⟨g, hg⟩ := exists_coeff_familyT ED s₀ Q hii hinj hdet hdetG c hK
  have hpole' : 1 < w' (Mu Ω' ι' ψb') := by
    show 1 < w' (PInt.lamL ED ψb' s₀ (fun a => ι' (secF MM.T Q c a)))
    rw [← lamT_eq hT' hdet]; exact hpole
  obtain ⟨β, hβ⟩ := pole_witnessT ED s₀ Q clA Mu g hg Ps Ω' ι' ψb' Γ' w' (compat_of_compatT hκ' hT') hw' hPsw
    hpole'
  obtain ⟨h, cc, s₀', N', hh, -, hmul, hN, hzero⟩ := onePole_count0 (Q := Q) (by omega)
    (a := MM.T.A.mass) (by linarith [MM.quarter_lt]) MM.le_third
  refine ⟨Q, by omega, hQpos, Ps, hPs, g.coeff β, h, cc, s₀', N', hmul, hN, hzero, ?_, hβ⟩
  intro Lf _ φ V P hP
  have key := point_regularT ED s₀ Q clA hdet ⌊MM.T.A.mass * Q⌋₊ L Mu g hg
    (fun Ω _ ι ψb hψ Γ _ w hw hcase => by
      obtain ⟨κ, hκ, hTκ⟩ := exists_compatT MM.T Q hinj ι ψb hψ
      have := HI Q (by omega) ha3 k c hc hband hK κ hκ Ω ι ψb hTκ Γ w hw hcase s₀ hd
      show w (PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))) ≤ 1
      rwa [lamT_eq hTκ hdet] at this)
    (fun Ω _ ι ψb hψ Γ _ w hw n hn hlt => by
      obtain ⟨κ, hκ, hTκ⟩ := exists_compatT MM.T Q hinj ι ψb hψ
      have := HS Q (by omega) ha4 k c hc hband hK κ hκ Ω ι ψb hTκ Γ w hw n hn hlt s₀ hd
      show w (ι (TF - cC (zeta Q ^ n)) * PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))) ≤ 1
      rwa [lamT_eq hTκ hdet] at this)
    Ps hPs
    (fun Ω _ ι ψb hψ Γ _ w hw hn hx => by
      obtain ⟨κ, hκ, hTκ⟩ := exists_compatT MM.T Q hinj ι ψb hψ
      have := HP1 κ hκ Ω ι ψb hTκ Γ w hw hn hx
      show w (PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))) ≤ 1
      rwa [lamT_eq hTκ hdet] at this)
    Lf φ V P hP β
  rw [hh]
  exact key

/-- **the one-pole grid at a matched minimum, band-bounded orbits** (corrected C3), T-form, from the polar pair with the polar link -/
theorem onePoleGridMM_ofTNB (hPP : PolarPairVal0TNB) : OnePoleGridMMB :=
  fun MM S3 ED Δ hΔ s₀ hs hii => onePoleGrid_of_val (onePoleValMM_ofTNB hPP MM S3 ED Δ hΔ s₀ hs hii)

/-- **the one-pole grid for band-bounded positive active orbits, from `ScalarTest`** -/
theorem onePoleGridMMB_of (hsc : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), MM.T.ScalarTest) :
    OnePoleGridMMB :=
  onePoleGridMM_ofTNB (polarPairVal0TNB_of hsc)

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.onePoleGridMMB_of
