import P.S45.PoleAtS

/-!
# S45/PoleAtS0 — block P with `𝒮 = {0, …, ⌊aQ⌋ − L}` (the point `T = 1` included)

`gridL` has row exponent `j` where the paper (w2-a6.tex, eq. `w2-G`) has `j − 1`: the Lean `G(T)` is the paper's
`G(ζT)`, and the Lean point `n = 0` (`T = 1`) is the paper's `T_1`, a point of `𝒮` (a pole point). The statements of
`OnePoleDefs.lean` / `PoleAtS.lean` are re-frozen here with `Finset.Icc 0 (⌊aQ⌋ − L)` under new names:
`ChartCoincideAt0`, `PolarPairVal0` (named input), `PoleAtS0`. Proved: `poleAtS0_of : GridNondeg → PolarPairVal0 →
PoleAtS0` (the proof of `poleAtS_of`, with the base point `n = 0`; the clause `𝒮 ≠ ∅` is no longer needed).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **"the local lattices coincide"** (w2-a7.tex l.659; w2-a6.tex l.871–873): the valuations centred at the points
of `𝒮` induce the same valuation ring of `ℂ(z,x)` (the ring `𝒪` of `s = z − 1` with `(v,t)` generic) -/
def ChartCoincideAt0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
    (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f)) →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
    (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
    (∃ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
  ∀ (Ω' : Type) [Field Ω'] (ι' : FTA m₁ m₂ m₃ →+* Ω') (ψb' : Kbar m₁ m₂ m₃ →+* Ω'),
    (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb' (polyBar f) = ι' (substA T Q clA f)) →
  ∀ (Γ' : Type) [LinearOrderedCommGroupWithZero Γ'] (w' : Valuation Ω' Γ'),
    (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w' (ι' (cF x)) = 1) →
    (∃ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), w' (ι' (TF - cC (zeta Q ^ n))) < 1) →
  ∀ y : Kzx m₁ m₂ m₃, w (ψb (algebraMap _ (Kbar m₁ m₂ m₃) y)) ≤ 1 ↔ w' (ψb' (algebraMap _ (Kbar m₁ m₂ m₃) y)) ≤ 1

/-- **named input of block P: the polar pair in valuation form** (`lem:w2-polar` (a), (b) as used in w2-a7.tex
l.655–659). At a positive active orbit `Δ` there are `L`, `dF` such that at every large admissible `Q` the set `𝒮`
is nonempty and there is a section `c ∈ GammaSet` vanishing on the band, with polynomial kernel field `Y`, such that
* (a) at every `T_n`, `n ∈ 𝒮`, some list sum of the outputs is nonzero (`g ≠ 0`);
* (b) at every valuation as in block I centred at a point of `𝒮`, exactly one conjugate `λ_s(Y)`, `s ∈ Δ`, has a
  pole, and it is simple with unit leading coefficient (`λ = g/s + O(1)`): `w(λ_s(Y)) w(T^Q − 1) = 1`;
* (c) the local lattices coincide (`ChartCoincideAt0`). -/
def PolarPairVal0 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ChartCoincideAt0 MM.T Q L ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧ PolyKernelField MM.T Y ∧
      IsSectionField MM.T Q clA Y c ∧
      (∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), ∃ l : Fin 3,
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          ∑ u ∈ MM.T.digitsOfArc Q clA a, c a u * MvPolynomial.C ((zeta Q ^ (n : ℤ)) ^ u) ≠ 0) ∧
      ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        ∃ s ∈ Δ, w (ψb (lamHat ED s Y)) * w (ι (TF ^ Q - 1)) = 1 ∧
          ∀ s' ∈ Δ, s' ≠ s → w (ψb (lamHat ED s' Y)) ≤ 1

/-- **FROZEN (block P): the pole at the points of `𝒮`** (w2-a7.tex l.655–660; `lem:w2-polar`). At a matched
minimum, for `s₀` in the positive active orbit: there are `L`, `dF` such that at every large admissible `Q` there
are a place `P_*` of `𝕃 = LField ED s₀`, unramified over `z = 1`, and a polynomial kernel field `Y`, the field of
a section `c ∈ GammaSet` vanishing on the band, with
* (P1) for every `(Ω, ι, ψb, w)` as in block I centred at a point of `𝒮` (`w(T − T_n) < 1`, some `n ∈ 𝒮`) and not
  over `P_*` (some `x ∈ O_{P_*}` has `w(ψb x) > 1`): `w(λ_{s₀}(Y)) ≤ 1`;
* (P2) some `(Ω, ι, ψb, w)` as in block I over `P_*` (`w(ψb x) ≤ 1` on `O_{P_*}`) has `w(λ_{s₀}(Y)) > 1`. -/
def PoleAtS0 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧ PolyKernelField MM.T Y ∧
      IsSectionField MM.T Q clA Y c ∧
      (∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) →
        w (ψb (lamHat ED s₀ Y)) ≤ 1) ∧
      ∃ (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
        (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) ∧
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧
        (∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) ∧
        1 < w (ψb (lamHat ED s₀ Y))

/-- **Block P: the pole at the points of `𝒮`**, from the polar pair in valuation form and the nondegenerate grid -/
theorem poleAtS0_of (hG : GridNondeg) (hP : PolarPairVal0) : PoleAtS0 := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ _
  obtain ⟨L, dF, q₁, Q₁, hq₁, hP'⟩ := hP MM S3 ED Δ hΔ
  obtain ⟨q₂, Q₂, hq₂, hG'⟩ := hG MM
  obtain ⟨dF', L', q₃, Q₃, η, hη, hq₃, horb, hd1, hact⟩ := hΔ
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
  obtain ⟨hCC, k, c, Y, hc1, hc2, hY, hc4, -, hb⟩ := hP' Q (le_of_max_le_left hQ) hadm1
  obtain ⟨-, hinj⟩ := hG' Q (le_of_max_le_right hQ) hadm2
  have h1S : 0 ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L) := Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩
  obtain ⟨Ω₀, _, ι₀, ψ₀, Γ₀, _, w₀, hc₀, ht₀, hn₀⟩ := exists_datum MM.T Q hinj 0
  obtain ⟨s, hsΔ, hpole, hoth⟩ := hb Ω₀ ι₀ ψ₀ hc₀ Γ₀ w₀ ht₀ ⟨0, h1S, hn₀⟩
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hsΔ
  -- compose with `σ`: now `s₀` is the polar index
  let ψ₁ : Kbar m₁ m₂ m₃ →+* Ω₀ := ψ₀.comp (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃)
  have hc₁ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψ₁ (polyBar f) = ι₀ (substA MM.T Q clA f) := fun f => by
    rw [← hc₀]
    show ψ₀ (σ (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f))) = _
    rw [σ.commutes]; rfl
  have hlam : ∀ t t', Conj ED σ t t' → ψ₁ (lamHat ED t Y) = ψ₀ (lamHat ED t' Y) := fun t t' h =>
    congrArg ψ₀ (conj_apply_toBar h hY)
  have hpole₁ : w₀ (ψ₁ (lamHat ED s₀ Y)) * w₀ (ι₀ (TF ^ Q - 1)) = 1 := by rw [hlam _ _ hσ]; exact hpole
  have hoth₁ : ∀ s' ∈ Δ, s' ≠ s₀ → w₀ (ψ₁ (lamHat ED s' Y)) ≤ 1 := fun s' hs' hne => by
    obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED s' (hdall s' hs')
    obtain ⟨t', ht'⟩ := exists_conj σ s' hz hz0
    rw [hlam _ _ ht']
    exact hoth t' (hcl σ s' t' hs' ht') fun h => hne (Conj.inj (h ▸ ht') hσ)
  have hg₀ := goodVal hcl hs₀ hd hY hc₁ ht₀ hn₀ hpole₁ hoth₁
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
  have hpol : 1 < w₀ (ψ₁ (lamHat ED s₀ Y)) := by
    have h1 : w₀ (ι₀ (TF ^ Q - 1)) < 1 := by rw [val_pi ht₀ hn₀]; exact hn₀
    by_contra hcon
    have := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (not_lt.1 hcon) h1 zero_le zero_lt_one
    rw [hpole₁, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨Ps, hord, k, c, Y, hc1, hc2, hY, hc4, ?_, ?_⟩
  · intro Ω _ ι ψb hc Γ _ w ht hnex hxex
    obtain ⟨n, hnS, hn⟩ := hnex
    obtain ⟨x, hxP, hx1⟩ := hxex
    by_contra hcon
    obtain ⟨s', hs'Δ, hpole', hoth'⟩ := hb Ω ι ψb hc Γ w ht ⟨n, hnS, hn⟩
    have hs' : s' = s₀ := by
      by_contra hne
      exact hcon (hoth' s₀ hs₀ (Ne.symm hne))
    rw [hs'] at hpole' hoth'
    have hg := goodVal hcl hs₀ hd hY hc ht hn hpole' hoth'
    have hK : ∀ y : Kzx m₁ m₂ m₃, (w₀.comap ψ₁) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 ↔
        (w.comap ψb) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 := fun y =>
      hCC Ω₀ ι₀ ψ₁ hc₁ Γ₀ w₀ ht₀ ⟨0, h1S, hn₀⟩ Ω ι ψb hc Γ w ht ⟨n, hnS, hn⟩ y
    have hx2 : (w.comap ψb) (x : Kbar m₁ m₂ m₃) ≤ 1 :=
      (good_compare hg₀ hg hK x.2).1 ((Valuation.mem_valuationSubring_iff _ _).1 hxP)
    exact absurd hx1 (not_lt.2 hx2)
  · exact ⟨Ω₀, inferInstance, ι₀, ψ₁, Γ₀, inferInstance, w₀, hc₁, ht₀,
      fun x hx => (Valuation.mem_valuationSubring_iff _ _).1 hx, hpol⟩


end Sep

end S45

end Circle
