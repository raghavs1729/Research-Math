import P.QD.QSectFinal

/-!
# QD/QSectChain — the chain from `QuarterSectionY0P` to `CoverFieldP` (polar-orbit forms)

Statement finding : `QD3.QuarterSectionY0D1` is stated for every `Δ` with `IsQuarterActive`, but
`lem:w3-degU` holds for the orbit of the polar eigenform only; the corrected item is `QSect.QuarterSectionY0P`
(`Δ = QC2.galOrbit ED i₀`, `ED.d i₀ = 1`, `QC2.IsPolarOn ED (Hgen QM.T) i₀`). This file is the per-orbit chain of
`QD3D1.lean` copied with these premises threaded through (same proofs); end to end `cover_final_6P`, and
`cover_final_P` with the section input discharged by `QSect.quarterSectionY0P_of`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open Circle.QSect

open QC QD QD2 S45 LaurentPolynomial

/-- polar-orbit form (`Δ = galOrbit ED i₀`, `i₀` polar, `d i₀ = 1`) of `Q29InputSome` -/
def Q29InputSomeP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    , (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        ∃ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι ∧ ∀ s ∈ (QC2.galOrbit ED i₀),
          lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)) ≠ 0

/-- polar-orbit form (`Δ = galOrbit ED i₀`, `i₀` polar, `d i₀ = 1`) of `QuarterSectionNormInput` -/
def QuarterSectionNormInputP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    , (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧
      ∀ _ : NeZero Q, (∀ l, ListGrid QM Q l) ∧
      ∃ (y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
        (D₂ Δ₁ : Polynomial ℂ) (ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃),
        IsSubstLift Q ι ∧
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (y a)) ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        D₂ ≠ 0 ∧ Δ₁ ≠ 0 ∧
        (∀ t : ℂ, (D₂ * Δ₁).IsRoot t → t = 0 ∨ ∃ k < Q / 4, t = zeta Q ^ k) ∧
        (∏ s ∈ (QC2.galOrbit ED i₀), lamT ED ι s (fun a => polyBar (y a))) *
            polyBar (Polynomial.aeval (MvPolynomial.X none) D₂) = polyBar n ∧
        ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c ≠ 0 →
          toRat (specP p₀ (substX QM.T Q n)) /
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (D₂ * Δ₁ ^ (QC2.galOrbit ED i₀).card) ≠ 0 ∧
          (ratDeg (toRat (specP p₀ (substX QM.T Q n)) /
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (D₂ * Δ₁ ^ (QC2.galOrbit ED i₀).card)) : ℝ) ≤
            QM.T.A.mass * Q + (QC2.galOrbit ED i₀).card * ε * Q + C

/-- polar-orbit form (`Δ = galOrbit ED i₀`, `i₀` polar, `d i₀ = 1`) of `NormSpecZInput` -/
def NormSpecZInputP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    , (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    ∀ b : ℕ, (∀ Y, QField QM ED (QC2.galOrbit ED i₀) Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ (QC2.galOrbit ED i₀), ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ b) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧
      ∀ _ : NeZero Q, (∀ l, ListGrid QM Q l) ∧
      ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c ≠ 0 →
        ∀ (k : ℤ) (f₀ : Polynomial ℂ), f₀.eval 0 ≠ 0 →
          Polynomial.toLaurent f₀ = LaurentPolynomial.T k * specP p₀ (subst0 QM.T Q L) →
          ∃ g h : RatFunc ℂ, g ≠ 0 ∧ g ^ b = algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀ * h ∧
            (∀ ξ, f₀.IsRoot ξ → h.denom.eval ξ ≠ 0) ∧
            (ratDeg g : ℝ) ≤ QM.T.A.mass * Q + (QC2.galOrbit ED i₀).card * ε * Q + C

/-- polar-orbit form (`Δ = galOrbit ED i₀`, `i₀` polar, `d i₀ = 1`) of `NormSpecInput` -/
def NormSpecInputP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    , (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    ∀ b : ℕ, (∀ Y, QField QM ED (QC2.galOrbit ED i₀) Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ (QC2.galOrbit ED i₀), ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ b) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧
      ∃ (f : Polynomial ℂ) (g h : RatFunc ℂ), f ≠ 0 ∧ g ≠ 0 ∧
        g ^ b = algebraMap (Polynomial ℂ) (RatFunc ℂ) f * h ∧
        (∀ ξ, f.IsRoot ξ → h.denom.eval ξ ≠ 0) ∧
        (Q : ℝ) * width QM.T 1 L ≤ f.natDegree + C ∧
        (ratDeg g : ℝ) ≤ QM.T.A.mass * Q + (QC2.galOrbit ED i₀).card * ε * Q + C

/-- polar-orbit form (`Δ = galOrbit ED i₀`, `i₀` polar, `d i₀ = 1`) of `NormEstimateC` -/
def NormEstimateCP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    , (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    ∀ b : ℕ, (∀ Y, QField QM ED (QC2.galOrbit ED i₀) Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ (QC2.galOrbit ED i₀), ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ b) →
    width QM.T 1 L ≤ b * QM.T.A.mass

/-- polar-orbit form (`Δ = galOrbit ED i₀`, `i₀` polar, `d i₀ = 1`) of `CoverField` -/
def CoverFieldP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    , (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) → Nonempty (QB.QCoverData QM.T S3.f)

theorem q29SomeP_of_split (hY0 : QuarterSectionY0P) (hTr : QuarterTranslates) : Q29InputSomeP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨η, hη, H⟩ := hY0 QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨q₁, hq₁, Hg⟩ := exists_listGrid QM
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₀, Q₀, hq₀, HC⟩ := H ε hε hεη
  obtain ⟨C', HT⟩ := hTr QM S3 ED (QC2.galOrbit ED i₀) hΔ ε hε C
  refine ⟨C', q₀ * q₁, Q₀, Nat.mul_pos hq₀ hq₁, fun Q _ hadm hQ₀ => ?_⟩
  have hadm0 : Admissible q₀ Q := ⟨hadm.1, (dvd_mul_right q₀ q₁).trans hadm.2⟩
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, (dvd_mul_left q₁ q₀).trans hadm.2⟩
  obtain ⟨c₀, h1, h2, h3⟩ := HC Q hadm0 hQ₀
  obtain ⟨k, cs, hdeg, hU, hdet⟩ := HT Q (Hg Q hadm1) c₀ h1 h2 h3
  obtain ⟨ι, hι⟩ := exists_substLift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hadm.1
  obtain ⟨γ, hγ⟩ := exists_generic_comb QM.T Q ED (QC2.galOrbit ED i₀) _ _ cs ι (hdet ι hι)
  refine ⟨fun a u => ∑ j, MvPolynomial.C (γ j) * cs j a u, totalDegree_comb cs γ hdeg, ?_, ι, hι, hγ⟩
  rw [fieldXRange_comb]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hU j)

theorem quarterSectionNormInputP_of_some (h29 : Q29InputSomeP) (hP : QuarterPolesInput) :
    QuarterSectionNormInputP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨η, hη, H⟩ := h29 QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨q₁, hq₁, Hg⟩ := exists_listGrid QM
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₀, Q₀', hq₀, HC⟩ := H ε hε hεη
  obtain ⟨C', HP⟩ := hP QM S3 ED (QC2.galOrbit ED i₀) hΔ ε hε C
  refine ⟨C', fun Q₀ => ⟨q₀ * q₁ * (Q₀ + Q₀' + 1), ?_, fun hNZ => ?_⟩⟩
  · have : 1 ≤ q₀ * q₁ := Nat.mul_pos hq₀ hq₁
    nlinarith
  set Q := q₀ * q₁ * (Q₀ + Q₀' + 1) with hQdef
  have hQ : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hq₁) (by omega)
  have hadm0 : Admissible q₀ Q := ⟨hQ, dvd_mul_of_dvd_left (dvd_mul_right q₀ q₁) _⟩
  have hadm1 : Admissible q₁ Q := ⟨hQ, dvd_mul_of_dvd_left (dvd_mul_left q₁ q₀) _⟩
  have hQ₀' : Q₀' ≤ Q := by
    have : 1 ≤ q₀ * q₁ := Nat.mul_pos hq₀ hq₁
    nlinarith
  have hgrid := Hg Q hadm1
  obtain ⟨c, hcdeg, hcU, ι, hι, hcnz⟩ := HC Q hadm0 hQ₀'
  obtain ⟨n, D₂, hD₂, hD₂r, hn, c₀, hc₀0, Hc₀⟩ := HP Q hgrid c hcdeg hcU ι hι hcnz
  set Y := fieldXRange QM.T Q (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
    (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c with hYdef
  obtain ⟨y, Δ₁, hΔ₁, hΔ₁r, hy⟩ := exists_rep QM Q hgrid (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
    (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c hcdeg
  set A := (Polynomial.aeval (X none) Δ₁ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) with hA
  refine ⟨hgrid, y, A ^ (QC2.galOrbit ED i₀).card * n, D₂, Δ₁, ι, hι, ?_, hD₂, hΔ₁, ?_, ?_, c₀, hc₀0, ?_⟩
  · have : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (y a)) = Polynomial.aeval (Trio.varT : Kzx m₁ m₂ m₃) Δ₁ • Y :=
      funext fun a => by rw [hy a]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ hcU
  · intro t ht
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at ht
    rcases ht with h | h
    · exact hD₂r t h
    · exact hΔ₁r t h
  · have hbar : (fun a => polyBar (y a)) = (polyBar A) • toBar Y := by
      funext a
      simp only [polyBar, toBar, Pi.smul_apply, smul_eq_mul]
      rw [hy a, map_mul, hA, algebraMap_aeval_X_none]
    rw [hbar, Finset.prod_congr rfl (fun s _ => lamT_smul ED ι s (polyBar A) (toBar Y)),
      Finset.prod_mul_distrib, Finset.prod_const, mul_assoc, hn]
    simp only [polyBar, map_mul, map_pow]
  · intro p₀ hp₀
    obtain ⟨h1, h2⟩ := Hc₀ p₀ hp₀
    have hΔ₁' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Δ₁ ≠ 0 := RatFunc.algebraMap_ne_zero hΔ₁
    have key : toRat (specP p₀ (substX QM.T Q (A ^ (QC2.galOrbit ED i₀).card * n))) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (D₂ * Δ₁ ^ (QC2.galOrbit ED i₀).card) =
        toRat (specP p₀ (substX QM.T Q n)) / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂ := by
      rw [map_mul (substX QM.T Q), map_pow, map_mul (specP p₀), map_pow, map_mul toRat, map_pow, hA,
        toRat_specP_substX_aeval, map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)), map_pow,
        mul_comm (algebraMap (Polynomial ℂ) (RatFunc ℂ) D₂), mul_div_mul_left _ _ (pow_ne_zero _ hΔ₁')]
    rw [key]
    exact ⟨h1, h2⟩

theorem normSpecZP_of_section (hSN : QuarterSectionNormInputP) (hNC : NoConstantPointS) :
    NormSpecZInputP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ L hL hLE b hdiv
  obtain ⟨η, hη, H⟩ := hSN QM S3 ED hd i₀ hd1 hpol hΔ
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, HC⟩ := H ε hε hεη
  refine ⟨C, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ₀, HQ⟩ := HC Q₀
  refine ⟨Q, hQ₀, fun hNZ => ?_⟩
  obtain ⟨hgrid, y, n, D₂, Δ₁, ι, hι, hyU, hD₂, hΔ₁, hroots, hn, c₁, hc₁, Hc₁⟩ := HQ hNZ
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hNZ.out
  -- Divisibility
  obtain ⟨v, hv⟩ := psiL_dvd_norm hΔ hL hdiv hQpos hι y hyU n (Polynomial.aeval (X none) D₂) hn
  have hθ : substX QM.T Q n ^ b = subst0 QM.T Q L * substX QM.T Q v := by
    rw [← map_pow, hv, map_mul, substX_psi]
  -- the generic condition
  set cS : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    ∏ k ∈ Finset.range (Q / 4), evP (zeta Q ^ k) (zeta_pow_ne_zero Q k) (subst0 QM.T Q L)
  have hcS : cS ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk =>
    hNC QM Q hgrid L hLE k (Finset.mem_range.1 hk)
  refine ⟨hgrid, c₁ * cS, mul_ne_zero hc₁ hcS, ?_⟩
  intro p₀ hp₀ k f₀ hf₀0 hf₀
  rw [map_mul, mul_ne_zero_iff] at hp₀
  obtain ⟨hp1, hp2⟩ := hp₀
  obtain ⟨hg0, hdeg⟩ := Hc₁ p₀ hp1
  set D : Polynomial ℂ := D₂ * Δ₁ ^ (QC2.galOrbit ED i₀).card
  have hD0 : D ≠ 0 := mul_ne_zero hD₂ (pow_ne_zero _ hΔ₁)
  set V : LaurentPolynomial ℂ := specP p₀ (substX QM.T Q v)
  obtain ⟨N, H', hH'⟩ := LaurentPolynomial.exists_T_pow V
  -- the cofactor `h = T^{-k} V / D^b`
  set h : RatFunc ℂ := toRat (T (-k) * V) / algebraMap (Polynomial ℂ) (RatFunc ℂ) (D ^ b)
  refine ⟨_, h, hg0, ?_, ?_, hdeg⟩
  · -- `g^b = f₀ h`
    have h1 : specP p₀ (substX QM.T Q n) ^ b = specP p₀ (subst0 QM.T Q L) * V := by
      rw [← map_pow, hθ, map_mul]
    have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀ * toRat (T (-k)) =
        toRat (specP p₀ (subst0 QM.T Q L)) := by
      rw [← toRat_toLaurent, hf₀, ← map_mul]
      congr 1
      rw [mul_right_comm, show T k * T (-k) = (1 : LaurentPolynomial ℂ) by
        rw [← T_add, add_neg_cancel, T_zero], one_mul]
    rw [div_pow, ← map_pow, h1, map_mul, ← h2]
    show _ = _ * (toRat (T (-k) * V) / algebraMap (Polynomial ℂ) (RatFunc ℂ) (D ^ b))
    simp only [map_mul, map_pow]
    ring
  · -- the cofactor is regular at the roots of `f₀`
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by
      rintro rfl; exact hf₀0 (by rw [← Polynomial.IsRoot.def]; exact hξ)
    -- `D(ξ) ≠ 0`
    have hDξ : D.eval ξ ≠ 0 := by
      intro hD
      have hr : (D₂ * Δ₁).IsRoot ξ := by
        simp only [D, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, mul_eq_zero] at hD ⊢
        rcases hD with h | h
        · exact Or.inl h
        · exact Or.inr (pow_eq_zero_iff'.1 h).1
      rcases hroots ξ hr with h0 | ⟨k', hk', rfl⟩
      · exact hξ0 h0
      · -- `f₀(ζ^k') = ζ^{k' k} L̂(ζ^k', p₀) ≠ 0`
        have hf := congrArg (evC (zeta Q ^ k') hξ0) hf₀
        rw [evC_toLaurent, map_mul, evC_T, evC_specP] at hf
        apply mul_ne_zero (zpow_ne_zero _ hξ0) _ (hf.symm.trans hξ)
        rw [map_prod] at hp2
        exact Finset.prod_ne_zero_iff.1 hp2 k' (Finset.mem_range.2 hk')
    -- `h = H' X^{-(k+N)} / D^b`
    have hVr : toRat V = algebraMap (Polynomial ℂ) (RatFunc ℂ) H' * RatFunc.X ^ (-(N : ℤ)) := by
      have := congrArg toRat hH'
      rw [toRat_toLaurent, map_mul, toRat_T] at this
      rw [this, mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    have hX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X :=
      (RatFunc.algebraMap_X).symm
    obtain ⟨num, den, hden0, hdenξ, hh⟩ : ∃ num den : Polynomial ℂ, den ≠ 0 ∧ den.eval ξ ≠ 0 ∧
        h = algebraMap _ (RatFunc ℂ) num / algebraMap _ (RatFunc ℂ) den := by
      have hh0 : h = algebraMap (Polynomial ℂ) (RatFunc ℂ) H' * RatFunc.X ^ (-k - N) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (D ^ b) := by
        simp only [h]
        rw [map_mul, toRat_T, hVr, ← mul_assoc, mul_comm (RatFunc.X ^ (-k)), mul_assoc,
          ← zpow_add₀ RatFunc.X_ne_zero]
        ring_nf
      rcases le_or_gt 0 (-k - N) with hj | hj
      · obtain ⟨j, hj'⟩ := Int.eq_ofNat_of_zero_le hj
        refine ⟨H' * Polynomial.X ^ j, D ^ b, pow_ne_zero _ hD0, by
          rw [Polynomial.eval_pow]; exact pow_ne_zero _ hDξ, ?_⟩
        rw [hh0, hj', zpow_natCast, hX]
        simp only [map_mul, map_pow]
      · obtain ⟨j, hj'⟩ := Int.exists_eq_neg_ofNat (le_of_lt hj)
        refine ⟨H', Polynomial.X ^ j * D ^ b,
          mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hD0), ?_, ?_⟩
        · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero _ hξ0) (pow_ne_zero _ hDξ)
        · rw [hh0, hj', zpow_neg, zpow_natCast, hX]
          simp only [map_mul, map_pow]
          ring
    have hdvd : h.denom ∣ den := (RatFunc.denom_dvd hden0).2 ⟨num, hh⟩
    intro hz
    obtain ⟨r, hr⟩ := hdvd
    apply hdenξ
    rw [hr, Polynomial.eval_mul, hz, zero_mul]

theorem normSpecP_of_Z (hZ : NormSpecZInputP) : NormSpecInputP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ L hL hLE b hdiv
  have hL0 : L ≠ 0 := ne_zero_of_laurentPrimitive hL
  obtain ⟨η, hη, h⟩ := hZ QM S3 ED hd i₀ hd1 hpol hΔ L hL hLE b hdiv
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, hC⟩ := h ε hε hεη
  refine ⟨|C| + 2 * L.totalDegree, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := hC (Q₀ + 1)
  have hQpos : 0 < Q := by omega
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨hG, c, hc, hspec⟩ := hQ' inferInstance
  obtain ⟨G⟩ := gridAll_of hG
  obtain ⟨hwin, htop, hbot⟩ := subst0_extreme G hL0
  set hne := MvPolynomial.support_nonempty.2 hL0
  set M := L.support.sup' hne (wE G)
  set m' := L.support.inf' hne (wB G)
  obtain ⟨p₀, hp₀⟩ := exists_eval_ne_zero (mul_ne_zero (mul_ne_zero hc htop) hbot)
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hp₀
  obtain ⟨⟨hpc, hpt⟩, hpb⟩ := hp₀
  obtain ⟨f₀, hf0, hdeg, hfL⟩ := exists_poly_of_win (win_specP hwin p₀)
    (by rw [coeff_specP]; exact hpt) (by rw [coeff_specP]; exact hpb)
  obtain ⟨g, k, hg, hgk, hreg, hpole⟩ := hspec p₀ hpc (-m') f₀ hf0 hfL
  have hf₀ : f₀ ≠ 0 := fun h0 => hf0 (by rw [h0, Polynomial.eval_zero])
  refine ⟨Q, by omega, hQpos, f₀, g, k, hf₀, hg, hgk, hreg, ?_, ?_⟩
  · have hw := width_le_span G hL0
    have hmM : m' ≤ M := by
      obtain ⟨c₀, hc₀⟩ := hne
      exact (Finset.inf'_le _ hc₀).trans ((wB_le_wE G c₀).trans (Finset.le_sup' _ hc₀))
    have hd : (f₀.natDegree : ℝ) = ((M - m' : ℤ) : ℝ) := by
      rw [hdeg]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hd]
    have := abs_nonneg C
    linarith
  · have : (0 : ℝ) ≤ 2 * L.totalDegree := by positivity
    have := le_abs_self C
    linarith

theorem normEstimateP_of_spec (hS : NormSpecInputP) : NormEstimateCP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ L hL hLE b hdiv
  obtain ⟨η, hη, h⟩ := hS QM S3 ED hd i₀ hd1 hpol hΔ L hL hLE b hdiv
  refine le_of_forall_eps (d := ((QC2.galOrbit ED i₀).card : ℝ)) (Nat.cast_nonneg b) (Nat.cast_nonneg _) hη fun ε hε hεη => ?_
  obtain ⟨C, hC⟩ := h ε hε hεη
  refine ⟨b * C + C, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ, hQ0, f, g, k, hf, hg, hfgh, hreg, hz, hp⟩ := hC Q₀
  refine ⟨Q, hQ, hQ0, ?_⟩
  have h1 : (f.natDegree : ℝ) ≤ b * (ratDeg g : ℝ) := by
    have := (natDegree_le_of_dvd_pow hf hg b hfgh hreg).trans
      (Nat.mul_le_mul_left b (natDegree_num_le_ratDeg g))
    exact_mod_cast this
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h2 : (b : ℝ) * ratDeg g ≤ b * (QM.T.A.mass * Q + (QC2.galOrbit ED i₀).card * ε * Q + C) :=
    mul_le_mul_of_nonneg_left hp hb
  nlinarith

theorem coverP_of_C (hN : NormEstimateCP) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    CoverFieldP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨q⟩ := hS QM S3 ED (QC2.galOrbit ED i₀) hΔ
  obtain ⟨L, hL, hfac, hdiv⟩ := q.Λ_prop
  have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
  have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac (ne_zero_of_laurentPrimitive hLp)
    fun p hp hpL => hE QM S3 ED (QC2.galOrbit ED i₀) hΔ p hp
      (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1) (hfac p hp hpL).1
      (hfac p hp hpL).2
  have hw := hN QM S3 ED hd i₀ hd1 hpol hΔ L hLp hLE 1 fun Y hY P hP => by rw [pow_one]; exact hdiv Y hY P hP
  rw [QM.massA, Nat.cast_one, one_mul] at hw
  have hW : width QM.T q.ss.d q.𝒟 ≤ 1 / 4 := by
    rw [width_of_norm QM.T q.ss.hd (ne_zero_of_laurentPrimitive hLp) q.𝒟_ne one_ne_zero
      (by rw [hL, C_1, one_mul])]
    exact hw
  obtain ⟨cd, hcd⟩ := quarterCover_of_source S3 q.ss ⟨q.𝒟, q.𝒟_ne, q.𝒟_fac, hW⟩
  exact ⟨⟨cd, hcd⟩⟩
/-- **the field `cover`, P form**, from the P section input, the poles inputs and the two tangency inputs -/
theorem cover_final_6P (hY0 : QuarterSectionY0P) (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf)
    (hPS : QuarterPolesSimple) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) : CoverFieldP :=
  coverP_of_C (normEstimateP_of_spec (normSpecP_of_Z (normSpecZP_of_section
    (quarterSectionNormInputP_of_some (q29SomeP_of_split hY0 (quarterTranslates_of quarterTranslatesGalois
      quarterTranslatesForm)) (polesInput_of_split hN hZ hPS)) noConstantPointS))) hE hS

end Circle.QD3

namespace Circle.QD3

/-- end to end, the section input discharged -/
theorem cover_final_P (hdeg : QBun.QuarterDegU0) (hb : QC2.QuarterPolarB)
    (h22 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf) (hPS : QuarterPolesSimple)
    (hE : QD.QuarterTangentEInput) (hS : QD.QuarterScalarTInput) : CoverFieldP :=
  cover_final_6P (Circle.QSect.quarterSectionY0P_of hdeg hb h22) hN hZ hPS hE hS

end Circle.QD3

#print axioms Circle.QD3.cover_final_P
