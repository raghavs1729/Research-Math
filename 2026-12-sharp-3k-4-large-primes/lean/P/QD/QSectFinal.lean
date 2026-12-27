import P.QD.QSectFinalA

/-!
# QD/QSectFinal — `lem:w3-section` (a), (b) at the orbit of the polar eigenform: `QuarterSectionY0P`

`quarterSectionY0P_of : QBun.QuarterDegU0 → QC2.QuarterPolarB → (∀ QM, QC.QuarterGroupInput QM) → QuarterSectionY0P`.
(a): `deg 𝒰_Q ≥ 0` gives a section in the windows (`exists_y0`), the count gives one with bounded degree in `p` and
`⌊εQ⌋` more powers of `T` (`siegelSection`). (b): if no transported member of `Δ` saw it, its trace would vanish
(`trace_KT`), it would lie in the substituted trace-zero part, hence be `g·x(T)` (`gridKer`, from `lem:w3-polar` (b), the
vanishing of the sums on `𝒮` and Q22); but every eigenform takes the value `1` on `x`.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "FTT" => FT m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem main_aux (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (hΔ : IsQuarterActive QM S3 ED Δ) (hb : QC2.QuarterPolarB) (h22 : QC.QuarterGroupInput QM)
    (hdegU : ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      DegNonneg QM.T Q {Y | (fun a => algebraMap SZ Kz (Y a)) ∈ quarterU ED Δ}) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c₀ : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c₀ a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c₀ ∈ quarterUQ ED Δ Q ∧
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι →
          ∃ s ∈ Δ, QD2.lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c₀)) ≠ 0 := by
  classical
  set U := quarterU ED Δ with hU
  obtain ⟨t, nz, hnz, -⟩ := baseChange Kz Kz (RingHom.id Kz) (Idx m₁ m₂ m₃) U
  choose bb hbb using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors SZ)
    (fun a : Idx m₁ m₂ m₃ => nz i a)
  choose n hn using hbb
  have hbne : ∀ i, algebraMap SZ Kz (bb i : SZ) ≠ 0 := fun i h0 =>
    nonZeroDivisors.ne_zero (bb i).2 ((IsFractionRing.injective SZ Kz) (h0.trans (map_zero _).symm))
  have hna : ∀ i a, algebraMap SZ Kz (n i a) = algebraMap SZ Kz (bb i : SZ) * nz i a := by
    intro i a; rw [hn i a]; simp [Algebra.smul_def]
  have hUeq : ∀ h : Idx m₁ m₂ m₃ → Kz, h ∈ U ↔ ∀ i, ∑ a, algebraMap SZ Kz (n i a) * h a = 0 := by
    intro h
    rw [hnz]
    refine forall_congr' fun i => ?_
    have : ∑ a, algebraMap SZ Kz (n i a) * h a = algebraMap SZ Kz (bb i : SZ) * ∑ a, nz i a * h a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hna]; ring
    rw [this, mul_eq_zero]
    exact ⟨Or.inr, fun h' => h'.resolve_left (hbne i)⟩
  set L := Lvec (S3.f 0) with hL
  let n' : Fin (t + 1) → Idx m₁ m₂ m₃ → SZ := Fin.cons L n
  have hV : ∀ h : Idx m₁ m₂ m₃ → Kz, (∀ i, ∑ a, algebraMap SZ Kz (n' i a) * h a = 0) → h ∈ traceZero ED Δ := by
    intro h hh
    exact traceZero_of hΔ ((hUeq h).2 fun i => hh i.succ) (hh 0)
  obtain ⟨η, q₁, Q₁, hη, hq₁, Hgrid⟩ := gridKer QM h22
  obtain ⟨q₂, hq₂, HG⟩ := QC.exists_listGrid QM
  obtain ⟨q₃, Q₃, hq₃, Hdeg⟩ := hdegU
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, Q₄, HS⟩ := siegelSection QM t n ε hε
  refine ⟨C, q₁ * q₂ * q₃, max (max Q₁ Q₃) Q₄, by positivity, fun Q _ hadm hQ => ?_⟩
  have ha1 : Admissible q₁ Q := ⟨hadm.1, (Dvd.intro (q₂ * q₃) (by ring)).trans hadm.2⟩
  have ha2 : Admissible q₂ Q := ⟨hadm.1, (Dvd.intro (q₁ * q₃) (by ring)).trans hadm.2⟩
  have ha3 : Admissible q₃ Q := ⟨hadm.1, (Dvd.intro_left (q₁ * q₂) rfl).trans hadm.2⟩
  have hQ1 : Q₁ ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQ3 : Q₃ ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ4 : Q₄ ≤ Q := (le_max_right _ _).trans hQ
  have hG := HG Q ha2
  obtain ⟨y₀, hy0, hy0mem, hy0win⟩ := exists_y0 QM Q hG U hΔ.2.2.1 (Hdeg Q ha3 hQ3)
  have hy0eq : ∀ i, ∑ a, QC.sigmaH QM.T Q (n i a) * y₀ a = 0 := by
    intro i
    apply IsFractionRing.injective Lp FTT
    rw [map_sum, map_zero]
    have := eq_of_mem_substSpan QM Q hG U (n i) (fun h hh => (hUeq h).1 hh i) hy0mem
    simpa only [map_mul] using this
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := HS Q hQ4 ⟨y₀, hy0, hy0eq, hy0win⟩
  intro lo hi
  refine ⟨c, hc1, ?_⟩
  set yc : Idx m₁ m₂ m₃ → Lp := fun a =>
    ∑ u ∈ Finset.Icc ⌈(Q : ℝ) * QM.T.startOf a⌉ (⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋),
      LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u with hyc
  obtain ⟨θ, hθ1, hθ2⟩ := transfer QM Q hG
  have hsub : ∀ a, ∑ u ∈ Finset.Icc (lo a) (hi a),
      LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u = yc a := by
    intro a
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by simp [hi])) fun u _ hu => ?_
    rw [hc2 a u (fun h => hu (Finset.mem_Icc.2 h)), map_zero, map_zero, zero_mul]
  set v := fieldXRange QM.T Q lo hi c with hv
  have hvy : ∀ a, θ (v a) = algebraMap Lp FTT (yc a) := fun a => by rw [hv, hθ2, hsub]
  have hvU : v ∈ quarterUQ ED Δ Q :=
    mem_quarterUQ_of_eqs QM Q hG θ hθ1 Δ t n (fun h hh => (hUeq h).2 hh) v
      (fun i => (eq_transfer QM Q θ hθ1 v yc hvy (n i)).2 (hc4 i))
  refine ⟨hvU, fun ι hι => ?_⟩
  by_contra hall
  have hall' : ∀ s ∈ Δ, QD2.lamT ED ι s (toBar v) = 0 := by
    intro s hs
    by_contra hne
    exact hall ⟨s, hs, hne⟩
  have htr := trace_KT hΔ Q ι hι hvU
  rw [Finset.sum_eq_zero hall', mul_zero] at htr
  have hLv : ∑ a, algebraMap SZ Kz (substTQ Q (L a)) * v a = 0 :=
    (algebraMap Kz (Kbar m₁ m₂ m₃)).injective (htr.trans (map_zero _).symm)
  have hLy : ∑ a, QC.sigmaH QM.T Q (L a) * yc a = 0 := (eq_transfer QM Q θ hθ1 v yc hvy L).1 hLv
  have heq' : ∀ i : Fin (t + 1), ∑ a, QC.sigmaH QM.T Q (n' i a) * yc a = 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hLy
    · exact hc4 j
  have hfl : 0 ≤ ⌊ε * Q⌋ := Int.floor_nonneg.2 (by positivity)
  set k := ⌊ε * Q⌋.toNat with hkdef
  have hkz : (k : ℤ) = ⌊ε * Q⌋ := Int.toNat_of_nonneg hfl
  have hk : (k : ℝ) ≤ η * Q := by
    have h1 : ((⌊ε * Q⌋ : ℤ) : ℝ) ≤ ε * Q := Int.floor_le _
    have h2 : ε * Q ≤ η * Q := mul_le_mul_of_nonneg_right hεη.le (Nat.cast_nonneg Q)
    have h3 : (k : ℝ) = ((⌊ε * Q⌋ : ℤ) : ℝ) := by rw [← hkz]; push_cast; rfl
    rw [h3]; exact h1.trans h2
  have hwin : ∀ a, ∀ e ∈ (yc a).coeff.support,
      ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + k := by
    intro a e he
    have hne := Finsupp.mem_support_iff.1 he
    rw [hyc, coeff_window] at hne
    by_contra hcon
    apply hne
    rw [if_neg]
    rw [Finset.mem_Icc, ← hkz]
    exact hcon
  obtain ⟨g, hg⟩ := Hgrid Q ha1 hQ1 hG (t + 1) n' (traceZero ED Δ) hV (traceZero_le ED Δ)
    (sums_traceZero hb QM S3 ED Δ) k hk yc heq' hwin
  by_cases hg0 : g = 0
  · obtain ⟨a, u, hau⟩ := hc3
    apply hau
    have hyc0 : yc a = 0 := by rw [hg a, hg0, zero_mul]
    by_cases hu : ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ u ∧ u ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋
    · have h2 : (yc a).coeff u = algebraMap _ (Fp m₁ m₂ m₃) (c a u) := by
        rw [hyc, coeff_window, if_pos (Finset.mem_Icc.2 hu)]
      rw [hyc0] at h2
      have h3 : algebraMap _ (Fp m₁ m₂ m₃) (c a u) = 0 := h2.symm
      exact (IsFractionRing.injective _ (Fp m₁ m₂ m₃)) (h3.trans (map_zero _).symm)
    · exact hc2 a u hu
  · have hgF : algebraMap Lp FTT g ≠ 0 :=
      fun h0 => hg0 ((IsFractionRing.injective Lp FTT) (h0.trans (map_zero _).symm))
    have hgx : ∀ a, QC2.psiK QM Q hG (QC.genX a) = algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a) := by
      intro a
      rw [← QC2.sigmaH_some]
      exact QC2.psiK_genPt QM Q hG (some a)
    have hx : ∀ m : Idx m₁ m₂ m₃ → SZ, ∑ a, QC.sigmaH QM.T Q (m a) * yc a = 0 →
        ∑ a, algebraMap SZ Kz (m a) * QC.genX a = 0 := by
      intro m hm
      apply (QC2.psiK QM Q hG).injective
      rw [map_zero, map_sum]
      have h1 := congrArg (algebraMap Lp FTT) hm
      rw [map_sum, map_zero] at h1
      have h2 : algebraMap Lp FTT g * ∑ a, QC2.psiK QM Q hG (algebraMap SZ Kz (m a) * QC.genX a) = 0 := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, QC2.psiK_alg, hgx, map_mul, hg a, map_mul]; ring
      exact (mul_eq_zero.1 h2).resolve_left hgF
    have hxU : QC.genX ∈ U := (hUeq _).2 fun i => hx (n i) (hc4 i)
    have h3 := trace_Kz hΔ hxU
    rw [hx L hLy, map_zero] at h3
    have hlam : ∀ s ∈ Δ, ED.lam s (toBar QC.genX) = 1 := fun s _ => ED.at_x s
    rw [Finset.sum_congr rfl hlam, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
    have hf : polyBar (S3.f 0) ≠ 0 := by
      intro h0
      have h2 := (algebraMap Kz (Kbar m₁ m₂ m₃)).injective (h0.trans (map_zero _).symm)
      exact (S3.hf 0).2.1.ne_zero ((IsFractionRing.injective SZ Kz) (h2.trans (map_zero _).symm))
    have hcard : ((Δ.card : ℕ) : Kbar m₁ m₂ m₃) ≠ 0 := by
      have hne : Δ.Nonempty := by exact_mod_cast hΔ.1.1
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hne)
    exact (mul_ne_zero hf hcard) h3.symm

/-- **`lem:w3-section` (a), (b)** at the orbit of the polar eigenform -/
theorem quarterSectionY0P_of (hdeg : QBun.QuarterDegU0) (hb : QC2.QuarterPolarB)
    (h22 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM) : QuarterSectionY0P :=
  fun QM S3 ED hd i₀ hd1 hpol hΔ => main_aux QM S3 ED _ hΔ hb (h22 QM) (hdeg QM ED hd i₀ hd1 hpol)

end Circle.QSect

#print axioms Circle.QSect.quarterSectionY0P_of
