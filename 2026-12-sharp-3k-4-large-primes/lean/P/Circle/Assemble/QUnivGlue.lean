import P.Circle.Assemble.QUnivWin
import P.Circle.Assemble.QNonGx
import P.QD.QSectFinalA
import P.QC.QC2False

/-!
# Circle/Assemble/QUnivGlue — `QSectionNonGxUniv` (piece (i) at the full orbits)

At an orbit containing every eigenform, `𝒰 = span ℋ` holds `x` and a vector `h₀ ∉ ℂ(z,x)·x`
(`QC2.exists_h0`), so `exists_win_nonGx` gives a window section of the substituted `𝒰` not proportional to `x(T)`;
clearing denominators in `p` gives a family `c`, its field lies in `𝒰_Q` (`mem_quarterUQ_of_eqs`, `transfer`), is a
kernel field (`kernelT_of_mem`) and is not `g x` (`transfer` sends `x` to `x(T)`).
-/

open MvPolynomial Circle Circle.QC

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

namespace CirclePlan.Assemble.QNG

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Fq" => Fp m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => _root_.MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "PZ" => _root_.MvPolynomial (Idx m₁ m₂ m₃) ℂ

theorem laurent_window_sum (α : ℤ → Fq) (lo hi : ℤ) (f : Lp)
    (hf : ∀ e ∈ f.coeff.support, lo ≤ e ∧ e ≤ hi) (hα : ∀ e, α e = f.coeff e) :
    ∑ u ∈ Finset.Icc lo hi, LaurentPolynomial.C (α u) * LaurentPolynomial.T u = f := by
  classical
  ext e
  have e1 : ∑ u ∈ Finset.Icc lo hi, LaurentPolynomial.C (α u) * LaurentPolynomial.T u =
      ∑ u ∈ Finset.Icc lo hi, LaurentPolynomial.C (α u) * LaurentPolynomial.T (id u) * (1 : Lp) := by
    simp
  rw [e1, QSect.coeff_comb]
  have e2 : ∀ u, α u * (1 : Lp).coeff (e - id u) = if u = e then α u else 0 := by
    intro u
    rw [← map_one (LaurentPolynomial.C (R := Fq)), LaurentPolynomial.C_apply]
    by_cases h : u = e
    · subst h; simp
    · have : e - u ≠ 0 := by omega
      simp [this, h]
  simp only [e2, Finset.sum_ite_eq']
  split_ifs with hm
  · exact hα e
  · by_contra hne
    have hs : e ∈ f.coeff.support := Finsupp.mem_support_iff.2 (Ne.symm hne)
    exact hm (Finset.mem_Icc.2 (hf e hs))

/-- piece (i) at one full orbit -/
theorem univ_at (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀)) (hall : ∀ s, s ∈ QC2.galOrbit ED i₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∃ c : Idx m₁ m₂ m₃ → ℤ → _root_.MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        S45.Sep.KernelT QM.T Q (S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c) ∧
        ∀ g : Trio.KT m₁ m₂ m₃, S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ≠ g • Trio.varX := by
  classical
  set Δ := QC2.galOrbit ED i₀ with hΔdef
  set U := quarterU ED Δ with hU
  have hmemU : ∀ h ∈ Hgen QM.T, h ∈ U := fun h hh =>
    Submodule.subset_span ⟨hh, fun s hs => absurd (hall s) hs⟩
  obtain ⟨h₀, hh₀, hh₀x⟩ := QC2.exists_h0 QM
  have hxU : (QC.genX : Idx m₁ m₂ m₃ → Kz) ∈ U := hmemU _ (QC.genX_mem_Hgen QM.T)
  have hnp : ¬ Prop2 h₀ (QC.genX : Idx m₁ m₂ m₃ → Kz) := by
    intro hP
    have hm1 := QM.counts.1
    set b : Idx m₁ m₂ m₃ := Sum.inl ⟨0, by omega⟩
    have hb := QC2.genX_ne_zero (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) b
    apply hh₀x
    refine Submodule.mem_span_singleton.2 ⟨h₀ b / QC.genX b, ?_⟩
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hb]
    exact (hP a b).symm
  obtain ⟨q₃, Q₃, hq₃, Hdeg⟩ := degU0_A QM ED hd i₀ hd1 hpol
  obtain ⟨q₂, hq₂, HG⟩ := QC.exists_listGrid QM
  obtain ⟨t, n, hn⟩ := quarterU_eqs ED Δ
  refine ⟨1, one_pos, fun ε hε _ => ⟨0, q₂ * q₃, Q₃, Nat.mul_pos hq₂ hq₃, fun Q _ hadm hQ => ?_⟩⟩
  have ha2 : Admissible q₂ Q := ⟨hadm.1, (dvd_mul_right _ _).trans hadm.2⟩
  have ha3 : Admissible q₃ Q := ⟨hadm.1, (dvd_mul_left _ _).trans hadm.2⟩
  have hG := HG Q ha2
  set k : ℕ := ⌊ε * Q⌋₊ + 0 with hk
  obtain ⟨y, hymem, hywin, hyng⟩ :=
    exists_win_nonGx QM Q hG U (Hdeg Q ha3 hQ) h₀ QC.genX (hmemU _ hh₀) hxU hnp k
  -- clearing denominators in `p`
  let sF : Finset (Σ _ : Idx m₁ m₂ m₃, ℤ) := Finset.univ.sigma fun a => (y a).coeff.support
  obtain ⟨b, hbint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors PZ) sF
    (fun i => (y i.1).coeff i.2)
  have hcex : ∀ a e, ∃ ce : PZ, algebraMap PZ Fq ce = algebraMap PZ Fq (b : PZ) * (y a).coeff e := by
    intro a e
    by_cases he : e ∈ (y a).coeff.support
    · obtain ⟨ce, hce⟩ := hbint ⟨a, e⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, he⟩)
      exact ⟨ce, by rw [hce, Algebra.smul_def]⟩
    · refine ⟨0, ?_⟩
      have h0 : (y a).coeff e = 0 := by
        by_contra hne; exact he (Finsupp.mem_support_iff.2 hne)
      rw [h0, mul_zero, map_zero]
  choose c hc using hcex
  set bb : Fq := algebraMap PZ Fq (b : PZ) with hbb
  have hbb0 : bb ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective PZ Fq (h0.trans (map_zero _).symm))
  have hCb : algebraMap Lp FTT (LaurentPolynomial.C bb) ≠ 0 := by
    intro h0
    have h1 := IsFractionRing.injective Lp FTT (h0.trans (map_zero _).symm)
    have h2 := congrArg (fun f : Lp => f.coeff 0) h1
    simp only [LaurentPolynomial.C_apply, if_pos rfl] at h2
    exact hbb0 (by simpa using h2)
  obtain ⟨θ, hθ1, hθ2⟩ := Circle.QSect.transfer QM Q hG
  set v := S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + 0) c with hv
  have hvy : ∀ a, θ (v a) = algebraMap Lp FTT (LaurentPolynomial.C bb * y a) := by
    intro a
    rw [hv, S45.Sep.qWinField, hθ2]
    congr 1
    refine laurent_window_sum _ _ _ _ (fun e he => ?_) (fun e => ?_)
    · have hne : (LaurentPolynomial.C bb * y a).coeff e ≠ 0 := Finsupp.mem_support_iff.1 he
      rw [QSect.coeff_C_mul] at hne
      have := hywin a e (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hne))
      exact this
    · rw [QSect.coeff_C_mul, hc]
  have hvU : v ∈ quarterUQ ED Δ Q := by
    refine Circle.QSect.mem_quarterUQ_of_eqs QM Q hG θ hθ1 Δ t n (fun h hh => (hn h).2 hh) v
      (fun i => (Circle.QSect.eq_transfer QM Q θ hθ1 v _ hvy (n i)).2 ?_)
    have e0 := Circle.QSect.eq_of_mem_substSpan QM Q hG U (n i) (fun h hh => (hn h).1 hh i) hymem
    apply IsFractionRing.injective Lp FTT
    rw [map_sum, map_zero]
    have e1 : ∑ a, algebraMap Lp FTT (QC.sigmaH QM.T Q (n i a) * (LaurentPolynomial.C bb * y a)) =
        algebraMap Lp FTT (LaurentPolynomial.C bb) *
          ∑ a, algebraMap Lp FTT (QC.sigmaH QM.T Q (n i a)) * algebraMap Lp FTT (y a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [map_mul]; ring
    rw [e1, e0, mul_zero]
  refine ⟨c, hvU, kernelT_of_mem ED Δ Q (subst_injective QM Q hG) hvU, fun g hg => ?_⟩
  have hx : ∀ a, θ ((Trio.varX : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) a) =
      algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a) := by
    intro a
    have e : ((Trio.varX : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) a) =
        algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q (_root_.MvPolynomial.X (some a))) := by
      rw [substTQ_X_some]; rfl
    rw [e, hθ1, QC2.sigmaH_some]
  obtain ⟨a, ha⟩ := hyng (θ g * (algebraMap Lp FTT (LaurentPolynomial.C bb))⁻¹)
  apply ha
  have e := congrArg θ (congrFun hg a)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hvy a, hx a, map_mul] at e
  field_simp
  rw [mul_comm]
  exact e

/-- **piece (i) at the full orbits** -/
theorem qSectionNonGxUniv_proof : QSectionNonGxUniv :=
  fun QM S3 ED hd i₀ hd1 hpol hΔ hall => univ_at QM S3 ED hd i₀ hd1 hpol hΔ hall

/-- **piece (i), `QSectionNonGxK`: no open input** -/
theorem qSectionNonGxK_proof : S45.Sep.QSectionNonGxK := qSectionNonGxK_of_univ qSectionNonGxUniv_proof

end CirclePlan.Assemble.QNG

#print axioms CirclePlan.Assemble.QNG.qSectionNonGxK_proof
