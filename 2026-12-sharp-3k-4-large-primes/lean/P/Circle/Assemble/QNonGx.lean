import P.Circle.Assemble.QuarterMain
import P.QD.QSectFinal
import P.QD.QD3Section
import P.S45.QOnePoleGlue
import P.Claim4.R1Psi

/-!
# Circle/Assemble/QNonGx — piece (i) of `QSectionPoleK`: the section with the non-`g x` clause

`qSectionNonGxK_of`: `Sep.QSectionNonGxK` from the proved `quarterSectionY0P_of` and the statement
`XNotInU` (`x ∉ 𝒰` at the polar orbit). Proof: the section `v` of `quarterSectionY0P_of` is nonzero (some `λ_s` sees
it through a substitution lift), it is a kernel field (`kernelT_of_mem`: the substitution `z ↦ T^Q` is a field map
`ψ` with `ψ ∘ ω(z,x) = τ_{T^Q}(x)`), and if `v = g x` then `g ≠ 0` and `x` satisfies the substituted equations of
`𝒰`, hence (`ψ` injective, `ψ x = x`) the equations of `𝒰` (`x_mem_of_gx`).
`xNotInU_of_ne`: `x ∉ 𝒰` when the orbit misses some `s` (`λ_s(x) = 1`, `λ_s = 0` on `𝒰` for `s ∉ Δ`).
`qSectionNonGxK_of_univ`: `QSectionNonGxK` from `QSectionNonGxUniv`, the same statement at the orbits containing every
eigenform (the only case not proved here). Not imported by `quarter_of` or the skeleton.
-/

open MvPolynomial

noncomputable section

namespace CirclePlan.Assemble.QNG

open Circle Circle.QC S3

variable {m₁ m₂ m₃ : ℕ}

local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "KTT" => Trio.KT m₁ m₂ m₃

/-- `x` as a vector over `ℂ(z,x)` -/
def xGenV : Idx m₁ m₂ m₃ → Kz := fun a => genPt (some a)

/-- `f ↦ f(T^Q, x)` into `ℂ(T, x)` -/
def sTH (Q : ℕ) : SZ →+* KTT :=
  (algebraMap SZ KTT).comp (MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) : SZ →ₐ[ℂ] SZ).toRingHom

/-- the substitution `z ↦ T^Q` as a field map, from an injectivity witness -/
def psiF (Q : ℕ) (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)) : Kz →+* KTT :=
  IsFractionRing.lift (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))

theorem psiF_alg (Q : ℕ) (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)) (f : SZ) :
    psiF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hinj (algebraMap SZ Kz f) = algebraMap SZ KTT (substTQ Q f) :=
  IsFractionRing.lift_algebraMap hinj f

/-- the injectivity witness at a large admissible `Q` (as in `mem_quarterUQ_of_eqs`) -/
theorem subst_injective (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) := by
  obtain ⟨θ, hθ1, -⟩ := Circle.QSect.transfer QM Q hG
  intro f g hfg
  have h1 := congrArg θ hfg
  simp only [sTH, RingHom.comp_apply] at h1
  have e : ∀ f : SZ, (MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) : SZ →ₐ[ℂ] SZ).toRingHom f =
      substTQ Q f := fun f => rfl
  rw [e, e, hθ1, hθ1] at h1
  exact psiH_injective QM Q hG h1

theorem substTQ_X_some (Q : ℕ) (a : Idx m₁ m₂ m₃) :
    substTQ Q (MvPolynomial.X (some a) : SZ) = MvPolynomial.X (some a) := by
  simp [substTQ]

theorem substTQ_X_none (Q : ℕ) : substTQ Q (MvPolynomial.X none : SZ) = MvPolynomial.X none ^ Q := by
  simp [substTQ]

/-- `𝒰` is cut out by polynomial equations -/
theorem quarterU_eqs {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    ∃ (t : ℕ) (n : Fin t → Idx m₁ m₂ m₃ → SZ), ∀ h : Idx m₁ m₂ m₃ → Kz,
      h ∈ quarterU ED Δ ↔ ∀ i, ∑ a, algebraMap SZ Kz (n i a) * h a = 0 := by
  classical
  set U := quarterU ED Δ with hU
  obtain ⟨t, nz, hnz, -⟩ := Circle.QSect.baseChange Kz Kz (RingHom.id Kz) (Idx m₁ m₂ m₃) U
  choose bb hbb using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors SZ)
    (fun a : Idx m₁ m₂ m₃ => nz i a)
  choose n hn using hbb
  have hbne : ∀ i, algebraMap SZ Kz (bb i : SZ) ≠ 0 := fun i h0 =>
    nonZeroDivisors.ne_zero (bb i).2 ((IsFractionRing.injective SZ Kz) (h0.trans (map_zero _).symm))
  have hna : ∀ i a, algebraMap SZ Kz (n i a) = algebraMap SZ Kz (bb i : SZ) * nz i a := by
    intro i a; rw [hn i a]; simp [Algebra.smul_def]
  refine ⟨t, n, fun h => ?_⟩
  rw [hnz]
  refine forall_congr' fun i => ?_
  have : ∑ a, algebraMap SZ Kz (n i a) * h a = algebraMap SZ Kz (bb i : SZ) * ∑ a, nz i a * h a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hna]; ring
  rw [this, mul_eq_zero]
  exact ⟨Or.inr, fun h' => h'.resolve_left (hbne i)⟩

/-- the generators of `𝒰_Q` are `ψ` of members of `𝒰` -/
theorem gen_eq_psi (Q : ℕ) (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)) (Y : Idx m₁ m₂ m₃ → SZ) :
    (fun a => algebraMap SZ KTT (substTQ Q (Y a))) =
      fun a => psiF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hinj (algebraMap SZ Kz (Y a)) := by
  funext a; rw [psiF_alg]

/-- members of `𝒰_Q` satisfy the substituted equations of `𝒰` -/
theorem eqs_of_mem {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (Q : ℕ) (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))
    {t : ℕ} (n : Fin t → Idx m₁ m₂ m₃ → SZ)
    (hn : ∀ h : Idx m₁ m₂ m₃ → Kz, h ∈ quarterU ED Δ ↔ ∀ i, ∑ a, algebraMap SZ Kz (n i a) * h a = 0)
    {v : Idx m₁ m₂ m₃ → KTT} (hv : v ∈ quarterUQ ED Δ Q) (i : Fin t) :
    ∑ a, psiF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hinj (algebraMap SZ Kz (n i a)) * v a = 0 := by
  classical
  set ψ := psiF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))
  let L : (Idx m₁ m₂ m₃ → KTT) →ₗ[KTT] KTT :=
    { toFun := fun v => ∑ a, ψ (algebraMap SZ Kz (n i a)) * v a
      map_add' := fun v w => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring }
  have hle : quarterUQ ED Δ Q ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Y, hY, rfl⟩
    show ∑ a, ψ (algebraMap SZ Kz (n i a)) * algebraMap SZ KTT (substTQ Q (Y a)) = 0
    have e : ∀ a, algebraMap SZ KTT (substTQ Q (Y a)) = ψ (algebraMap SZ Kz (Y a)) :=
      fun a => (psiF_alg Q hinj (Y a)).symm
    simp only [e]
    have h0 := (hn _).1 hY i
    have := congrArg ψ h0
    simpa only [map_sum, map_mul, map_zero] using this
  exact hle hv

/-- if `g x ∈ 𝒰_Q` with `g ≠ 0`, then `x ∈ 𝒰` -/
theorem x_mem_of_gx {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (Q : ℕ) (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))
    {g : KTT} (hg : g ≠ 0) (hv : g • Trio.varX ∈ quarterUQ ED Δ Q) : xGenV ∈ quarterU ED Δ := by
  classical
  obtain ⟨t, n, hn⟩ := quarterU_eqs ED Δ
  set ψ := psiF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))
  refine (hn _).2 fun i => ?_
  have h1 := eqs_of_mem ED Δ Q hinj n hn hv i
  have hx : ∀ a, (Trio.varX : Idx m₁ m₂ m₃ → KTT) a = ψ (xGenV a) := by
    intro a
    show genPt (some a) = ψ (genPt (some a))
    unfold genPt
    rw [psiF_alg, substTQ_X_some]
  have h2 : g * ψ (∑ a, algebraMap SZ Kz (n i a) * xGenV a) = 0 := by
    rw [← h1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Pi.smul_apply, smul_eq_mul, hx a]; ring
  have h3 := (mul_eq_zero.1 h2).resolve_left hg
  exact ψ.injective (h3.trans (map_zero ψ).symm)

/-- `λ_s = 0` on `𝒰` for `s ∉ Δ` -/
theorem lam_eq_zero_of_mem {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {s : Fin ED.n}
    (hs : s ∉ Δ) {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ quarterU ED Δ) : ED.lam s (toBar h) = 0 := by
  classical
  let L : (Idx m₁ m₂ m₃ → Kz) →ₗ[Kz] Kbar m₁ m₂ m₃ :=
    { toFun := fun h => ED.lam s (toBar h)
      map_add' := fun h h' => by
        rw [← map_add]; congr 1; funext a; simp [toBar]
      map_smul' := fun c h => by
        have e : toBar (c • h) = (algebraMap Kz (Kbar m₁ m₂ m₃) c) • toBar h := by
          funext a; simp [toBar, Algebra.smul_def]
        rw [e, map_smul, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
  have hle : quarterU ED Δ ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro h ⟨-, hh⟩
    exact hh s hs
  exact hle hh

/-- **`x ∉ 𝒰` when the orbit misses some `s`** -/
theorem xNotInU_of_ne {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (h : ∃ s, s ∉ Δ) :
    xGenV ∉ quarterU ED Δ := by
  obtain ⟨s, hs⟩ := h
  intro hx
  have h1 := lam_eq_zero_of_mem ED Δ hs hx
  have h2 := ED.at_x s
  have e : toBar (xGenV (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = toBar (fun v => genPt (some v)) := rfl
  rw [e, h2] at h1
  exact one_ne_zero h1

theorem quarterU_le_Hgen {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    quarterU ED Δ ≤ Hgen T :=
  Submodule.span_le.2 fun _ hh => hh.1

/-- **members of `𝒰_Q` are kernel fields** -/
theorem kernelT_of_mem {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (Q : ℕ)
    (hinj : Function.Injective (sTH (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))
    {v : Idx m₁ m₂ m₃ → KTT} (hv : v ∈ quarterUQ ED Δ Q) : S45.Sep.KernelT T Q v := by
  classical
  set ψ := psiF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hinj
  have hz : ψ (genPt (none : ZX m₁ m₂ m₃)) = (Trio.varT : KTT) ^ Q := by
    unfold genPt
    rw [psiF_alg, substTQ_X_none, map_pow]; rfl
  have hx : (fun u => ψ (genPt (some u))) = (Trio.varX : Idx m₁ m₂ m₃ → KTT) := by
    funext u
    show ψ (genPt (some u)) = genPt (some u)
    unfold genPt
    rw [psiF_alg, substTQ_X_some]
  have hM : (omegaGen T).map ψ = contract (T.tauZ ((Trio.varT : KTT) ^ Q)) Trio.varX := by
    unfold omegaGen
    rw [Circle.contract_tauZ_map, hz, hx]
  have hle : quarterUQ ED Δ Q ≤
      LinearMap.ker (contract (T.tauZ ((Trio.varT : KTT) ^ Q)) Trio.varX).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Y, hY, rfl⟩
    have hH := quarterU_le_Hgen ED Δ hY
    simp only [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hH
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have e : (fun a => algebraMap SZ KTT (substTQ Q (Y a))) = fun a => ψ (algebraMap SZ Kz (Y a)) :=
      funext fun a => (psiF_alg Q hinj (Y a)).symm
    rw [e, ← hM]
    funext b
    have h1 := RingHom.map_mulVec ψ (omegaGen T) (fun a => algebraMap SZ Kz (Y a)) b
    rw [hH] at h1
    simpa [Function.comp_def] using h1.symm
  exact hle hv

/-- the statement left: `x ∉ 𝒰` at the polar orbit -/
def XNotInU : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    (fun a => genPt (some a) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) ∉ quarterU ED (QC2.galOrbit ED i₀)

/-- piece (i) at one polar orbit with `x ∉ 𝒰` -/
theorem nonGx_at {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀)) (hx : xGenV ∉ quarterU ED (QC2.galOrbit ED i₀)) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        S45.Sep.KernelT QM.T Q (S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c) ∧
        ∀ g : Trio.KT m₁ m₂ m₃, S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ≠ g • Trio.varX := by
  classical
  obtain ⟨η, hη, H⟩ := Circle.QSect.quarterSectionY0P_of degU0_A _root_.S3.QP.quarterPolarB
    (fun QM => QC.AlgBranchQG.quarterGroupInput QM) QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨q₂, hq₂, HG⟩ := QC.exists_listGrid QM
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, q₀, Q₀, hq₀, K⟩ := H ε hε hεη
  refine ⟨C, q₀ * q₂, Q₀, Nat.mul_pos hq₀ hq₂, fun Q _ hadm hQ => ?_⟩
  have ha1 : Admissible q₀ Q := ⟨hadm.1, (dvd_mul_right _ _).trans hadm.2⟩
  have ha2 : Admissible q₂ Q := ⟨hadm.1, (dvd_mul_left _ _).trans hadm.2⟩
  have hG := HG Q ha2
  have hinj := subst_injective QM Q hG
  obtain ⟨c₀, -, hU, hlam⟩ := K Q ha1 hQ
  refine ⟨c₀, ?_⟩
  have hwin : S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c₀ =
      fieldXRange QM.T Q (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉)
        (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C) c₀ := by
    unfold S45.Sep.qWinField
    congr 1
    funext a
    have h0 : (0 : ℝ) ≤ ε * Q := mul_nonneg hε.le (Nat.cast_nonneg Q)
    push_cast
    rw [Int.natCast_floor_eq_floor h0]
    ring
  rw [hwin]
  refine ⟨hU, kernelT_of_mem ED _ Q hinj hU, fun g hg => ?_⟩
  obtain ⟨ι, hι⟩ := Circle.QD3.exists_substLift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (NeZero.pos Q)
  obtain ⟨s, -, hs⟩ := hlam ι hι
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hg
    apply hs
    rw [hg]
    simp [QD2.lamT, toBar]
  rw [hg] at hU
  exact hx (x_mem_of_gx ED _ Q hinj hg0 hU)


/-- **piece (i)**: `QSectionNonGxK` from `quarterSectionY0P_of` and `x ∉ 𝒰` -/
theorem qSectionNonGxK_of (hx : XNotInU) : S45.Sep.QSectionNonGxK := by
  classical
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  exact nonGx_at QM S3 ED hd i₀ hd1 hpol hΔ (hx QM S3 ED hd i₀ hd1 hpol hΔ)


/-- **the statement left for piece (i)**: `QSectionNonGxK` at the polar orbits that contain every eigenform (there
`𝒰 = ℋ ∋ x` can hold, and the reduction to `x ∉ 𝒰` gives nothing) -/
def QSectionNonGxUniv : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) → (∀ s, s ∈ QC2.galOrbit ED i₀) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q ∧
        S45.Sep.KernelT QM.T Q (S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c) ∧
        ∀ g : Trio.KT m₁ m₂ m₃, S45.Sep.qWinField QM.T Q (⌊ε * Q⌋₊ + C) c ≠ g • Trio.varX

/-- **piece (i)**: `QSectionNonGxK` from `QSectionNonGxUniv` (the orbits missing some eigenform: proved here) -/
theorem qSectionNonGxK_of_univ (hU : QSectionNonGxUniv) : S45.Sep.QSectionNonGxK := by
  classical
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  by_cases hall : ∀ s, s ∈ QC2.galOrbit ED i₀
  · exact hU QM S3 ED hd i₀ hd1 hpol hΔ hall
  · push_neg at hall
    exact nonGx_at QM S3 ED hd i₀ hd1 hpol hΔ (xNotInU_of_ne ED _ hall)

/-- **piece (i) when the orbit misses some eigenform** (no open input) -/
theorem xNotInU_of_ne_univ (h : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (ED : EigenData QM.T), (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) → ∃ s, s ∉ QC2.galOrbit ED i₀) : XNotInU :=
  fun QM S3 ED hd i₀ hd1 hpol hΔ => xNotInU_of_ne ED _ (h QM S3 ED hd i₀ hd1 hpol hΔ)

end CirclePlan.Assemble.QNG

#print axioms CirclePlan.Assemble.QNG.qSectionNonGxK_of
#print axioms CirclePlan.Assemble.QNG.qSectionNonGxK_of_univ


