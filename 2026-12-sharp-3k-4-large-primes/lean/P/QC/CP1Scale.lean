import P.QC.QC2CPChain

/-!
# QC/CP1Scale — the scaling `x ↦ c x` and the eigenforms (`w3-orbit.tex` l.230–231)

"Scaling `x` by `λ` keeps `H`, divides every `A_h` (`h` fixed) by `λ`, hence every eigenform by `λ`."
`scale_exists`: for `c ≠ 0` there are the automorphism `θ : x ↦ c x` of `ℂ(z,x)` and an extension `θb` to `K̄` such
that `θ ω = c ω`, `θ H ⊆ H` and `θb(ℓ_s(h)) = c⁻¹ ℓ_s(θ h)` for EVERY eigenform `ℓ_s` and every `h ∈ H`
(the extension is chosen so that its permutation of the eigenforms is trivial: `θb = (θb_e)^{n!}`, `e^{n!} = c`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP1

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## extension of ring homomorphisms to an algebraic extension -/

theorem exists_lift_hom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed M] (f : K →+* M) :
    ∃ g : L →+* M, ∀ y, g (algebraMap K L y) = f y := by
  let _ := f.toAlgebra
  let g : L →ₐ[K] M := IsAlgClosed.lift
  exact ⟨g.toRingHom, fun y => g.commutes y⟩

/-! ## the scaling of `ℂ(z,x)` -/

/-- `x ↦ c x` on polynomials -/
def scPoly (c : ℂ) : SZ →ₐ[ℂ] SZ :=
  aeval fun o : ZX m₁ m₂ m₃ => match o with
    | none => X none
    | some v => C c * X (some v)

theorem scPoly_comp (c : ℂ) (hc : c ≠ 0) (p : SZ) : scPoly c⁻¹ (scPoly c p) = p := by
  have : ((scPoly c⁻¹).comp (scPoly c) : SZ →ₐ[ℂ] SZ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | v
    · simp [scPoly]
    · simp only [AlgHom.comp_apply, scPoly, aeval_X, map_mul, algHom_C, AlgHom.id_apply]
      rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  exact congrArg (fun F => F p) this

theorem inj_sc (c : ℂ) (hc : c ≠ 0) :
    Function.Injective ((algebraMap SZ Kz).comp (scPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c).toRingHom) :=
  (IsFractionRing.injective SZ Kz).comp fun (p q : SZ) h => by
    have h' : scPoly c p = scPoly c q := h
    have := congrArg (scPoly c⁻¹) h'
    rwa [scPoly_comp c hc, scPoly_comp c hc] at this

/-- the scaling `x ↦ c x` of `ℂ(z,x)` -/
def Θ (c : ℂ) (hc : c ≠ 0) : Kz →+* Kz := IsFractionRing.lift (inj_sc c hc)

theorem Θ_alg (c : ℂ) (hc : c ≠ 0) (p : SZ) :
    Θ c hc (algebraMap SZ Kz p) = algebraMap SZ Kz (scPoly c p) :=
  IsFractionRing.lift_algebraMap (inj_sc c hc) p

theorem scales_Θ (c : ℂ) (hc : c ≠ 0) : CP.ScalesX c (Θ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c hc) := by
  refine ⟨fun a => ?_, ?_, fun v => ?_⟩
  · have e : algebraMap ℂ Kz a = algebraMap SZ Kz (C a) := rfl
    rw [e, Θ_alg]
    congr 1
    exact algHom_C _ a
  · have e : (genPt (none : ZX m₁ m₂ m₃) : Kz) = algebraMap SZ Kz (X none) := rfl
    rw [e, Θ_alg]
    congr 1
    simp [scPoly]
  · have e : (genPt (some v : ZX m₁ m₂ m₃) : Kz) = algebraMap SZ Kz (X (some v)) := rfl
    have e' : algebraMap ℂ Kz c = algebraMap SZ Kz (C c) := rfl
    rw [e, e', Θ_alg, ← map_mul]
    congr 1
    simp [scPoly]

theorem scales_unique {c : ℂ} {θ₁ θ₂ : Kz →+* Kz} (h₁ : CP.ScalesX c θ₁) (h₂ : CP.ScalesX c θ₂) :
    θ₁ = θ₂ := by
  refine IsFractionRing.ringHom_ext (A := SZ) fun x => ?_
  have : θ₁.comp (algebraMap SZ Kz) = θ₂.comp (algebraMap SZ Kz) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · have e : algebraMap SZ Kz (C a) = algebraMap ℂ Kz a := rfl
      simp only [RingHom.comp_apply]
      rw [e, h₁.1, h₂.1]
    · have e : algebraMap SZ Kz (X o) = genPt o := rfl
      simp only [RingHom.comp_apply]
      rw [e]
      rcases o with _ | v
      · rw [h₁.2.1, h₂.2.1]
      · rw [h₁.2.2, h₂.2.2]
  exact RingHom.congr_fun this x

theorem scales_comp {c c' : ℂ} {θ₁ θ₂ : Kz →+* Kz} (h₁ : CP.ScalesX c θ₁) (h₂ : CP.ScalesX c' θ₂) :
    CP.ScalesX (c * c') (θ₁.comp θ₂) :=
  ⟨fun a => by rw [RingHom.comp_apply, h₂.1, h₁.1], by rw [RingHom.comp_apply, h₂.2.1, h₁.2.1],
    fun v => by
      rw [RingHom.comp_apply, h₂.2.2, map_mul, h₁.1, h₁.2.2, ← mul_assoc, ← map_mul, mul_comm c' c]⟩

theorem scales_id : CP.ScalesX 1 (RingHom.id Kz) :=
  ⟨fun _ => rfl, rfl, fun v => by simp⟩

/-! ## the scaling and `ω`, `H` -/

theorem map_altExtend' {F : Type*} [Field F] (θ : F →+* F) (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (u a b : Idx m₁ m₂ m₃) :
    θ (altExtend g u a b) = altExtend (fun i j k => θ (g i j k)) u a b := by
  rcases u with u | u | u <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [altExtend]

theorem θ_tau {c : ℂ} {θ : Kz →+* Kz} (hθ : CP.ScalesX c θ) (T : Trio m₁ m₂ m₃) (u a b : Idx m₁ m₂ m₃) :
    θ (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u a b) = T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u a b := by
  rw [Trio.tauZ, map_altExtend']
  simp only [map_zpow₀, hθ.2.1]

theorem θ_contract {c : ℂ} {θ : Kz →+* Kz} (hθ : CP.ScalesX c θ) (T : Trio m₁ m₂ m₃)
    (h : Idx m₁ m₂ m₃ → Kz) (a b : Idx m₁ m₂ m₃) :
    θ (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a b) =
      contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (fun u => θ (h u)) a b := by
  simp only [contract, map_sum, map_mul, θ_tau hθ]

theorem θ_omega {c : ℂ} {θ : Kz →+* Kz} (hθ : CP.ScalesX c θ) (T : Trio m₁ m₂ m₃)
    (a b : Idx m₁ m₂ m₃) : θ (omegaGen T a b) = algebraMap ℂ Kz c * omegaGen T a b := by
  rw [omegaGen, θ_contract hθ]
  simp only [contract, hθ.2.2, Finset.mul_sum, mul_assoc]

theorem θ_Hgen {c : ℂ} (hc : c ≠ 0) {θ : Kz →+* Kz} (hθ : CP.ScalesX c θ) (T : Trio m₁ m₂ m₃)
    {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ Hgen T) : (fun a => θ (h a)) ∈ Hgen T := by
  have h0 : ∀ a, ∑ b, omegaGen T a b * h b = 0 := fun a => by
    have := congrFun (show (omegaGen T).mulVecLin h = 0 from hh) a
    simpa [Matrix.mulVec, dotProduct] using this
  show (omegaGen T).mulVecLin _ = 0
  funext a
  have := congrArg θ (h0 a)
  simp only [map_sum, map_mul, θ_omega hθ, map_zero, mul_assoc, ← Finset.mul_sum] at this
  have hc' : algebraMap ℂ Kz c ≠ 0 := (map_ne_zero _).2 hc
  simpa [Matrix.mulVec, dotProduct] using (mul_eq_zero.1 this).resolve_left hc'

/-! ## transported forms -/

/-- the form `y ↦ Σ_a y_a θb(φ(e_a))` -/
def scF (θb : 𝕂 →+* 𝕂) (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 where
  toFun y := ∑ a, y a * θb (φ (fun b => if a = b then 1 else 0))
  map_add' y y' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem scF_toBar (θ θ' : Kz →+* Kz) (θb : 𝕂 →+* 𝕂)
    (hθb : ∀ y, θb (algebraMap Kz 𝕂 y) = algebraMap Kz 𝕂 (θ y)) (hinv : ∀ y, θ (θ' y) = y)
    (φ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) (h : Idx m₁ m₂ m₃ → Kz) :
    scF θb φ (toBar h) = θb (φ (toBar fun a => θ' (h a))) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ (toBar _), map_sum]
  simp only [scF, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, toBar, hθb, hinv]

theorem algC (a : ℂ) : algebraMap Kz 𝕂 (algebraMap ℂ Kz a) = algebraMap ℂ 𝕂 a :=
  (IsScalarTower.algebraMap_apply ℂ Kz 𝕂 a).symm

/-- the transformed factorization: `∏ (c θb(λ_t(h)))^{2d_t} = ∏ λ_t(θ h)^{2d_t}` on `H` -/
theorem prod_scale {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {c : ℂ} (hc : c ≠ 0) {θ : Kz →+* Kz} (hθ : CP.ScalesX c θ) (θb : 𝕂 →+* 𝕂)
    (hθb : ∀ y, θb (algebraMap Kz 𝕂 y) = algebraMap Kz 𝕂 (θ y))
    {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ Hgen T) :
    ∏ t, (algebraMap ℂ 𝕂 c * θb (ED.lam t (toBar h))) ^ (2 * ED.d t) =
      ∏ t, ED.lam t (toBar fun a => θ (h a)) ^ (2 * ED.d t) := by
  have hf : algebraMap Kz 𝕂 (Matrix.of fun a b : J =>
        contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1).det =
      algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det *
        ∏ t, ED.lam t (toBar h) ^ (2 * ED.d t) := by
    rw [← det_map_alg, ← det_map_alg]; exact ED.factor J hJ h hh
  have hf' : algebraMap Kz 𝕂 (Matrix.of fun a b : J =>
        contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (fun a => θ (h a)) a.1 b.1).det =
      algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det *
        ∏ t, ED.lam t (toBar fun a => θ (h a)) ^ (2 * ED.d t) := by
    rw [← det_map_alg, ← det_map_alg]; exact ED.factor J hJ _ (θ_Hgen hc hθ T hh)
  have e1 : θ (Matrix.of fun a b : J =>
        contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1).det =
      (Matrix.of fun a b : J =>
        contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (fun a => θ (h a)) a.1 b.1).det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact θ_contract hθ T h a.1 b.1
  have e2 : θ (Matrix.of fun a b : J => omegaGen T a.1 b.1).det =
      algebraMap ℂ Kz c ^ (omegaGen T).rank * (Matrix.of fun a b : J => omegaGen T a.1 b.1).det := by
    rw [RingHom.map_det]
    have : θ.mapMatrix (Matrix.of fun a b : J => omegaGen T a.1 b.1) =
        algebraMap ℂ Kz c • (Matrix.of fun a b : J => omegaGen T a.1 b.1) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact θ_omega hθ T a.1 b.1
    rw [this, Matrix.det_smul, Fintype.card_coe, hJ]
  have hθf := congrArg θb hf
  rw [hθb, map_mul, hθb, map_prod, e1, e2, hf', map_mul, map_pow, algC] at hθf
  have hB : algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 :=
    (map_ne_zero _).2 hJ0
  have hθf' : algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det *
        ∏ t, ED.lam t (toBar fun a => θ (h a)) ^ (2 * ED.d t) =
      algebraMap Kz 𝕂 (Matrix.of fun a b : J => omegaGen T a.1 b.1).det *
        (algebraMap ℂ 𝕂 c ^ (omegaGen T).rank * ∏ t, θb (ED.lam t (toBar h) ^ (2 * ED.d t))) := by
    rw [hθf]; ring
  have := mul_left_cancel₀ hB hθf'
  rw [this]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ED.sum_d, map_pow]

/-! ## one step: the permutation of the eigenforms -/

theorem perm_step {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {c : ℂ} (hc : c ≠ 0) {θ : Kz →+* Kz} (hθ : CP.ScalesX c θ) (θb : 𝕂 →+* 𝕂)
    (hθb : ∀ y, θb (algebraMap Kz 𝕂 y) = algebraMap Kz 𝕂 (θ y)) :
    ∃ π : Equiv.Perm (Fin ED.n), ∀ s, ∀ h ∈ Hgen T, θb (ED.lam s (toBar h)) =
      algebraMap ℂ 𝕂 c⁻¹ * ED.lam (π s) (toBar fun a => θ (h a)) := by
  classical
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
  set θ' : Kz →+* Kz := Θ c⁻¹ hci with hθ'def
  have hθ' : CP.ScalesX c⁻¹ θ' := scales_Θ c⁻¹ hci
  have hinv : ∀ y, θ (θ' y) = y := fun y => by
    have h1 := scales_comp hθ hθ'
    rw [mul_inv_cancel₀ hc] at h1
    exact RingHom.congr_fun (scales_unique h1 scales_id) y
  have hinv' : ∀ y, θ' (θ y) = y := fun y => by
    have h1 := scales_comp hθ' hθ
    rw [inv_mul_cancel₀ hc] at h1
    exact RingHom.congr_fun (scales_unique h1 scales_id) y
  have hcb : algebraMap ℂ 𝕂 c ≠ 0 := (map_ne_zero _).2 hc
  have hcc : algebraMap ℂ 𝕂 c * algebraMap ℂ 𝕂 c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set L : Fin ED.n → MvPolynomial (Fin (pH T)) 𝕂 := fun t => linP T (ED.lam t) with hL
  set M : Fin ED.n → MvPolynomial (Fin (pH T)) 𝕂 := fun t =>
    linP T (algebraMap ℂ 𝕂 c • scF θb (ED.lam t)) with hM
  have evL : ∀ t cc, MvPolynomial.eval (kpt T cc) (L t) = ED.lam t (toBar (vecH T cc)) := fun t cc =>
    eval_linP T _ cc
  have evM : ∀ t cc, MvPolynomial.eval (kpt T cc) (M t) =
      algebraMap ℂ 𝕂 c * θb (ED.lam t (toBar fun a => θ' (vecH T cc a))) := fun t cc => by
    rw [hM, eval_linP, LinearMap.smul_apply, scF_toBar θ θ' θb hθb hinv, smul_eq_mul]
  obtain ⟨cx, hcx⟩ := exists_vecH T (QC.genX_mem_Hgen T)
  have hx1 : ∀ t, ED.lam t (toBar (vecH T cx)) = 1 := fun t => by rw [hcx]; exact ED.at_x t
  have L1 : ∀ t, MvPolynomial.eval (kpt T cx) (L t) = 1 := fun t => by rw [evL, hx1]
  have M1 : ∀ t, MvPolynomial.eval (kpt T cx) (M t) = 1 := fun t => by
    rw [evM, hcx]
    have e : (toBar fun a => θ' (QC.genX a) : Idx m₁ m₂ m₃ → 𝕂) =
        algebraMap ℂ 𝕂 c⁻¹ • toBar (fun v => genPt (some v)) := by
      funext a
      simp only [toBar, QC.genX, hθ'.2.2, map_mul, algC, Pi.smul_apply, smul_eq_mul]
    rw [e, map_smul, ED.at_x, smul_eq_mul, mul_one, ← algC c⁻¹, hθb, hθ.1, algC, hcc]
  have Ld : ∀ t, (L t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (L1 t) (eval_linP_zero T _)
  have Md : ∀ t, (M t).totalDegree = 1 := fun t =>
    totalDegree_eq_one_of (totalDegree_linP_le T _) (M1 t) (eval_linP_zero T _)
  have ne0 : ∀ P : MvPolynomial (Fin (pH T)) 𝕂, P.totalDegree = 1 → P ≠ 0 := fun P hP h => by
    rw [h] at hP; simp at hP
  have hprod : ∏ t, M t ^ (2 * ED.d t) = ∏ t, L t ^ (2 * ED.d t) := by
    refine poly_eq_of_K T fun cc => ?_
    simp only [map_prod, map_pow, evM, evL]
    have hm : (fun a => θ' (vecH T cc a)) ∈ Hgen T := θ_Hgen hci hθ' T (vecH_mem T cc)
    have := prod_scale ED J hJ hJ0 hc hθ θb hθb hm
    simp only [hinv] at this
    exact this
  have hex : ∀ s, ∃ t, L t = M s := by
    intro s
    have hp : Prime (M s) := prime_of_totalDegree_one (Md s)
    have hdv : M s ∣ ∏ t, L t ^ (2 * ED.d t) := by
      rw [← hprod]
      exact (dvd_pow_self (M s) (by have := hd s; omega)).trans
        (Finset.dvd_prod_of_mem (fun t => M t ^ (2 * ED.d t)) (Finset.mem_univ s))
    obtain ⟨t, -, hdt⟩ := (Prime.dvd_finsetProd_iff hp _).1 hdv
    exact ⟨t, eq_of_dvd_lin (Md s) (Ld t).le (ne0 _ (Ld t)) (M1 s) (L1 t) (hp.dvd_of_dvd_pow hdt)⟩
  choose π hπ using hex
  have key : ∀ s, ∀ h ∈ Hgen T, θb (ED.lam s (toBar h)) =
      algebraMap ℂ 𝕂 c⁻¹ * ED.lam (π s) (toBar fun a => θ (h a)) := by
    intro s h hh
    obtain ⟨cc, hcc'⟩ := exists_vecH T (θ_Hgen hc hθ T hh)
    have := congrArg (MvPolynomial.eval (kpt T cc)) (hπ s)
    rw [evL, evM, hcc'] at this
    simp only [hinv'] at this
    rw [this, ← mul_assoc, mul_comm (algebraMap ℂ 𝕂 c⁻¹), hcc, one_mul]
  have inj : Function.Injective π := by
    intro s s₁ hs
    by_contra hne
    obtain ⟨h, hh, hne'⟩ := ED.distinct s s₁ hne
    apply hne'
    apply θb.injective
    rw [key s h hh, key s₁ h hh, hs]
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), key⟩

/-! ## iteration -/

theorem iter_step {T : Trio m₁ m₂ m₃} (ED : EigenData T) {e : ℂ} (he : e ≠ 0) {θ₁ : Kz →+* Kz}
    (hθ₁ : CP.ScalesX e θ₁) (θb₁ : 𝕂 →+* 𝕂)
    (hθb₁ : ∀ y, θb₁ (algebraMap Kz 𝕂 y) = algebraMap Kz 𝕂 (θ₁ y)) (π : Equiv.Perm (Fin ED.n))
    (hπ : ∀ s, ∀ h ∈ Hgen T, θb₁ (ED.lam s (toBar h)) =
      algebraMap ℂ 𝕂 e⁻¹ * ED.lam (π s) (toBar fun a => θ₁ (h a))) (k : ℕ) :
    ∃ (θ : Kz →+* Kz) (θb : 𝕂 →+* 𝕂), CP.ScalesX (e ^ k) θ ∧
      (∀ y, θb (algebraMap Kz 𝕂 y) = algebraMap Kz 𝕂 (θ y)) ∧
      ∀ s, ∀ h ∈ Hgen T, θb (ED.lam s (toBar h)) =
        algebraMap ℂ 𝕂 (e ^ k)⁻¹ * ED.lam ((π ^ k) s) (toBar fun a => θ (h a)) := by
  induction k with
  | zero =>
    refine ⟨RingHom.id _, RingHom.id _, ?_, fun y => rfl, fun s h hh => ?_⟩
    · rw [pow_zero]; exact scales_id
    · simp
  | succ k ih =>
    obtain ⟨θ, θb, h1, h2, h3⟩ := ih
    refine ⟨θ.comp θ₁, θb.comp θb₁, ?_, fun y => ?_, fun s h hh => ?_⟩
    · rw [pow_succ]; exact scales_comp h1 hθ₁
    · rw [RingHom.comp_apply, hθb₁, h2, RingHom.comp_apply]
    · rw [RingHom.comp_apply, hπ s h hh, map_mul, ← algC, h2, h1.1, algC,
        h3 _ _ (θ_Hgen he hθ₁ T hh), ← mul_assoc, ← map_mul, pow_succ e, mul_inv, mul_comm e⁻¹,
        pow_succ π, Equiv.Perm.mul_apply]
      rfl

theorem scale_exists {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ∃ (θ : Kzx m₁ m₂ m₃ →+* Kzx m₁ m₂ m₃) (θb : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃),
      CP.ScalesX c θ ∧
      (∀ y, θb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (θ y)) ∧
      (∀ a b, θ (omegaGen T a b) = algebraMap ℂ (Kzx m₁ m₂ m₃) c * omegaGen T a b) ∧
      (∀ h ∈ Hgen T, (fun a => θ (h a)) ∈ Hgen T) ∧
      ∀ s, ∀ h ∈ Hgen T, θb (ED.lam s (toBar h)) =
        algebraMap ℂ (Kbar m₁ m₂ m₃) c⁻¹ * ED.lam s (toBar fun a => θ (h a)) := by
  classical
  have hN : 0 < ED.n.factorial := Nat.factorial_pos _
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at he
    exact hc he.symm
  obtain ⟨θb₁, hθb₁⟩ := exists_lift_hom (L := Kbar m₁ m₂ m₃)
    ((algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp (Θ e he0))
  obtain ⟨π, hπ⟩ := perm_step ED hd J hJ hJ0 he0 (scales_Θ e he0) θb₁ hθb₁
  obtain ⟨θ, θb, h1, h2, h3⟩ := iter_step ED he0 (scales_Θ e he0) θb₁ hθb₁ π hπ ED.n.factorial
  have hπ1 : π ^ ED.n.factorial = 1 := by
    have := pow_card_eq_one (G := Equiv.Perm (Fin ED.n)) (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  rw [he] at h1 h3
  rw [hπ1] at h3
  exact ⟨θ, θb, h1, h2, θ_omega h1 T, fun h hh => θ_Hgen hc h1 T hh, h3⟩

end Circle.QC2.CP1
