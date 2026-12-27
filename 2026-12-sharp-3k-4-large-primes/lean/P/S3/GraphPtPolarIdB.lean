import P.S3.GraphPtPolarIdA

/-!
# S3/GraphPtPolarIdB — `PolarIdent`: a polar section over `ℂ(z,x)` and the polar polynomial field

The polar section of `S3.G16.polar_section` has entries in `ℂ(s,v,t)`; the image of `ℂ(z,x)` is `ℂ(s, πv, t)`
(the list sums `u_l(v)` do not occur in `z = 1+s`, `x = πv + s t e`). The substitution `v ↦ πv + c e`
(`sigC c` on `ℂ[s,v,t]`, `sigB c` on `ℂ[v,t]`) fixes the image of `polarSubE` and factors through `ℂ(z,x)`
(`backC c`, `iota_backC`). Applied to numerators and a common denominator of a section `Y'` with `Good T Rsp Y' 1`
(for generic `c`) it gives a vector `Y^K ∈ H` over `ℂ(z,x)` with `Good T Rsp (ι Y^K) 1` (`descent`).
`polar_field`: the polynomial kernel field `Y* = d · Y^K` and the valuations of `λ_u(Y*) / d`, `u ≠ sℓ`.
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.GPt.PolarId

open S3.PV S3.PI S3.G16 S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- `v ↦ πv + c e` on `ℂ[s,v,t]` -/
def sigC (c : Fin 3 → ℂ) : Rst m₁ m₂ m₃ →ₐ[ℂ] Rst m₁ m₂ m₃ :=
  aeval fun o => match o with
    | none => X none
    | some (Sum.inl a) => X (some (Sum.inl a)) -
        (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (some (Sum.inl b)) -
          C (c (listOf a))) * C (eVec (listOf a) a)
    | some (Sum.inr l) => X (some (Sum.inr l))

/-- `v ↦ πv + c e` on `ℂ[v,t]` -/
def sigB (c : Fin 3 → ℂ) : Rvt m₁ m₂ m₃ →ₐ[ℂ] Rvt m₁ m₂ m₃ :=
  aeval fun o => match o with
    | Sum.inl a => X (Sum.inl a) -
        (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b) -
          C (c (listOf a))) * C (eVec (listOf a) a)
    | Sum.inr l => X (Sum.inr l)

/-- the left inverse of `polarSubE` into `ℂ(z,x)` with `u(v) = c` -/
def backC (c : Fin 3 → ℂ) : Rst m₁ m₂ m₃ →ₐ[ℂ] Kzx m₁ m₂ m₃ :=
  aeval fun o => match o with
    | none => genPt none - 1
    | some (Sum.inl a) => genPt (some a) -
        (uGen (listOf a) - algebraMap ℂ _ (c (listOf a))) * algebraMap ℂ _ (eVec (listOf a) a)
    | some (Sum.inr l) => uGen l / (genPt none - 1)

theorem red0_sigC (c : Fin 3 → ℂ) (P : Rst m₁ m₂ m₃) : red0 (sigC c P) = sigB c (red0 P) := by
  have : (red0.comp (sigC c) : Rst m₁ m₂ m₃ →ₐ[ℂ] Rvt m₁ m₂ m₃) = (sigB c).comp red0 := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a | l
    · simp [sigC, red0]
    · simp [sigC, sigB, red0]
    · simp [sigC, sigB, red0]
  exact congrArg (fun F => F P) this

/-- `Σ_{b ∈ l} x_b = s t_l` after the substitution -/
theorem sum_polarSubE {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l),
      polarSubE (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = X none * X (some (Sum.inr l)) := by
  have e : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l),
      polarSubE (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = X (some (Sum.inl b)) +
        (X none * X (some (Sum.inr l)) -
          ∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = l), X (some (Sum.inl b'))) *
            C (eVec l b) := fun b hb => by
    rw [polarSubE, aeval_X]
    dsimp only
    rw [(Finset.mem_filter.1 hb).2]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, sum_eVec ha₀, C_1, mul_one]
  ring

theorem sigC_polarSubE (c : Fin 3 → ℂ) (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    sigC c (polarSubE p) = polarSubE p := by
  have : ((sigC c).comp polarSubE : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Rst m₁ m₂ m₃) = polarSubE := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [polarSubE, sigC]
    · simp only [AlgHom.comp_apply]
      rw [polarSubE, aeval_X]
      simp only [map_add, map_sub, map_mul, map_sum, algHom_C, MvPolynomial.algebraMap_eq]
      simp only [sigC, aeval_X]
      have hsum : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
          ((X (some (Sum.inl b)) : Rst m₁ m₂ m₃) -
            (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = listOf b), X (some (Sum.inl b')) -
              C (c (listOf b))) * C (eVec (listOf b) b)) = C (c (listOf a)) := by
        have e : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
            ((X (some (Sum.inl b)) : Rst m₁ m₂ m₃) -
              (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = listOf b), X (some (Sum.inl b')) -
                C (c (listOf b))) * C (eVec (listOf b) b)) =
            X (some (Sum.inl b)) -
              (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = listOf a), X (some (Sum.inl b')) -
                C (c (listOf a))) * C (eVec (listOf a) b) := fun b hb => by
          rw [(Finset.mem_filter.1 hb).2]
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, sum_eVec rfl, C_1,
          mul_one]
        ring
      rw [hsum]
      ring
  exact congrArg (fun F => F p) this

theorem iota_backC (hn : Nonempty3 m₁ m₂ m₃) (c : Fin 3 → ℂ) (P : Rst m₁ m₂ m₃) :
    ι (backC c P) = algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (sigC c P) := by
  have hs : (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)) (X none) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _
  have hu : ∀ l, ι (uGen l : Kzx m₁ m₂ m₃) =
      algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (X none * X (some (Sum.inr l))) := by
    intro l
    rw [uGen, map_sum, ← sum_polarSubE (listOf_rep hn l), map_sum]
    exact Finset.sum_congr rfl fun b _ => ι_genPt _
  have hz : ι (genPt (none : ZX m₁ m₂ m₃) - 1 : Kzx m₁ m₂ m₃) =
      algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (X none) := by
    rw [map_sub, map_one, ι_genPt, polarSubE, aeval_X]
    simp
  have : (ι.comp (backC c).toRingHom : Rst m₁ m₂ m₃ →+* Kst m₁ m₂ m₃) =
      (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)).comp (sigC c).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHom_C,
        MvPolynomial.algebraMap_eq]
      rw [ι_C, IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
    · intro o
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases o with _ | a | l
      · rw [backC, aeval_X, hz, sigC, aeval_X]
      · rw [backC, aeval_X, sigC, aeval_X]
        simp only [map_sub, map_mul, ι_C, hu, ι_genPt]
        rw [polarSubE, aeval_X]
        simp only [map_add, map_sub, map_mul, map_sum]
        rw [IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃), MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
        ring
      · rw [backC, aeval_X, sigC, aeval_X, map_div₀, hu, hz, map_mul, mul_div_cancel_left₀ _ hs]
  exact congrArg (fun F => F P) this

theorem backC_polarSubE (hn : Nonempty3 m₁ m₂ m₃) (c : Fin 3 → ℂ) (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    backC c (polarSubE p) = algebraMap _ (Kzx m₁ m₂ m₃) p := by
  apply (ι (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).injective
  rw [iota_backC hn, sigC_polarSubE, ι_alg]

theorem sigB_piV (c : Fin 3 → ℂ) (a : Idx m₁ m₂ m₃) : sigB c (piV a) = piV a := by
  rw [piV, ← red0_sigC, sigC_polarSubE]

theorem sigB_aeval_piV (c : Fin 3 → ℂ) (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    sigB c (aeval piV f) = aeval piV f := by
  have : ((sigB c).comp (aeval piV) : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] Rvt m₁ m₂ m₃) = aeval piV := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, aeval_X, sigB_piV]
  exact congrArg (fun F => F f) this

theorem sigB_rnumP (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (c : Fin 3 → ℂ) (l : Fin 3) :
    sigB c (rnumP T Rsp l) = rnumP T Rsp l ∧ sigB c (D0 Rsp) = D0 Rsp := by
  have hd : ∀ l, sigB c (denP Rsp l) = denP Rsp l := fun l => sigB_aeval_piV c _
  have hn : ∀ l, sigB c (numP Rsp l) = numP Rsp l := fun l => sigB_aeval_piV c _
  have hD : sigB c (D0 Rsp) = D0 Rsp := by
    rw [D0, map_prod]; exact Finset.prod_congr rfl fun l _ => hd l
  have hp : sigB c (pP T l) = pP T l := by
    rw [pP, map_sub, map_sum]
    congr 1
    · rw [sigB, aeval_X]
    · exact Finset.sum_congr rfl fun a _ => by rw [map_mul, algHom_C, sigB_piV, MvPolynomial.algebraMap_eq]
  refine ⟨?_, hD⟩
  rw [rnumP, map_add, map_mul, map_mul, map_prod, hD, hp, hn]
  congr 2
  exact Finset.prod_congr rfl fun l _ => hd l

/-- a generic `c` does not kill a given nonzero polynomial -/
theorem exists_sigB_ne {F : Rvt m₁ m₂ m₃} (hF : F ≠ 0) : ∃ c : Fin 3 → ℂ, sigB c F ≠ 0 := by
  obtain ⟨pt, hpt⟩ := exists_ne_zero' hF
  set c : Fin 3 → ℂ :=
    fun l => ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), pt (Sum.inl b) with hc
  refine ⟨c, fun h0 => hpt ?_⟩
  have : ((MvPolynomial.eval pt).comp (sigB c).toRingHom : Rvt m₁ m₂ m₃ →+* ℂ) = MvPolynomial.eval pt := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro o
      rcases o with a | l
      · simp [sigB, hc]
      · simp [sigB]
  have h1 := congrArg (fun G => G F) this
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  rw [← h1, h0, map_zero]

/-- vectors of `Wsp` are killed by `ω` -/
theorem ker_of_Wsp (T : Trio m₁ m₂ m₃) {w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃} (hw : w ∈ Wsp T) :
    (omegaGen T).map (fun y => φ (ι y)) *ᵥ w = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have h0 : (omegaGen T) *ᵥ u = 0 := hu
    funext a
    have := congrFun h0 a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this ⊢
    simp only [Matrix.map_apply, κz_apply, ← map_mul, ← map_sum, this, map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mulVec_smul, hx, smul_zero]

/-- **descent**: a section over `ℂ(z,x)` with the properties of the polar section -/
theorem descent (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hDn : ∀ l, denP Rsp l ≠ 0) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hG : Good T Rsp Y' 1) :
    ∃ (YK : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (N : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃) (D : Rst m₁ m₂ m₃),
      YK ∈ Hgen T ∧ red0 D ≠ 0 ∧
      (∀ a, ι (YK a) * algebraMap _ _ D = algebraMap _ _ (N a)) ∧
      (∀ l, rnumP T Rsp l * red0 D =
        D0 Rsp * red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), N a)) ∧
      Good T Rsp (fun a => ι (YK a)) 1 := by
  classical
  set A := algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) with hA
  have hAinj : Function.Injective A := IsFractionRing.injective _ _
  have hD0 : D0 Rsp ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hDn l
  have hD0K : algK (D0 Rsp) ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD0
  obtain ⟨hW, hreg, hsum⟩ := hG
  choose g Na Da hDa hNa hga using hreg
  set Dc : Rst m₁ m₂ m₃ := ∏ a, Da a with hDc
  set Nc : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃ := fun a => Na a * ∏ b ∈ Finset.univ.erase a, Da b with hNc
  have hrDc : red0 Dc ≠ 0 := by
    rw [hDc, map_prod]; exact Finset.prod_ne_zero_iff.2 fun a _ => hDa a
  have hYc : ∀ a, Y' a * A Dc = A (Nc a) := fun a => by
    rw [hDc, ← Finset.mul_prod_erase Finset.univ Da (Finset.mem_univ a), hNc]
    simp only [map_mul]
    rw [← hNa a]; ring
  -- the kernel relation
  have hker : ∀ a, ∑ b, ι (omegaGen T a b) * A (Nc b) = 0 := by
    intro a
    have h1 := congrFun (ker_of_Wsp T hW) a
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, ← map_mul, ← map_sum] at h1
    have h2 : ∑ b, ι (omegaGen T a b) * Y' b = 0 := (map_eq_zero φ).1 h1
    have h3 := congrArg (· * A Dc) h2
    simp only [zero_mul, Finset.sum_mul] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun b _ => by rw [← hYc b]; ring
  -- the sums
  have hsumc : ∀ l, rnumP T Rsp l * red0 Dc =
      D0 Rsp * red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Nc a) := by
    intro l
    have hrK : algK (red0 Dc) ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hrDc
    have h1 : RegRed (usumE Y' l)
        (algK (red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Nc a)) / algK (red0 Dc)) := by
      refine ⟨_, Dc, hrDc, ?_, by rw [div_mul_cancel₀ _ hrK]⟩
      rw [usumE, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun a _ => hYc a
    have h2 := regRed_unique (hsum l) h1
    rw [mul_one] at h2
    apply IsFractionRing.injective (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)
    rw [map_mul, map_mul]
    change algK (rnumP T Rsp l) * algK (red0 Dc) = algK (D0 Rsp) * algK _
    rw [algK_rnumP T Rsp hDn l, h2]
    field_simp
  obtain ⟨c, hc⟩ := exists_sigB_ne hrDc
  have hrD : red0 (sigC c Dc) ≠ 0 := by rw [red0_sigC]; exact hc
  have hDne : A (sigC c Dc) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro h; exact hrD (by rw [h, map_zero])
  have hbD : backC c Dc ≠ 0 := by
    intro h; apply hDne; rw [← iota_backC hn, h, map_zero]
  set YK : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun a => backC c (Nc a) / backC c Dc with hYK
  have hιY : ∀ a, ι (YK a) * A (sigC c Dc) = A (sigC c (Nc a)) := fun a => by
    rw [hYK]
    simp only [map_div₀, iota_backC hn]
    rw [div_mul_cancel₀ _ hDne]
  have hH : YK ∈ Hgen T := by
    rw [Hgen, LinearMap.mem_ker]
    funext a
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply]
    obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (fun b => omegaGen T a b)
    choose P hP using hq
    have hq0 : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact nonZeroDivisors.coe_ne_zero q
    have hP' : ∀ b, algebraMap _ (Kzx m₁ m₂ m₃) (P b) =
        algebraMap _ (Kzx m₁ m₂ m₃) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) * omegaGen T a b := fun b => by
      rw [hP b, Algebra.smul_def]
    -- polynomial identity
    have h1 : ∑ b, polarSubE (P b) * Nc b = 0 := by
      apply hAinj
      rw [map_sum, map_zero]
      have h2 := congrArg (ι (algebraMap _ (Kzx m₁ m₂ m₃) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) * ·) (hker a)
      simp only [mul_zero, Finset.mul_sum] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, ← ι_alg, hP' b, map_mul]; ring
    have h2 := congrArg (backC c) h1
    rw [map_sum, map_zero] at h2
    simp only [map_mul, backC_polarSubE hn, hP'] at h2
    have h3 : algebraMap _ (Kzx m₁ m₂ m₃) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) *
        ∑ b, omegaGen T a b * backC c (Nc b) = 0 := by
      rw [Finset.mul_sum, ← h2]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h4 := (mul_eq_zero.1 h3).resolve_left hq0
    have h5 : ∑ b, omegaGen T a b * YK b = (∑ b, omegaGen T a b * backC c (Nc b)) / backC c Dc := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by rw [hYK]; ring
    rw [h5, h4, zero_div]
  have hsumD : ∀ l, rnumP T Rsp l * red0 (sigC c Dc) =
      D0 Rsp * red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), sigC c (Nc a)) := by
    intro l
    have := congrArg (sigB c) (hsumc l)
    rw [map_mul, map_mul, (sigB_rnumP T Rsp c l).1, (sigB_rnumP T Rsp c l).2, ← red0_sigC, ← red0_sigC,
      map_sum] at this
    exact this
  refine ⟨YK, fun a => sigC c (Nc a), sigC c Dc, hH, hrD, hιY, hsumD, ?_, fun a => ?_, fun l => ?_⟩
  · have : (fun a => φ (ι (YK a))) = fun a => κz (YK a) := rfl
    rw [this]
    exact Submodule.subset_span ⟨YK, hH, rfl⟩
  · have hrK : algK (red0 (sigC c Dc)) ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hrD
    exact ⟨algK (red0 (sigC c (Nc a))) / algK (red0 (sigC c Dc)), _, sigC c Dc, hrD, hιY a,
      by rw [div_mul_cancel₀ _ hrK]⟩
  · refine ⟨∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), sigC c (Nc a), sigC c Dc, hrD, ?_, ?_⟩
    · rw [usumE, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun a _ => hιY a
    · rw [mul_one]
      have h1 := congrArg algK (hsumD l)
      rw [map_mul, map_mul, algK_rnumP T Rsp hDn l] at h1
      exact mul_left_cancel₀ hD0K (by rw [← h1]; ring)

/-- **the polar polynomial field**: `Y* = d · Y^K` with `Y^K` a section over `ℂ(z,x)` with the properties of the
polar section; for `u ≠ sℓ`, `s · λ_u(Y*) / d` has valuation `< 1` -/
theorem polar_field (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (sℓ : Fin ED.n) (hGP : GraphPolar T Rsp ED sℓ) :
    ∃ (Ys : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (d : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
      (N : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃) (D : Rst m₁ m₂ m₃),
      PolyKernelField T Ys ∧ d ≠ 0 ∧ red0 D ≠ 0 ∧
      (∀ a, polarSubE (Ys a) * D = polarSubE d * N a) ∧
      (∀ l, rnumP T Rsp l * red0 D =
        D0 Rsp * red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), N a)) ∧
      ∀ u, u ≠ sℓ → ∃ μ : Kbar m₁ m₂ m₃,
        ED.lam u (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Ys a)) =
          algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap _ _ d) * μ ∧ val (sΩ * κ μ) < 1 := by
  classical
  have hDn : ∀ l, denP Rsp l ≠ 0 := denP_ne T hn Rsp hR
  obtain ⟨Y', hY'⟩ := polar_section T hn hUT Rsp hR
  obtain ⟨YK, N, D, hH, hrD, hιY, hsumD, hGood⟩ := descent T hn Rsp hDn hY'
  -- the polar index is `sℓ`
  obtain ⟨i, hi⟩ := (polar_cases T hn hUT Rsp hR ED hGood).2 one_ne_zero
  have hsl := hGP (fun a => ι (YK a)) hGood.1 hGood.2.1 1 hGood.2.2
  have his : i = sℓ := by
    by_contra hne
    exact unit_of_cong (val_ψ_unit one_ne_zero) hsl (hi.2.2 sℓ (Ne.symm hne) (hd sℓ))
  subst his
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) YK
  choose Ys hYs using hq
  set d : MvPolynomial (ZX m₁ m₂ m₃) ℂ := Subtype.val q with hdq
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero q
  have hYs' : ∀ a, algebraMap _ (Kzx m₁ m₂ m₃) (Ys a) = algebraMap _ (Kzx m₁ m₂ m₃) d * YK a := fun a => by
    rw [hYs a, Algebra.smul_def]
  have hvec : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Ys a)) = algebraMap _ (Kzx m₁ m₂ m₃) d • YK := by
    funext a; rw [hYs' a]; rfl
  refine ⟨Ys, d, N, D, ?_, hd0, hrD, fun a => ?_, hsumD, fun u hu => ?_⟩
  · rw [PolyKernelField, hvec]; exact (Hgen T).smul_mem _ hH
  · apply IsFractionRing.injective (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)
    rw [map_mul, map_mul, ← ι_alg, ← ι_alg, hYs' a, map_mul, mul_assoc, hιY a]
  · refine ⟨ED.lam u (toBar YK), ?_, ?_⟩
    · have : toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Ys a)) =
          algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap _ _ d) • toBar YK := by
        funext a; simp only [toBar, hYs' a, map_mul, Pi.smul_apply, smul_eq_mul]
      rw [this, map_smul, smul_eq_mul]
    · have e : κ (ED.lam u (toBar YK)) = lamΩ ED u (fun a => φ (ι (YK a))) := by
        rw [← lamΩ_bar]; congr 1; funext a; rw [toBar, κ_alg]
      rw [e]
      exact hi.2.2 u hu (hd u)

end S3.GPt.PolarId
