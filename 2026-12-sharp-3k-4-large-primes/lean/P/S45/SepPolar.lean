import P.S3.PolarCorrected
import P.S45.TangentE

/-!
# S45/SepPolar — `S45.PolarE` from the polar pair in section 3's chart (`S3.PolarAt`, conclusion (ii))

The polar statement's owner (`S3.PolarAtGap`, conclusion `S3.PolarAt`) works in the chart
`x_a = (π v)_a + s t_l e_l(a)`, `π v = v − u_l(v) e_l` (`Circle.polarSubE`, `P/S3/PolarCorrected.lean`, copied unchanged
); `PolarE` uses `x_a = (E y)_a + s t_l e_l(a)`, `E y = y − (list means)`
(`S45.polarSubE`). Both parametrize `E`. With the invertible linear change `v = Bop y`,
`Bop y = y + u_l(y) e_l − u_l(y)/n_l` (inverse `Aop`), one has `π(Bop y) = E y`, so the algebra automorphism
`ψ : v ↦ Bop y` of `ℂ[s, v, t]` carries one substitution to the other (`psi_polarSubE`), fixes `s` and the `t`, and
commutes with the reduction at `s = 0` (`red0_psi`).

* `PolarIIAt T Rsp 𝒰` — conclusion (ii) of `S3.PolarAt T Rsp 𝒰` with `RegSecE`, `usumE`, `polarFields` unfolded
  (in a tree with `P/S3/PolarStrong.lean`: `S3.PolarAt T Rsp 𝒰 → PolarIIAt T Rsp 𝒰` is
  `fun ⟨_, Y', hY', g, hg, hs, _⟩ => ⟨Y', hY', g, hg, hs⟩`).
* `PolarEBody 𝒰` — the body of `S45.PolarE` after `PosPlaneAt …` (`polarE_iff`); `QPolarE ED Δ` is
  `PolarEBody (quarterU ED Δ)`.
* **`polarEBody_of_II`**: `PolarIIAt T Rsp 𝒰 → PolarEBody 𝒰`, for every `𝒰`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-! ### The change of chart on vectors -/

section Lin

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- the list sum `u_l` -/
def uS (l : Fin 3) (y : Idx m₁ m₂ m₃ → B) : B :=
  ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), y b

/-- `e_l(a)` in `B` -/
def eB (l : Fin 3) (a : Idx m₁ m₂ m₃) : B := algebraMap ℂ B (eVec l a)

/-- `1/n_l` in `B` -/
def nInv (m₁ m₂ m₃ : ℕ) (l : Fin 3) : B := algebraMap ℂ B (PA.lcard m₁ m₂ m₃ l)⁻¹

/-- `A y = y − u_l(y) e_l + u_l(y)/n_l` -/
def Aop (y : Idx m₁ m₂ m₃ → B) : Idx m₁ m₂ m₃ → B := fun a =>
  y a - uS (listOf a) y * eB (listOf a) a + nInv m₁ m₂ m₃ (listOf a) * uS (listOf a) y

/-- `B y = y + u_l(y) e_l − u_l(y)/n_l` -/
def Bop (y : Idx m₁ m₂ m₃ → B) : Idx m₁ m₂ m₃ → B := fun a =>
  y a + uS (listOf a) y * eB (listOf a) a - nInv m₁ m₂ m₃ (listOf a) * uS (listOf a) y

theorem sum_eVec (l : Fin 3) (h : ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), eVec l b = 1 := by
  classical
  obtain ⟨a, rfl⟩ := h
  rw [Finset.sum_filter]
  rcases a with i | j | k
  · have hm : 0 < m₁ := Fin.pos i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [listOf, eVec, if_true, Fin.isValue]
    simp [Finset.sum_ite_eq', Fin.ext_iff]
    rw [Finset.card_eq_one]
    exact ⟨⟨0, hm⟩, by ext x; simp [Fin.ext_iff]⟩
  · have hm : 0 < m₂ := Fin.pos j
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [listOf, eVec, Fin.isValue]
    simp [Fin.ext_iff]
    rw [Finset.card_eq_one]
    exact ⟨⟨0, hm⟩, by ext x; simp [Fin.ext_iff]⟩
  · have hm : 0 < m₃ := Fin.pos k
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [listOf, eVec, Fin.isValue]
    simp [Fin.ext_iff]
    rw [Finset.card_eq_one]
    exact ⟨⟨0, hm⟩, by ext x; simp [Fin.ext_iff]⟩

theorem uS_lin (l : Fin 3) (y : Idx m₁ m₂ m₃ → B) (κ : B) :
    uS l (fun a => y a + κ * (uS (listOf a) y * eB (listOf a) a - nInv m₁ m₂ m₃ (listOf a) * uS (listOf a) y)) =
      uS l y := by
  classical
  set F := Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l)
  show ∑ b ∈ F, (y b + κ * (uS (listOf b) y * eB (listOf b) b -
    nInv m₁ m₂ m₃ (listOf b) * uS (listOf b) y)) = ∑ b ∈ F, y b
  have e : ∀ b ∈ F, y b + κ * (uS (listOf b) y * eB (listOf b) b - nInv m₁ m₂ m₃ (listOf b) * uS (listOf b) y) =
      y b + κ * (uS l y * eB l b - nInv m₁ m₂ m₃ l * uS l y) := fun b hb => by
    rw [(Finset.mem_filter.1 hb).2]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  by_cases h : ∃ a : Idx m₁ m₂ m₃, listOf a = l
  · have h1 : ∑ b ∈ F, (eB l b : B) = 1 := by
      simp only [eB, F, ← map_sum, sum_eVec l h, map_one]
    have hc : (F.card : ℂ) ≠ 0 := by
      obtain ⟨a, ha⟩ := h
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩)
    have h2 : (F.card : B) * nInv m₁ m₂ m₃ l = 1 := by
      simp only [nInv, PA.lcard]
      rw [← map_natCast (algebraMap ℂ B), ← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [h1, mul_one, ← mul_assoc, h2, one_mul, sub_self, mul_zero, add_zero]
  · push_neg at h
    have hF : F = ∅ := Finset.filter_eq_empty_iff.2 fun b _ => h b
    simp [hF]

theorem Aop_eq (y : Idx m₁ m₂ m₃ → B) : Aop y = fun a => y a + (-1) * (uS (listOf a) y * eB (listOf a) a -
    nInv m₁ m₂ m₃ (listOf a) * uS (listOf a) y) := by
  funext a; simp only [Aop]; ring

theorem Bop_eq (y : Idx m₁ m₂ m₃ → B) : Bop y = fun a => y a + 1 * (uS (listOf a) y * eB (listOf a) a -
    nInv m₁ m₂ m₃ (listOf a) * uS (listOf a) y) := by
  funext a; simp only [Bop]; ring

theorem uS_Aop (l : Fin 3) (y : Idx m₁ m₂ m₃ → B) : uS l (Aop y) = uS l y := by
  rw [Aop_eq, uS_lin]

theorem uS_Bop (l : Fin 3) (y : Idx m₁ m₂ m₃ → B) : uS l (Bop y) = uS l y := by
  rw [Bop_eq, uS_lin]

theorem Aop_Bop (y : Idx m₁ m₂ m₃ → B) : Aop (Bop y) = y := by
  funext a; simp only [Aop, uS_Bop]; simp only [Bop]; ring

theorem Bop_Aop (y : Idx m₁ m₂ m₃ → B) : Bop (Aop y) = y := by
  funext a; simp only [Bop, uS_Aop]; simp only [Aop]; ring

/-- `π (B y) = E y` -/
theorem Bop_sub (y : Idx m₁ m₂ m₃ → B) (a : Idx m₁ m₂ m₃) :
    Bop y a - uS (listOf a) y * eB (listOf a) a = PA.Eop y a := by
  simp only [Bop, PA.Eop, PA.Sop, Pi.sub_apply, Algebra.smul_def, nInv, uS]
  ring

variable {B' : Type*} [CommRing B'] [Algebra ℂ B']

theorem map_uS (f : B →ₐ[ℂ] B') (l : Fin 3) (y : Idx m₁ m₂ m₃ → B) :
    f (uS l y) = uS l (fun a => f (y a)) := by simp [uS, map_sum]

theorem map_eB (f : B →ₐ[ℂ] B') (l : Fin 3) (a : Idx m₁ m₂ m₃) : f (eB l a) = eB l a := by
  simp [eB]

theorem map_nInv (f : B →ₐ[ℂ] B') (l : Fin 3) : f (nInv m₁ m₂ m₃ l) = nInv m₁ m₂ m₃ l := by
  simp [nInv]

theorem map_Aop (f : B →ₐ[ℂ] B') (y : Idx m₁ m₂ m₃ → B) (a : Idx m₁ m₂ m₃) :
    f (Aop y a) = Aop (fun b => f (y b)) a := by
  simp only [Aop, map_add, map_sub, map_mul, map_uS, map_eB, map_nInv]

theorem map_Bop (f : B →ₐ[ℂ] B') (y : Idx m₁ m₂ m₃ → B) (a : Idx m₁ m₂ m₃) :
    f (Bop y a) = Bop (fun b => f (y b)) a := by
  simp only [Bop, map_add, map_sub, map_mul, map_uS, map_eB, map_nInv]

end Lin

/-! ### The automorphisms -/

/-- the variables `v` of `ℂ[s, v, t]` -/
def yS : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ := fun c => X (some (Sum.inl c))

/-- the variables `v` of `ℂ[v, t]` -/
def yT : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun c => X (Sum.inl c)

/-- the variables of `ℂ[v]` -/
def yI : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun c => X c

/-- `v ↦ op v` on `ℂ[s, v, t]` -/
def subS (op : (Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ) → Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    MvPolynomial (SV m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (SV m₁ m₂ m₃) ℂ :=
  aeval fun o => match o with
    | none => X none
    | some (Sum.inl b) => op yS b
    | some (Sum.inr l) => X (some (Sum.inr l))

/-- `v ↦ op v` on `ℂ[v, t]` -/
def subT (op : (Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) →
      Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ :=
  aeval fun o => match o with
    | Sum.inl b => op yT b
    | Sum.inr l => X (Sum.inr l)

/-- `v ↦ op v` on `ℂ[v]` -/
def subI (op : (Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) → Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval fun b => op yI b

theorem subS_yS (op) (b : Idx m₁ m₂ m₃) : subS op (yS b) = op yS b := by simp [subS, yS]
theorem subT_yT (op) (b : Idx m₁ m₂ m₃) : subT op (yT b) = op yT b := by simp [subT, yT]
theorem subI_yI (op) (b : Idx m₁ m₂ m₃) : subI op (yI b) = op yI b := by simp [subI, yI]

theorem subS_BA : (subS Bop).comp (subS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Aop) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun o => ?_
  rcases o with _ | b | l
  · simp [subS]
  · show subS Bop (subS Aop (yS b)) = yS b
    rw [subS_yS, map_Aop]
    simp only [subS_yS]
    exact congrFun (Aop_Bop yS) b
  · simp [subS]

theorem subS_AB : (subS Aop).comp (subS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Bop) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun o => ?_
  rcases o with _ | b | l
  · simp [subS]
  · show subS Aop (subS Bop (yS b)) = yS b
    rw [subS_yS, map_Bop]
    simp only [subS_yS]
    exact congrFun (Bop_Aop yS) b
  · simp [subS]

theorem subT_BA : (subT Bop).comp (subT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Aop) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun o => ?_
  rcases o with b | l
  · show subT Bop (subT Aop (yT b)) = yT b
    rw [subT_yT, map_Aop]
    simp only [subT_yT]
    exact congrFun (Aop_Bop yT) b
  · simp [subT]

theorem subT_AB : (subT Aop).comp (subT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Bop) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun o => ?_
  rcases o with b | l
  · show subT Aop (subT Bop (yT b)) = yT b
    rw [subT_yT, map_Bop]
    simp only [subT_yT]
    exact congrFun (Bop_Aop yT) b
  · simp [subT]

/-- `ψ : v ↦ B v` on `ℂ[s, v, t]` -/
def psiS : MvPolynomial (SV m₁ m₂ m₃) ℂ ≃ₐ[ℂ] MvPolynomial (SV m₁ m₂ m₃) ℂ :=
  AlgEquiv.ofAlgHom (subS Bop) (subS Aop) subS_BA subS_AB

/-- `ψ₀ : v ↦ B v` on `ℂ[v, t]` -/
def psiT : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ :=
  AlgEquiv.ofAlgHom (subT Bop) (subT Aop) subT_BA subT_AB

theorem psiS_apply (f : MvPolynomial (SV m₁ m₂ m₃) ℂ) : psiS f = subS Bop f := rfl
theorem psiT_apply (f : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) : psiT f = subT Bop f := rfl

/-- **reduction at `s = 0` commutes with `ψ`** -/
theorem red0_psi (f : MvPolynomial (SV m₁ m₂ m₃) ℂ) : red0 (psiS f) = psiT (red0 f) := by
  rw [psiS_apply, psiT_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun o => ?_)) f
  rcases o with _ | b | l
  · simp [subS, red0]
  · show red0 (subS Bop (yS b)) = subT Bop (red0 (yS b))
    rw [subS_yS, map_Bop]
    have : red0 (yS b) = yT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) b := by simp [red0, yS, yT]
    rw [this, subT_yT]
    congr 1; funext c; simp [red0, yS, yT]
  · simp [subS, subT, red0]

/-- `ψ₀` on polynomials in `v` only -/
theorem psiT_rename (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    psiT (rename Sum.inl f) = rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (subI Bop f) := by
  rw [psiT_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun b => ?_)) f
  show subT Bop (rename Sum.inl (yI b)) = rename Sum.inl (subI Bop (yI b))
  rw [subI_yI, map_Bop]
  have : rename Sum.inl (yI b) = yT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) b := by simp [yI, yT]
  rw [this, subT_yT]
  congr 1; funext c; simp [yI, yT]

/-- **`ψ` carries section 3's chart to the chart** -/
theorem psi_polarSubE (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    psiS (_root_.Circle.polarSubE f) = Circle.S45.polarSubE f := by
  rw [psiS_apply, ← AlgHom.comp_apply]
  refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun o => ?_)) f
  rcases o with _ | a
  · simp [_root_.Circle.polarSubE, Circle.S45.polarSubE, subS]
  · simp only [AlgHom.comp_apply, _root_.Circle.polarSubE, Circle.S45.polarSubE, aeval_X]
    rw [map_add, map_mul, map_sub, map_mul, map_sum]
    have h1 : subS Bop (X (some (Sum.inl a)) : MvPolynomial (SV m₁ m₂ m₃) ℂ) = Bop yS a := subS_yS Bop a
    have h2 : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
        subS Bop (X (some (Sum.inl b)) : MvPolynomial (SV m₁ m₂ m₃) ℂ) = uS (listOf a) yS := by
      rw [show (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
          subS Bop (X (some (Sum.inl b)) : MvPolynomial (SV m₁ m₂ m₃) ℂ)) = uS (listOf a) (Bop yS) from
        Finset.sum_congr rfl fun b _ => subS_yS Bop b, uS_Bop]
    have h3 : rename some (PA.Eop PA.yv a) = PA.Eop (yS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) a := by
      have := congrFun (PA.Eop_map (rename (R := ℂ) (some : Idx m₁ m₂ m₃ ⊕ Fin 3 → SV m₁ m₂ m₃)) PA.yv) a
      rw [this]; congr 1; funext c; simp [PA.yv, yS]
    rw [h1, h2, h3, ← Bop_sub]
    simp [subS, eB]
    ring

/-! ### Fraction fields -/

/-- `ψ` on `ℂ(s, v, t)` -/
def PsiS : Kst m₁ m₂ m₃ ≃+* Kst m₁ m₂ m₃ :=
  IsFractionRing.ringEquivOfRingEquiv (psiS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingEquiv

/-- `ψ₀` on `ℂ(v, t)` -/
def PsiT : Kvt m₁ m₂ m₃ ≃+* Kvt m₁ m₂ m₃ :=
  IsFractionRing.ringEquivOfRingEquiv (psiT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingEquiv

theorem PsiS_alg (f : MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    PsiS (algebraMap _ (Kst m₁ m₂ m₃) f) = algebraMap _ (Kst m₁ m₂ m₃) (psiS f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

theorem PsiT_alg (f : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) :
    PsiT (algebraMap _ (Kvt m₁ m₂ m₃) f) = algebraMap _ (Kvt m₁ m₂ m₃) (psiT f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

theorem algT_ne {f : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ} (hf : f ≠ 0) :
    algebraMap _ (Kvt m₁ m₂ m₃) f ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hf

theorem rename_inl_ne {f : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hf : f ≠ 0) :
    rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) f ≠ 0 :=
  fun h => hf (rename_injective _ Sum.inl_injective (by rw [h, map_zero]))

/-! ### The response after the change of chart -/

/-- `v_a ↦ (π v)_a` in `ℂ[v]` -/
def vv₁ (a : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  X a - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X b) * C (eVec (listOf a) a)

set_option maxHeartbeats 2000000 in
/-- **`ψ₀(t_l + α_l(π v) − …) = t_l + γ_l/δ_l`**, `γ_l, δ_l ∈ ℂ[v]` -/
theorem resp_form (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) :
    ∃ δ γ : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ, (∀ l, δ l ≠ 0) ∧ ∀ l,
      PsiT (rRespE T Rsp l) * algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)
          (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (δ l)) =
        algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)
          (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (δ l) * X (Sum.inr l) +
            rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (γ l)) := by
  classical
  set alg := algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)
  have hPa : ∀ f, PsiT (alg f) = alg (psiT f) := fun f => PsiT_alg f
  have hvv : ∀ a, (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
      X (Sum.inl b)) * C (eVec (listOf a) a) : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) =
      rename Sum.inl (vv₁ a) := fun a => by simp [vv₁, map_sum]
  have haev : ∀ p : MvPolynomial (Idx m₁ m₂ m₃) ℂ, aeval (fun a =>
      (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
        X (Sum.inl b)) * C (eVec (listOf a) a) : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ)) p =
      rename Sum.inl (aeval vv₁ p) := fun p => by
    rw [funext hvv, aeval_hom']
  set P : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => subI Bop (aeval vv₁ (Rsp.num l))
  set Q : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => subI Bop (aeval vv₁ (Rsp.den l))
  set V : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun a => subI Bop (vv₁ a)
  refine ⟨fun l => if Q l = 0 then 1 else Q l, fun l => (if Q l = 0 then 0 else P l) -
    (if Q l = 0 then 1 else Q l) * ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      C ((T.startOf a : ℝ) : ℂ) * V a, fun l => by show (if Q l = 0 then 1 else Q l) ≠ 0; split_ifs with h; exacts [one_ne_zero, h], fun l => ?_⟩
  have hR0 : rRespE T Rsp l = alg (X (Sum.inr l)) + alg (rename Sum.inl (aeval vv₁ (Rsp.num l))) /
      alg (rename Sum.inl (aeval vv₁ (Rsp.den l))) -
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        alg (C ((T.startOf a : ℝ) : ℂ)) * alg (rename Sum.inl (vv₁ a)) := by
    dsimp only [rRespE]
    rw [haev, haev]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hvv a]
  have hX : psiT (X (Sum.inr l) : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) = X (Sum.inr l) := by
    simp [psiT_apply, subT]
  have hC : ∀ c : ℂ, psiT (C c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) = C c := fun c => by
    simp [psiT_apply, subT]
  have hR : PsiT (rRespE T Rsp l) = alg (X (Sum.inr l)) + alg (rename Sum.inl (P l)) / alg (rename Sum.inl (Q l)) -
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        alg (C ((T.startOf a : ℝ) : ℂ)) * alg (rename Sum.inl (V a)) := by
    rw [hR0, PsiT.map_sub, PsiT.map_add, map_div₀ PsiT, map_sum PsiT, hPa, hPa, hPa, hX, psiT_rename, psiT_rename]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PsiT.map_mul, hPa, hPa, hC, psiT_rename]
  rw [hR]
  by_cases hq : Q l = 0
  · simp only [hq, if_true, map_zero, div_zero, add_zero, map_one, one_mul, zero_sub, map_neg, map_sum,
      map_mul, mul_one, map_add, rename_C]
    ring
  · have hq' : alg (rename Sum.inl (Q l)) ≠ 0 := algT_ne (rename_inl_ne hq)
    simp only [hq, if_false, map_add, map_sub, map_mul, map_sum, rename_C]
    field_simp
    ring

/-! ### The adapter -/

/-- conclusion (ii) of `S3.PolarAt T Rsp 𝒰`, unfolded -/
def PolarIIAt (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∃ Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃,
    (Y' ∈ Submodule.span (Kst m₁ m₂ m₃)
        {Y' | ∃ Y, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 ∧ Y' = subVecE Y} ∧
      ∀ a, ∃ g, RegRed (Y' a) g) ∧
    ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ ∀ l, RegRed
      (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Y' a) (rRespE T Rsp l * g)

/-- the body of `S45.PolarE` (after `PosPlaneAt …`) at a subspace `𝒰` -/
def PolarEBody (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∃ (k : ℕ) (Yj : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    (∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yj j a)) ∈ 𝒰) ∧
    ∃ (φ : Fin k → Kst m₁ m₂ m₃) (W : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ),
      (∀ a, algebraMap _ (Kst m₁ m₂ m₃) (W a) =
        ∑ j, φ j * algebraMap _ (Kst m₁ m₂ m₃) (Circle.S45.polarSubE (Yj j a))) ∧
      ∃ (G : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (δ : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
        (γ : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ), G ≠ 0 ∧ δ ≠ 0 ∧
        ∀ l, rename Sum.inl δ *
            ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), red0 (W a) =
          (rename Sum.inl δ * X (Sum.inr l) + rename Sum.inl (γ l)) * G

theorem polarE_iff {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} :
    PolarE MM S3 ED Δ ↔ ∃ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 ∧ PolarEBody 𝒰 := Iff.rfl

/-- **the adapter**: conclusion (ii) of the polar pair in section 3's chart gives the body of `PolarE` -/
theorem polarEBody_of_II (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (h : PolarIIAt T Rsp 𝒰) :
    PolarEBody 𝒰 := by
  classical
  have hPS : ∀ f, PsiS ((algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) f) = (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (psiS f) := fun f => PsiS_alg f
  have hPT : ∀ f, PsiT ((algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) f) = (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (psiT f) := fun f => PsiT_alg f
  obtain ⟨Y', ⟨hspan, hreg⟩, g, hg0, hRR⟩ := h
  obtain ⟨k, c, f, hsum⟩ := Submodule.mem_span_set'.1 hspan
  choose Yj hYj hYjeq using fun j => (f j).2
  have hY'a : ∀ a, Y' a = ∑ j, c j * (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (_root_.Circle.polarSubE (Yj j a)) := by
    intro a
    rw [← hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hYjeq j]
    rfl
  choose ga hga using hreg
  choose Na Da hDa hNa _hr using hga
  set D := ∏ a, Da a
  have hD0 : red0 D ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun a _ => hDa a
  set M : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ := fun a => Na a * ∏ b ∈ Finset.univ.erase a, Da b
  have hM : ∀ a, Y' a * (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) D = (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (M a) := by
    intro a
    simp only [D, M]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, ← mul_assoc, hNa a, ← map_mul]
  choose Nl Dl hDl hNl hgl using hRR
  obtain ⟨δl, γl, hδl, hresp⟩ := resp_form T Rsp
  set δ := ∏ l, δl l
  set γ' : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => γl l * ∏ l' ∈ Finset.univ.erase l, δl l'
  have hδ0 : δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hδl l
  have hresp' : ∀ l, PsiT (rRespE T Rsp l) * (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (rename Sum.inl δ) =
      (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (rename Sum.inl δ * X (Sum.inr l) + rename Sum.inl (γ' l)) := by
    intro l
    have e : δ = δl l * ∏ l' ∈ Finset.univ.erase l, δl l' := (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
    have h1 := congrArg (· * (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (rename Sum.inl (∏ l' ∈ Finset.univ.erase l, δl l'))) (hresp l)
    rw [e]
    simp only [γ', map_mul, map_add] at h1 ⊢
    rw [← mul_assoc, h1]
    ring
  set H : Kvt m₁ m₂ m₃ := (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (psiT (red0 D)) * PsiT g
  have hH : H ≠ 0 := mul_ne_zero (algT_ne fun h0 => hD0 (psiT.injective (by rw [h0, map_zero])))
    ((map_ne_zero PsiT).2 hg0)
  obtain ⟨A, Bd, hBd, hAB⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) H
  have hBd0 : Bd ≠ 0 := nonZeroDivisors.ne_zero hBd
  have hA0 : A ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hAB; exact hH hAB.symm
  refine ⟨k, Yj, hYj, fun j => (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (rename some Bd) * (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (psiS D) * PsiS (c j),
    fun a => rename some Bd * psiS (M a), fun a => ?_, A, δ, γ', hA0, hδ0, fun l => ?_⟩
  · rw [map_mul, ← hPS, ← hM a, PsiS.map_mul, hPS, hY'a a, map_sum PsiS, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PsiS.map_mul, hPS, psi_polarSubE]
    ring
  · have e1 : (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), M a) * Dl l = D * Nl l := by
      apply IsFractionRing.injective (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)
      rw [map_mul, map_mul, map_sum, ← hNl l, Finset.sum_mul]
      simp only [← hM]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have e2 : (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), red0 (psiS (M a))) *
        psiT (red0 (Dl l)) = psiT (red0 D) * psiT (red0 (Nl l)) := by
      have := congrArg (fun p => red0 (psiS p)) e1
      simpa only [map_mul, map_sum, red0_psi] using this
    have hgl' : PsiT (rRespE T Rsp l) * PsiT g * (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (psiT (red0 (Dl l))) = (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (psiT (red0 (Nl l))) := by
      have := congrArg PsiT (hgl l)
      simpa only [map_mul, hPT] using this
    have hDl' : (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (psiT (red0 (Dl l))) ≠ 0 :=
      algT_ne fun h0 => hDl l (psiT.injective (by rw [h0, map_zero]))
    have e3 : (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), red0 (psiS (M a))) =
        H * PsiT (rRespE T Rsp l) := by
      apply mul_right_cancel₀ hDl'
      rw [← map_mul, e2, map_mul, ← hgl']
      simp only [H]
      ring
    apply IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)
    have hred : ∀ a, red0 (rename some Bd * psiS (M a)) = Bd * red0 (psiS (M a)) := fun a => by
      rw [map_mul, red0_rename]
    rw [Finset.sum_congr rfl fun a _ => hred a, ← Finset.mul_sum, map_mul, map_mul, map_mul, e3, ← hresp' l,
      ← hAB]
    have hB' : (algebraMap (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (Kvt m₁ m₂ m₃)) Bd ≠ 0 := algT_ne hBd0
    field_simp

/-- `PolarE` from the polar pair (ii) at one positive plane -/
theorem polarE_of_II {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (h : ∃ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 ∧ PolarIIAt MM.T S3.Rsp 𝒰) :
    PolarE MM S3 ED Δ := by
  obtain ⟨𝒰, h1, h2⟩ := h
  exact ⟨𝒰, h1, polarEBody_of_II _ _ _ h2⟩

/-- **`PolarE` from the polar pair at the gap twists** (`S3.PolarAtGap`'s frame, with its premise `IK.QInt MM.T Q`
abstracted as `QI Q`, and a common denominator `D` with `D ∣ Q → QI Q`, as `S3.qint_of_denom` provides) for the
parameters `dF`, `L`, `q₀` of the positive active orbit -/
theorem polarE_of_gap {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ) (QI : ℕ → Prop)
    (hQI : ∃ D : ℕ, 0 < D ∧ ∀ Q, D ∣ Q → QI Q)
    (hgap : ∀ dF L q₀ : ℕ, ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
      ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → QI Q → ∀ k : ℕ, η * Q ≤ k →
        MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
          MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k →
        MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ →
        PolarIIAt MM.T S3.Rsp (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k)) :
    PolarE MM S3 ED Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq₀, -, -, hQ⟩ := hΔ
  obtain ⟨D, hD, hDQ⟩ := hQI
  obtain ⟨Q₁, hQ₁⟩ := hgap dF L q₀ η hη
  set Q := q₀ * D * (Q₀ + Q₁ + 1)
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hD) (Nat.succ_pos _)
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hle : Q₀ + Q₁ + 1 ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hq₀ hD)
  have hadm : Admissible q₀ Q := ⟨hQpos, ⟨D * (Q₀ + Q₁ + 1), by simp only [Q]; ring⟩⟩
  obtain ⟨k, hk, hgapk, hne, hH, hact, -⟩ := hQ Q (by omega) hadm
  refine polarE_of_II ⟨_, ⟨dF, L, q₀, Q, k, η, inferInstance, hη, hq₀, hadm, hk, rfl, hgapk, hne, hH, hact⟩,
    hQ₁ Q (by omega) hadm (hDQ Q ⟨q₀ * (Q₀ + Q₁ + 1), by simp only [Q]; ring⟩) k hk hgapk hne⟩

end Sep

end S45

end Circle
