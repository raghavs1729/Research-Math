import P.S3.PolarIICut

/-!
# S45/Y0Spec — a rational kernel field with the polar residue `g₀ ≠ 0` (item 5.1 of the `PolarPairVal0TN` plan)

The chart `polarSubE` (`z = 1 + s`, `x_a = (πv)_a + s t_l e_l(a)`, `πv = v − u_l(v) e_l`) sees `v` only through `πv`,
so `ℂ(s,v,t) = ι(ℂ(z,x))(u_1(v), u_2(v), u_3(v))`. Specializing `u_l(v) ↦ c_l` (`sigC c`: `v ↦ πv + c e`, a
`ℂ[s]`-algebra map fixing `polarSubE`, compatible with the reduction `s = 0` through `sigB c` on `ℂ[v,t]`, which
fixes `πv` and `t`, hence `rRespE`) and pulling back along `backC c` (`ι ∘ backC c = sigC c`) turns a regular section
`Σ β_i subVecE(Y_i)` of a subspace `𝒰` with residue `g ≠ 0` into `Y₀ = Σ backC(β_i) Y_i ∈ 𝒰` (a `ℂ(z,x)`-vector) whose
image `ι ∘ Y₀` is again a regular section, with residue `sigB(g) ≠ 0`, for a generic `c` (finitely many nonzero
polynomials must not be killed; `exists_sigC_ne`). Source: `lem:w2-polar` (a), w2-a6.tex l.856–876 ("`(v,t)`
generic"); the specialization is the paper's genericity of `v`.

Main result: **`exists_Y0`**.
-/

open MvPolynomial Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle

namespace S45

namespace Y0

/-! ## transport of fractions along a ring endomorphism -/

section rel

variable {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  (f : A →+* A)

/-- `y` is the image of `x` under `f` (on a representation whose denominator survives) -/
def Rel (x y : K) : Prop :=
  ∃ p q : A, f q ≠ 0 ∧ x * algebraMap A K q = algebraMap A K p ∧ y * algebraMap A K (f q) = algebraMap A K (f p)

variable {f}

theorem alg_ne {q : A} (h : q ≠ 0) : algebraMap A K q ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 h

theorem rel_alg (p : A) : Rel f (algebraMap A K p) (algebraMap A K (f p)) :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one], by rw [map_one, map_one, mul_one]⟩

theorem rel_fix {p : A} (hp : f p = p) : Rel f (algebraMap A K p) (algebraMap A K p) := by
  have := rel_alg (K := K) (f := f) p
  rwa [hp] at this

theorem rel_add {x y x' y' : K} (h : Rel f x y) (h' : Rel f x' y') : Rel f (x + x') (y + y') := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have hq0' : q' ≠ 0 := fun h => hq' (by rw [h, map_zero])
  refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← e1, ← e1']; ring
  · simp only [map_mul, map_add]; rw [← e2, ← e2']; ring

theorem rel_mul {x y x' y' : K} (h : Rel f x y) (h' : Rel f x' y') : Rel f (x * x') (y * y') := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  refine ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_mul, map_mul, ← e1, ← e1']; ring
  · rw [map_mul, map_mul, map_mul, map_mul, ← e2, ← e2']; ring

theorem rel_neg {x y : K} (h : Rel f x y) : Rel f (-x) (-y) := by
  have := rel_mul (rel_alg (K := K) (f := f) (-1)) h
  simpa [map_neg, map_one] using this

theorem rel_sub {x y x' y' : K} (h : Rel f x y) (h' : Rel f x' y') : Rel f (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact rel_add h (rel_neg h')

theorem rel_zero : Rel f (0 : K) 0 := by
  have := rel_alg (K := K) (f := f) 0
  simpa using this

theorem rel_sum {ι : Type*} (s : Finset ι) {x y : ι → K} (h : ∀ i ∈ s, Rel f (x i) (y i)) :
    Rel f (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rel_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact rel_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem rel_div_alg {a d : A} (hd : d = 0 ∨ f d ≠ 0) :
    Rel f (algebraMap A K a / algebraMap A K d) (algebraMap A K (f a) / algebraMap A K (f d)) := by
  rcases hd with hd | hd
  · subst hd; simpa using rel_zero
  · refine ⟨a, d, hd, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (alg_ne fun h => hd (by rw [h, map_zero]))]
    · rw [div_mul_cancel₀ _ (alg_ne hd)]

theorem rel_unique {x y y' : K} (h : Rel f x y) (h' : Rel f x y') : y = y' := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  have hpq : p * q' = p' * q := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, ← e1, ← e1']; ring
  have hf := congrArg f hpq
  rw [map_mul, map_mul] at hf
  have h1 : y = algebraMap A K (f p) / algebraMap A K (f q) := by rw [← e2, mul_div_cancel_right₀ _ (alg_ne hq)]
  have h2 : y' = algebraMap A K (f p') / algebraMap A K (f q') := by
    rw [← e2', mul_div_cancel_right₀ _ (alg_ne hq')]
  rw [h1, h2, div_eq_div_iff (alg_ne hq) (alg_ne hq')]
  have := congrArg (algebraMap A K) hf
  rwa [map_mul, map_mul] at this

end rel

/-! ## the specialization `u_l(v) ↦ c_l` -/

open S3.PV

variable {m₁ m₂ m₃ : ℕ}

local notation "Rs" => Rst m₁ m₂ m₃
local notation "Rv" => Rvt m₁ m₂ m₃

/-- `u_l(v)` in `ℂ[s,v,t]` -/
def uS (l : Fin 3) : Rs := ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), X (some (Sum.inl b))

/-- `u_l(v)` in `ℂ[v,t]` -/
def uV (l : Fin 3) : Rv := ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), X (Sum.inl b)

/-- `v ↦ πv + c e` on `ℂ[s,v,t]` -/
def sigC (c : Fin 3 → ℂ) : Rs →ₐ[ℂ] Rs :=
  aeval fun o => match o with
    | none => X none
    | some (Sum.inl a) => X (some (Sum.inl a)) - (uS (listOf a) - C (c (listOf a))) * C (eVec (listOf a) a)
    | some (Sum.inr l) => X (some (Sum.inr l))

/-- `v ↦ πv + c e` on `ℂ[v,t]` -/
def sigB (c : Fin 3 → ℂ) : Rv →ₐ[ℂ] Rv :=
  aeval fun o => match o with
    | Sum.inl a => X (Sum.inl a) - (uV (listOf a) - C (c (listOf a))) * C (eVec (listOf a) a)
    | Sum.inr l => X (Sum.inr l)

theorem sum_eVec_C {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) {R : Type*} [CommRing R] [Algebra ℂ R] :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), algebraMap ℂ R (eVec l b) = 1 := by
  rw [← map_sum, S3.sum_eVec ha₀, map_one]

theorem uS_sigC (c : Fin 3 → ℂ) {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    sigC c (uS l : Rst m₁ m₂ m₃) = C (c l) := by
  rw [uS, map_sum]
  have : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), sigC c (X (some (Sum.inl b))) =
      X (some (Sum.inl b)) - (uS l - C (c l)) * C (eVec l b) := by
    intro b hb
    rw [(Finset.mem_filter.1 hb).2.symm]
    simp only [sigC, aeval_X]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← uS]
  have h1 := sum_eVec_C (R := Rs) ha₀
  simp only [MvPolynomial.algebraMap_eq] at h1
  rw [h1]; ring

theorem uV_sigB (c : Fin 3 → ℂ) {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    sigB c (uV l : Rvt m₁ m₂ m₃) = C (c l) := by
  rw [uV, map_sum]
  have : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), sigB c (X (Sum.inl b)) =
      X (Sum.inl b) - (uV l - C (c l)) * C (eVec l b) := by
    intro b hb
    rw [(Finset.mem_filter.1 hb).2.symm]
    simp only [sigB, aeval_X]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← uV]
  have h1 := sum_eVec_C (R := Rv) ha₀
  simp only [MvPolynomial.algebraMap_eq] at h1
  rw [h1]; ring

/-- `sigC` fixes the chart -/
theorem sigC_polarSubE (c : Fin 3 → ℂ) (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    sigC c (polarSubE p) = polarSubE p := by
  have : ((sigC c).comp polarSubE : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Rs) = polarSubE := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [polarSubE, sigC]
    · simp only [AlgHom.comp_apply, polarSubE, aeval_X, map_add, map_mul, map_sub]
      have hu : sigC c (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
          X (some (Sum.inl b))) = C (c (listOf a)) := uS_sigC c (a₀ := a) rfl
      rw [hu]
      simp only [sigC, aeval_X, algHom_C, MvPolynomial.algebraMap_eq]
      rw [← uS]; ring
  exact congrArg (fun F => F p) this

/-- the reduction commutes with the specialization -/
theorem red0_sigC (c : Fin 3 → ℂ) (p : Rs) : red0 (sigC c p) = sigB c (red0 p) := by
  have : ((red0 : Rs →ₐ[ℂ] Rv).comp (sigC c)) = (sigB c).comp red0 := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a | l
    · simp [sigC, red0]
    · simp only [AlgHom.comp_apply, sigC, red0, aeval_X, map_sub, map_mul, algHom_C, uS, map_sum,
        Option.elim, sigB, uV, MvPolynomial.algebraMap_eq]
    · simp [sigC, red0, sigB]
  exact congrArg (fun F => F p) this

/-- the projected point `πv` -/
def vvP (a : Idx m₁ m₂ m₃) : Rv :=
  X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) *
    C (eVec (listOf a) a)

theorem sigB_vvP (c : Fin 3 → ℂ) (a : Idx m₁ m₂ m₃) : sigB c (vvP a) = vvP a := by
  have hu : sigB c (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
      X (Sum.inl b)) = C (c (listOf a)) := uV_sigB c (a₀ := a) rfl
  simp only [vvP, map_sub, map_mul, hu, algHom_C, MvPolynomial.algebraMap_eq]
  simp only [sigB, aeval_X]
  rw [← uV]; ring

theorem sigB_aeval_vvP (c : Fin 3 → ℂ) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    sigB c (aeval vvP p) = aeval vvP p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2; funext a; exact sigB_vvP c a

theorem sigC_rename (c : Fin 3 → ℂ) (p : Rv) : sigC c (rename some p) = rename some (sigB c p) := by
  have : (sigC c).comp (rename some) = ((rename some).comp (sigB c) : Rv →ₐ[ℂ] Rs) := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with a | l
    · simp only [AlgHom.comp_apply, rename_X, sigC, sigB, aeval_X, map_sub, map_mul, rename_C, uS, uV,
        map_sum]
    · simp [sigC, sigB]
  exact congrArg (fun F => F p) this

/-! ## pulling back to `ℂ(z,x)` -/

/-- `s ↦ z − 1`, `v ↦ π x + c e`, `t_l ↦ u_l(x)/(z − 1)`: a right inverse of `ι` on the specialized point -/
def backC (c : Fin 3 → ℂ) : Rs →ₐ[ℂ] Kzx m₁ m₂ m₃ :=
  aeval fun o => match o with
    | none => genPt none - 1
    | some (Sum.inl a) => genPt (some a) - uGen (listOf a) * algebraMap ℂ _ (eVec (listOf a) a) +
        algebraMap ℂ _ (c (listOf a)) * algebraMap ℂ _ (eVec (listOf a) a)
    | some (Sum.inr l) => uGen l / (genPt none - 1)

theorem sum_polarSubE {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), polarSubE (X (some b)) =
      (X none * X (some (Sum.inr l)) : Rs) := by
  have : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), polarSubE (X (some b)) =
      (X (some (Sum.inl b)) + (X none * X (some (Sum.inr l)) - uS l) * C (eVec l b) : Rs) := by
    intro b hb
    rw [(Finset.mem_filter.1 hb).2.symm]
    simp only [polarSubE, aeval_X, uS]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← uS]
  have h1 := sum_eVec_C (R := Rs) ha₀
  simp only [MvPolynomial.algebraMap_eq] at h1
  rw [h1]; ring

theorem ι_uGen {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l) :
    ι (uGen l : Kzx m₁ m₂ m₃) = algebraMap Rs (Kst m₁ m₂ m₃) (X none * X (some (Sum.inr l))) := by
  rw [uGen, map_sum]
  simp only [ι_genPt]
  rw [← map_sum, sum_polarSubE ha₀]

theorem s_ne : algebraMap Rs (Kst m₁ m₂ m₃) (X none) ≠ 0 :=
  Y0.alg_ne (X_ne_zero _)

/-- **`ι ∘ backC c = sigC c`** -/
theorem ι_backC (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (c : Fin 3 → ℂ) (p : Rs) :
    ι (backC c p) = algebraMap Rs (Kst m₁ m₂ m₃) (sigC c p) := by
  have : (ι.comp (backC c).toRingHom : Rs →+* Kst m₁ m₂ m₃) =
      (algebraMap Rs (Kst m₁ m₂ m₃)).comp (sigC c).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, algHom_C]
      rw [ι_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · intro o
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rcases o with _ | a | l
      · simp only [backC, sigC, aeval_X, map_sub, map_one, ι_genPt, polarSubE, map_add]
        ring
      · simp only [backC, sigC, aeval_X, map_sub, map_add, map_mul, ι_genPt, ι_C, ι_uGen (rfl : listOf a = _)]
        have hC : ∀ r : ℂ, algebraMap ℂ (Kst m₁ m₂ m₃) r = algebraMap Rs (Kst m₁ m₂ m₃) (C r) := fun r => by
          rw [IsScalarTower.algebraMap_apply ℂ Rs (Kst m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
        simp only [hC, ← map_mul, ← map_sub, ← map_add]
        congr 1
        simp only [polarSubE, aeval_X, uS, C_mul]
        ring
      · obtain ⟨a₀, ha₀⟩ := hm l
        simp only [backC, sigC, aeval_X, map_div₀, map_sub, map_one, ι_genPt, ι_uGen ha₀, polarSubE, map_add,
          add_sub_cancel_left, map_mul]
        exact mul_div_cancel_left₀ _ s_ne
  exact congrArg (fun F => F p) this

/-! ## a generic `c` -/

/-- the specialization with `c` replaced by new variables -/
def sigG : Rs →ₐ[ℂ] MvPolynomial (SV m₁ m₂ m₃ ⊕ Fin 3) ℂ :=
  aeval fun o => match o with
    | none => X (Sum.inl none)
    | some (Sum.inl a) => X (Sum.inl (some (Sum.inl a))) -
        (rename Sum.inl (uS (listOf a)) - X (Sum.inr (listOf a))) * C (eVec (listOf a) a)
    | some (Sum.inr l) => X (Sum.inl (some (Sum.inr l)))

theorem sigG_left_inv (p : Rs) : aeval (Sum.elim X uS) (sigG p) = p := by
  have : ((aeval (Sum.elim X uS)).comp sigG : Rs →ₐ[ℂ] Rs) = AlgHom.id ℂ Rs := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a | l
    · simp [sigG]
    · simp only [AlgHom.comp_apply, sigG, aeval_X, map_sub, map_mul, aeval_rename, algHom_C, Sum.elim_inl,
        Sum.elim_inr, AlgHom.id_apply]
      have : aeval (Sum.elim X uS ∘ Sum.inl) (uS (listOf a) : Rs) = uS (listOf a) := by
        conv_rhs => rw [← MvPolynomial.aeval_X_left_apply (uS (listOf a) : Rs)]
        rfl
      rw [this]; ring
    · simp [sigG]
  exact congrArg (fun F => F p) this

theorem spec_sigG (c : Fin 3 → ℂ) (p : Rs) :
    aeval (Sum.elim X (fun l => C (c l))) (sigG p) = sigC c p := by
  have : ((aeval (Sum.elim X (fun l => C (c l)))).comp sigG : Rs →ₐ[ℂ] Rs) = sigC c := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a | l
    · simp [sigG, sigC]
    · simp only [AlgHom.comp_apply, sigG, sigC, aeval_X, map_sub, map_mul, aeval_rename, algHom_C, Sum.elim_inl,
        Sum.elim_inr]
      have : aeval (Sum.elim X (fun l => C (c l)) ∘ Sum.inl) (uS (listOf a) : Rs) = uS (listOf a) := by
        conv_rhs => rw [← MvPolynomial.aeval_X_left_apply (uS (listOf a) : Rs)]
        rfl
      rw [this, MvPolynomial.algebraMap_eq]
    · simp [sigG, sigC]
  exact congrArg (fun F => F p) this

/-- **a generic specialization does not kill a nonzero polynomial** -/
theorem exists_sigC_ne {P : Rs} (hP : P ≠ 0) : ∃ c : Fin 3 → ℂ, sigC c P ≠ 0 := by
  have hG : sigG P ≠ 0 := fun h => hP (by rw [← sigG_left_inv P, h, map_zero])
  obtain ⟨x, hx⟩ : ∃ x : SV m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval x (sigG P) ≠ 0 := by
    by_contra h
    push Not at h
    exact hG (MvPolynomial.funext fun x => by rw [h x, map_zero])
  refine ⟨x ∘ Sum.inr, fun h0 => hx ?_⟩
  have e : ∀ q : MvPolynomial (SV m₁ m₂ m₃ ⊕ Fin 3) ℂ,
      eval (x ∘ Sum.inl) (aeval (Sum.elim X (fun l => C ((x ∘ Sum.inr) l))) q) = eval x q := by
    intro q
    have : ((eval (x ∘ Sum.inl)).comp (aeval (Sum.elim X (fun l => C ((x ∘ Sum.inr) l)))).toRingHom :
        MvPolynomial (SV m₁ m₂ m₃ ⊕ Fin 3) ℂ →+* ℂ) = eval x := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro o; rcases o with o | l <;> simp
    exact congrArg (fun F => F q) this
  rw [← e, spec_sigG, h0, map_zero]

/-! ## the rational field -/

theorem rel_rRespE (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (c : Fin 3 → ℂ) (l : Fin 3) :
    Rel ((sigB c : Rv →ₐ[ℂ] Rv) : Rv →+* Rv) (rRespE T Rsp l) (rRespE T Rsp l) := by
  have hvv : (fun a : Idx m₁ m₂ m₃ => (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter
      (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) * C (eVec (listOf a) a) : Rv)) = vvP := rfl
  have hfix : ∀ p : MvPolynomial (Idx m₁ m₂ m₃) ℂ, ((sigB c : Rv →ₐ[ℂ] Rv) : Rv →+* Rv) (aeval vvP p) =
      aeval vvP p := fun p => sigB_aeval_vvP c p
  unfold rRespE
  simp only [hvv]
  refine rel_sub (rel_add (rel_fix ?_) ?_) (rel_sum _ fun a _ => rel_mul (rel_fix ?_) (rel_fix ?_))
  · show sigB c (X (Sum.inr l)) = X (Sum.inr l)
    simp [sigB]
  · have := rel_div_alg (K := Kvt m₁ m₂ m₃) (f := ((sigB c : Rv →ₐ[ℂ] Rv) : Rv →+* Rv))
      (a := aeval vvP (Rsp.num l)) (d := aeval vvP (Rsp.den l))
      (by by_cases h : aeval vvP (Rsp.den l) = 0
          · exact Or.inl h
          · exact Or.inr (by rw [hfix]; exact h))
    rwa [hfix, hfix] at this
  · show sigB c (C _) = C _
    simp
  · exact sigB_vvP c a

/-- transport of regularity -/
theorem regRed_of_rel (c : Fin 3 → ℂ) {x y : Kst m₁ m₂ m₃} {N D : Rs}
    (hx : x * algebraMap Rs _ D = algebraMap Rs _ N) (hcD : sigB c (red0 D) ≠ 0)
    (hxy : Rel ((sigC c : Rs →ₐ[ℂ] Rs) : Rs →+* Rs) x y) :
    RegRed y (algebraMap Rv _ (sigB c (red0 N)) / algebraMap Rv _ (sigB c (red0 D))) ∧
      Rel ((sigB c : Rv →ₐ[ℂ] Rv) : Rv →+* Rv) (algebraMap Rv (Kvt m₁ m₂ m₃) (red0 N) / algebraMap Rv _ (red0 D))
        (algebraMap Rv _ (sigB c (red0 N)) / algebraMap Rv _ (sigB c (red0 D))) := by
  have hσD : sigC c D ≠ 0 := fun h => hcD (by rw [← red0_sigC, h, map_zero])
  have hy : y = algebraMap Rs (Kst m₁ m₂ m₃) (sigC c N) / algebraMap Rs _ (sigC c D) :=
    rel_unique hxy ⟨N, D, hσD, hx, div_mul_cancel₀ _ (alg_ne hσD)⟩
  refine ⟨⟨sigC c N, sigC c D, by rw [red0_sigC]; exact hcD, by rw [hy, div_mul_cancel₀ _ (alg_ne hσD)], ?_⟩,
    rel_div_alg (Or.inr hcD)⟩
  rw [red0_sigC, red0_sigC, div_mul_cancel₀ _ (alg_ne hcD)]

/-- **a rational kernel field with the polar residue** (see the header) -/
theorem exists_Y0 (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) {b : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃}
    (hb : S3.RegSecE 𝒰 b) {g : Kvt m₁ m₂ m₃} (hg : g ≠ 0)
    (hgl : ∀ l, RegRed (S3.usumE b l) (rRespE T Rsp l * g)) :
    ∃ Y₀ ∈ 𝒰, ∃ g₀ : Kvt m₁ m₂ m₃, g₀ ≠ 0 ∧ S3.RegSecE 𝒰 (fun a => ι (Y₀ a)) ∧
      ∀ l, RegRed (S3.usumE (fun a => ι (Y₀ a)) l) (rRespE T Rsp l * g₀) := by
  classical
  obtain ⟨hspan, hreg⟩ := hb
  obtain ⟨n, β, Yf, hsum⟩ := Submodule.mem_span_set'.1 hspan
  choose Yp hYpU hYpeq using fun i => (Yf i).2
  choose numβ denβ hdenβ hβ using fun i => IsFractionRing.div_surjective (A := Rs) (β i)
  have hreg' : ∀ a, ∃ N Dn : Rs, red0 Dn ≠ 0 ∧ b a * algebraMap Rs _ Dn = algebraMap Rs _ N := fun a => by
    obtain ⟨g', N, Dn, h1, h2, -⟩ := hreg a
    exact ⟨N, Dn, h1, h2⟩
  choose Na Da hDa hNa using hreg'
  have hgl' : ∀ l, ∃ N Dn : Rs, red0 Dn ≠ 0 ∧ S3.usumE b l * algebraMap Rs _ Dn = algebraMap Rs _ N ∧
      (rRespE T Rsp l * g) * algebraMap Rv _ (red0 Dn) = algebraMap Rv _ (red0 N) := fun l => hgl l
  choose Nl Dl hDl hNl hRl using hgl'
  obtain ⟨Gn, Gd, hGd, hGeq⟩ := IsFractionRing.div_surjective (A := Rv) g
  have hGd0 : Gd ≠ 0 := nonZeroDivisors.ne_zero hGd
  have hGn0 : Gn ≠ 0 := fun h => hg (by rw [← hGeq, h, map_zero, zero_div])
  have hden0 : ∀ i, denβ i ≠ 0 := fun i => nonZeroDivisors.ne_zero (hdenβ i)
  -- a generic `c`
  set P : Rs := (∏ i, denβ i) *
    rename some ((∏ a, red0 (Da a)) * (∏ l, red0 (Dl l)) * Gd * Gn) with hPdef
  have hP : P ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hden0 i) ?_
    refine (map_ne_zero_iff _ (rename_injective _ (Option.some_injective _))).2 ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hDa a)
      (Finset.prod_ne_zero_iff.2 fun l _ => hDl l)) hGd0) hGn0
  obtain ⟨c, hc⟩ := exists_sigC_ne hP
  rw [hPdef, map_mul, sigC_rename, map_prod] at hc
  obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.1 hc
  have hc2' := (map_ne_zero_iff _ (rename_injective _ (Option.some_injective _))).1 hc2
  simp only [map_mul, map_prod] at hc2'
  obtain ⟨hc3, hcGn⟩ := mul_ne_zero_iff.1 hc2'
  obtain ⟨hc4, hcGd⟩ := mul_ne_zero_iff.1 hc3
  obtain ⟨hc5, hc6⟩ := mul_ne_zero_iff.1 hc4
  have hcβ : ∀ i, sigC c (denβ i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hc1 i (Finset.mem_univ _)
  have hcDa : ∀ a, sigB c (red0 (Da a)) ≠ 0 := fun a => Finset.prod_ne_zero_iff.1 hc5 a (Finset.mem_univ _)
  have hcDl : ∀ l, sigB c (red0 (Dl l)) ≠ 0 := fun l => Finset.prod_ne_zero_iff.1 hc6 l (Finset.mem_univ _)
  -- the field
  set γ : Fin n → Kzx m₁ m₂ m₃ := fun i => backC c (numβ i) / backC c (denβ i) with hγ
  set Y₀ : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun a => ∑ i, γ i * algebraMap _ _ (Yp i a) with hY₀
  have hY₀U : Y₀ ∈ 𝒰 := by
    have : Y₀ = ∑ i, γ i • (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yp i a)) := by
      funext a; simp only [hY₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYpU i)
  have hιγ : ∀ i, ι (γ i) = algebraMap Rs _ (sigC c (numβ i)) / algebraMap Rs _ (sigC c (denβ i)) := fun i => by
    rw [hγ]; simp only [map_div₀, ι_backC hm]
  have hιY : ∀ a, ι (Y₀ a) = ∑ i, ι (γ i) * algebraMap Rs _ (polarSubE (Yp i a)) := fun a => by
    simp only [hY₀, map_sum, map_mul, ι_alg]
  have hbent : ∀ a, b a = ∑ i, β i * algebraMap Rs _ (polarSubE (Yp i a)) := fun a => by
    have := congrFun hsum.symm a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hYpeq] at this
    exact this
  have relb : ∀ a, Rel ((sigC c : Rs →ₐ[ℂ] Rs) : Rs →+* Rs) (b a) (ι (Y₀ a)) := fun a => by
    rw [hbent a, hιY a]
    refine rel_sum _ fun i _ => rel_mul ?_ (rel_fix (sigC_polarSubE c _))
    rw [← hβ i, hιγ i]
    exact rel_div_alg (Or.inr (hcβ i))
  -- the specialized residue
  set g₀ : Kvt m₁ m₂ m₃ := algebraMap Rv _ (sigB c Gn) / algebraMap Rv _ (sigB c Gd) with hg₀
  have relg : Rel ((sigB c : Rv →ₐ[ℂ] Rv) : Rv →+* Rv) g g₀ := by
    rw [← hGeq]; exact rel_div_alg (Or.inr hcGd)
  refine ⟨Y₀, hY₀U, g₀, div_ne_zero (alg_ne hcGn) (alg_ne hcGd), ⟨?_, fun a => ?_⟩, fun l => ?_⟩
  · have : (fun a => ι (Y₀ a)) = ∑ i, ι (γ i) • subVecE (Yp i) := by
      funext a; simp only [hιY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subVecE]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Yp i, hYpU i, rfl⟩)
  · exact ⟨_, (regRed_of_rel c (hNa a) (hcDa a) (relb a)).1⟩
  · have relu : Rel ((sigC c : Rs →ₐ[ℂ] Rs) : Rs →+* Rs) (S3.usumE b l) (S3.usumE (fun a => ι (Y₀ a)) l) :=
      rel_sum _ fun a _ => relb a
    obtain ⟨hR, hrel⟩ := regRed_of_rel c (hNl l) (hcDl l) relu
    have e1 : rRespE T Rsp l * g = algebraMap Rv (Kvt m₁ m₂ m₃) (red0 (Nl l)) / algebraMap Rv _ (red0 (Dl l)) :=
      eq_div_of_mul_eq (alg_ne (hDl l)) (hRl l)
    rw [← e1] at hrel
    have e2 := rel_unique hrel (rel_mul (rel_rRespE T Rsp c l) relg)
    rwa [e2] at hR

end Y0

end S45

end Circle
