import P.S3.OrdField
import P.S3.OrbitReduce

/-!
# S3/OrdExtend — the product formula of B3.10 and `EigenData.factor` on the `Ω`-span of `H`

`polyId_extend`: a polynomial identity over `L` that holds on the image of a `K`-subspace `U ⊆ K^n`
(`K` infinite, `j : K → L`) holds on the `L`-span of that image (restrict to a basis of `U`, then
`MvPolynomial.funext_set` on the infinite box `j(K)^m`). Applied with `U = H = Hgen T`, `j = κz` (`ℂ(z,x) → Ω`):
* `prodΩ`: `f(ẑ, w) = κ(f(z,x)) ∏ Λ_s(w)^{m_s}` for `w` in the span `Wsp T` (from `MultOne`'s product formula);
* `factorΩ`: `det (ι_w τ_ẑ)_J = det (ω_ẑ)_J ∏ Λ_s(w)^{2d_s}` (from `EigenData.factor`),
where `Λ_s` is the eigenform `λ_s` written in coordinates over `Ω` (`lamΩ`, `lamΩ_bar`).
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PV

variable {m₁ m₂ m₃ : ℕ}

/-- **a polynomial identity on a subspace extends to the span of its image** -/
theorem polyId_extend {K L n : Type*} [Field K] [Infinite K] [Field L] [Fintype n]
    (j : K →+* L) (U : Submodule K (n → K)) (P : MvPolynomial n L)
    (hP : ∀ u ∈ U, MvPolynomial.eval (fun a => j (u a)) P = 0) :
    ∀ w ∈ Submodule.span L ((fun u : n → K => fun a => j (u a)) '' U), MvPolynomial.eval w P = 0 := by
  classical
  let b := Module.finBasis K U
  let B : Fin (Module.finrank K U) → n → L := fun i a => j ((b i : n → K) a)
  let Q : MvPolynomial (Fin (Module.finrank K U)) L := aeval (fun a => ∑ i, X i * C (B i a)) P
  have hQ : ∀ c, MvPolynomial.eval c Q = MvPolynomial.eval (∑ i, c i • B i) P := by
    intro c
    have key : ∀ p : MvPolynomial n L, MvPolynomial.eval c (aeval (fun a => ∑ i, X i * C (B i a)) p) =
        MvPolynomial.eval (∑ i, c i • B i) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C x => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p a hp => simp [hp, Finset.sum_apply]
    exact key P
  have hQ0 : Q = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range j)
      (fun _ => Set.infinite_range_of_injective j.injective) fun x hx => ?_
    choose c hc using fun i => hx i (Set.mem_univ i)
    rw [hQ, map_zero]
    have : (∑ i, x i • B i) = fun a => j (((∑ i, c i • b i : U) : n → K) a) := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul,
        map_sum, map_mul, B, hc]
    rw [this]
    exact hP _ (Submodule.coe_mem _)
  intro w hw
  have hle : Submodule.span L ((fun u : n → K => fun a => j (u a)) '' U) ≤
      Submodule.span L (Set.range B) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    show (fun a => j (u a)) ∈ _
    have e := b.sum_repr ⟨u, hu⟩
    have : (fun a => j (u a)) = ∑ i, j (b.repr ⟨u, hu⟩ i) • B i := by
      funext a
      have := congrArg (fun y : U => j ((y : n → K) a)) e
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B]
      exact this.symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (hle hw)
  rw [← hQ, hQ0, map_zero]

instance : Infinite (Kzx m₁ m₂ m₃) :=
  Infinite.of_injective (algebraMap ℂ (Kzx m₁ m₂ m₃)) (algebraMap ℂ (Kzx m₁ m₂ m₃)).injective

/-- `ℂ(z,x) → Ω` as a `ℂ`-algebra map -/
def κz : Kzx m₁ m₂ m₃ →ₐ[ℂ] Ω m₁ m₂ m₃ :=
  { (φ.comp ι : Kzx m₁ m₂ m₃ →+* Ω m₁ m₂ m₃) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, ι_C]
      exact (IsScalarTower.algebraMap_apply ℂ (Kst m₁ m₂ m₃) (Ω m₁ m₂ m₃) c).symm }

theorem κz_apply (y : Kzx m₁ m₂ m₃) : κz y = φ (ι y) := rfl

theorem κ_alg' (y : Kzx m₁ m₂ m₃) : κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = κz y := κ_alg y

/-- the `Ω`-span of `H` -/
def Wsp (T : Trio m₁ m₂ m₃) : Submodule (Ω m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :=
  Submodule.span _ ((fun u : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ => fun a => κz (u a)) '' (Hgen T))

/-- the eigenform `λ_s` in coordinates over `Ω` -/
def lamΩ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    Ω m₁ m₂ m₃ :=
  ∑ a, w a * κ (ED.lam s (fun b => if a = b then 1 else 0))

theorem lamΩ_bar {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (h : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :
    lamΩ ED s (fun a => κ (h a)) = κ (ED.lam s h) := by
  rw [LinearMap.pi_apply_eq_sum_univ (ED.lam s) h, map_sum, lamΩ]
  simp [smul_eq_mul, map_mul]

theorem lamΩ_lin {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (c c' : Ω m₁ m₂ m₃)
    (w w' : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    lamΩ ED s (fun a => c * w a + c' * w' a) = c * lamΩ ED s w + c' * lamΩ ED s w' := by
  simp only [lamΩ, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- the polynomial of `Λ_s` -/
def lamPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃) :=
  ∑ a, X a * C (κ (ED.lam s (fun b => if a = b then 1 else 0)))

theorem eval_lamPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    MvPolynomial.eval w (lamPoly ED s) = lamΩ ED s w := by
  simp [lamPoly, lamΩ]

/-- `f(ẑ, w)` -/
def evΩ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : Ω m₁ m₂ m₃) (w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    Ω m₁ m₂ m₃ :=
  aeval (fun o => Option.elim o z w) f

/-- `ẑ` -/
abbrev zΩ : Ω m₁ m₂ m₃ := κz (genPt (none : ZX m₁ m₂ m₃))

theorem evΩ_eq_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : Ω m₁ m₂ m₃) (w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) :
    evΩ f z w = MvPolynomial.eval w
      (aeval (fun o => Option.elim o (C z) X) f : MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃)) := by
  have : (aeval (fun o => Option.elim o z w) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Ω m₁ m₂ m₃) =
      ((aeval w : MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃) →ₐ[Ω m₁ m₂ m₃] Ω m₁ m₂ m₃).restrictScalars ℂ).comp
        (aeval (fun o => Option.elim o (C z) X)) := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | a <;> simp
  rw [evΩ, this, ← coe_aeval_eq_eval]
  rfl

theorem κz_evalAtVec (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    κz (evalAtVec f h) = evΩ f zΩ (fun a => κz (h a)) := by
  rw [evalAtVec, evΩ, comp_aeval_apply]
  refine congrArg (fun g => aeval g f) ?_
  funext o; rcases o with _ | a <;> rfl

/-- **the product formula on the `Ω`-span of `H`** -/
theorem prodΩ (T : Trio m₁ m₂ m₃) (ED : EigenData T) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (mult : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec f h) =
      polyBar f * ∏ s, ED.lam s (toBar h) ^ mult s) :
    ∀ w ∈ Wsp T, evΩ f zΩ w = κ (polyBar f) * ∏ s, lamΩ ED s w ^ mult s := by
  intro w hw
  let P : MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃) :=
    aeval (fun o => Option.elim o (C zΩ) X) f - C (κ (polyBar f)) * ∏ s, lamPoly ED s ^ mult s
  have hP : ∀ w, MvPolynomial.eval w P = evΩ f zΩ w - κ (polyBar f) * ∏ s, lamΩ ED s w ^ mult s := by
    intro w
    simp only [P, map_sub, map_mul, eval_C, map_prod, map_pow, eval_lamPoly, evΩ_eq_eval]
  have := polyId_extend (κz : Kzx m₁ m₂ m₃ →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom (Hgen T) P (fun u hu => by
    show MvPolynomial.eval (fun a => κz (u a)) P = 0
    rw [hP, sub_eq_zero]
    have e := congrArg κ (hprod u hu)
    rw [κ_alg', κz_evalAtVec, map_mul, map_prod] at e
    rw [e]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, ← lamΩ_bar]
    simp only [toBar, κ_alg']) w hw
  rwa [hP, sub_eq_zero] at this

/-- `τ` commutes with field maps -/
theorem tauZ_map {F F' : Type*} [Field F] [Field F'] (ρ : F →+* F') (T : Trio m₁ m₂ m₃) (z : F)
    (a b c : Idx m₁ m₂ m₃) : ρ (T.tauZ z a b c) = T.tauZ (ρ z) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [Trio.tauZ, altExtend, map_zpow₀]

/-- **`EigenData.factor` on the `Ω`-span of `H`** -/
theorem factorΩ (T : Trio m₁ m₂ m₃) (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) :
    ∀ w ∈ Wsp T, (Matrix.of fun a b : J => contract (T.tauZ zΩ) w a.1 b.1).det =
      (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)).det * ∏ s, lamΩ ED s w ^ (2 * ED.d s) := by
  intro w hw
  let M : Matrix J J (MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃)) :=
    Matrix.of fun a b => ∑ u, X u * C (T.tauZ zΩ u a.1 b.1)
  let P : MvPolynomial (Idx m₁ m₂ m₃) (Ω m₁ m₂ m₃) :=
    M.det - C (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)).det * ∏ s, lamPoly ED s ^ (2 * ED.d s)
  have hM : ∀ w, (M.map (MvPolynomial.eval w)) =
      Matrix.of fun a b : J => contract (T.tauZ zΩ) w a.1 b.1 := by
    intro w; ext a b; simp [M, contract]
  have hP : ∀ w, MvPolynomial.eval w P = (Matrix.of fun a b : J => contract (T.tauZ zΩ) w a.1 b.1).det -
      (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)).det * ∏ s, lamΩ ED s w ^ (2 * ED.d s) := by
    intro w
    simp only [P, map_sub, map_mul, eval_C, map_prod, map_pow, eval_lamPoly]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]
  have := polyId_extend (κz : Kzx m₁ m₂ m₃ →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom (Hgen T) P (fun u hu => by
    show MvPolynomial.eval (fun a => κz (u a)) P = 0
    rw [hP, sub_eq_zero]
    have e := congrArg κ (ED.factor J hJ u hu)
    rw [RingHom.map_det, map_mul, RingHom.map_det, map_prod] at e
    have e1 : (κ.mapMatrix (Matrix.of fun a b : J =>
        algebraMap _ (Kbar m₁ m₂ m₃) (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) u a.1 b.1))) =
        Matrix.of fun a b : J => contract (T.tauZ zΩ) (fun a => κz (u a)) a.1 b.1 := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, κ_alg', contract,
        map_sum, map_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      exact tauZ_map ((κz : Kzx m₁ m₂ m₃ →ₐ[ℂ] Ω m₁ m₂ m₃) : Kzx m₁ m₂ m₃ →+* Ω m₁ m₂ m₃) T _ c a.1 b.1
    have e2 : (κ.mapMatrix (Matrix.of fun a b : J => algebraMap _ (Kbar m₁ m₂ m₃) (omegaGen T a.1 b.1))) =
        Matrix.of fun a b : J => κz (omegaGen T a.1 b.1) := by
      ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, κ_alg']
    rw [e1, e2] at e
    rw [e]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, ← lamΩ_bar]
    simp only [toBar, κ_alg']) w hw
  rwa [hP, sub_eq_zero] at this

end PV

end S3
