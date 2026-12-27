import P.S45.Iso3Stmt
import P.S45.IsoLines

/-!
# S45/Iso3Pre — preamble of block (III): the good set of `a`, `GoodPt` at its points, the predicate `Act`

At a chart point `(t, v)` with `F : ChartTriFacts G T t v ρ vs A` (`w2-a7.tex` l.196–236):

* `GoodA F cZ a`: `a₁a₂a₃ ≠ 0`, `cZ(p(a)) ≠ 0` and `det(I + A_a) ≠ 0` on `V = D/K` (three polynomial conditions on
  `a`; `𝖿(z, y, a) ≠ 0` of l.227–229);
* `exists_goodPoly`: `GoodA F cZ a ↔ P(a) ≠ 0` for one polynomial `P` on `ℂ³`; `isOpen_goodA`,
  `goodA_nonempty` (from `SliceOff`);
* `goodPt_of_goodA`: `GoodPt G T t v (wOf vs a)` at such `a` (the block computation `PtFacts.mem_ker_iff_block`);
* `Act ED sℓ F a`: the activity predicate on pairs `(μ, ψ)` (`JointSp = ⊥`, or the eigenform of the pair is the
  value of a member of the orbit of `sℓ`).
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- **the good set of `a`** (`w2-a7.tex` l.196–203, l.227–229): `a₁a₂a₃ ≠ 0`, the point `p(a)` is off `{cZ = 0}`,
and `I + A_a` is invertible on `V = D/K` -/
def GoodA (F : ChartTriFacts G T t v ρ vs A) (cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (a : Fin 3 → ℂ) : Prop :=
  a 0 * a 1 * a 2 ≠ 0 ∧ MvPolynomial.eval (chartPt G T t v vs a) cZ ≠ 0 ∧
    LinearMap.det (1 + F.chartTri.Aa a) ≠ 0

/-- **the activity predicate** on the pairs `(μ, ψ)` at `a` (`w2-a7.tex` l.238–245): the joint space is zero, or
the eigenform of the pair (`PairForm`) is the value `Lam s` of a member `s` of the orbit of `sℓ`, for some system
of values `Lam` at `p(a)` -/
def Act (ED : EigenData T) (sℓ : Fin ED.n) (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) :
    ℂ → (Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) → Prop := fun μ ψ =>
  F.chartTri.JointSp a μ ψ = ⊥ ∨
    ∃ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam ∧
      ∃ s ∈ S3.O15.orbitSet ED sℓ, PairForm F a μ ψ (Lam s)

theorem GoodA.mul_left {F : ChartTriFacts G T t v ρ vs A} {c c' : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {a : Fin 3 → ℂ} (h : GoodA F (c * c') a) : GoodA F c a :=
  ⟨h.1, fun h0 => h.2.1 (by rw [map_mul, h0, zero_mul]), h.2.2⟩

theorem GoodA.mul_right {F : ChartTriFacts G T t v ρ vs A} {c c' : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {a : Fin 3 → ℂ} (h : GoodA F (c * c') a) : GoodA F c' a :=
  ⟨h.1, fun h0 => h.2.1 (by rw [map_mul, h0, mul_zero]), h.2.2⟩

/-! ## `ν(w_a) = a`, `w_a ∈ K`, `Σ a_m A_m` represents `w_a` -/

theorem wOf_mem (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) : wOf vs a ∈ G.Kker T t v := by
  show wOf vs a ∈ Ksub G T t v
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (F.hvs j)

theorem nu_wOf (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) : G.nu t v (wOf vs a) = a := by
  rw [← _root_.S3.nuL_apply, wOf, map_sum]
  simp only [map_smul, _root_.S3.nuL_apply, F.hνvs]
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

theorem represents_wOf (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) :
    G.Represents T t v ρ (wOf vs a) (∑ m, a m • A m) := by
  intro z p
  have hs : ∀ (s : Finset (Fin 3)), G.ωth T t v ρ ((∑ j ∈ s, a j • A j) z) p =
      G.theta T t v ρ (∑ j ∈ s, a j • vs j) z p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, LinearMap.zero_apply]
      have e0 : G.ωth T t v ρ 0 p = 0 := by rw [← ωL_apply, map_zero, LinearMap.zero_apply]
      have := S3.theta_smul1 (G := G) (t := t) (v := v) (T := T) ρ (0 : Idx m₁ m₂ m₃ → ℂ) z p (0 : ℂ)
      rw [zero_smul, zero_mul] at this
      rw [e0, this]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, LinearMap.add_apply, ← ωL_apply, map_add,
        LinearMap.add_apply, ωL_apply, ωL_apply, ih, S3.theta_add1, LinearMap.smul_apply, ← ωL_apply,
        map_smul, LinearMap.smul_apply, ωL_apply, F.hA b z p, S3.theta_smul1, smul_eq_mul]
  exact hs Finset.univ

/-- `A_a` on `D/K` is induced by `Σ a_m A_m` -/
theorem Aa_mk (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    F.chartTri.Aa a (Submodule.Quotient.mk z) = Submodule.Quotient.mk ((∑ m, a m • A m) z) := by
  show (∑ m, a m • F.Aq m) (Submodule.Quotient.mk z) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ChartTriFacts.Aq_mk]
  have := map_sum (Ksub G T t v).mkQ (fun d => a d • A d z) Finset.univ
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] at this
  exact this.symm

/-- `I + A_a` is injective modulo `K` at a good `a` (the hypothesis of `PtFacts.mem_ker_iff_block`) -/
theorem GoodA.inj {F : ChartTriFacts G T t v ρ vs A} {cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {a : Fin 3 → ℂ}
    (h : GoodA F cZ a) (z : Idx m₁ m₂ m₃ → ℂ) (hz : z + (∑ m, a m • A m) z ∈ G.Kker T t v) :
    z ∈ G.Kker T t v := by
  have hU : IsUnit (1 + F.chartTri.Aa a) := (LinearMap.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ h.2.2)
  have hk := (LinearMap.isUnit_iff_ker_eq_bot _).1 hU
  have h0 : (1 + F.chartTri.Aa a) (Submodule.Quotient.mk z) = 0 := by
    rw [LinearMap.add_apply, Module.End.one_apply, Aa_mk, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero]
    exact hz
  exact (Submodule.Quotient.mk_eq_zero _).1 ((LinearMap.ker_eq_bot'.1 hk) _ h0)

/-- **`GoodPt` at the good `a`** (`w2-a7.tex` l.198–203: `ker L_t(y + w_a) = H₀ ⊕ ℂ w_a`) -/
theorem goodPt_of_goodA (F : ChartTriFacts G T t v ρ vs A) (PF : PtFacts G T t v ρ) (hPt : G.Pt t v)
    {cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {a : Fin 3 → ℂ} (h : GoodA F cZ a) :
    GoodPt G T t v (wOf vs a) := by
  have ha : ∀ i, a i ≠ 0 := by
    have h1 := h.1
    intro i hi
    apply h1
    fin_cases i <;> simp_all
  refine ⟨hPt, wOf_mem F a, fun i => by rw [nu_wOf F a]; exact ha i, fun g => ?_⟩
  have hν : G.nu t v (wOf vs a) ≠ 0 := by
    rw [nu_wOf F a]; intro h0; exact ha 0 (by rw [h0]; rfl)
  have := PF.mem_ker_iff_block (wOf_mem F a) hν (represents_wOf F a) h.inj g
  rw [← this, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-! ## The good set is the nonvanishing set of a polynomial -/

/-- the affine map `a ↦ p(a)` as polynomials in `a` -/
def chartPoly (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → MvPolynomial (Fin 3) ℂ := fun o =>
  Option.elim o (C (Complex.exp t))
    (fun i => C (Complex.exp (t * (T.startOf i : ℂ))) * (C (G.y t v i) + ∑ m, X m * C (vs m i)))

theorem eval_chartPoly (a : Fin 3 → ℂ) (o : ZX m₁ m₂ m₃) :
    eval a (chartPoly G T t v vs o) = chartPt G T t v vs a o := by
  rcases o with _ | i
  · simp [chartPoly, chartPt, S3.GPt.ptOf]
  · simp [chartPoly, chartPt, S3.GPt.ptOf, S3.G16.Zt, wOf, Finset.sum_apply]

theorem eval_bind_chartPoly (a : Fin 3 → ℂ) (cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    eval a (aeval (chartPoly G T t v vs) cZ) = eval (chartPt G T t v vs a) cZ := by
  have : (eval a).comp (aeval (chartPoly G T t v vs) :
      MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ).toRingHom =
      eval (fun o => eval a (chartPoly G T t v vs o)) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => by simp
  have h2 : (fun o => eval a (chartPoly G T t v vs o)) = chartPt G T t v vs a :=
    funext fun o => eval_chartPoly a o
  rw [← h2]
  exact RingHom.congr_fun this cZ

/-- `a ↦ det(I + A_a)` is a polynomial in `a` -/
theorem exists_detPoly {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : Fin 3 → End ℂ V) :
    ∃ P : MvPolynomial (Fin 3) ℂ, ∀ a : Fin 3 → ℂ, eval a P = LinearMap.det (1 + ∑ m, a m • B m) := by
  classical
  let b := Module.finBasis ℂ V
  let N : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) (MvPolynomial (Fin 3) ℂ) :=
    1 + ∑ m, (X m : MvPolynomial (Fin 3) ℂ) • (LinearMap.toMatrix b b (B m)).map C
  refine ⟨N.det, fun a => ?_⟩
  rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
  congr 1
  have h1 : LinearMap.toMatrix b b (1 + ∑ m, a m • B m) = 1 + ∑ m, a m • LinearMap.toMatrix b b (B m) := by
    rw [map_add, map_sum, LinearMap.toMatrix_one]
    simp only [map_smul]
  rw [h1]
  ext i j
  simp only [N, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, map_add, map_sum, smul_eq_mul, map_mul, eval_X, eval_C]
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **the good set is the nonvanishing set of one polynomial on `ℂ³`** -/
theorem exists_goodPoly (F : ChartTriFacts G T t v ρ vs A) (cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ∃ P : MvPolynomial (Fin 3) ℂ, (∀ a, GoodA F cZ a ↔ eval a P ≠ 0) ∧
      (SliceOff G T t v vs cZ → P ≠ 0) := by
  obtain ⟨P3, hP3⟩ := exists_detPoly F.chartTri.A
  refine ⟨X 0 * X 1 * X 2 * aeval (chartPoly G T t v vs) cZ * P3, fun a => ?_, fun hS => ?_⟩
  · simp only [GoodA, map_mul, eval_X, eval_bind_chartPoly, hP3, mul_ne_zero_iff, and_assoc]
  · obtain ⟨a0, ha0⟩ := hS
    have h1 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 := fun h0 => by
      have := congrArg (eval (fun _ => (1 : ℂ))) h0
      simp at this
    have h2 : aeval (chartPoly G T t v vs) cZ ≠ 0 := fun h0 => ha0 (by
      rw [← eval_bind_chartPoly, h0, map_zero])
    have h3 : P3 ≠ 0 := fun h0 => by
      have := hP3 0
      rw [h0, map_zero] at this
      simp at this
    exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- the good set is open -/
theorem isOpen_goodA (F : ChartTriFacts G T t v ρ vs A) (cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    IsOpen {a | GoodA F cZ a} := by
  obtain ⟨P, hP, -⟩ := exists_goodPoly F cZ
  have : {a | GoodA F cZ a} = (fun a => eval a P) ⁻¹' {0}ᶜ := by
    ext a; exact hP a
  rw [this]
  exact isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval P)

/-- the good set is nonempty when the slice is not contained in `{cZ = 0}` -/
theorem goodA_nonempty (F : ChartTriFacts G T t v ρ vs A) {cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hS : SliceOff G T t v vs cZ) : {a | GoodA F cZ a}.Nonempty := by
  obtain ⟨P, hP, hne⟩ := exists_goodPoly F cZ
  by_contra hemp
  refine hne hS (mvPoly_eq_zero_of_open isOpen_univ ⟨0, trivial⟩ P fun a _ => ?_)
  by_contra ha
  exact hemp ⟨a, (hP a).2 ha⟩

end Iso3

end S45

end Circle
