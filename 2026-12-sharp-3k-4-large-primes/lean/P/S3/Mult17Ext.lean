import P.S3.Mult17Simple

/-!
# S3/Mult17Ext — B3.17(b) from a simple zero over any extension field of `K̄`

The source verifies the two geometric facts of `prop:w2-planes`(b) (l.1017–1022) in a field of meromorphic germs
containing `K` ("The coordinates `x = v + ste` with independent `v,t` embed `𝕂` into a field of meromorphic germs, and
the joint eigenforms there come from those over `K̄`", l.1003–1005). So the named input is stated over an arbitrary
field `L` with a `K̄`-algebra structure (`L` = a germ field, or `Ω`, or `K̄` itself), and asks only for the points the
argument uses:
* (V') a point `y' ∈ L·H` with `λ_{sℓ}(y') = 0`, `λ_u(y') ≠ 0` for `u ≠ sℓ`, and `f_l(z, y') = 0`;
* (D) points `y, w ∈ L·H` with `λ_{sℓ}(y) = 0` and `∂_ε f_l(z, y + εw)|_{ε=0} ≠ 0`.
Proved: the product formula on `L·H` (`prodFormula_ext`), (V') ⇒ `m ≥ 1`, (D) ⇒ `m ≤ 1` (`mult_eq_one_ext`);
`GraphSimpleZeroExt ⇒ GraphMultOne` (`graphMultOne_of_ext`). With `L = K̄` the input asks less than `GraphSimpleZero`
((V') at one point instead of all of `ker λ_{sℓ}`; that implication is not formalized here), and any field may be used.
-/

open Circle S3.O15

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

section Ext

variable (L : Type) [Field L] [Algebra (Kbar m₁ m₂ m₃) L]

/-- `K̄^D → L^D` -/
def toL (g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : Idx m₁ m₂ m₃ → L := fun a => algebraMap (Kbar m₁ m₂ m₃) L (g a)

/-- `L·H` -/
def HL (T : Trio m₁ m₂ m₃) : Submodule L (Idx m₁ m₂ m₃ → L) :=
  Submodule.span L ((fun h => toL L (toBar h)) '' (Hgen T : Set (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)))

/-- the eigenform `λ_s` over `L` (coordinates) -/
def lamL {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : (Idx m₁ m₂ m₃ → L) →ₗ[L] L where
  toFun g := ∑ a, g a * algebraMap (Kbar m₁ m₂ m₃) L (ED.lam s (Pi.single a 1))
  map_add' g g' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

theorem lamL_toL {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :
    lamL L ED s (toL L g) = algebraMap (Kbar m₁ m₂ m₃) L (ED.lam s g) := by
  conv_rhs => rw [show g = ∑ a, g a • Pi.single a (1 : Kbar m₁ m₂ m₃) by
    funext b; simp [Finset.sum_apply, Pi.single_apply]]
  simp [lamL, toL, map_sum, map_smul, smul_eq_mul, map_mul]

/-- `f(z, g)` over `L` -/
def evalL (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (g : Idx m₁ m₂ m₃ → L) : L :=
  MvPolynomial.eval₂ ((algebraMap (Kbar m₁ m₂ m₃) L).comp (algebraMap ℂ (Kbar m₁ m₂ m₃))) (fun o => Option.elim o (algebraMap (Kbar m₁ m₂ m₃) L zB) g) f

theorem evalL_toL (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :
    evalL L f (toL L g) = algebraMap (Kbar m₁ m₂ m₃) L (evalBar f g) := by
  rw [evalBar, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, evalL]
  congr 1
  funext o
  rcases o with _ | a <;> rfl

/-- `ε ↦ f(z, y + εw)` over `L` -/
def lineL (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y w : Idx m₁ m₂ m₃ → L) : Polynomial L :=
  MvPolynomial.eval₂ (Polynomial.C.comp ((algebraMap (Kbar m₁ m₂ m₃) L).comp (algebraMap ℂ (Kbar m₁ m₂ m₃)))) (fun o => Option.elim o
    (Polynomial.C (algebraMap (Kbar m₁ m₂ m₃) L zB))
    (fun a => Polynomial.C (y a) + Polynomial.X * Polynomial.C (w a))) f

theorem lineL_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y w : Idx m₁ m₂ m₃ → L) (ε : L) :
    (lineL L f y w).eval ε = evalL L f (y + ε • w) := by
  rw [← Polynomial.coe_evalRingHom, lineL, MvPolynomial.eval₂_comp_left, evalL]
  congr 1
  · ext c; simp
  · funext o
    rcases o with _ | a
    · simp
    · simp only [Function.comp, Option.elim, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      try ring

/-- **the product formula on `L·H`** -/
theorem prodFormula_ext (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3)
    {g : Idx m₁ m₂ m₃ → L} (hg : g ∈ HL L MM.T) :
    evalL L (S3.f l) g = algebraMap Kb L (polyBar (S3.f l)) * ∏ u, lamL L ED u g ^ mult l u := by
  classical
  have hinfK : Infinite K := inferInstance
  set j : K →+* L := (algebraMap Kb L).comp (algebraMap K Kb)
  set P : MvPolynomial (Idx m₁ m₂ m₃) L :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp ((algebraMap (Kbar m₁ m₂ m₃) L).comp (algebraMap ℂ (Kbar m₁ m₂ m₃))))
        (fun o => Option.elim o (MvPolynomial.C (algebraMap Kb L zB)) MvPolynomial.X) (S3.f l) -
      MvPolynomial.C (algebraMap Kb L (polyBar (S3.f l))) *
        ∏ u, (∑ a, MvPolynomial.X a * MvPolynomial.C (algebraMap Kb L (ED.lam u (Pi.single a 1)))) ^ mult l u
  have hevP : ∀ g : Idx m₁ m₂ m₃ → L, MvPolynomial.eval g P =
      evalL L (S3.f l) g - algebraMap Kb L (polyBar (S3.f l)) * ∏ u, lamL L ED u g ^ mult l u := by
    intro g
    simp only [P, map_sub, map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sum, MvPolynomial.eval_X]
    congr 1
    · erw [MvPolynomial.eval₂_comp_left]; rw [evalL]
      congr 1
      · ext c; simp
      · funext o; rcases o with _ | a <;> simp
  have hP : ∀ u ∈ Hgen MM.T, MvPolynomial.eval (fun a => j (u a)) P = 0 := by
    intro u hu
    have e : (fun a => j (u a)) = toL L (toBar u) := rfl
    rw [hevP, e, evalL_toL, evalBar_toBar, hprod l u hu]
    simp only [lamL_toL, map_mul, map_prod, map_pow, sub_self]
  have hg' : g ∈ Submodule.span L ((fun u : Idx m₁ m₂ m₃ → K => fun a => j (u a)) '' (Hgen MM.T)) := hg
  have := _root_.S3.PV.polyId_extend j (Hgen MM.T) P hP g hg'
  rw [hevP, sub_eq_zero] at this
  exact this

/-- **(V') and (D) over `L` give multiplicity one** -/
theorem mult_eq_one_ext (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3) (sℓ : Fin ED.n)
    (hV : ∃ y ∈ HL L MM.T, lamL L ED sℓ y = 0 ∧ (∀ u, u ≠ sℓ → lamL L ED u y ≠ 0) ∧ evalL L (S3.f l) y = 0)
    (hD : ∃ y ∈ HL L MM.T, ∃ w ∈ HL L MM.T, lamL L ED sℓ y = 0 ∧ (lineL L (S3.f l) y w).derivative.eval 0 ≠ 0) :
    mult l sℓ = 1 := by
  classical
  have hc : algebraMap Kb L (polyBar (S3.f l)) ≠ 0 :=
    (map_ne_zero _).2 (polyBar_ne_zero (S3.hf l).2.1.ne_zero)
  have hge : 1 ≤ mult l sℓ := by
    obtain ⟨y, hy, hly, hoth, hf⟩ := hV
    rw [prodFormula_ext L MM S3 ED mult hprod l hy] at hf
    by_contra h0
    have h0' : mult l sℓ = 0 := by omega
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun u _ => ?_) hf
    by_cases hu : u = sℓ
    · rw [hu, h0', pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hoth u hu)
  obtain ⟨y, hy, w, hw, hly, hder⟩ := hD
  have hinf : Infinite L := Infinite.of_injective _ (algebraMap Kb L).injective
  set R : Polynomial L := Polynomial.C (algebraMap Kb L (polyBar (S3.f l))) *
    ∏ u, (Polynomial.C (lamL L ED u y) + Polynomial.X * Polynomial.C (lamL L ED u w)) ^ mult l u
  have hPR : lineL L (S3.f l) y w = R := by
    refine Polynomial.funext fun ε => ?_
    rw [lineL_eval, prodFormula_ext L MM S3 ED mult hprod l ((HL L MM.T).add_mem hy ((HL L MM.T).smul_mem _ hw))]
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, map_add, map_smul, smul_eq_mul]
  by_contra hne
  have h2 : 2 ≤ mult l sℓ := by omega
  have hdvd : Polynomial.X ^ 2 ∣ R := by
    refine dvd_mul_of_dvd_right ?_ _
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ sℓ))
    rw [hly, map_zero, zero_add, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
  obtain ⟨Q, hQ⟩ := hdvd
  apply hder
  rw [hPR, hQ, Polynomial.derivative_mul]
  simp

end Ext

/-- **named input (weakest form of the geometric part of B3.17(b))**: for the graph eigenform `sℓ` and every list,
some extension field `L` of `K̄` (e.g. the source's field of meromorphic germs) contains (V') a point of `L·H ∩ ker λ_{sℓ}`
off the other forms where `f_l` vanishes, and (D) a simple zero of `f_l` on `L·H ∩ ker λ_{sℓ}` along some `w ∈ L·H`
(w2-a6.tex l.1017–1022) -/
def GraphSimpleZeroExt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → ∀ l : Fin 3,
      ∃ (L : Type) (_ : Field L) (_ : Algebra (Kbar m₁ m₂ m₃) L),
        (∃ y ∈ HL L MM.T, lamL L ED sℓ y = 0 ∧ (∀ u, u ≠ sℓ → lamL L ED u y ≠ 0) ∧ evalL L (S3.f l) y = 0) ∧
        ∃ y ∈ HL L MM.T, ∃ w ∈ HL L MM.T, lamL L ED sℓ y = 0 ∧ (lineL L (S3.f l) y w).derivative.eval 0 ≠ 0

theorem graphMultOne_of_ext (h : GraphSimpleZeroExt) : GraphMultOne := by
  intro m₁ m₂ m₃ MM S3 ED hd sℓ hsℓ mult hprod l
  obtain ⟨L, _, _, hV, hD⟩ := h MM S3 ED hd sℓ hsℓ l
  exact mult_eq_one_ext L MM S3 ED mult hprod l sℓ hV hD

/-- **B3.17(b)** in the consumer form of `S3.O15.activeOrbitInputD_of` (`hM`), from `GraphSimpleZeroExt` -/
theorem multOneDelta_of_ext (h : GraphSimpleZeroExt) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  multOneDelta_of (graphMultOne_of_ext h)

end S3.M17
