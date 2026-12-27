import P.S3.Orbit15Main
import P.S45.TangentB

/-!
# S3/Mult17Orbit — B3.17(b): `MultOneDelta` for the orbit of the graph eigenform

Source: w2-a6.tex, Proposition `prop:w2-planes`(b) (l.986–987, proof l.1017–1024): `m_i^* = 1`, i.e. every member of
`Δ` occurs with multiplicity one in every product formula `f_i|_H = f_i(x) ∏ λ^{m_{i,λ}}`. The proof there has two
parts:
* (Galois constancy) the multiplicities are constant on `Δ` (Lemma `w2-mstar`, first sentence, l.966: "Constancy on
  `Δ` is Lemma `w2-focaleq`(c)"; `w2-focaleq`(c), l.596–598, last clause, proof l.651–653): **proved here**,
  `mult_eq_of_orbit`, for every `EigenData` (no condition on `d`);
* (the graph eigenform) the eigenform `ℓ` of the graph chart occurs with multiplicity exactly one (l.1017–1024: the
  zero of `f_i|_H` at `y ∈ H₀` is simple along `w`, and `H₀ = ker ℓ` lies in the zero set by the linear fibres of the
  Gauss map): the named input `GraphMultOne` (geometric; not proved here).

`multOneDelta_of`: B3.17(b) in exactly the form consumed by `S3.O15.activeOrbitInputD_of` (`hM`): for `ED` with all
`d ≥ 1` and every `sℓ` with `GraphPolar MM.T S3.Rsp ED sℓ`, `MultOneDelta MM S3 ED (orbitFinset ED sℓ)`.

Proof of the constancy (one variable): for a vector `h₀ ∈ H` separating the forms (`O15.exists_sep`) the product
formula on the line `h₀ + ε x` (`ε ∈ K`, `λ_u(x) = 1`) reads `f(z, h₀ + εx) = f(z,x) ∏_u (λ_u(h₀) + ε)^{m_u}`, a polynomial
identity in `ε` over `K̄` (infinitely many `ε`), so `m_t` is the multiplicity of the root `−λ_t(h₀)` of the polynomial
`ε ↦ f(z, h₀ + εx)`, which has coefficients in `K`. Applying `σ ∈ Gal(K̄/K)` with `λ_t = σ ∘ λ_s` on `H` gives a second
factorization with distinct roots `−σλ_u(h₀)`, in which the root `−σλ_s(h₀) = −λ_t(h₀)` has multiplicity `m_s`.
-/

open Circle S3.O15

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `ε ↦ f(z, h₀ + ε x)` over `K` -/
def linePoly (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h₀ : Idx m₁ m₂ m₃ → K) : Polynomial K :=
  MvPolynomial.aeval (fun o => Option.elim o (Polynomial.C (genPt (none : ZX m₁ m₂ m₃)))
    (fun a => Polynomial.C (h₀ a) + Polynomial.X * Polynomial.C (xK a))) f

theorem linePoly_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h₀ : Idx m₁ m₂ m₃ → K) (ε : K) :
    (linePoly f h₀).eval ε = evalAtVec f (h₀ + ε • xK) := by
  have h := MvPolynomial.comp_aeval (R := ℂ) (fun o => Option.elim o (Polynomial.C (genPt (none : ZX m₁ m₂ m₃)))
    (fun a => Polynomial.C (h₀ a) + Polynomial.X * Polynomial.C (xK a))) ((Polynomial.aeval ε).restrictScalars ℂ)
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply] at this
  rw [linePoly, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.restrictScalars_apply ℂ, this, evalAtVec]
  congr 2
  funext o
  rcases o with _ | a
  · simp
  · simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, Option.elim]

/-- a polynomial over `K̄` agreeing at all points of `K` with `c ∏ (a_u + ε)^{e_u}`, distinct `a_u`: the root `−a_i`
has multiplicity `e_i` -/
theorem rootMult_of_identity {n : ℕ} (P : Polynomial Kb) {c : Kb} (hc : c ≠ 0) (a : Fin n → Kb)
    (ha : Function.Injective a) (e : Fin n → ℕ)
    (h : ∀ ε : K, P.eval (algebraMap K Kb ε) = c * ∏ u, (a u + algebraMap K Kb ε) ^ e u) (i : Fin n) :
    P.rootMultiplicity (-a i) = e i := by
  classical
  set R : Polynomial Kb := Polynomial.C c * ∏ u, (Polynomial.X - Polynomial.C (-a u)) ^ e u
  have hPR : P = R := by
    refine Polynomial.eq_of_infinite_eval_eq P R ?_
    refine Set.Infinite.mono (s := Set.range (algebraMap K Kb)) ?_
      (Set.infinite_range_of_injective (algebraMap K Kb).injective)
    rintro _ ⟨ε, rfl⟩
    simp only [Set.mem_setOf_eq, R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, sub_neg_eq_add, h ε]
    congr 1
    exact Finset.prod_congr rfl fun u _ => by rw [add_comm]
  have hne : (∏ u, (Polynomial.X - Polynomial.C (-a u)) ^ e u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [hPR, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.2 hc) hne),
    Polynomial.rootMultiplicity_C, zero_add]
  exact rootMult_prod (fun u => -a u) (fun u v huv => ha (neg_inj.1 huv)) e i

theorem polyBar_ne_zero {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : f ≠ 0) : polyBar f ≠ 0 := by
  rw [polyBar]
  intro h
  rw [map_eq_zero_iff _ (algebraMap K Kb).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K)] at h
  exact hf h

/-- **Galois constancy** (Lemma `w2-focaleq`(c), last clause; Lemma `w2-mstar`, first sentence): the exponents of a
product formula are equal on a Galois orbit -/
theorem mult_eq_of_orbit (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3) {s t : Fin ED.n}
    (ht : t ∈ orbitSet ED s) : mult l t = mult l s := by
  classical
  obtain ⟨h₀, hh₀, hsep⟩ := exists_sep ED
  obtain ⟨σ, hσ⟩ := ht
  have hx : (xK : Idx m₁ m₂ m₃ → K) ∈ Hgen MM.T := S45.x_mem_Hgen' MM.T
  set P : Polynomial Kb := (linePoly (S3.f l) h₀).map (algebraMap K Kb)
  set c := polyBar (S3.f l)
  have hc : c ≠ 0 := polyBar_ne_zero (S3.hf l).2.1.ne_zero
  have hP : ∀ ε : K, P.eval (algebraMap K Kb ε) = algebraMap K Kb ((linePoly (S3.f l) h₀).eval ε) := fun ε => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hval : ∀ ε : K, P.eval (algebraMap K Kb ε) =
      c * ∏ u, (ED.lam u (toBar h₀) + algebraMap K Kb ε) ^ mult l u := by
    intro ε
    rw [hP, linePoly_eval, hprod l _ ((Hgen MM.T).add_mem hh₀ ((Hgen MM.T).smul_mem ε hx))]
    refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [lam_add_smul, show ED.lam u (toBar xK) = 1 from lamK_x ED u, mul_one]
  have hval' : ∀ ε : K, P.eval (algebraMap K Kb ε) =
      c * ∏ u, (σ (ED.lam u (toBar h₀)) + algebraMap K Kb ε) ^ mult l u := by
    intro ε
    have e1 := congrArg σ (hval ε)
    rw [hP, AlgEquiv.commutes] at e1
    rw [hP, e1, map_mul, map_prod]
    have hcσ : σ c = c := by
      show σ (polyBar (S3.f l)) = polyBar (S3.f l)
      unfold polyBar; exact AlgEquiv.commutes σ _
    rw [hcσ]
    refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [map_pow, map_add, AlgEquiv.commutes]
  have hinj : Function.Injective fun u => ED.lam u (toBar h₀) := fun u v huv => by
    by_contra hne; exact hsep u v hne huv
  have hinj' : Function.Injective fun u => σ (ED.lam u (toBar h₀)) := σ.injective.comp hinj
  have e1 := rootMult_of_identity P hc _ hinj (mult l) hval t
  have e2 := rootMult_of_identity P hc _ hinj' (mult l) hval' s
  rw [← hσ h₀ hh₀] at e2
  rw [← e1, e2]

/-- **named input (geometric part of B3.17(b))**: the eigenform of the graph chart occurs with multiplicity one in
every product formula (w2-a6.tex l.1017–1024: "So `ℓ` occurs in `f_i|_H` with multiplicity exactly one") -/
def GraphMultOne : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ →
      ∀ mult, Orb.ProjEqProduct MM S3 ED mult → ∀ l, mult l sℓ = 1

/-- `MultOneDelta` on the orbit of an index of multiplicity one -/
theorem multOneDelta_orbit (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (h1 : ∀ mult, Orb.ProjEqProduct MM S3 ED mult → ∀ l, mult l sℓ = 1) :
    Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) := by
  intro mult hprod l s hs
  have hs' : s ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hs
  rw [mult_eq_of_orbit MM S3 ED mult hprod l hs']
  exact h1 mult hprod l

/-- **B3.17(b)** in the form consumed by `S3.O15.activeOrbitInputD_of` (`hM`), from `GraphMultOne` -/
theorem multOneDelta_of (hG : GraphMultOne) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  fun MM S3 ED hd sℓ hsℓ => multOneDelta_orbit MM S3 ED sℓ (hG MM S3 ED hd sℓ hsℓ)

/-- `ActiveOrbitInputD` (the corrected `ActiveOrbitInput'`) from B3.15's inputs and `GraphMultOne` -/
theorem activeOrbitInputD_of' (hS : Orb.SectionsInput) (hP : PolarInput) (hGr : GraphInput) (hD : DegreeInput)
    (hG : GraphMultOne) : ActiveOrbitInputD :=
  activeOrbitInputD_of hS hP hGr hD (multOneDelta_of hG)

end S3.M17
