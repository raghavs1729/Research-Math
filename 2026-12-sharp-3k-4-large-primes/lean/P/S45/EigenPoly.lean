import P.S45.Taylor
import P.S45.Transfer

/-!
# S45/EigenPoly — B4.12 (ii): `ℓ(Y) ∈ \overline{ℂ(z)}[x]` (mixednorm.md l.238–253)

`eigen_mem_CzbarX`: let `g ∈ K̄` be integral over `ℂ[z,x]` (an eigenvalue `ℓ(Y)` of the polynomial
Jacobian `J_Y`), and suppose that for every list `j`, `g = Σ_b α_j(b) r_b` with `r_b ∈ ℂ(z,x)` and every
`α_j(b)` algebraic over `ℂ[z, x_j]` (B4.4 (iii) and B4.12 (i)). Then `g ∈ \overline{ℂ(z)}[x]`.

Proof, one variable at a time. Fix `a`, take a list `j ≠` the list of `a`, and let `E` be the field of
constants of `∂_a`. Every `α_j(b)` lies in `E` (`der_eq_zero_of_algebraic`), and so do `z` and the `x_b`,
`b ≠ a`; so `g` is a quotient of polynomials in `x_a` over `E` (`ratField`). `x_a` is transcendental over
`E` (`∂_a x_a = 1`), `E[x_a]` is integrally closed, and `g` is integral over it, so `g ∈ E[x_a]`
(`poly_of_integral`) and `∂_a^N g = 0` for `N > deg`. Then `mem_CzbarX_of_iterate` (`S45/Taylor`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the field of constants of a derivation -/
def constD (E : Derivation ℂ 𝕂 𝕂) : Subfield 𝕂 where
  carrier := {c | E c = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := E.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero E
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  inv_mem' x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact map_zero E
    have h1 := E.leibniz x x⁻¹
    rw [mul_inv_cancel₀ h0, E.map_one_eq_zero, hx, smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left h0

theorem mem_constD {E : Derivation ℂ 𝕂 𝕂} {c : 𝕂} : c ∈ constD E ↔ E c = 0 := Iff.rfl

/-- an element algebraic over a subalgebra killed by `E` is killed by `E` -/
theorem der_eq_zero_of_algebraic (E : Derivation ℂ 𝕂 𝕂) {R : Subalgebra ℂ 𝕂}
    (hR : ∀ r ∈ R, E r = 0) {c : 𝕂} (hc : IsAlgebraic R c) : E c = 0 := by
  obtain ⟨p, hp0, hpc⟩ := hc
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  have hder := Transfer.der_eval₂ E (algebraMap R 𝕂) p c
  have hsum : (p.sum fun k r => E (algebraMap R 𝕂 r) * c ^ k) = 0 := by
    rw [Polynomial.sum_def]
    exact Finset.sum_eq_zero fun k _ => by rw [show E (algebraMap R 𝕂 _) = 0 from hR _ (Subtype.prop _),
      zero_mul]
  rw [← Polynomial.aeval_def, hpc, map_zero, hsum, zero_add] at hder
  by_cases hd : Polynomial.aeval c (Polynomial.derivative p) = 0
  · by_cases hn : p.natDegree = 0
    · exfalso
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C] at hpc
      have : p.coeff 0 = 0 := Subtype.ext (by simpa using hpc)
      exact hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hn, this, map_zero])
    · exact ih _ (h ▸ Polynomial.natDegree_derivative_lt hn) _
        (Polynomial.derivative_ne_zero.2 hn) hd rfl
  · rw [← Polynomial.aeval_def] at hder
    exact (mul_eq_zero.1 hder.symm).resolve_left hd

/-- `y` with `E y = 1` is transcendental over the constants of `E` -/
theorem aeval_injective_of_der (E : Derivation ℂ 𝕂 𝕂) {y : 𝕂} (hy : E y = 1) :
    Function.Injective (Polynomial.aeval (R := constD E) y) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  by_contra hp0
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  have hder := Transfer.der_eval₂ E (algebraMap (constD E) 𝕂) p y
  have hsum : (p.sum fun k r => E (algebraMap (constD E) 𝕂 r) * y ^ k) = 0 := by
    rw [Polynomial.sum_def]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show E (algebraMap (constD E) 𝕂 _) = 0 from Subtype.prop (p.coeff k), zero_mul]
  rw [← Polynomial.aeval_def, hp, map_zero, hsum, zero_add, hy, mul_one,
    ← Polynomial.aeval_def] at hder
  by_cases hn : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C] at hp
    have : p.coeff 0 = 0 := Subtype.ext (by simpa using hp)
    exact hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hn, this, map_zero])
  · exact ih _ (h ▸ Polynomial.natDegree_derivative_lt hn) _ hder.symm
      (Polynomial.derivative_ne_zero.2 hn) rfl

/-- quotients of polynomials in `y` over `F` -/
def ratField (F : Subfield 𝕂) (y : 𝕂) : Subfield 𝕂 where
  carrier := {g | ∃ p q : Polynomial F, Polynomial.aeval y q ≠ 0 ∧
    g * Polynomial.aeval y q = Polynomial.aeval y p}
  mul_mem' {g h} := by
    rintro ⟨p, q, hq, hg⟩ ⟨p', q', hq', hh⟩
    refine ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [map_mul, map_mul, ← hg, ← hh]; ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  add_mem' {g h} := by
    rintro ⟨p, q, hq, hg⟩ ⟨p', q', hq', hh⟩
    refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hg, ← hh]; ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_mul]⟩
  neg_mem' {g} := by
    rintro ⟨p, q, hq, hg⟩
    exact ⟨-p, q, hq, by rw [map_neg, ← hg, neg_mul]⟩
  inv_mem' g := by
    rintro ⟨p, q, hq, hg⟩
    by_cases h0 : g = 0
    · rw [h0, inv_zero]; exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_mul]⟩
    refine ⟨q, p, ?_, ?_⟩
    · rw [← hg]; exact mul_ne_zero h0 hq
    · rw [← hg, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

theorem mem_ratField_of_range {F : Subfield 𝕂} {y g : 𝕂}
    (h : g ∈ (Polynomial.aeval (R := F) y).range) : g ∈ ratField F y := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
  rw [map_one, mul_one, ← hp]; rfl

theorem mem_ratField_of_mem {F : Subfield 𝕂} {y g : 𝕂} (h : g ∈ F) : g ∈ ratField F y :=
  mem_ratField_of_range ⟨Polynomial.C ⟨g, h⟩, by
    show Polynomial.aeval y (Polynomial.C (⟨g, h⟩ : F)) = g
    rw [Polynomial.aeval_C]; rfl⟩

/-- a quotient of polynomials in a transcendental `y`, integral over the polynomials, is a polynomial -/
theorem poly_of_integral {F : Subfield 𝕂} {y : 𝕂}
    (hinj : Function.Injective (Polynomial.aeval (R := F) y)) {g : 𝕂} (hg : g ∈ ratField F y)
    {P : Polynomial 𝕂} (hPm : P.Monic) (hPc : ∀ k, P.coeff k ∈ (Polynomial.aeval (R := F) y).range)
    (hP : P.eval g = 0) : ∃ R : Polynomial F, g = Polynomial.aeval y R := by
  classical
  set φ : Polynomial F →ₐ[F] 𝕂 := Polynomial.aeval y
  obtain ⟨p, q, hq, hgq⟩ := hg
  have hq0 : q ≠ 0 := by rintro rfl; exact hq (map_zero _)
  let Φ : FractionRing (Polynomial F) →+* 𝕂 := IsFractionRing.lift hinj
  have hΦ : ∀ r, Φ (algebraMap _ _ r) = φ r := fun r => IsFractionRing.lift_algebraMap _ _
  set x : FractionRing (Polynomial F) := algebraMap _ _ p / algebraMap _ _ q
  have hx : Φ x = g := by
    rw [map_div₀, hΦ, hΦ, div_eq_iff hq]; exact hgq.symm
  have hl : P ∈ Polynomial.lifts φ.toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 hPc
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hPm
  have hint : IsIntegral (Polynomial F) x := by
    refine ⟨Q, hQm, ?_⟩
    apply Φ.injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hc : Φ.comp (algebraMap (Polynomial F) (FractionRing (Polynomial F))) = φ.toRingHom :=
      RingHom.ext hΦ
    rw [hc, ← Polynomial.eval_map, hQ, hx]
    exact hP
  obtain ⟨R, hR⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨R, ?_⟩
  rw [← hx, ← hR, hΦ]

/-- `E^[N]` of a polynomial in `y` with constant coefficients vanishes for `N > deg` -/
theorem iter_aeval_eq_zero (E : Derivation ℂ 𝕂 𝕂) {y : 𝕂} (hy : E y = 1)
    (R : Polynomial (constD E)) : E^[R.natDegree + 1] (Polynomial.aeval y R) = 0 := by
  have hsum : ∀ (N : ℕ) (s : Finset ℕ) (f : ℕ → 𝕂), E^[N] (∑ k ∈ s, f k) = ∑ k ∈ s, E^[N] (f k) := by
    intro N s f
    induction N generalizing f with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply, map_sum, ih]
      rfl
  rw [Polynomial.aeval_eq_sum_range, hsum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k < R.natDegree + 1 := Finset.mem_range.1 hk
  rw [Algebra.smul_def, iter_monomial E hy _ k (algebraMap (constD E) 𝕂 (R.coeff k))
    (Subtype.prop (R.coeff k)),
    (Nat.descFactorial_eq_zero_iff_lt).2 hk', Nat.cast_zero, mul_zero, zero_mul]

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem Dx_zBar (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) : Dx a (zBar m₁ m₂ m₃) = 0 := by
  have h := hDx a (X none)
  rw [pderiv_X, Pi.single_apply, if_neg (Option.some_ne_none a).symm, map_zero, map_zero] at h
  exact h

theorem fin3_succ_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

/-- `∂_a` kills `ℂ[z, x_j]` for `a` outside list `j` -/
theorem listAlg_killed (hDx : PdExt Dx) {a : Idx m₁ m₂ m₃} {j : Fin 3} (hj : j ≠ listOf a) :
    ∀ r ∈ listAlg m₁ m₂ m₃ j, Dx a r = 0 := by
  intro r hr
  refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => Derivation.map_algebraMap _ c)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun x y _ _ hx hy => by rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]) hr
  rcases hx with rfl | ⟨b, hb, rfl⟩
  · exact Dx_zBar hDx a
  · rw [pd_x hDx b a, if_neg]
    rintro rfl
    exact hj hb.symm

/-- polynomials of `ℂ[z,x]` are polynomials in `x_a` over the constants of `∂_a` -/
theorem polyK_range (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃) (p : Pwx m₁ m₂ m₃) :
    polyK p ∈ (Polynomial.aeval (R := constD (Dx a)) (xBar a)).range := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C ⟨algebraMap ℂ 𝕂 c, Derivation.map_algebraMap _ c⟩, ?_⟩
    show Polynomial.aeval (xBar a) (Polynomial.C (⟨algebraMap ℂ 𝕂 c, _⟩ : constD (Dx a))) = _
    rw [Polynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    cases i with
    | none =>
      refine ⟨Polynomial.C ⟨zBar m₁ m₂ m₃, Dx_zBar hDx a⟩, ?_⟩
      show Polynomial.aeval (xBar a) (Polynomial.C (⟨zBar m₁ m₂ m₃, _⟩ : constD (Dx a))) = _
      rw [Polynomial.aeval_C]; rfl
    | some b =>
      by_cases hb : b = a
      · subst hb
        exact ⟨Polynomial.X, by
          show Polynomial.aeval (xBar b) Polynomial.X = _
          rw [Polynomial.aeval_X]; rfl⟩
      · have hk : Dx a (xBar b) = 0 := by rw [pd_x hDx, if_neg hb]
        refine ⟨Polynomial.C ⟨xBar b, hk⟩, ?_⟩
        show Polynomial.aeval (xBar a) (Polynomial.C (⟨xBar b, _⟩ : constD (Dx a))) = _
        rw [Polynomial.aeval_C]; rfl

/-- one variable: `∂_a^N g = 0` for some `N` -/
theorem eigen_iterate (hDx : PdExt Dx) {g : 𝕂} {P : Polynomial (Pwx m₁ m₂ m₃)} (hPm : P.Monic)
    (hP : P.eval₂ (polyK : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂).toRingHom g = 0) (α : Fin 3 → Idx m₁ m₂ m₃ → 𝕂)
    (hα : ∀ j b, IsAlgebraic (listAlg m₁ m₂ m₃ j) (α j b)) (r : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
    (hl : ∀ j, g = ∑ b, α j b * algebraMap _ 𝕂 (r b)) (a : Idx m₁ m₂ m₃) :
    ∃ N, (Dx a)^[N] g = 0 := by
  set E := Dx a
  set j := listOf a + 1
  have hj : j ≠ listOf a := fin3_succ_ne _
  have hy : E (xBar a) = 1 := by rw [pd_x hDx, if_pos rfl]
  have hinj := aeval_injective_of_der E hy
  have hαF : ∀ b, α j b ∈ constD E := fun b =>
    der_eq_zero_of_algebraic E (listAlg_killed hDx hj) (hα j b)
  have hK : ∀ c : Kzx m₁ m₂ m₃, algebraMap _ 𝕂 c ∈ ratField (constD E) (xBar a) := by
    intro c
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Pwx m₁ m₂ m₃) c
    rw [map_div₀]
    exact div_mem (mem_ratField_of_range (polyK_range hDx a p))
      (mem_ratField_of_range (polyK_range hDx a q))
  have hg : g ∈ ratField (constD E) (xBar a) := by
    rw [hl j]
    exact sum_mem fun b _ => mul_mem (mem_ratField_of_mem (hαF b)) (hK (r b))
  obtain ⟨R, hR⟩ := poly_of_integral hinj hg (P := P.map polyK.toRingHom) (hPm.map _)
    (fun k => by rw [Polynomial.coeff_map]; exact polyK_range hDx a _)
    (by rw [Polynomial.eval_map]; exact hP)
  exact ⟨R.natDegree + 1, by rw [hR]; exact iter_aeval_eq_zero E hy R⟩

/-- **B4.12 (ii)** from B4.12 (i), B4.4 (iii) and the integrality of `ℓ(Y)` over `ℂ[z,x]` -/
theorem eigen_mem_CzbarX (hDx : PdExt Dx) {g : 𝕂} {P : Polynomial (Pwx m₁ m₂ m₃)} (hPm : P.Monic)
    (hP : P.eval₂ (polyK : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂).toRingHom g = 0) (α : Fin 3 → Idx m₁ m₂ m₃ → 𝕂)
    (hα : ∀ j b, IsAlgebraic (listAlg m₁ m₂ m₃ j) (α j b)) (r : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
    (hl : ∀ j, g = ∑ b, α j b * algebraMap _ 𝕂 (r b)) : g ∈ CzbarX m₁ m₂ m₃ := by
  classical
  choose N hN using eigen_iterate hDx hPm hP α hα r hl
  set M := Finset.univ.sup N
  refine mem_CzbarX_of_iterate hDx M g fun a => ?_
  have hle : N a ≤ M := Finset.le_sup (Finset.mem_univ a)
  rw [show M = (M - N a) + N a by omega, Function.iterate_add_apply, hN a, iter_zero_of]

/-- **B4.12 (ii)** in form (`eigenform_field`, second part), from B4.12 (i) (`hα`), B4.4 (iii)
on polynomial kernel fields (`hl`), and the integrality of `ℓ_s(Y)` over `ℂ[z,x]` (`hint`). Its conclusion is the
hypothesis `hii` of `eigenform_field_degree_of` (`S45/FieldGen`). -/
theorem eigenform_field_ii_of (hDx : PdExt Dx) {T : Trio m₁ m₂ m₃} {ED : EigenData T} (s : Fin ED.n)
    (α : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (hα : ∀ j b, IsAlgebraic (listAlg m₁ m₂ m₃ j) (α j b))
    (hl : ∀ Y, PolyKernelField T Y → ∀ j,
      ∑ b, α j b * toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) b =
        ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))
    (hint : ∀ Y, PolyKernelField T Y → ∃ P : Polynomial (Pwx m₁ m₂ m₃), P.Monic ∧
      P.eval₂ (polyK : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂).toRingHom
        (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) = 0) :
    ∀ Y, PolyKernelField T Y →
      ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃ := by
  intro Y hY
  obtain ⟨P, hPm, hP⟩ := hint Y hY
  exact eigen_mem_CzbarX hDx hPm hP α hα (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))
    fun j => (hl Y hY j).symm

end S45

end Circle
