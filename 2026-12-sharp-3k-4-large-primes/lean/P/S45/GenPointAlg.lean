import P.S45.JacobianAlg
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Complex.Basic

/-!
# S45/GenPointAlg — a generic point of a linear family (algebraic half of B6)

Source: w2-a7.tex `prop:w2-sep` (a) (l.757–760), w3-norm.tex l.214–215 ("evaluating a combination of this basis with
independent indeterminate coefficients `θ` gives a rational map whose image is dense in `{F_i = 0}`").

`K` a field of characteristic 0 with derivations `D b` (`b ∈ ι`), `D b (x c) = δ_{bc}`, vanishing on a subfield `N`
with `K` algebraic over `N[x]`. Let `q j : κ → K` (`j < r`) be vectors such that the points `Σ_j c_j q_j` with
CONSTANT coefficients `c ∈ ℂ^r` satisfy no common polynomial relation over `N` (hypothesis `H`: this is what the
chart gives). Then (`exists_generic_point`) there are `θ ∈ K^r` such that the Jacobian `(D b (Σ_j θ_j q_j l))` has a
left inverse (rank `|κ|`), provided `|κ| ≤ |ι|`.

Proof: over `L = Frac K[θ]` with the derivations `D b` (coefficientwise) and `∂/∂θ_j` the generic combination
`Σ θ_j q_j` is algebraically independent over `N`, so by the Jacobian criterion
(`GraphGenAlg.exists_dual_of_algebraicIndependent`) the matrix `[Σ_j θ_j D_b q_j | q_j]` has a nonzero maximal minor;
the specialisation `θ_j = c_j + s⁻¹ Σ x_{σ l}` (`c ∈ ℂ^r`, `s ∈ ℂ^×`) turns the `θ`-columns of the minor into
`x`-columns.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace GenPoint

section CoeffDer

variable {R K σ : Type*} [CommRing R] [Field K] [Algebra R K]

/-- the coefficientwise extension of a derivation of `K` to `K[θ]` (as a function) -/
def coeffFun (D : Derivation R K K) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ s ∈ p.support, monomial s (D (p.coeff s))

theorem coeff_coeffFun (D : Derivation R K K) (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (coeffFun D p).coeff s = D (p.coeff s) := by
  classical
  simp only [coeffFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq p.support s]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

/-- the coefficientwise extension of a derivation of `K` to `K[θ]` -/
def coeffDer (D : Derivation R K K) : Derivation R (MvPolynomial σ K) (MvPolynomial σ K) :=
  Derivation.mk'
    { toFun := coeffFun D
      map_add' := fun p q => by
        ext s; simp only [coeff_coeffFun, MvPolynomial.coeff_add, map_add]
      map_smul' := fun c p => by
        ext s; simp only [coeff_coeffFun, MvPolynomial.coeff_smul, RingHom.id_apply, Derivation.map_smul] }
    (fun p q => by
      classical
      ext s
      show (coeffFun D (p * q)).coeff s = (p • coeffFun D q + q • coeffFun D p).coeff s
      rw [coeff_coeffFun, MvPolynomial.coeff_add, smul_eq_mul, smul_eq_mul, mul_comm q, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
        map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coeff_coeffFun, coeff_coeffFun, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring)

theorem coeff_coeffDer (D : Derivation R K K) (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (coeffDer D p).coeff s = D (p.coeff s) := coeff_coeffFun D p s

theorem coeffDer_C (D : Derivation R K K) (a : K) : coeffDer D (C a : MvPolynomial σ K) = C (D a) := by
  classical
  ext s
  rw [coeff_coeffDer, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · rfl
  · exact map_zero _

theorem coeffDer_X (D : Derivation R K K) (j : σ) : coeffDer D (X j : MvPolynomial σ K) = 0 := by
  classical
  ext s
  rw [coeff_coeffDer, MvPolynomial.coeff_X, MvPolynomial.coeff_zero]
  split_ifs
  · exact Derivation.map_one_eq_zero D
  · exact map_zero _

end CoeffDer

section Ext

variable (R : Type*) {A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [Field L] [Algebra A L]
  [Algebra R L] [IsScalarTower R A L] [Algebra.FormallyEtale A L]

/-- extension of a derivation `A → L` to `L`, for `L` formally étale over `A` -/
def extDer (δ : Derivation R A L) : Derivation R L L :=
  ((KaehlerDifferential.isBaseChange_of_formallyEtale R A L).lift δ.liftKaehlerDifferential).compDer
    (KaehlerDifferential.D R L)

theorem extDer_algebraMap (δ : Derivation R A L) (a : A) : extDer R δ (algebraMap A L a) = δ a := by
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale R A L
  show (hb.lift δ.liftKaehlerDifferential) (KaehlerDifferential.D R L (algebraMap A L a)) = _
  rw [← KaehlerDifferential.map_D R R A L, hb.lift_eq, Derivation.liftKaehlerDifferential_comp_D]

end Ext

/-- a spanning family of columns contains an invertible square matrix -/
theorem exists_cols {F κ E : Type*} [Field F] [Fintype κ] [DecidableEq κ] [Finite E]
    (col : E → κ → F) (hspan : Submodule.span F (Set.range col) = ⊤) :
    ∃ e : κ → E, Function.Injective e ∧ (Matrix.of fun l' l => col (e l) l').det ≠ 0 := by
  classical
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent F (Set.range col)
  have hfin : b.Finite := (Set.finite_range col).subset hbs
  haveI := hfin.fintype
  let B : Module.Basis b F (κ → F) := Module.Basis.mk hli (by
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hbspan, hspan])
  have hcard : Fintype.card b = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let eq : κ ≃ b := (Fintype.equivOfCardEq hcard).symm
  choose e₀ he₀ using fun w : b => hbs w.2
  have hB : ∀ l, B (eq l) = col (e₀ (eq l)) := fun l => by
    rw [Module.Basis.mk_apply, he₀]
  refine ⟨fun l => e₀ (eq l), fun l l' h => ?_, ?_⟩
  · have h2 : ((eq l : b) : κ → F) = eq l' := by rw [← he₀ (eq l), ← he₀ (eq l')]; exact congrArg col h
    exact eq.injective (Subtype.ext h2)
  · let B' : Module.Basis κ F (κ → F) := B.reindex eq.symm
    have hu := ((Pi.basisFun F κ).is_basis_iff_det (v := B')).1 ⟨B'.linearIndependent, B'.span_eq⟩
    rw [Pi.basisFun_det_apply] at hu
    have e1 : (Matrix.of fun l' l => col (e₀ (eq l)) l') = (Matrix.of (B' : κ → κ → F)).transpose := by
      ext l' l
      simp only [Matrix.of_apply, Matrix.transpose_apply, B', Module.Basis.reindex_apply, Equiv.symm_symm, hB]
    rw [e1, Matrix.det_transpose]
    exact hu.ne_zero

/-- an injective map into `ι ⊕ ρ` from a set no larger than `ι` has an injective "left part" -/
theorem exists_sigma {κ ι ρ : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hκ : Fintype.card κ ≤ Fintype.card ι) (e : κ → ι ⊕ ρ) (he : Function.Injective e) :
    ∃ σ : κ → ι, Function.Injective σ ∧ ∀ l b, e l = Sum.inl b → σ l = b := by
  classical
  let Bs : Finset ι := Finset.univ.filter fun b => ∃ l, e l = Sum.inl b
  let Ls : Finset κ := Finset.univ.filter fun l => ∃ b, e l = Sum.inl b
  have hLB : Ls.card = Bs.card := by
    refine Finset.card_bij (fun l hl => ((Finset.mem_filter.1 hl).2).choose) ?_ ?_ ?_
    · intro l hl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, l, ((Finset.mem_filter.1 hl).2).choose_spec⟩
    · intro l hl l' hl' h
      have h1 := ((Finset.mem_filter.1 hl).2).choose_spec
      have h2 := ((Finset.mem_filter.1 hl').2).choose_spec
      exact he (by rw [h1, h2, h])
    · intro b hb
      obtain ⟨l, hl⟩ := (Finset.mem_filter.1 hb).2
      have hlL : l ∈ Ls := Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hl⟩
      refine ⟨l, hlL, ?_⟩
      have h1 := ((Finset.mem_filter.1 hlL).2).choose_spec
      exact Sum.inl_injective (h1.symm.trans hl)
  have hcard : Lsᶜ.card ≤ Bsᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hLB]
    exact Nat.sub_le_sub_right hκ _
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hcard
  let eqv : {l // l ∈ Lsᶜ} ≃ {b // b ∈ t} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, htc])
  have hmemL : ∀ l, (∃ b, e l = Sum.inl b) ↔ l ∈ Ls := fun l => by simp [Ls]
  let σ : κ → ι := fun l => if h : ∃ b, e l = Sum.inl b then h.choose
    else (eqv ⟨l, Finset.mem_compl.2 fun hl => h ((hmemL l).2 hl)⟩ : ι)
  have hσ1 : ∀ l b, e l = Sum.inl b → σ l = b := by
    intro l b hl
    have h : ∃ b, e l = Sum.inl b := ⟨b, hl⟩
    simp only [σ, dif_pos h]
    exact Sum.inl_injective (h.choose_spec.symm.trans hl)
  have hσ2 : ∀ l, (¬ ∃ b, e l = Sum.inl b) → σ l ∈ Bsᶜ := by
    intro l h
    simp only [σ, dif_neg h]
    exact hts (eqv _).2
  refine ⟨σ, fun l l' h => ?_, hσ1⟩
  by_cases h1 : ∃ b, e l = Sum.inl b <;> by_cases h2 : ∃ b, e l' = Sum.inl b
  · obtain ⟨b, hb⟩ := h1
    obtain ⟨b', hb'⟩ := h2
    rw [hσ1 l b hb, hσ1 l' b' hb'] at h
    exact he (by rw [hb, hb', h])
  · exfalso
    obtain ⟨b, hb⟩ := h1
    have := hσ2 l' h2
    rw [← h, hσ1 l b hb] at this
    exact Finset.mem_compl.1 this (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hb⟩)
  · exfalso
    obtain ⟨b, hb⟩ := h2
    have := hσ2 l h1
    rw [h, hσ1 l' b hb] at this
    exact Finset.mem_compl.1 this (Finset.mem_filter.2 ⟨Finset.mem_univ _, l', hb⟩)
  · simp only [σ, dif_neg h1, dif_neg h2] at h
    have := eqv.injective (Subtype.ext h)
    exact congrArg Subtype.val this

/-- a nonzero polynomial over `K` does not vanish at some translate `c + a` of a point with complex coordinates -/
theorem exists_eval_translate_ne {K : Type*} [Field K] [Algebra ℂ K] {r : ℕ}
    {p : MvPolynomial (Fin r) K} (hp : p ≠ 0) (a : Fin r → K) :
    ∃ c : Fin r → ℂ, eval (fun j => algebraMap ℂ K (c j) + a j) p ≠ 0 := by
  classical
  let p' : MvPolynomial (Fin r) K := bind₁ (fun j => X j + C (a j)) p
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    have : bind₁ (fun j => (X j - C (a j) : MvPolynomial (Fin r) K)) p' = p := by
      simp only [p', bind₁_bind₁]
      have : (fun i => bind₁ (fun j => (X j - C (a j) : MvPolynomial (Fin r) K)) (X i + C (a i))) = X := by
        funext i
        simp [bind₁_X_right]
      rw [this]
      exact aeval_X_left_apply p
    rw [← this, h0, map_zero]
  by_contra hcon
  push_neg at hcon
  apply hp'
  haveI : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  refine funext_set (s := fun _ => Set.range (algebraMap ℂ K))
    (fun _ => Set.infinite_range_of_injective (algebraMap ℂ K).injective) fun y hy => ?_
  rw [map_zero]
  choose c hc using fun j => hy j (Set.mem_univ j)
  have := hcon c
  have e1 : ∀ (z : Fin r → K) (g : MvPolynomial (Fin r) K), eval z g = aeval z g := fun z g =>
    (RingHom.congr_fun (coe_aeval_eq_eval z) g).symm
  rw [e1] at this ⊢
  simp only [p']
  rw [aeval_bind₁]
  have e2 : (fun i => aeval y (X i + C (a i))) = fun j => algebraMap ℂ K (c j) + a j := by
    funext j; simp [hc]
  rw [e2]
  exact this

section Main

variable {K : Type} [Field K] [CharZero K] [Algebra ℂ K]

/-- **a generic point of a linear family** (statement in the header) -/
theorem exists_generic_point (N : Subfield K)
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → Derivation ℂ K K) (hD : ∀ b, ∀ c ∈ N, D b c = 0)
    (x : ι → K) (hx : ∀ b c, D b (x c) = if b = c then 1 else 0)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin N (Set.range x)) K)
    {κ : Type} [Fintype κ] [DecidableEq κ] (hκ : Fintype.card κ ≤ Fintype.card ι)
    {r : ℕ} (q : Fin r → κ → K)
    (H : ∀ P : MvPolynomial κ N, P ≠ 0 →
      ∃ c : Fin r → ℂ, aeval (fun l => ∑ j, algebraMap ℂ K (c j) * q j l) P ≠ 0) :
    ∃ (θ : Fin r → K) (v : κ → ι → K), ∀ l l',
      ∑ b, v l b * D b (∑ j, θ j * q j l') = if l = l' then 1 else 0 := by
  classical
  let A := MvPolynomial (Fin r) K
  let L := FractionRing A
  haveI : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have hinj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  -- the derivations of `A` and of `L`
  let dA : ι ⊕ Fin r → Derivation ℂ A A :=
    Sum.elim (fun b => coeffDer (D b)) (fun j => (pderiv j : Derivation K A A).restrictScalars ℂ)
  let DL : ι ⊕ Fin r → Derivation ℂ L L := fun e => extDer ℂ ((Algebra.linearMap A L).compDer (dA e))
  have hDL : ∀ e (p : A), DL e (algebraMap A L p) = algebraMap A L (dA e p) := fun e p =>
    extDer_algebraMap ℂ _ p
  have hKL : ∀ a : K, algebraMap K L a = algebraMap A L (C a) := fun a => by
    rw [IsScalarTower.algebraMap_apply K A L, MvPolynomial.algebraMap_eq]
  let xL : ι ⊕ Fin r → L := Sum.elim (fun b => algebraMap K L (x b)) (fun j => algebraMap A L (X j))
  let NL : Subfield L := N.map (algebraMap K L)
  have hNL : ∀ e, ∀ c ∈ NL, DL e c = 0 := by
    rintro e c ⟨a, ha, rfl⟩
    show DL e (algebraMap K L a) = 0
    rw [hKL, hDL]
    rcases e with b | j
    · show algebraMap A L (coeffDer (D b) (C a)) = 0
      rw [coeffDer_C, hD b a ha, map_zero, map_zero]
    · show algebraMap A L (pderiv j (C a)) = 0
      rw [pderiv_C, map_zero]
  have hxL : ∀ e e', DL e (xL e') = if e = e' then 1 else 0 := by
    intro e e'
    rcases e with b | j <;> rcases e' with c | k
    · show DL (Sum.inl b) (algebraMap K L (x c)) = _
      rw [hKL, hDL]
      show algebraMap A L (coeffDer (D b) (C (x c))) = _
      rw [coeffDer_C, hx]
      by_cases h : b = c <;> simp [h]
    · show DL (Sum.inl b) (algebraMap A L (X k)) = _
      rw [hDL]
      show algebraMap A L (coeffDer (D b) (X k)) = _
      rw [coeffDer_X, map_zero]; simp
    · show DL (Sum.inr j) (algebraMap K L (x c)) = _
      rw [hKL, hDL]
      show algebraMap A L (pderiv j (C (x c))) = _
      rw [pderiv_C, map_zero]; simp
    · show DL (Sum.inr j) (algebraMap A L (X k)) = _
      rw [hDL]
      show algebraMap A L (pderiv j (X k)) = _
      rw [pderiv_X]
      by_cases h : j = k <;> simp [h, Pi.single_apply, eq_comm]
  -- `L` is algebraic over `N[x, θ]`
  have halgL : Algebra.IsAlgebraic (Algebra.adjoin NL (Set.range xL)) L := by
    set S' := Algebra.adjoin NL (Set.range xL)
    let Tc := Subalgebra.algebraicClosure S' L
    have hS' : ∀ s : K, s ∈ Algebra.adjoin N (Set.range x) → algebraMap K L s ∈ S' := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem s hs =>
        obtain ⟨b, rfl⟩ := hs
        exact Algebra.subset_adjoin ⟨Sum.inl b, rfl⟩
      | algebraMap n =>
        exact Subalgebra.algebraMap_mem S' (⟨algebraMap K L n, n, n.2, rfl⟩ : NL)
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | mul s t _ _ hs ht => rw [map_mul]; exact mul_mem hs ht
    let ψ : Algebra.adjoin N (Set.range x) →+* S' :=
      ((algebraMap K L).comp (Algebra.adjoin N (Set.range x)).val.toRingHom).codRestrict S'
        (fun s => hS' s s.2)
    have hψ : Function.Injective ψ := fun s t h => by
      have := congrArg Subtype.val h
      exact Subtype.ext ((algebraMap K L).injective this)
    have hK : ∀ a : K, algebraMap K L a ∈ Tc := by
      intro a
      obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
      refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).2 hp0, ?_⟩
      have e1 : Polynomial.aeval (algebraMap K L a) (p.map ψ) =
          algebraMap K L (Polynomial.aeval a p) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
        rfl
      rw [e1, hpa, map_zero]
    have hA : ∀ p : A, algebraMap A L p ∈ Tc := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => rw [← hKL]; exact hK a
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j hp =>
        rw [map_mul]
        refine mul_mem hp ?_
        exact isAlgebraic_algebraMap (⟨algebraMap A L (X j), Algebra.subset_adjoin ⟨Sum.inr j, rfl⟩⟩ : S')
    refine ⟨fun l => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) l
    rw [div_eq_mul_inv]
    exact (hA a).mul (IsAlgebraic.inv (hA b))
  -- the generic combination
  let YA : κ → A := fun l => ∑ j, X j * C (q j l)
  let JA : κ → ι ⊕ Fin r → A := fun l e =>
    Sum.elim (fun b => ∑ j, X j * C (D b (q j l))) (fun j => C (q j l)) e
  have hJA : ∀ l e, dA e (YA l) = JA l e := by
    intro l e
    rcases e with b | j
    · show coeffDer (D b) (∑ j, X j * C (q j l)) = ∑ j, X j * C (D b (q j l))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, coeffDer_C, coeffDer_X, smul_zero, add_zero, smul_eq_mul]
    · show pderiv j (∑ k, X k * C (q k l)) = C (q j l)
      rw [map_sum, Finset.sum_eq_single j]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_zero, zero_add, smul_eq_mul]
        simp
      · intro k _ hk
        rw [Derivation.leibniz, pderiv_C, pderiv_X, smul_zero, zero_add, smul_eq_mul]
        simp [Pi.single_apply, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hY : AlgebraicIndependent NL (fun l : κ => algebraMap A L (YA l)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    let φN : N →+* NL := ((algebraMap K L).comp N.subtype).codRestrict NL (fun n => ⟨n, n.2, rfl⟩)
    have hφs : Function.Surjective φN := by
      rintro ⟨_, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨P', rfl⟩ := MvPolynomial.map_surjective φN hφs P
    let Gp : A := eval₂ (C.comp N.subtype) YA P'
    have hG : algebraMap A L Gp = 0 := by
      rw [← hP]
      simp only [Gp]
      rw [eval₂_comp_left (algebraMap A L), aeval_def, eval₂_map]
      congr 1
    have hG0 : Gp = 0 := hinj (by rw [hG, map_zero])
    by_contra hP0
    have hP'0 : P' ≠ 0 := fun h => hP0 (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := H P' hP'0
    apply hc
    have := congrArg (eval fun j => algebraMap ℂ K (c j)) hG0
    simp only [Gp] at this
    rw [eval₂_comp_left (eval fun j => algebraMap ℂ K (c j)), map_zero] at this
    rw [aeval_def, ← this]
    congr 1
    · ext n
      simp
      rfl
    · funext l
      simp [YA]
  obtain ⟨V, hV⟩ := GraphGenAlg.exists_dual_of_algebraicIndependent NL DL hNL xL hxL halgL _ hY
  -- a nonzero maximal minor
  let col : ι ⊕ Fin r → κ → L := fun e l => algebraMap A L (JA l e)
  have hspan : Submodule.span L (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : u = ∑ l, u l • ∑ e, V l e • col e := by
      funext l'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
      have : ∀ l, ∑ e, V l e * algebraMap A L (JA l' e) = if l = l' then 1 else 0 := fun l => by
        rw [← hV l l']
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hDL, hJA]
      simp [this]
    rw [hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
  obtain ⟨e, he, hdet⟩ := exists_cols col hspan
  obtain ⟨σ, hσ, hσe⟩ := exists_sigma hκ e he
  -- the polynomial matrix in the scaling parameter
  let ZP : Matrix κ κ (Polynomial A) := Matrix.of fun l' l =>
    (if (e l).isRight then Polynomial.X * Polynomial.C (JA l' (Sum.inl (σ l))) else 0)
      + Polynomial.C (JA l' (e l))
  have hZP : ZP.det ≠ 0 := by
    intro h0
    apply hdet
    have h1 : (Matrix.of fun l' l => col (e l) l') =
        ((algebraMap A L).comp (Polynomial.evalRingHom (0 : A))).mapMatrix ZP := by
      ext l' l
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ZP, col, RingHom.comp_apply,
        Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    rw [h1, ← RingHom.map_det, h0, map_zero]
  obtain ⟨s₀, hs₀, hs⟩ : ∃ s₀ : ℂ, s₀ ≠ 0 ∧
      Polynomial.eval (C (algebraMap ℂ K s₀) : A) ZP.det ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hZP
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (C (algebraMap ℂ K ((n : ℂ) + 1)) : A)) ?_ ?_
    · intro n n' h
      have h1 := (algebraMap ℂ K).injective (C_injective _ _ h)
      exact_mod_cast add_right_cancel h1
    · intro n
      exact hcon _ (Nat.cast_add_one_ne_zero n)
  set sK : K := algebraMap ℂ K s₀ with hsK
  have hsK0 : sK ≠ 0 := fun h => hs₀ ((algebraMap ℂ K).injective (by rw [← hsK, h, map_zero]))
  let Xs : Fin r → K := fun j => ∑ l, if e l = Sum.inr j then x (σ l) else 0
  let a : Fin r → K := fun j => algebraMap ℂ K s₀⁻¹ * Xs j
  obtain ⟨c, hc⟩ := exists_eval_translate_ne hs a
  let θ : Fin r → K := fun j => algebraMap ℂ K (c j) + a j
  -- the Jacobian of the specialised point
  let Av : κ → ι → K := fun l' b => ∑ j, θ j * D b (q j l')
  have hDθ : ∀ l j, D (σ l) (θ j) = if e l = Sum.inr j then sK⁻¹ else 0 := by
    intro l j
    simp only [θ, a, Xs, map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz, smul_eq_mul,
      mul_zero, add_zero, map_sum]
    have : ∀ l'', D (σ l) (if e l'' = Sum.inr j then x (σ l'') else 0) =
        if l'' = l then (if e l = Sum.inr j then 1 else 0) else 0 := by
      intro l''
      by_cases h1 : l'' = l
      · subst h1
        by_cases h2 : e l'' = Sum.inr j <;> simp [h2, hx]
      · by_cases h2 : e l'' = Sum.inr j
        · have hne : ¬ σ l = σ l'' := fun h => h1 (hσ h).symm
          simp [h2, hx, h1, hne]
        · simp [h2, h1]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, hsK, map_inv₀]
    split_ifs <;> simp
  have hJt : ∀ l' l, D (σ l) (∑ j, θ j * q j l') =
      Av l' (σ l) + ∑ j, (if e l = Sum.inr j then sK⁻¹ else 0) * q j l' := by
    intro l' l
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hDθ, smul_eq_mul, smul_eq_mul]
    ring
  let Jt : Matrix κ κ K := Matrix.of fun l' l => D (σ l) (∑ j, θ j * q j l')
  let u : κ → K := fun l => if (e l).isRight then sK else 1
  have hu0 : ∀ l, u l ≠ 0 := fun l => by simp only [u]; split_ifs <;> simp [hsK0]
  have hevA : ∀ l' b, eval θ (JA l' (Sum.inl b)) = Av l' b := fun l' b => by simp [JA, Av]
  have hevQ : ∀ l' j, eval θ (JA l' (Sum.inr j)) = q j l' := fun l' j => by simp [JA]
  have hZK : ((eval θ).comp (Polynomial.evalRingHom (C sK : A))).mapMatrix ZP = Jt * Matrix.diagonal u := by
    ext l' l
    rw [Matrix.mul_diagonal]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ZP, Matrix.of_apply, RingHom.comp_apply,
      Polynomial.coe_evalRingHom, Jt, hJt, u]
    rcases hel : e l with b | j
    · have hb : σ l = b := hσe l b hel
      simp [hevA, hb]
    · simp only [Sum.isRight_inr, if_true, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, map_add, map_mul, eval_C, hevA, hevQ, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      field_simp
  have hJdet : Jt.det ≠ 0 := by
    intro h0
    apply hc
    have h1 := congrArg Matrix.det hZK
    rw [← RingHom.map_det, Matrix.det_mul, h0, zero_mul] at h1
    exact h1
  -- the dual vectors
  have hunit : IsUnit Jt.transpose.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hJdet
  let W : Matrix κ κ K := Jt.transpose⁻¹
  have hW : W * Jt.transpose = 1 := Matrix.nonsing_inv_mul _ hunit
  refine ⟨θ, fun l b => ∑ k, W l k * (if σ k = b then 1 else 0), fun l l' => ?_⟩
  have h2 : ∑ b, (∑ k, W l k * (if σ k = b then 1 else 0)) * D b (∑ j, θ j * q j l') =
      ∑ k, W l k * D (σ k) (∑ j, θ j * q j l') := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  rw [h2]
  have h3 := congrFun (congrFun hW l) l'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Jt, Matrix.of_apply, Matrix.one_apply] at h3
  exact h3

end Main

end GenPoint

end S45

end Circle
