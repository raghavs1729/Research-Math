import P.S5.TwoVar

/-!
# S5/TwoPrime — `(𝒫̃(t₁), 𝒫̃(t₂))` is prime in `ℂ[ξ, t₁, t₂][1/(t₁ t₂ (t₂ − t₁))]`

`τ` carries `F₁ = f(t₁^Q, ξ_lo)` to `t₁^L 𝒫̃(t₁)` and `F₂ = f(t₂^Q, ξ_{lo+1})` to `t₂^L 𝒫̃(t₂)`; `F₁`, `F₂`
are prime polynomials in disjoint sets of variables, so `(F₁, F₂)` is prime by the library fact
**(L.tensor)** (`LTensor`): over `ℂ` (algebraically closed) the tensor product of two domains is a domain
(Milne, *Algebraic Geometry*, Prop. 4.15; Bourbaki, *Algèbre* V §17). Localizing and pulling back along the
automorphism `σ = τ⁻¹` gives the claim (`J'_prime`).
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **(L.tensor)** (named library fact): prime polynomials in disjoint variables over `ℂ` generate a prime
ideal (`ℂ[σ]/(p) ⊗_ℂ ℂ[τ]/(q)` is a domain, `ℂ` algebraically closed) -/
def LTensor : Prop :=
  ∀ {σ τ : Type} (p : MvPolynomial σ ℂ) (q : MvPolynomial τ ℂ), Prime p → Prime q →
    (Ideal.span ({MvPolynomial.rename Sum.inl p, MvPolynomial.rename Sum.inr q} :
      Set (MvPolynomial (σ ⊕ τ) ℂ))).IsPrime

theorem prime_rename_of_injective {σ τ : Type} (e : σ → τ) (he : Function.Injective e)
    (p : MvPolynomial σ ℂ) (hp : Prime p) : Prime (MvPolynomial.rename e p) := by
  let e' := Equiv.ofInjective e he
  have hren : MvPolynomial.rename e p =
      MvPolynomial.rename ((↑) : Set.range e → τ) (MvPolynomial.rename e' p) := by
    rw [MvPolynomial.rename_rename]; rfl
  have h1 : Prime (MvPolynomial.rename e' p) :=
    (MulEquiv.prime_iff (MvPolynomial.renameEquiv ℂ e').toMulEquiv).mpr hp
  rw [hren]
  exact (MvPolynomial.prime_rename_iff (Set.range e)).mpr h1

variable (i : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)

/-- `ℂ[ξ] → Big` -/
def ιR : Rξ m₁ m₂ m₃ →+* Big m₁ m₂ m₃ :=
  (MvPolynomial.rename (fun p : Idx m₁ m₂ m₃ × ℤ => (some (some p) : W2 m₁ m₂ m₃))).toRingHom

/-- `ℂ[ξ][t₁][t₂] → Big` -/
def ι₂ : (Rξ m₁ m₂ m₃)[X][X] →+* Big m₁ m₂ m₃ :=
  eval₂RingHom (eval₂RingHom ιR t₁B) t₂B

theorem ι₂_C (q : (Rξ m₁ m₂ m₃)[X]) : ι₂ (C q) = eval₂ ιR t₁B q := by simp [ι₂]

theorem ι₂_mapC (q : (Rξ m₁ m₂ m₃)[X]) : ι₂ (q.map C) = eval₂ ιR t₂B q := by
  rw [ι₂, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext r <;> simp

/-- `F₁ = f(t₁^Q, ξ_{·,lo})`, `F₂ = f(t₂^Q, ξ_{·,lo+1})` -/
def F₁B (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Big m₁ m₂ m₃ :=
  MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (t₁B ^ Q) (fun a => ξB (a, lo a))) f
def F₂B (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Big m₁ m₂ m₃ :=
  MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (t₂B ^ Q) (fun a => ξB (a, lo a + 1))) f

/-- a ring hom out of `ℂ[ξ][T]` fixing the constants commutes with `aeval` -/
theorem ringHom_aeval (φ : (Rξ m₁ m₂ m₃)[X] →+* Big m₁ m₂ m₃)
    (hφ : ∀ r : ℂ, φ (C (MvPolynomial.C r)) = MvPolynomial.C r) (g : ZX m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    φ (MvPolynomial.aeval g f) = MvPolynomial.aeval (fun o => φ (g o)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq, hφ]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p o hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

theorem eval₂_genX (t : Big m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) :
    eval₂ ιR t (Circle.S5.genX lo hi a) = XB lo hi a t := by
  simp [Circle.S5.genX, XB, eval₂_finsetSum, ιR, ξB]

variable {i lo hi}

/-- `τ(F₁) = 𝒫(t₁)`, `τ(F₂) = 𝒫(t₂)` -/
theorem tauB_F₁ (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList i f) :
    tauB i lo hi (F₁B lo Q f) = eval₂ ιR t₁B (genRoot Q lo hi f) := by
  have h1 : eval₂ ιR t₁B (genRoot Q lo hi f) =
      MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => eval₂ ιR t₁B (Option.elim o (X ^ Q) (Circle.S5.genX lo hi))) f :=
    ringHom_aeval (eval₂RingHom ιR t₁B) (fun r => by simp [ιR]) _ f
  rw [h1, F₁B, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro o c ho hc
  cases o with
  | none => simp [tauB_t₁]
  | some a =>
    have ha : listOf a = i := hf c (MvPolynomial.mem_support_iff.mpr hc) a (Finsupp.mem_support_iff.mp ho)
    simp [eval₂_genX, tauB, ξB, tauV, ha]

theorem tauB_F₂ (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList i f) :
    tauB i lo hi (F₂B lo Q f) = eval₂ ιR t₂B (genRoot Q lo hi f) := by
  have h1 : eval₂ ιR t₂B (genRoot Q lo hi f) =
      MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => eval₂ ιR t₂B (Option.elim o (X ^ Q) (Circle.S5.genX lo hi))) f :=
    ringHom_aeval (eval₂RingHom ιR t₂B) (fun r => by simp [ιR]) _ f
  rw [h1, F₂B, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro o c ho hc
  cases o with
  | none => simp [tauB_t₂]
  | some a =>
    have ha : listOf a = i := hf c (MvPolynomial.mem_support_iff.mpr hc) a (Finsupp.mem_support_iff.mp ho)
    simp [eval₂_genX, tauB, ξB, tauV, ha]

/-- `(F₁, F₂)` is prime (from **(L.tensor)**) -/
theorem J₀_prime (hL : LTensor) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hp : Prime (substTQ Q f)) :
    (Ideal.span ({F₁B lo Q f, F₂B lo Q f} : Set (Big m₁ m₂ m₃))).IsPrime := by
  classical
  set S₁ : Set (W2 m₁ m₂ m₃) := {w | w = none ∨ ∃ a, w = some (some (a, lo a))}
  let e₁ : ZX m₁ m₂ m₃ → {w // w ∈ S₁} := fun o => Option.elim o ⟨none, Or.inl rfl⟩
    (fun a => ⟨some (some (a, lo a)), Or.inr ⟨a, rfl⟩⟩)
  let e₂ : ZX m₁ m₂ m₃ → {w // ¬ w ∈ S₁} := fun o => Option.elim o
    ⟨some none, by rintro (h | ⟨a, h⟩) <;> cases h⟩
    (fun a => ⟨some (some (a, lo a + 1)), by
      rintro (h | ⟨b, h⟩)
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h; omega⟩)
  have he₁ : Function.Injective e₁ := by
    intro o o' h
    cases o <;> cases o' <;> simp_all [e₁, Subtype.ext_iff]
  have he₂ : Function.Injective e₂ := by
    intro o o' h
    cases o <;> cases o' <;> simp_all [e₂, Subtype.ext_iff]
  have hP := hL _ _ (prime_rename_of_injective e₁ he₁ _ hp) (prime_rename_of_injective e₂ he₂ _ hp)
  let E := MvPolynomial.renameEquiv ℂ (Equiv.sumCompl (fun w : W2 m₁ m₂ m₃ => w ∈ S₁))
  have hmap := Ideal.map_isPrime_of_equiv E.toRingEquiv
    (I := Ideal.span ({MvPolynomial.rename Sum.inl (MvPolynomial.rename e₁ (substTQ Q f)),
      MvPolynomial.rename Sum.inr (MvPolynomial.rename e₂ (substTQ Q f))} : Set _))
  rw [Ideal.map_span, Set.image_pair] at hmap
  have h1 : E.toRingEquiv
      (MvPolynomial.rename Sum.inl (MvPolynomial.rename e₁ (substTQ Q f))) = F₁B lo Q f := by
    change MvPolynomial.rename _ (MvPolynomial.rename Sum.inl
      (MvPolynomial.rename e₁ (substTQ Q f))) = _
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, F₁B, substTQ, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 2
    funext o
    cases o <;> simp [e₁, t₁B, ξB]
  have h2 : E.toRingEquiv
      (MvPolynomial.rename Sum.inr (MvPolynomial.rename e₂ (substTQ Q f))) = F₂B lo Q f := by
    change MvPolynomial.rename _ (MvPolynomial.rename Sum.inr
      (MvPolynomial.rename e₂ (substTQ Q f))) = _
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, F₂B, substTQ, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    congr 2
    funext o
    cases o <;> simp [e₂, t₂B, ξB]
  convert hmap using 3
  · exact h1.symm
  · rw [Set.singleton_eq_singleton_iff]; exact h2.symm

/-- **`(𝒫̃(t₁), 𝒫̃(t₂))` is prime in `R2`** -/
theorem J'_prime (hL : LTensor) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList i f)
    (hp : Prime (substTQ Q f)) (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P)
    (h2 : TwoDigits i lo hi)
    (hpt : ∃ v : W2 m₁ m₂ m₃ → ℂ, MvPolynomial.eval v (F₁B lo Q f) = 0 ∧
      MvPolynomial.eval v (F₂B lo Q f) = 0 ∧ MvPolynomial.eval v sB ≠ 0) :
    (Ideal.span ({algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (ι₂ (C P)),
      algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (ι₂ (P.map C))} : Set (R2 m₁ m₂ m₃))).IsPrime := by
  classical
  set A := algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃)
  set J₀ := Ideal.span ({F₁B lo Q f, F₂B lo Q f} : Set (Big m₁ m₂ m₃))
  have hJ₀ := J₀_prime hL Q f hp (lo := lo)
  obtain ⟨v, hv1, hv2, hvs⟩ := hpt
  have hker : J₀ ≤ RingHom.ker (MvPolynomial.eval v) := by
    rw [Ideal.span_le]
    rintro x (rfl | h)
    · exact hv1
    · rw [Set.mem_singleton_iff.mp h]; exact hv2
  have hdisj : Disjoint ((Submonoid.powers (sB : Big m₁ m₂ m₃) : Set (Big m₁ m₂ m₃))) (J₀ : Set _) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    have := hker hx
    rw [RingHom.mem_ker, map_pow] at this
    exact hvs (pow_eq_zero_iff'.mp this).1
  have hJ₀R := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (sB : Big m₁ m₂ m₃))
    (R2 m₁ m₂ m₃) J₀ hJ₀ hdisj
  rw [Ideal.map_span, Set.image_pair] at hJ₀R
  set J₀R := Ideal.span ({A (F₁B lo Q f), A (F₂B lo Q f)} : Set (R2 m₁ m₂ m₃))
  set J' := Ideal.span ({A (ι₂ (C P)), A (ι₂ (P.map C))} : Set (R2 m₁ m₂ m₃))
  -- `τ(F_k) = t_k^L 𝒫̃(t_k)`
  have e1 : tauR i lo hi (A (F₁B lo Q f)) = A t₁B ^ L * A (ι₂ (C P)) := by
    rw [tauR_alg, tauB_F₁ Q f hf, hP, eval₂_mul, eval₂_X_pow, ι₂_C, map_mul, map_pow]
  have e2 : tauR i lo hi (A (F₂B lo Q f)) = A t₂B ^ L * A (ι₂ (P.map C)) := by
    rw [tauR_alg, tauB_F₂ Q f hf, hP, eval₂_mul, eval₂_X_pow, ι₂_mapC, map_mul, map_pow]
  have hst := sig_tau h2 (i := i) (lo := lo) (hi := hi)
  have hts := tau_sig h2 (i := i) (lo := lo) (hi := hi)
  have hsig1 : sigR i lo hi (A t₁B) = A t₁B := by rw [sigR_alg, sigB_t₁]
  have hsig2 : sigR i lo hi (A t₂B) = A t₂B := by rw [sigR_alg, sigB_t₂]
  have key : J' = J₀R.comap (sigR i lo hi) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | h)
      · show sigR i lo hi (A (ι₂ (C P))) ∈ J₀R
        have h1 : sigR i lo hi (tauR i lo hi (A (F₁B lo Q f))) = A (F₁B lo Q f) := by
          rw [← RingHom.comp_apply, hst, RingHom.id_apply]
        rw [e1, map_mul, map_pow, hsig1] at h1
        have hmem : A (F₁B lo Q f) ∈ J₀R := Ideal.subset_span (Set.mem_insert _ _)
        rw [← h1] at hmem
        exact (Ideal.unit_mul_mem_iff_mem _ (isUnit_t₁.pow L)).mp hmem
      · rw [Set.mem_singleton_iff.mp h]
        show sigR i lo hi (A (ι₂ (P.map C))) ∈ J₀R
        have h1 : sigR i lo hi (tauR i lo hi (A (F₂B lo Q f))) = A (F₂B lo Q f) := by
          rw [← RingHom.comp_apply, hst, RingHom.id_apply]
        rw [e2, map_mul, map_pow, hsig2] at h1
        have hmem : A (F₂B lo Q f) ∈ J₀R := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        rw [← h1] at hmem
        exact (Ideal.unit_mul_mem_iff_mem _ (isUnit_t₂.pow L)).mp hmem
    · intro x hx
      have hle : J₀R ≤ J'.comap (tauR i lo hi) := by
        rw [Ideal.span_le]
        rintro y (rfl | h)
        · show tauR i lo hi (A (F₁B lo Q f)) ∈ J'
          rw [e1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · rw [Set.mem_singleton_iff.mp h]
          show tauR i lo hi (A (F₂B lo Q f)) ∈ J'
          rw [e2]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have := hle (Ideal.mem_comap.mp hx)
      rw [Ideal.mem_comap, ← RingHom.comp_apply, hts, RingHom.id_apply] at this
      exact this
  rw [key]
  exact Ideal.IsPrime.comap _

end Circle.S5c
