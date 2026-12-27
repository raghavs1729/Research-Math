import P.QD.CPList

/-!
# QD/CPGeneric — the list-level parametrization from a linear space with a polynomial spanning family

Source: `w3-norm.tex` l.213–218: "`F_i(w,·)` vanishes on `L_i ∩ ker n_i` … `L_i ∩ ker n_i` has a basis rational in
`(w,x)`. Evaluating a combination of this basis with independent indeterminate coefficients `θ` gives a rational map
whose image is dense in `{F_i = 0}`".

Setting: `Ω` an infinite field with an injective `j : ℂ[w, x] → Ω` (the generic point `(w, x)`; in the application
`Ω = K̄`, `j = evw w`), `N_1, …, N_k : Idx → ℂ[w, x]` (a spanning family of `L_i ∩ ker n_i`, denominators cleared: the
space is linear, so a rational basis can be scaled to a polynomial one). For `c ∈ Ω^k` the point
`pt c = (w, Σ_r c_r N_r(w,x) on list i, x on the other lists)`.

* `listParam_of_generic`: if `F` vanishes at `pt c` for every `c` (vanishing on the space), and some `pt c₀` is a
  generic point of `{F = 0}` among polynomials in `(w, x_i)` (density), then `ListParam i F`, with
  `φ(x_a) = Σ_r θ_r N_r(a)` (`a` on list `i`), `t = (x, θ)`.
-/

open MvPolynomial

noncomputable section

namespace Circle.CP

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

section Generic

variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω] (j : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Ω) (i : Fin 3) {k : ℕ}
  (N : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)

/-- the point `(w, Σ_r c_r N_r on list i, x elsewhere)` of `Ω` -/
def ptC (c : Fin k → Ω) : ZX m₁ m₂ m₃ → Ω :=
  fun o => Option.elim o (j (X none)) fun a => if listOf a = i then ∑ r, c r * j (N r a) else j (X (some a))

/-- `x_a ↦ Σ_r θ_r N_r(a)` on list `i`, into `ℂ[w, x][θ]` -/
def phiA : 𝒜 →ₐ[ℂ] MvPolynomial (Fin k) 𝒜 :=
  aeval fun o => Option.elim o (C (X none)) fun a =>
    if listOf a = i then ∑ r, (X r : MvPolynomial (Fin k) 𝒜) * C (N r a) else C (X (some a))

/-- specialization `θ ↦ c` of `ℂ[w, x][θ]` in `Ω` -/
def evC (c : Fin k → Ω) : MvPolynomial (Fin k) 𝒜 →+* Ω := eval₂Hom (j : 𝒜 →+* Ω) c

theorem evC_phiA (c : Fin k → Ω) (G : 𝒜) : evC j c (phiA i N G) = aeval (ptC j i N c) G := by
  have : (evC j c).comp (phiA i N : 𝒜 →+* MvPolynomial (Fin k) 𝒜) =
      (aeval (ptC j i N c) : 𝒜 →ₐ[ℂ] Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [show (C z : 𝒜) = algebraMap ℂ 𝒜 z from rfl, AlgHom.commutes, AlgHom.commutes]
      rw [show algebraMap ℂ (MvPolynomial (Fin k) 𝒜) z = C (algebraMap ℂ 𝒜 z) from rfl]
      simp only [evC, coe_eval₂Hom, eval₂_C, RingHom.coe_coe, AlgHom.commutes]
    · rintro (_ | a)
      · simp [evC, phiA, ptC]
      · simp only [RingHom.comp_apply, RingHom.coe_coe, phiA, aeval_X, Option.elim, ptC]
        split_ifs with h
        · simp [evC]
        · simp [evC]
  exact congrArg (fun f => f G) this

/-- a polynomial in `θ` over `ℂ[w, x]` vanishing at every `c ∈ Ω^k` is zero -/
theorem eq_zero_of_evC [Infinite Ω] (hj : Function.Injective j) (P : MvPolynomial (Fin k) 𝒜)
    (h : ∀ c : Fin k → Ω, evC j c P = 0) : P = 0 := by
  have h1 : MvPolynomial.map (j : 𝒜 →+* Ω) P = 0 := by
    apply MvPolynomial.funext
    intro c
    rw [MvPolynomial.eval_map, map_zero]
    exact h c
  exact MvPolynomial.map_injective (j : 𝒜 →+* Ω) hj (h1.trans (map_zero _).symm)

/-- `ℂ[w, x] → ℂ[w, (x, θ)]` -/
def incl : 𝒜 →ₐ[ℂ] MvPolynomial (Option (Idx m₁ m₂ m₃ ⊕ Fin k)) ℂ :=
  aeval fun o : ZX m₁ m₂ m₃ => X (o.map Sum.inl)

/-- `ℂ[w, x][θ] → ℂ[w, (x, θ)]` -/
def vHom : MvPolynomial (Fin k) 𝒜 →+* MvPolynomial (Option (Idx m₁ m₂ m₃ ⊕ Fin k)) ℂ :=
  eval₂Hom (incl (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (k := k)).toRingHom fun r => X (some (Sum.inr r))

/-- `ℂ[w, (x, θ)] → ℂ[w, x][θ]` -/
def uHom : MvPolynomial (Option (Idx m₁ m₂ m₃ ⊕ Fin k)) ℂ →ₐ[ℂ] MvPolynomial (Fin k) 𝒜 :=
  aeval fun o => match o with
    | none => C (X none)
    | some (Sum.inl a) => C (X (some a))
    | some (Sum.inr r) => X r

theorem uHom_incl (p : 𝒜) : uHom (k := k) (incl p) = C p := by
  have : (uHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (k := k)).toRingHom.comp
      (incl (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (k := k)).toRingHom = (C : 𝒜 →+* MvPolynomial (Fin k) 𝒜) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show (C z : 𝒜) = algebraMap ℂ 𝒜 z from rfl, AlgHom.commutes, AlgHom.commutes]
      rfl
    · rintro (_ | a)
      · simp [incl, uHom]
      · simp [incl, uHom]
  exact congrArg (fun f => f p) this

theorem uHom_vHom (P : MvPolynomial (Fin k) 𝒜) : uHom (vHom P) = P := by
  have : (uHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (k := k)).toRingHom.comp
      (vHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (k := k)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply, vHom, coe_eval₂Hom, eval₂_C]
      exact uHom_incl p
    · intro r
      simp [vHom, uHom]
  exact congrArg (fun f => f P) this

theorem vHom_injective : Function.Injective (vHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (k := k)) :=
  Function.LeftInverse.injective uHom_vHom

/-- **the list-level parametrization from vanishing on the space and one generic point** -/
theorem listParam_of_generic [Infinite Ω] (hj : Function.Injective j) (F : 𝒜)
    (hvan : ∀ c : Fin k → Ω, aeval (ptC j i N c) F = 0)
    (hgen : ∃ c₀ : Fin k → Ω, ∀ G : 𝒜, OnlyList i G → aeval (ptC j i N c₀) G = 0 → F ∣ G) :
    ListParam i F := by
  classical
  let R := MvPolynomial (Option (Idx m₁ m₂ m₃ ⊕ Fin k)) ℂ
  let φ : 𝒜 →ₐ[ℂ] FractionRing R := aeval fun o => algebraMap R (FractionRing R) (vHom (phiA i N (X o)))
  have hφ : ∀ G : 𝒜, φ G = algebraMap R (FractionRing R) (vHom (phiA i N G)) := by
    have : (φ : 𝒜 →+* FractionRing R) =
        ((algebraMap R (FractionRing R)).comp vHom).comp (phiA i N : 𝒜 →+* MvPolynomial (Fin k) 𝒜) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [show (C z : 𝒜) = algebraMap ℂ 𝒜 z from rfl, AlgHom.commutes, AlgHom.commutes]
        rw [show algebraMap ℂ (MvPolynomial (Fin k) 𝒜) z = C (algebraMap ℂ 𝒜 z) from rfl]
        simp only [vHom, coe_eval₂Hom, eval₂_C]
        rw [IsScalarTower.algebraMap_apply ℂ R (FractionRing R)]
        show _ = algebraMap R (FractionRing R) (incl (algebraMap ℂ 𝒜 z))
        rw [AlgHom.commutes]
      · intro o
        simp only [RingHom.comp_apply, RingHom.coe_coe, φ, aeval_X]
    exact fun G => congrArg (fun f => f G) this
  refine ⟨Idx m₁ m₂ m₃ ⊕ Fin k, φ, ?_, ?_, ?_⟩
  · rw [hφ]
    simp [phiA, vHom, incl]
    rfl
  · rw [hφ]
    have : phiA i N F = 0 := eq_zero_of_evC j hj _ fun c => by rw [evC_phiA]; exact hvan c
    rw [this, map_zero, map_zero]
  · intro G hG hφG
    obtain ⟨c₀, hc₀⟩ := hgen
    rw [hφ] at hφG
    have h1 : vHom (phiA i N G) = 0 :=
      IsFractionRing.injective R (FractionRing R) (hφG.trans (map_zero _).symm)
    have h2 : phiA i N G = 0 := vHom_injective (h1.trans (map_zero _).symm)
    refine hc₀ G hG ?_
    rw [← evC_phiA, h2, map_zero]

end Generic

end Circle.CP
