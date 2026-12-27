import P.S45.DualPotential
import P.S45.GraphGenAlg
import P.Circle.ValStatements
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# S45/GenPointRed — reduction to polynomials over `ℂ[z]` (glue of B6)

* `Nz`: the subfield `ℂ(z)` of `K̄`; it contains `ℂ` and `z`, and the `∂_b` vanish on it (`Dx_Nz`).
* `clear_denominators`: a nonzero polynomial `P` over `ℂ(z)` in the variables of list `i` other than `a₀` gives a
  nonzero `F ∈ ℂ[z, x]`, `OnlyList i`, of degree `0` in `x_{a₀}`, with `F(z, y) = d · P(y)` for all `y`.
* `exists_var_of_vanish`: a nonzero `OnlyList i` polynomial vanishing over infinitely many values of `z` has positive
  degree in some variable of list `i`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace GenPoint

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `p ↦ p(z)` -/
def zHom (m₁ m₂ m₃ : ℕ) : Polynomial ℂ →+* Kbar m₁ m₂ m₃ := (Polynomial.aeval (zBar m₁ m₂ m₃)).toRingHom

/-- `ℂ(z) ⊆ K̄` -/
def Nz (m₁ m₂ m₃ : ℕ) : Subfield (Kbar m₁ m₂ m₃) := Subfield.closure ((zHom m₁ m₂ m₃).range : Set _)

theorem algebraMap_mem_Nz (c : ℂ) : algebraMap ℂ 𝕂 c ∈ Nz m₁ m₂ m₃ :=
  Subfield.subset_closure ⟨Polynomial.C c, by simp [zHom]⟩

theorem zBar_mem_Nz : zBar m₁ m₂ m₃ ∈ Nz m₁ m₂ m₃ :=
  Subfield.subset_closure ⟨Polynomial.X, by simp [zHom]⟩

theorem Dx_zBar (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) : Dx b (zBar m₁ m₂ m₃) = 0 := by
  show Dx b (polyBar (X none)) = 0
  unfold polyBar
  rw [hDx b, pderiv_X_of_ne (Option.some_ne_none b).symm, map_zero, map_zero]

theorem Dx_zHom (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) (p : Polynomial ℂ) : Dx b (zHom m₁ m₂ m₃ p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    have e : zHom m₁ m₂ m₃ (Polynomial.monomial n a) = algebraMap ℂ 𝕂 a * zBar m₁ m₂ m₃ ^ n := by
      simp [zHom, Polynomial.aeval_monomial]
    rw [e, Derivation.leibniz, Derivation.map_algebraMap, Derivation.leibniz_pow, Dx_zBar hDx]
    simp

theorem Dx_Nz (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) : ∀ c ∈ Nz m₁ m₂ m₃, Dx b c = 0 := by
  intro c hc
  induction hc using Subfield.closure_induction with
  | mem x hx => obtain ⟨p, rfl⟩ := hx; exact Dx_zHom hDx b p
  | one => exact Derivation.map_one_eq_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, map_zero]
    · have h1 : Dx b (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ h0]; exact Derivation.map_one_eq_zero _
      rw [Derivation.leibniz, hx, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left h0
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

/-- the variables of list `i` other than `a₀` -/
abbrev Kap (i : Fin 3) (a₀ : Idx m₁ m₂ m₃) := {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ a₀}

/-- `z` and the variables of `Kap i a₀` inside `ZX` -/
def inc (i : Fin 3) (a₀ : Idx m₁ m₂ m₃) : Option (Kap i a₀) → ZX m₁ m₂ m₃ :=
  fun o => Option.elim o none fun l => some l.1

theorem inc_injective (i : Fin 3) (a₀ : Idx m₁ m₂ m₃) : Function.Injective (inc i a₀) := by
  intro o o' h
  rcases o with _ | l <;> rcases o' with _ | l'
  · rfl
  · simp [inc] at h
  · simp [inc] at h
  · simp only [inc, Option.elim, Option.some.injEq] at h
    rw [Subtype.ext h]

/-- the `x`-variables are algebraically independent over `ℂ(z)` -/
theorem xBar_algebraicIndependent (hDx : PdExt Dx) (i : Fin 3) (a₀ : Idx m₁ m₂ m₃) :
    AlgebraicIndependent (Nz m₁ m₂ m₃) (fun l : Kap i a₀ => xBar l.1) := by
  classical
  let e := Fintype.equivFin (Kap i a₀)
  have h := GraphGenAlg.algebraicIndependent_of_derivations (Nz m₁ m₂ m₃) (fun j => Dx (e.symm j).1)
    (fun j a ha => Dx_Nz hDx _ a ha) (fun k => xBar (e.symm k).1) (fun j k => by
      rw [pd_x hDx]
      by_cases hjk : j = k
      · subst hjk; simp
      · have : (e.symm k).1 ≠ (e.symm j).1 := fun h => hjk (e.symm.injective (Subtype.ext h)).symm
        simp [this, hjk])
  have h2 := h.comp e e.injective
  simpa [Function.comp_def] using h2

set_option maxHeartbeats 1000000 in
/-- **clearing the denominators** (statement in the header) -/
theorem clear_denominators (hDx : PdExt Dx) (i : Fin 3) (a₀ : Idx m₁ m₂ m₃)
    (P : MvPolynomial (Kap i a₀) (Nz m₁ m₂ m₃)) (hP : P ≠ 0) :
    ∃ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ, F ≠ 0 ∧ OnlyList i F ∧ degreeOf (some a₀) F = 0 ∧
      ∃ d : 𝕂, ∀ y : Idx m₁ m₂ m₃ → 𝕂,
        aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (zBar m₁ m₂ m₃) y) F =
          d * aeval (fun l : Kap i a₀ => y l.1) P := by
  classical
  have hfrac : ∀ s, ∃ num den : Polynomial ℂ, zHom m₁ m₂ m₃ den ≠ 0 ∧
      zHom m₁ m₂ m₃ num = zHom m₁ m₂ m₃ den * (P.coeff s : 𝕂) := by
    intro s
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (P.coeff s).2
    rw [Subring.closure_eq] at hy hz
    obtain ⟨n, rfl⟩ := hy
    obtain ⟨dd, rfl⟩ := hz
    by_cases h0 : zHom m₁ m₂ m₃ dd = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [h0, div_zero] at hyz
      simp [← hyz]
    · exact ⟨n, dd, h0, by rw [← hyz]; field_simp⟩
  choose num den hden hnum using hfrac
  set D := ∏ s ∈ P.support, den s with hDdef
  set cP : (Kap i a₀ →₀ ℕ) → Polynomial ℂ := fun s => num s * ∏ s' ∈ P.support.erase s, den s' with hcPdef
  have hcP : ∀ s ∈ P.support, zHom m₁ m₂ m₃ (cP s) = zHom m₁ m₂ m₃ D * (P.coeff s : 𝕂) := by
    intro s hs
    simp only [hcPdef, hDdef]
    rw [map_mul, hnum s, ← Finset.mul_prod_erase P.support den hs, map_mul]
    ring
  have hD0 : zHom m₁ m₂ m₃ D ≠ 0 := by
    rw [hDdef, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun s _ => hden s
  let F₁ : MvPolynomial (Option (Kap i a₀)) ℂ := ∑ s ∈ P.support,
    Polynomial.aeval (X none : MvPolynomial (Option (Kap i a₀)) ℂ) (cP s) * ∏ l ∈ s.support, X (some l) ^ s l
  have hinc := inc_injective i a₀
  have heval : ∀ y : Idx m₁ m₂ m₃ → 𝕂,
      aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (zBar m₁ m₂ m₃) y) (rename (inc i a₀) F₁) =
        zHom m₁ m₂ m₃ D * aeval (fun l : Kap i a₀ => y l.1) P := by
    intro y
    rw [aeval_rename, aeval_def (R := Nz m₁ m₂ m₃), eval₂_eq, Finset.mul_sum]
    simp only [F₁, map_sum, map_mul, map_prod, map_pow, aeval_X]
    refine Finset.sum_congr rfl fun s hs => ?_
    have e1 : aeval ((fun o : ZX m₁ m₂ m₃ => Option.elim o (zBar m₁ m₂ m₃) y) ∘ inc i a₀)
        (Polynomial.aeval (X none : MvPolynomial (Option (Kap i a₀)) ℂ) (cP s)) = zHom m₁ m₂ m₃ (cP s) := by
      rw [← Polynomial.aeval_algHom_apply, aeval_X]
      rfl
    rw [e1, hcP s hs, mul_assoc]
    rfl
  have hsup : ∀ c ∈ (rename (inc i a₀) F₁).support, ∀ o, o ∉ Set.range (inc i a₀) → c o = 0 := by
    intro c hc o ho
    rw [support_rename_of_injective hinc] at hc
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hc
    exact Finsupp.mapDomain_of_notMem_range _ _ ho
  refine ⟨rename (inc i a₀) F₁, ?_, ?_, ?_, zHom m₁ m₂ m₃ D, heval⟩
  · intro h0
    have h1 := heval (fun a => xBar a)
    rw [h0, map_zero] at h1
    have hx0 := (mul_eq_zero.1 h1.symm).resolve_left hD0
    exact hP ((algebraicIndependent_iff.1 (xBar_algebraicIndependent hDx i a₀)) P hx0)
  · intro c hc a hca
    by_contra hl
    apply hca
    refine hsup c hc _ ?_
    rintro ⟨o, ho⟩
    rcases o with _ | l
    · simp [inc] at ho
    · simp only [inc, Option.elim, Option.some.injEq] at ho
      exact hl (ho ▸ l.2.1)
  · refine Nat.lt_one_iff.1 ((degreeOf_lt_iff one_pos).2 fun c hc => ?_)
    rw [hsup c hc]
    · exact one_pos
    · rintro ⟨o, ho⟩
      rcases o with _ | l
      · simp [inc] at ho
      · simp only [inc, Option.elim, Option.some.injEq] at ho
        exact l.2.2 ho

theorem poly_eval_aux (z : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    Polynomial.eval z (aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o Polynomial.X 0) f) =
      eval (fun o : ZX m₁ m₂ m₃ => Option.elim o z 0) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => rcases o with _ | a <;> simp [hp]

/-- a nonzero `OnlyList i` polynomial vanishing over infinitely many `z` involves a variable of list `i` -/
theorem exists_var_of_vanish (i : Fin 3) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf0 : f ≠ 0) (hfl : OnlyList i f)
    {Z : Set ℂ} (hZ : Z.Infinite) (hv : ∀ z ∈ Z, ∃ x : Idx m₁ m₂ m₃ → ℂ, evalZX (z, x) f = 0) :
    ∃ a₀, listOf a₀ = i ∧ degreeOf (some a₀) f ≠ 0 := by
  classical
  by_contra hcon
  have hcon' : ∀ a₀ : Idx m₁ m₂ m₃, listOf a₀ = i → degreeOf (some a₀) f = 0 := fun a₀ hl => by
    by_contra h; exact hcon ⟨a₀, hl, h⟩
  have hm : ∀ m ∈ f.support, ∀ a : Idx m₁ m₂ m₃, m (some a) = 0 := by
    intro m hm a
    by_contra hma
    have hl := hfl m hm a hma
    have := (degreeOf_lt_iff one_pos).1 (by rw [hcon' a hl]; exact one_pos) m hm
    omega
  have hdep : ∀ pt pt' : ZX m₁ m₂ m₃ → ℂ, pt none = pt' none → eval pt f = eval pt' f := by
    intro pt pt' h
    rw [eval_eq, eval_eq]
    refine Finset.sum_congr rfl fun m hmm => ?_
    congr 1
    refine Finset.prod_congr rfl fun o ho => ?_
    rcases o with _ | a
    · rw [h]
    · exact absurd (hm m hmm a) (Finsupp.mem_support_iff.1 ho)
  let p : Polynomial ℂ := aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o Polynomial.X 0) f
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (hZ.mono fun z hz => ?_)
    obtain ⟨x, hx⟩ := hv z hz
    show Polynomial.eval z p = 0
    rw [poly_eval_aux, ← hx]
    exact hdep _ _ rfl
  apply hf0
  refine MvPolynomial.funext fun pt => ?_
  rw [map_zero, hdep pt (fun o => Option.elim o (pt none) 0) rfl, ← poly_eval_aux, show
    aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o Polynomial.X 0) f = p from rfl, hp0, Polynomial.eval_zero]

end GenPoint

end S45

end Circle
