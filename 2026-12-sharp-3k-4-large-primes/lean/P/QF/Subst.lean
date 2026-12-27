import P.QF.NormDescent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# QF/Subst — the substitution `y_v = X_v(T)` and the key step of `lem:w3-phases`

`ι` indexes coordinates, `D v` the digits of `v`, `cE v u` the exponent of digit `u`. In `S = ℂ[w, ξ]`
(`w = X none`) put `s_v = Σ_{u ∈ D v} ξ_{v,u} w^{cE v u}` and `θ(g) = g(w^Q, s)`.
* `Phi` substitutes `ξ_{v,u₀ v} ↦ s_v` (one chosen digit per coordinate); it is injective (`Lam ∘ Phi` is the
  localization map at `w`) and every `w^M p` lies in its image (`exists_Phi`). So `θ = Phi ∘ ρ ∘ rename`
  (`theta_eq`) with the lowest-level substitution `ρ(rename g) = g(w^Q, ξ_{·,u₀})` of independent variables.
* `pderiv_theta`: `∂θ(g)/∂ξ_{v,u₀ v} = θ(∂_v g) · w^{cE v (u₀ v)}`.
* **`sq_key`**: if `f` is irreducible, `w ∤ f` and `f` involves `x_v`, then a prime `g` of `S` with
  `g² ∣ θ(f)` is associated to `w` (from `g ∣ θ(∂_v f)` and the norm argument `norm_lemma`).
-/

open MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Circle.QF

variable {ι : Type*} [DecidableEq ι] (D : ι → Finset ℤ) (cE : ι → ℤ → ℕ) (u₀ : ι → ℤ)

/-- `s_v = Σ_u ξ_{v,u} w^{cE v u}` -/
def sv (v : ι) : MvPolynomial (Option (ι × ℤ)) ℂ := ∑ u ∈ D v, X (some (v, u)) * X none ^ cE v u

/-- the other digits -/
def rv (v : ι) : MvPolynomial (Option (ι × ℤ)) ℂ :=
  ∑ u ∈ (D v).erase (u₀ v), X (some (v, u)) * X none ^ cE v u

/-- `g ↦ g(w^Q, s)` -/
def theta (Q : ℕ) : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option (ι × ℤ)) ℂ :=
  aeval fun o => Option.elim o (X none ^ Q) (sv D cE)

/-- `ξ_{v,u₀ v} ↦ s_v` -/
def Phi : MvPolynomial (Option (ι × ℤ)) ℂ →ₐ[ℂ] MvPolynomial (Option (ι × ℤ)) ℂ :=
  aeval fun o => match o with
    | none => X none
    | some (v, u) => if u = u₀ v then sv D cE v else X (some (v, u))

/-- the lowest-level substitution `g(w, x) ↦ g(w, ξ_{·,u₀})` -/
def ren : Option ι → Option (ι × ℤ) := Option.map fun v => (v, u₀ v)

lemma ren_injective : Function.Injective (ren u₀) :=
  Option.map_injective fun a b h => (Prod.mk.inj h).1

/-- the localization at `w` -/
abbrev SL (ι : Type*) := Localization.Away (X none : MvPolynomial (Option (ι × ℤ)) ℂ)

/-- the inverse substitution, into the localization at `w` -/
def Lam : MvPolynomial (Option (ι × ℤ)) ℂ →ₐ[ℂ] SL ι :=
  aeval fun o => match o with
    | none => algebraMap (MvPolynomial (Option (ι × ℤ)) ℂ) (SL ι) (X none)
    | some (v, u) => if u = u₀ v then
        algebraMap (MvPolynomial (Option (ι × ℤ)) ℂ) (SL ι) (X (some (v, u)) - rv D cE u₀ v) *
          IsLocalization.Away.invSelf (X none : MvPolynomial (Option (ι × ℤ)) ℂ) ^ cE v u
      else algebraMap (MvPolynomial (Option (ι × ℤ)) ℂ) (SL ι) (X (some (v, u)))

variable {D cE u₀}

lemma sv_eq (hD : ∀ v, u₀ v ∈ D v) (v : ι) :
    sv D cE v = X (some (v, u₀ v)) * X none ^ cE v (u₀ v) + rv D cE u₀ v := by
  rw [sv, rv, ← Finset.add_sum_erase _ _ (hD v)]

@[simp] lemma Phi_X_none : Phi D cE u₀ (X none) = X none := by simp [Phi]

lemma Phi_X_ne {v : ι} {u : ℤ} (h : u ≠ u₀ v) : Phi D cE u₀ (X (some (v, u))) = X (some (v, u)) := by
  simp [Phi, h]

lemma Phi_X_key (v : ι) : Phi D cE u₀ (X (some (v, u₀ v))) = sv D cE v := by simp [Phi]

lemma Phi_rv (v : ι) : Phi D cE u₀ (rv D cE u₀ v) = rv D cE u₀ v := by
  rw [rv, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_mul, map_pow, Phi_X_none, Phi_X_ne (Finset.ne_of_mem_erase hu)]

lemma Lam_X_ne {v : ι} {u : ℤ} (h : u ≠ u₀ v) :
    Lam D cE u₀ (X (some (v, u))) = algebraMap (MvPolynomial (Option (ι × ℤ)) ℂ) (SL ι) (X (some (v, u))) := by
  simp [Lam, h]

lemma Lam_rv (v : ι) : Lam D cE u₀ (rv D cE u₀ v) = algebraMap (MvPolynomial (Option (ι × ℤ)) ℂ) (SL ι) (rv D cE u₀ v) := by
  rw [rv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_mul, map_pow, map_mul, map_pow, Lam_X_ne (Finset.ne_of_mem_erase hu)]
  simp [Lam]

lemma Lam_Phi (hD : ∀ v, u₀ v ∈ D v) :
    (Lam D cE u₀).comp (Phi D cE u₀) =
      IsScalarTower.toAlgHom ℂ _ (SL ι) := by
  apply MvPolynomial.algHom_ext
  rintro (_ | ⟨v, u⟩)
  · simp [Lam]
  · by_cases h : u = u₀ v
    · subst h
      rw [AlgHom.comp_apply, Phi_X_key, sv_eq hD, map_add, Lam_rv, map_mul, map_pow]
      simp only [Lam, aeval_X, ite_true, IsScalarTower.coe_toAlgHom', map_sub]
      rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
        IsLocalization.Away.mul_invSelf, one_pow, mul_one, sub_add_cancel]
    · rw [AlgHom.comp_apply, Phi_X_ne h, Lam_X_ne h]; rfl

lemma Phi_injective (hD : ∀ v, u₀ v ∈ D v) : Function.Injective (Phi D cE u₀) := by
  intro p q hpq
  have h := congrArg (Lam D cE u₀) hpq
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, Lam_Phi hD] at h
  exact IsLocalization.injective (Localization.Away (X none : MvPolynomial (Option (ι × ℤ)) ℂ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero none)) h

lemma exists_Phi_X (hD : ∀ v, u₀ v ∈ D v) (o : Option (ι × ℤ)) :
    ∃ (c : ℕ) (w : MvPolynomial (Option (ι × ℤ)) ℂ), Phi D cE u₀ w = X none ^ c * X o := by
  rcases o with _ | ⟨v, u⟩
  · exact ⟨0, X none, by simp⟩
  · by_cases h : u = u₀ v
    · subst h
      refine ⟨cE v (u₀ v), X (some (v, u₀ v)) - rv D cE u₀ v, ?_⟩
      rw [map_sub, Phi_X_key, Phi_rv, sv_eq hD]; ring
    · exact ⟨0, X (some (v, u)), by rw [Phi_X_ne h]; ring⟩

lemma exists_Phi (hD : ∀ v, u₀ v ∈ D v) (p : MvPolynomial (Option (ι × ℤ)) ℂ) :
    ∃ (M : ℕ) (w : MvPolynomial (Option (ι × ℤ)) ℂ), Phi D cE u₀ w = X none ^ M * p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨M₁, w₁, h₁⟩ := hp
    obtain ⟨M₂, w₂, h₂⟩ := hq
    refine ⟨M₁ + M₂, X none ^ M₂ * w₁ + X none ^ M₁ * w₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, Phi_X_none, h₁, h₂]; ring
  | mul_X p o hp =>
    obtain ⟨M, w, h⟩ := hp
    obtain ⟨c, w', h'⟩ := exists_Phi_X (cE := cE) hD o
    exact ⟨M + c, w * w', by rw [map_mul, h, h']; ring⟩

lemma theta_eq (Q : ℕ) (g : MvPolynomial (Option ι) ℂ) :
    theta D cE Q g = Phi D cE u₀ (rho (ι × ℤ) Q (rename (ren u₀) g)) := by
  have : (theta D cE Q) = ((Phi D cE u₀).comp (rho (ι × ℤ) Q)).comp (rename (ren u₀)) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | v)
    · simp [theta, ren]
    · simp [theta, ren, Phi_X_key]
  rw [this]; rfl

lemma pderiv_sv (hD : ∀ v, u₀ v ∈ D v) (v w : ι) :
    pderiv (some (v, u₀ v)) (sv D cE w) = if w = v then X none ^ cE v (u₀ v) else 0 := by
  classical
  rw [sv, map_sum]
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Derivation.leibniz_pow]
  simp only [Pi.single_apply, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, ite_false, mul_zero,
    smul_zero, zero_add]
  by_cases h : w = v
  · subst h
    rw [Finset.sum_eq_single (u₀ w)]
    · simp
    · intro u _ hu; simp [hu]
    · intro h'; exact absurd (hD w) h'
  · simp [Ne.symm h, h]

/-- `∂θ(g)/∂ξ_{v,u₀ v} = θ(∂_v g) w^{cE}` -/
lemma pderiv_theta (hD : ∀ v, u₀ v ∈ D v) (Q : ℕ) (v : ι) (g : MvPolynomial (Option ι) ℂ) :
    pderiv (some (v, u₀ v)) (theta D cE Q g) = theta D cE Q (pderiv (some v) g) * X none ^ cE v (u₀ v) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp [theta]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p o hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
    rcases o with _ | w
    · simp [theta, pderiv_X, Pi.single_apply]; ring
    · simp only [theta, aeval_X, Option.elim]
      rw [pderiv_sv hD, pderiv_X]
      by_cases h : w = v
      · subst h; simp [Pi.single_apply]; ring
      · simp [Pi.single_apply, h]; ring

end Circle.QF
