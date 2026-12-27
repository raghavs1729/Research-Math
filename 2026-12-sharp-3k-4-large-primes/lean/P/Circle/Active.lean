import P.Circle.S3Defs

/-!
# Circle/Active — joint spaces, conormals and simple forms at the generic point (activeleaves.md,
activelog.md)

Definitions only. Conventions:
* Everything is at the **generic point** `(z, x)` over a field `F` with `[Algebra ℂ(z,x) F]`, typically
  a finite extension containing the values of the joint eigenforms (U18). `xF` is the generic point
  in `F`, `zF` the variable `z`.
* `RepresentsF h A`: `τ_z(x, A z, p) = τ_z(h, z, p)` for all `z, p` (`ω(A_h z̄, p̄) = τ(h, z, p)`).
* `kerF` is `H = ker ω` over `F`; `jointSpace λ` is the preimage `K_λ ⊆ F^D` of the joint generalized
  eigenspace `V_λ ⊆ D/H` for the eigenform `λ`.
* `listKer λs i s` is the kernel of `D_i → V_s` (the list-`i` vectors lying in the sum of the other
  joint spaces); a **conormal** `n` of `(s, i)` is a nonzero functional on list `i` vanishing on it;
  the **simple form** `σ_s = ρ_s n_1 ∧ n_2 ∧ n_3` is normalized by `σ_s = τ_z` on `K_s × K_s × D`, and
  `S_s = σ_s(x_1, x_2, x_3) = ρ_s n_1(x_1) n_2(x_2) n_3(x_3)` (activelog.md l.10–26).
-/

open Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

variable (F : Type*) [Field F] [Algebra (Kzx m₁ m₂ m₃) F]

/-- the generic point and `z` in `F` -/
def xF (_T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F := fun a => algebraMap (Kzx m₁ m₂ m₃) F (genPt (some a))
def zF (_T : Trio m₁ m₂ m₃) : F := algebraMap (Kzx m₁ m₂ m₃) F (genPt (none : ZX m₁ m₂ m₃))

variable (T : Trio m₁ m₂ m₃)

/-- `τ_z(a, b, c)` over `F` -/
def tauF (a b c : Idx m₁ m₂ m₃ → F) : F :=
  ∑ i, ∑ j, ∑ k, a i * b j * c k * T.tauZ (zF F T) i j k

/-- `H = ker ω(z,x)` over `F` -/
def kerF : Submodule F (Idx m₁ m₂ m₃ → F) := LinearMap.ker (contract (T.tauZ (zF F T)) (xF F T)).mulVecLin

/-- `A` represents `A_h` -/
def RepresentsF (h : Idx m₁ m₂ m₃ → F) (A : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F)) : Prop :=
  ∀ z p, tauF F T (xF F T) (A z) p = tauF F T h z p

/-- `K_λ`: vectors whose class lies in the joint generalized eigenspace of `λ` -/
def jointSpace (lam : (Idx m₁ m₂ m₃ → F) →ₗ[F] F) : Submodule F (Idx m₁ m₂ m₃ → F) where
  carrier := {d | ∀ h ∈ kerF F T, ∀ A, RepresentsF F T h A →
    (((A - lam h • LinearMap.id : Module.End F (Idx m₁ m₂ m₃ → F))) ^ Fintype.card (Idx m₁ m₂ m₃)) d ∈ kerF F T}
  zero_mem' := fun h _ A _ => by simp
  add_mem' := fun ha hb h hh A hA => by
    rw [map_add]; exact Submodule.add_mem _ (ha h hh A hA) (hb h hh A hA)
  smul_mem' := fun c d hd h hh A hA => by
    rw [map_smul]; exact Submodule.smul_mem _ c (hd h hh A hA)

/-- the list-`i` vectors in the sum of the joint spaces other than `s` (kernel of `D_i → V_s`) -/
def listKer {n : ℕ} (lams : Fin n → (Idx m₁ m₂ m₃ → F) →ₗ[F] F) (i : Fin 3) (s : Fin n) :
    Submodule F (Idx m₁ m₂ m₃ → F) :=
  onList i ⊓ (kerF F T ⊔ ⨆ s' ∈ ({s}ᶜ : Set (Fin n)), jointSpace F T (lams s'))

/-- `n` is a conormal of `(s, i)` -/
def IsConormal {n : ℕ} (lams : Fin n → (Idx m₁ m₂ m₃ → F) →ₗ[F] F) (i : Fin 3) (s : Fin n)
    (nv : Idx m₁ m₂ m₃ → F) : Prop :=
  nv ≠ 0 ∧ (∀ a, listOf a ≠ i → nv a = 0) ∧ ∀ d ∈ listKer F T lams i s, ∑ a, nv a * d a = 0

/-- the simple form `σ = ρ n₁ ∧ n₂ ∧ n₃` on three vectors -/
def simpleForm (ρ : F) (n : Fin 3 → Idx m₁ m₂ m₃ → F) (a b c : Idx m₁ m₂ m₃ → F) : F :=
  ρ * (Matrix.of fun i j : Fin 3 => ∑ v, n i v * ![a, b, c] j v).det

/-- `ρ` normalizes `σ` against `τ_z` on `K_s × K_s × D` -/
def Normalized {n : ℕ} (lams : Fin n → (Idx m₁ m₂ m₃ → F) →ₗ[F] F) (s : Fin n) (ρ : F)
    (nv : Fin 3 → Idx m₁ m₂ m₃ → F) : Prop :=
  ∀ h ∈ jointSpace F T (lams s), ∀ l ∈ jointSpace F T (lams s), ∀ p,
    simpleForm F ρ nv h l p = tauF F T h l p

/-- `S = σ(x₁, x₂, x₃) = ρ n₁(x₁) n₂(x₂) n₃(x₃)` -/
def Sval (ρ : F) (nv : Fin 3 → Idx m₁ m₂ m₃ → F) : F :=
  ρ * ∏ i : Fin 3, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), nv i a * xF F T a

/-- `α_i = n_i / n_i(x_i)` -/
def alphaLog (nv : Fin 3 → Idx m₁ m₂ m₃ → F) (i : Fin 3) : Idx m₁ m₂ m₃ → F := fun a =>
  nv i a / ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = i), nv i b * xF F T b

end Circle
