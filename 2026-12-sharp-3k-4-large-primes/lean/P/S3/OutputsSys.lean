import P.S3.OutputsSemi
import P.S3.OutputsGTripleCore
import P.Circle.PositivePlane
import P.Circle.Line

/-!
# S3/OutputsSys — the system of (O) for an arbitrary input digit vector

w1-rank.tex, Proposition `prop:outputs`: for inputs `x` with digit coefficients `g` (supported on the digits,
`g l u` the coefficient of list `l` at the residue `u`), the conditions on an output digit vector `Y` are
(i) at `n ∈ Ω' = {⌊aQ⌋+1, …, Q}`: `Y_l(n) x_{l'}(n) = Y_{l'}(n) x_l(n)` (2×2 minors);
(ii) at `s ∈ 𝒮 = {1, …, ⌊aQ⌋ − L}`: `Y_l(s) r_{l'}(s) = Y_{l'}(s) r_l(s)`, cleared of the denominators
`den_l(v(s))`: `r_l = u_l(p(s)) + F_l(v(s))` with the grid data `v(s) = Vz`, `p(s) = Pz` (gradient form
`t_l − b·v_l`, w1-rank.tex l.598–607), `rN_l = u_l(p) den_l(v) + num_l(v)`, `rD_l = den_l(v)`.

`OptG T Rsp Q L g` is this solution space; it is the kernel of the matrix `Gmat` (`OptG_eq_ker`), whose entries are
polynomial functions of `g` (`Gmat_poly`). Hence (`finrank_OptG_ge`, from `S3.Out.finrank_ker_ge_of_generically`)
a lower bound on `dim OptG` at generic points of a polynomially parametrized family of inputs holds at every point
of the family: this is the rank clause of `prop:outputs` ("at every input `x` (generic or not)").
-/

open Finset Module MvPolynomial Matrix Circle Circle.OGrid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace S3.Out

variable {m₁ m₂ m₃ : ℕ}

section Sys

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)

/-- output digit indices: an arc and one of its digits -/
abbrev DIx := Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a)

/-- output sum of list `l` at `T_s` (the body of `S3.Orb.yv`) -/
def yG (Y : DIx T Q → ℂ) (s : ℕ) (l : Fin 3) : ℂ :=
  ∑ a ∈ (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l), ∑ u : ↥(T.digitsOfArc Q ![true, true, false] a),
    Y ⟨a, u⟩ * (zeta Q ^ (s : ℤ)) ^ (u : ℤ)

/-- `yG` as a linear functional -/
def yGL (s : ℕ) (l : Fin 3) : (DIx T Q → ℂ) →ₗ[ℂ] ℂ where
  toFun Y := yG T Q Y s l
  map_add' Y Y' := by simp only [yG, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r Y := by simp only [yG, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, RingHom.id_apply]

theorem yG_add (Y Y' : DIx T Q → ℂ) (s : ℕ) (l : Fin 3) : yG T Q (Y + Y') s l = yG T Q Y s l + yG T Q Y' s l :=
  (yGL T Q s l).map_add Y Y'

theorem yG_smul (r : ℂ) (Y : DIx T Q → ℂ) (s : ℕ) (l : Fin 3) : yG T Q (r • Y) s l = r * yG T Q Y s l :=
  (yGL T Q s l).map_smul r Y

variable (g : Fin 3 → ZMod Q → ℂ)

/-- input sum of list `l` at `T_s` -/
def xG (s : ℕ) (l : Fin 3) : ℂ := transformOf Q (g l) (s : ZMod Q)

/-- grid data `v(s)` -/
def vG (s : ℕ) : Idx m₁ m₂ m₃ → ℂ := Vz T Q g (ell Q (s : ZMod Q))

/-- grid data `p(s)` -/
def pG (s : ℕ) : Idx m₁ m₂ m₃ → ℂ := Pz T Q g (ell Q (s : ZMod Q))

/-- numerator of the response: `u_l(p) den_l(v) + num_l(v)` -/
def rNG (s : ℕ) (l : Fin 3) : ℂ :=
  listSum l (pG T Q g s) * eval (vG T Q g s) (Rsp.den l) + eval (vG T Q g s) (Rsp.num l)

/-- denominator of the response -/
def rDG (s : ℕ) (l : Fin 3) : ℂ := eval (vG T Q g s) (Rsp.den l)

/-- the run `𝒮` -/
abbrev SG : Finset ℕ := Icc 1 (⌊T.A.mass * Q⌋₊ - L)

/-- `Ω'` -/
abbrev OG : Finset ℕ := Icc (⌊T.A.mass * Q⌋₊ + 1) Q

/-- **the solution space of (O)** at the input `g` -/
def OptG : Submodule ℂ (DIx T Q → ℂ) where
  carrier := {Y | (∀ s ∈ OG T Q, ∀ l l' : Fin 3, yG T Q Y s l * xG Q g s l' = yG T Q Y s l' * xG Q g s l) ∧
    (∀ s ∈ SG T Q L, ∀ l l' : Fin 3,
      yG T Q Y s l * rNG T Rsp Q g s l' * rDG T Rsp Q g s l = yG T Q Y s l' * rNG T Rsp Q g s l * rDG T Rsp Q g s l')}
  zero_mem' := ⟨fun s _ l l' => by simp [yG], fun s _ l l' => by simp [yG]⟩
  add_mem' := by
    rintro Y Y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun s hs l l' => ?_, fun s hs l l' => ?_⟩
    · rw [yG_add, yG_add]; linear_combination h1 s hs l l' + h1' s hs l l'
    · rw [yG_add, yG_add]; linear_combination h2 s hs l l' + h2' s hs l l'
  smul_mem' := by
    rintro r Y ⟨h1, h2⟩
    refine ⟨fun s hs l l' => ?_, fun s hs l l' => ?_⟩
    · rw [yG_smul, yG_smul]; linear_combination r * h1 s hs l l'
    · rw [yG_smul, yG_smul]; linear_combination r * h2 s hs l l'

/-- a bound for the frequencies used -/
abbrev NG : ℕ := Q + ⌊T.A.mass * Q⌋₊ + 1

/-- the rows of the system -/
abbrev RowG := (Fin 3 × Fin 3 × Fin (NG T Q)) ⊕ (Fin 3 × Fin 3 × Fin (NG T Q))

open Classical in
/-- the rows as linear functionals -/
def rowL : RowG T Q → (DIx T Q → ℂ) →ₗ[ℂ] ℂ
  | Sum.inl (l, l', s) => if (s : ℕ) ∈ OG T Q then
      xG Q g s l' • yGL T Q s l - xG Q g s l • yGL T Q s l' else 0
  | Sum.inr (l, l', s) => if (s : ℕ) ∈ SG T Q L then
      (rNG T Rsp Q g s l' * rDG T Rsp Q g s l) • yGL T Q s l -
        (rNG T Rsp Q g s l * rDG T Rsp Q g s l') • yGL T Q s l' else 0

/-- the matrix of the system -/
def Gmat : Matrix (RowG T Q) (DIx T Q) ℂ := fun i j => rowL T Rsp Q L g i (fun j' => if j = j' then 1 else 0)

theorem Gmat_mulVec (Y : DIx T Q → ℂ) (i : RowG T Q) : (Gmat T Rsp Q L g *ᵥ Y) i = rowL T Rsp Q L g i Y := by
  rw [LinearMap.pi_apply_eq_sum_univ (rowL T Rsp Q L g i) Y]
  simp only [mulVec, dotProduct, Gmat, smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem mem_OptG_iff (Y : DIx T Q → ℂ) : Y ∈ OptG T Rsp Q L g ↔ ∀ i, rowL T Rsp Q L g i Y = 0 := by
  classical
  constructor
  · rintro ⟨h1, h2⟩ i
    rcases i with ⟨l, l', s⟩ | ⟨l, l', s⟩
    · simp only [rowL]
      split_ifs with hs
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, yGL, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul]
        linear_combination h1 s hs l l'
      · rfl
    · simp only [rowL]
      split_ifs with hs
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, yGL, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul]
        linear_combination h2 s hs l l'
      · rfl
  · intro h
    refine ⟨fun s hs l l' => ?_, fun s hs l l' => ?_⟩
    · have hsN : s < NG T Q := by show s < Q + ⌊T.A.mass * Q⌋₊ + 1; have := (mem_Icc.1 hs).2; omega
      have := h (Sum.inl (l, l', ⟨s, hsN⟩))
      simp only [rowL, hs, if_pos, LinearMap.sub_apply, LinearMap.smul_apply, yGL, LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul] at this
      linear_combination this
    · have hsN : s < NG T Q := by show s < Q + ⌊T.A.mass * Q⌋₊ + 1; have := (mem_Icc.1 hs).2; omega
      have := h (Sum.inr (l, l', ⟨s, hsN⟩))
      simp only [rowL, hs, if_pos, LinearMap.sub_apply, LinearMap.smul_apply, yGL, LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul] at this
      linear_combination this

theorem OptG_eq_ker : OptG T Rsp Q L g = LinearMap.ker (Gmat T Rsp Q L g).mulVecLin := by
  ext Y
  rw [mem_OptG_iff, LinearMap.mem_ker]
  constructor
  · intro h; funext i; rw [Matrix.mulVecLin_apply, Gmat_mulVec, h]; rfl
  · intro h i; rw [← Gmat_mulVec, ← Matrix.mulVecLin_apply, h]; rfl

end Sys

/-! ### polynomial dependence on the input -/

section Poly

variable {σ : Type*}

theorem IsPolyFun.ite (p : Prop) [Decidable p] {f : (σ → ℂ) → ℂ} (hf : IsPolyFun f) :
    IsPolyFun (fun c => if p then f c else 0) := by
  by_cases hp : p
  · simpa [hp] using hf
  · simpa [hp] using IsPolyFun.const (σ := σ) 0

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)
  (g : (σ → ℂ) → Fin 3 → ZMod Q → ℂ) (hg : ∀ l u, IsPolyFun fun c => g c l u)
include hg

theorem xG_poly (s : ℕ) (l : Fin 3) : IsPolyFun fun c => xG Q (g c) s l :=
  IsPolyFun.sum _ fun u _ => (hg l u).mul (IsPolyFun.const _)

theorem vG_poly (s : ℕ) (a : Idx m₁ m₂ m₃) : IsPolyFun fun c => vG T Q (g c) s a :=
  IsPolyFun.sum _ fun d _ => (hg _ _).mul (IsPolyFun.const _)

theorem pG_poly (s : ℕ) (a : Idx m₁ m₂ m₃) : IsPolyFun fun c => pG T Q (g c) s a :=
  IsPolyFun.sum _ fun d _ => ((IsPolyFun.const _).mul (hg _ _)).mul (IsPolyFun.const _)

theorem rDG_poly (s : ℕ) (l : Fin 3) : IsPolyFun fun c => rDG T Rsp Q (g c) s l :=
  IsPolyFun.comp (Rsp.den l) fun a => vG_poly T Q g hg s a

theorem rNG_poly (s : ℕ) (l : Fin 3) : IsPolyFun fun c => rNG T Rsp Q (g c) s l :=
  ((IsPolyFun.sum _ fun a _ => pG_poly T Q g hg s a).mul (rDG_poly T Rsp Q g hg s l)).add
    (IsPolyFun.comp (Rsp.num l) fun a => vG_poly T Q g hg s a)

theorem Gmat_poly (i : RowG T Q) (j : DIx T Q) : IsPolyFun fun c => Gmat T Rsp Q L (g c) i j := by
  classical
  rcases i with ⟨l, l', s⟩ | ⟨l, l', s⟩
  · by_cases hs : (s : ℕ) ∈ OG T Q
    · simp only [Gmat, rowL, hs, if_true, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      exact ((xG_poly Q g hg s l').mul (IsPolyFun.const _)).sub
        ((xG_poly Q g hg s l).mul (IsPolyFun.const _))
    · simp only [Gmat, rowL, hs, if_false, LinearMap.zero_apply]
      exact IsPolyFun.const 0
  · by_cases hs : (s : ℕ) ∈ SG T Q L
    · simp only [Gmat, rowL, hs, if_true, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      exact (((rNG_poly T Rsp Q g hg s l').mul (rDG_poly T Rsp Q g hg s l)).mul (IsPolyFun.const _)).sub
        (((rNG_poly T Rsp Q g hg s l).mul (rDG_poly T Rsp Q g hg s l')).mul (IsPolyFun.const _))
    · simp only [Gmat, rowL, hs, if_false, LinearMap.zero_apply]
      exact IsPolyFun.const 0

/-- **upper semicontinuity of `dim OptG`** along a polynomial family of inputs -/
theorem finrank_OptG_ge (k : ℕ)
    (h : Generically (σ := σ) (K := ℂ) fun c => k ≤ finrank ℂ (OptG T Rsp Q L (g c))) (c : σ → ℂ) :
    k ≤ finrank ℂ (OptG T Rsp Q L (g c)) := by
  have e : ∀ c, OptG T Rsp Q L (g c) = LinearMap.ker (Gmat T Rsp Q L (g c)).mulVecLin :=
    fun c => OptG_eq_ker T Rsp Q L (g c)
  rw [e]
  exact finrank_ker_ge_of_generically (fun c => Gmat T Rsp Q L (g c)) (Gmat_poly T Rsp Q L g hg) k
    (h.mono fun c hc => by rwa [e] at hc) c

end Poly

end S3.Out
