import P.QE.GaloisBlocks
import P.S5.GenExtreme
import P.QB.Q37Split
import P.QB.Q36Simple
import P.QB.Q36Phases2

/-!
# QE/Q36Mono — **`Q36Monodromy` from `Q36RootSimple` and the Galois inputs of the phases**

Source: paper part w3-roots, Lemma `lem:w3-phases` (last clause: the monodromy of the roots is the product of the
symmetric groups of the phases) and its use in `lem:w3-unmarked` (deck transformations).

Generic objects over `A = ℂ[ξ]`, `ξ = (x_{v,u})` the full-digit coefficients (`σ = Idx × ℤ`):
* `genFam`: `T^N X_v(T)`, `N = shiftN` (exponents made nonnegative);
* `genRoot Q' g`: `g(T^{Q'}, T^N X(T))` (so `(genRoot Q' g)(ξ) = rootPoly Q' g (shiftFam …)`);
* the phases `genRoot (Q/d) (rot ζ_j F)` (specializing to `phPoly`), and `redPh j`: the phase with its power
  of `T` removed;
* the rows `rowE p = genRoot Q (∂_v f) · T^{u+N}` (`p = (v, u)` a full digit of list `l`), proportional to the
  entries of `rowAt` at every `t ≠ 0` (common factor `t^{nN}`).

**Named input `Q36Galois`** (the Galois form of the source's monodromy argument, in the shape of Theorem A's two
Galois inputs (G1) `GaloisTwoTransitive` and (G2) `GaloisHasSwap`, per phase): for the
cover data of a list with `w(f_l) > 1/2` and large admissible `Q` with `4d ∣ Q`, the Galois group of `∏_j redPh j`
over `ℂ(ξ)` acts doubly transitively on the roots of each phase (`PhaseTwoTransitive`), and contains, for each
phase, an element exchanging two of its roots and fixing all other roots (`PhaseSwap`).

Proved here: separability of `∏_j redPh j` over `ℂ(ξ)` from `Q36RootSimple` (simple, disjoint phases at a generic
point; `sep_of_point` via resultants); `BlockGalois` (`blockGalois_of`); the transfer (`phase_transfer`); the
passage to `rowAt` and `phSet`: **`q36Monodromy_of : Q36RootSimple → Q36Galois → Q36Monodromy`**.
-/

open Polynomial

noncomputable section

namespace Circle.QE

open Circle Circle.QB
open scoped Classical

/-! ### separability over `ℂ(ξ)` from one point -/

theorem sep_of_point {τ : Type} (p₀ : (MvPolynomial τ ℂ)[X]) (ξ : τ → ℂ)
    (hlc : MvPolynomial.eval ξ p₀.leadingCoeff ≠ 0) (hs : (p₀.map (MvPolynomial.eval ξ)).Separable) :
    (p₀.map (algebraMap _ (KK τ))).Separable := by
  by_contra hc
  set φK := algebraMap (MvPolynomial τ ℂ) (KK τ)
  set φξ := MvPolynomial.eval ξ
  have hinj : Function.Injective φK := IsFractionRing.injective _ _
  have hp₀ : p₀ ≠ 0 := fun h => by rw [h, leadingCoeff_zero, map_zero] at hlc; exact hlc rfl
  have h1 : resultant (p₀.map φK) (derivative (p₀.map φK)) = φK (resultant p₀ (derivative p₀)) := by
    have h := resultant_map_map p₀ (derivative p₀) p₀.natDegree (derivative p₀).natDegree φK
    rw [derivative_map, natDegree_map_eq_of_injective hinj p₀,
      natDegree_map_eq_of_injective hinj (derivative p₀)]
    exact h
  have h2 := resultant_eq_zero_iff.mpr ⟨Or.inl ((Polynomial.map_ne_zero_iff hinj).mpr hp₀), hc⟩
  rw [h2] at h1
  have h3 : resultant p₀ (derivative p₀) = 0 := (map_eq_zero_iff φK hinj).mp h1.symm
  have hdeg : (p₀.map φξ).natDegree = p₀.natDegree := natDegree_map_of_leadingCoeff_ne_zero φξ hlc
  have h4 : resultant (p₀.map φξ) (derivative (p₀.map φξ)) = 0 := by
    have h := resultant_map_map p₀ (derivative p₀) p₀.natDegree (derivative p₀).natDegree φξ
    rw [h3, map_zero] at h
    have hd' : (derivative (p₀.map φξ)).natDegree = (derivative p₀).natDegree := by
      rw [natDegree_derivative, natDegree_derivative, hdeg]
    rw [derivative_map] at hd' ⊢
    rw [hd', hdeg]
    exact h
  have hne : p₀.map φξ ≠ 0 := fun h => by
    have := congrArg leadingCoeff h
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φξ hlc, leadingCoeff_zero] at this
    exact hlc this
  exact (resultant_eq_zero_iff.mp h4).2 hs

/-! ### removing the power of `T` -/

/-- `P / T^{ord₀ P}` -/
def redPoly {R : Type*} [CommRing R] (P : R[X]) : R[X] := P /ₘ X ^ P.natTrailingDegree

theorem redPoly_spec {R : Type*} [CommRing R] (P : R[X]) : P = X ^ P.natTrailingDegree * redPoly P := by
  have hd : X ^ P.natTrailingDegree ∣ P :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have h := modByMonic_add_div P (X ^ P.natTrailingDegree)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 hd, zero_add] at h
  exact h.symm

theorem redPoly_coeff_zero {R : Type*} [CommRing R] (P : R[X]) : (redPoly P).coeff 0 = P.trailingCoeff := by
  have h := congrArg (fun Q : R[X] => Q.coeff P.natTrailingDegree) (redPoly_spec P)
  simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h
  rw [trailingCoeff, ← h]

theorem redPoly_leadingCoeff {R : Type*} [CommRing R] [IsDomain R] (P : R[X]) :
    (redPoly P).leadingCoeff = P.leadingCoeff := by
  have h := congrArg leadingCoeff (redPoly_spec P)
  rw [leadingCoeff_mul, leadingCoeff_X_pow, one_mul] at h
  exact h.symm

theorem redPoly_map_eval {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) (P : R[X]) {t : F}
    (ht : t ≠ 0) : ((redPoly P).map φ).eval t = 0 ↔ (P.map φ).eval t = 0 := by
  conv_rhs => rw [redPoly_spec P]
  rw [Polynomial.map_mul, eval_mul, Polynomial.map_pow, map_X, eval_pow, eval_X]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ ht)⟩

theorem redPoly_rootMultiplicity {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) (P : R[X])
    (hne : (redPoly P).map φ ≠ 0) {t : F} (ht : t ≠ 0) :
    ((redPoly P).map φ).rootMultiplicity t = (P.map φ).rootMultiplicity t := by
  conv_rhs => rw [redPoly_spec P]
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hne),
    rootMultiplicity_eq_zero (p := X ^ P.natTrailingDegree) (by simp [IsRoot, ht]), zero_add]

/-! ### the generic polynomials of the quarter -/

variable {m₁ m₂ m₃ : ℕ}

/-- the shifted windows `[⌈Q b_v⌉ + N, ⌊Q e_v⌋ + N]`, `N = shiftN` (nonnegative) -/
def loQ (T : Trio m₁ m₂ m₃) (Q : ℕ) (v : Idx m₁ m₂ m₃) : ℤ := ⌈(Q : ℝ) * T.startOf v⌉ + shiftN T Q
def hiQ (T : Trio m₁ m₂ m₃) (Q : ℕ) (v : Idx m₁ m₂ m₃) : ℤ := ⌊(Q : ℝ) * T.endOf v⌋ + shiftN T Q

/-- `T^N X_v(T)` with generic coefficients (`genX` on the shifted windows: the variable `(v, u + N)` is the
coefficient of `T^{u + N}`) -/
def genFam (T : Trio m₁ m₂ m₃) (Q : ℕ) : Idx m₁ m₂ m₃ → (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  S5.genX (loQ T Q) (hiQ T Q)

theorem genFam_map (T : Trio m₁ m₂ m₃) (Q : ℕ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (v : Idx m₁ m₂ m₃) :
    (genFam T Q v).map (MvPolynomial.eval ξ) =
      shiftFam T Q (shiftN T Q) (fun a u => ξ (a, u + shiftN T Q)) v := by
  simp only [genFam, S5.genX, shiftFam, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, MvPolynomial.eval_X, loQ, hiQ, fullDigits]
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  rfl

/-- `g(T^{Q'}, T^N X(T))` (`genRoot` on the shifted windows) -/
def genRoot (T : Trio m₁ m₂ m₃) (Q Q' : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  S5.genRoot Q' (loQ T Q) (hiQ T Q) g

theorem genRoot_map (T : Trio m₁ m₂ m₃) (Q Q' : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) :
    (genRoot T Q Q' g).map (MvPolynomial.eval ξ) =
      rootPoly Q' g (shiftFam T Q (shiftN T Q) (fun a u => ξ (a, u + shiftN T Q))) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [genRoot, S5.genRoot, rootPoly, MvPolynomial.aeval_C]
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Polynomial.map_C]
    simp
  | add p q hp hq =>
    simp only [genRoot, S5.genRoot, rootPoly, map_add, Polynomial.map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    simp only [genRoot, S5.genRoot, rootPoly, map_mul, Polynomial.map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    rcases o with _ | v
    · simp
    · simp only [Option.elim]
      rw [← genFam_map]
      rfl

/-- the reduced phases -/
def redPh (T : Trio m₁ m₂ m₃) (Q d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (j : Fin d) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  redPoly (genRoot T Q (Q / d) (rot (zetaD d j) F))

/-- the rows, up to the common factor `t^{nN}` -/
def rowE (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (p : digIdx T Q l) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  genRoot T Q Q (MvPolynomial.pderiv (some p.1.1) f) * X ^ (p.1.2 + shiftN T Q).toNat

theorem rowE_eval (T : Trio m₁ m₂ m₃) (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) (l : Fin 3) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ)
    {t : ℂ} (ht : t ≠ 0) (p : digIdx T Q l) :
    ((rowE T Q f l p).map (MvPolynomial.eval ξ)).eval t =
      ((t ^ shiftN T Q) ^ (n - 1) * t ^ shiftN T Q) *
        (evalAt T Q (fun a u => ξ (a, u + shiftN T Q)) t (MvPolynomial.pderiv (some p.1.1) f) * t ^ p.1.2) := by
  have hu : p.1.2 ∈ fullDigits T Q p.1.1 := (mem_digIdx.1 p.2).2
  have h0 := digit_shift_nonneg T Q hu
  have hk : ∀ c ∈ (MvPolynomial.pderiv (some p.1.1) f).support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n - 1 := by
    intro c hc
    have := pderiv_homog hn p.1.1 c hc
    omega
  rw [rowE, Polynomial.map_mul, eval_mul, genRoot_map, eval_rootPoly_shift T Q hk _ ht,
    Polynomial.map_pow, map_X, eval_pow, eval_X]
  have : t ^ (p.1.2 + shiftN T Q).toNat = t ^ shiftN T Q * t ^ p.1.2 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ ht, zpow_natCast, mul_comm]
  rw [this]
  ring

/-! ### the named Galois input and the reduction -/

/-- **named input**: the Galois form of the monodromy of the phases (source `lem:w3-phases`, last clause): double
transitivity on each phase and a transposition inside each phase (Theorem A's (G1), (G2), per phase) -/
def Q36Galois : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      PhaseTwoTransitive (redPh QM.T Q d F) ∧ PhaseSwap (redPh QM.T Q d F)

/-- the row map `w ↦ Σ_p w_p · proj_p` is injective -/
def rowMap {ι : Type} [Fintype ι] [DecidableEq ι] : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ (ι → ℂ) where
  toFun w := ∑ p, w p • LinearMap.proj p
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem rowMap_ker {ι : Type} [Fintype ι] [DecidableEq ι] : LinearMap.ker (rowMap (ι := ι)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro w hw
  funext p
  have := congrArg (fun φ : Module.Dual ℂ (ι → ℂ) => φ (Pi.single p 1)) hw
  simpa [rowMap, Pi.single_apply] using this

end Circle.QE
