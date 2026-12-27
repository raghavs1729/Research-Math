import P.QE.PhaseTwo2
import P.QB.Q36Phases2

/-!
# QE/PhaseTwo3 — `Q36Galois` from `LTensor`, the irreducibility of the phases and a transposition per phase

* `Q36PhaseIrr` (named input): for the cover data and large admissible `Q` with `4d ∣ Q`, every phase
  `F(ζ_j z^{Q/d}, x)` is irreducible in `ℂ[z, x]`. Source: paper part w3-roots, proof of `lem:w3-phases`, first
  sentence ("Since `F` is irreducible over `\overline{ℂ(w)} ⊇ ℂ(T)`, each `F_l` is irreducible over `ℂ(T)`"); the
  absolute irreducibility of `F` is part of the cover data of the source (`eq:w3-sep`, paper part w3-norm), not of
  `quarter_cover` (`CoverData1` records only `Irreducible F`, which does not imply it:
  `F = z x₁² − x₂²` is irreducible, `F(z², x) = (z x₁ − x₂)(z x₁ + x₂)`).
* `Q36Swap` (named input): the per-phase transposition `PhaseSwap` (Theorem A's (G2), `GaloisHasSwap`, per phase).
* `LTensor` (library fact, the form; Bourbaki Alg. V §17).

**`q36Galois_of : LTensor → Q36PhaseIrr → Q36Swap → Q36Galois`** (double transitivity per phase proved:
`phaseTwoTransitive_of`).
-/

open Polynomial

noncomputable section

namespace Circle.QE

open Circle Circle.QB Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

theorem rot_rot {ζ : ℂ} (hζ : ζ ≠ 0) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : rot ζ⁻¹ (rot ζ F) = F := by
  ext c
  rw [QB.coeff_rot, QB.coeff_rot, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul]

theorem not_X_dvd_rot {ζ : ℂ} (hζ : ζ ≠ 0) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hF : ¬ MvPolynomial.X none ∣ F) : ¬ MvPolynomial.X none ∣ rot ζ F := by
  intro h
  apply hF
  have h1 := map_dvd (MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
    Option.elim o (MvPolynomial.C ζ⁻¹ * MvPolynomial.X none) (fun a => MvPolynomial.X (some a)))) h
  have h2 : rot ζ⁻¹ (rot ζ F) = F := rot_rot hζ F
  rw [show (MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
    Option.elim o (MvPolynomial.C ζ⁻¹ * MvPolynomial.X none) (fun a => MvPolynomial.X (some a)))) (rot ζ F) =
      rot ζ⁻¹ (rot ζ F) from rfl, h2, MvPolynomial.aeval_X] at h1
  simp only [Option.elim] at h1
  exact (dvd_mul_left _ _).trans h1

theorem onlyList_rot {ζ : ℂ} (hζ : ζ ≠ 0) {l : Fin 3} {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hF : OnlyList l F) : OnlyList l (rot ζ F) := by
  intro c hc; rw [QB.support_rot hζ] at hc; exact hF c hc

theorem homogX_rot {ζ : ℂ} (hζ : ζ ≠ 0) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : HomogX F) :
    HomogX (rot ζ F) := by
  obtain ⟨n, hn⟩ := hF
  exact ⟨n, fun c hc => by rw [QB.support_rot hζ] at hc; exact hn c hc⟩

/-- **(G1) per phase for the quarter** -/
theorem phaseTwoTransitive_of (hL : LTensor) {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {l : Fin 3}
    {d : ℕ} {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hCD : CoverData1 QM S3 l d F) {Q : ℕ} (hQd : 0 < Q / d)
    (h2d : TwoDigits l (loQ QM.T Q) (hiQ QM.T Q))
    (hirr : ∀ j, Irreducible (substTQ (Q / d) (rot (zetaD d j) F)))
    (hne : ∀ j, genRoot QM.T Q (Q / d) (rot (zetaD d j) F) ≠ 0) :
    PhaseTwoTransitive (redPh QM.T Q d F) := by
  obtain ⟨-, hOL, -, hLP, hFhom, -, -⟩ := hCD
  have hred : ∀ j, redPh QM.T Q d F j ≠ 0 := fun j h0 => by
    apply hne j
    rw [redPoly_spec (genRoot QM.T Q (Q / d) (rot (zetaD d j) F))]
    rw [show redPoly (genRoot QM.T Q (Q / d) (rot (zetaD d j) F)) = redPh QM.T Q d F j from rfl, h0,
      mul_zero]
  have hpK : pK (redPh QM.T Q d F) ≠ 0 := by
    unfold pK
    rw [Ne, Polynomial.map_eq_zero_iff (IsFractionRing.injective _ _)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hred j
  intro j a b c e hab hce ha hb hc he
  refine two_trans_big (redPh QM.T Q d F) j hpK ?_ a b c e hab hce ha hb hc he
  have hP := redPoly_spec (genRoot QM.T Q (Q / d) (rot (zetaD d j) F))
  have hP0 : (redPh QM.T Q d F j).coeff 0 ≠ 0 := by
    rw [redPh, redPoly_coeff_zero]
    exact mt trailingCoeff_eq_zero.1 (hne j)
  exact two_trans_own hL l (rot (zetaD d j) F) (onlyList_rot (zetaD_ne_zero d j) hOL) (hirr j)
    (not_X_dvd_rot (zetaD_ne_zero d j) hLP.1) (homogX_rot (zetaD_ne_zero d j) hFhom) hQd
    (loQ QM.T Q) (hiQ QM.T Q) h2d _ (redPh QM.T Q d F j) hP hP0

end Circle.QE

namespace Circle.QE

open Circle Circle.QB Circle.S5 Circle.S5c

/-- **named input**: the phases `F(ζ_j z^{Q/d}, x)` are irreducible (absolute irreducibility of `F`, source
`eq:w3-sep` and the first sentence of the proof of `lem:w3-phases`) -/
def Q36PhaseIrr : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ j : Fin d, Irreducible (substTQ (Q / d) (rot (zetaD d j) F))

/-- **named input**: a transposition inside each phase (Theorem A's (G2), per phase) -/
def Q36Swap : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      PhaseSwap (redPh QM.T Q d F)

/-- **`Q36Galois` from `LTensor`, the irreducibility of the phases and a transposition per phase** -/
theorem q36Galois_of (hL : LTensor) (hI : Q36PhaseIrr) (hS : Q36Swap) : Q36Galois := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₁, Q₁, hq₁, h1⟩ := hI hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, h2⟩ := hS hQU QM S3 l hW d F hCD
  have hd := hCD.1
  have hFs : F.support.Nonempty := MvPolynomial.support_nonempty.2 hCD.2.2.1.ne_zero
  set Q₄ := ∑ v : Idx m₁ m₂ m₃, ⌈2 / (QM.T.endOf v - QM.T.startOf v)⌉₊
  refine ⟨q₁ * q₂, Q₁ + Q₂ + Q₄ + d, by positivity, fun Q hQ h4d hQ0 => ?_⟩
  obtain ⟨hQ1, hQ2⟩ := admissible_mul hQ
  refine ⟨?_, h2 Q hQ2 h4d (by omega)⟩
  have hQd : 0 < Q / d := Nat.div_pos (by omega) hd
  have hgap : ∀ a, ⌈(Q : ℝ) * QM.T.startOf a⌉ + 1 ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ := by
    intro a
    have h3 : ⌈2 / (QM.T.endOf a - QM.T.startOf a)⌉₊ ≤ Q₄ :=
      Finset.single_le_sum (f := fun v => ⌈2 / (QM.T.endOf v - QM.T.startOf v)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h4 : (⌈2 / (QM.T.endOf a - QM.T.startOf a)⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : _ ≤ Q)
    have h5 := le_trans (Nat.le_ceil (2 / (QM.T.endOf a - QM.T.startOf a))) h4
    rw [div_le_iff₀ (arc_len_pos QM.T a)] at h5
    have e1 := Int.ceil_lt_add_one ((Q : ℝ) * QM.T.startOf a)
    have e2 := Int.sub_one_lt_floor ((Q : ℝ) * QM.T.endOf a)
    have : ((⌈(Q : ℝ) * QM.T.startOf a⌉ + 1 : ℤ) : ℝ) < (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℝ) + 1 := by
      push_cast; nlinarith
    have : (⌈(Q : ℝ) * QM.T.startOf a⌉ + 1 : ℤ) < ⌊(Q : ℝ) * QM.T.endOf a⌋ + 1 := by exact_mod_cast this
    omega
  have h2d : TwoDigits l (loQ QM.T Q) (hiQ QM.T Q) := fun a _ => by
    have := shiftN_ge QM.T Q a
    have := hgap a
    simp only [loQ, hiQ]
    omega
  have hle : ∀ a, plN QM.T Q (shiftN QM.T Q) a ≤ puN QM.T Q (shiftN QM.T Q) a := fun a =>
    Int.toNat_le_toNat (by have := hgap a; omega)
  have hne : ∀ j, genRoot QM.T Q (Q / d) (rot (zetaD d j) F) ≠ 0 := by
    intro j h0
    obtain ⟨w, hw, hwP⟩ := phase_extremes QM.T hQd hle F hFs j
    obtain ⟨ξ, hξ⟩ := CirclePlan.Curve.exists_eval_ne_zero hw
    have := (hwP ξ hξ).1
    have hx : (fun a u => ξ (a, u)) =
        fun a u => (ξ ∘ fun p : Idx m₁ m₂ m₃ × ℤ => (p.1, p.2 - (shiftN QM.T Q : ℤ))) (a, u + shiftN QM.T Q) := by
      funext a u; simp
    rw [hx, phPoly, ← genRoot_map, h0, Polynomial.map_zero, coeff_zero] at this
    exact this rfl
  exact phaseTwoTransitive_of hL hCD hQd h2d (h1 Q hQ1 h4d (by omega)) hne

end Circle.QE
