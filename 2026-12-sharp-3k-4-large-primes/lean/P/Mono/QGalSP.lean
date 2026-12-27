import P.Mono.QGalPoint

/-!
# Mono/QGalSP — `QSimplePoint` (simple tangency of each quarter phase) and `Q36GaloisAbs`

`QSimplePoint` and `Q36GaloisAbs` are the statements (P/Mono/QGalMain.lean),
copied unchanged; `redPh` is the quarter width's (P/QE/Q36Mono.lean).

**Proved here**:
* `qSimplePoint_of : QPhasesDistinct → QSimplePoint` (Mono/QGalPoint `phaseSimplePoint_of` in eventual form);
* `q36GaloisAbs_of : LTensor → QSimplePoint → Q36GaloisAbs` ((G1) by `phaseTwoTransitive_of`, (G2) by
  Mono/QGalSwap `phaseSwap_of_simplePoint`);
* `q36GaloisAbs_of_distinct : LTensor → QPhasesDistinct → Q36GaloisAbs`.

**Named input** `QPhasesDistinct`: the `d` conjugates `F(ζ^k w, x)` of the cover are pairwise non-associate.
Source: w3-roots.tex l.69–70 ("two of them are not associate over `ℂ(T)`"); it holds because `f_l = S3.f l` is
irreducible (S3Data.hf), so `f_l(w^d, x) = c w^r ∏_k F(ζ^k w, x)` is squarefree (separability over `ℂ(z)`);
not formalized here (the squarefreeness of `f(w^d, x)` needs a norm argument).
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono.QGal

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE

/-- **named input**: the conjugate factors of the cover are pairwise non-associate (w3-roots.tex l.69–70) -/
def QPhasesDistinct : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F → ∀ k k' : Fin d, k ≠ k' →
      ¬ Associated (rot (zetaD d k) F) (rot (zetaD d k') F)

/-- the source's simple tangency of each phase -/
def QSimplePoint : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F → (∀ n : ℕ, 0 < n → Irreducible (substTQ n F)) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ j : Fin d, PhaseSimplePoint (redPh QM.T Q d F) j

/-- corrected form of `QE.Q36Galois` -/
def Q36GaloisAbs : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F → (∀ n : ℕ, 0 < n → Irreducible (substTQ n F)) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      PhaseTwoTransitive (redPh QM.T Q d F) ∧ PhaseSwap (redPh QM.T Q d F)

variable {m₁ m₂ m₃ : ℕ}

theorem substTQ_rot' (n : ℕ) (c : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substTQ n (rot (c ^ n) F) = rot c (substTQ n F) := by
  rw [substTQ, rot, MvPolynomial.comp_aeval_apply, rot, substTQ, MvPolynomial.comp_aeval_apply]
  congr 2
  funext o
  cases o <;> simp [mul_pow]

theorem irreducible_substTQ_rot' {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ≠ 0)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Irreducible (substTQ n F)) :
    Irreducible (substTQ n (rot ζ F)) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ζ hn
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hc; exact hζ hc.symm
  rw [← hc, substTQ_rot']
  exact (MulEquiv.irreducible_iff (rotEquiv c hc0).toMulEquiv).mpr h

/-- association of `substTQ n p, substTQ n q` comes from that of `p, q` -/
theorem associated_of_substTQ {n : ℕ} (hn : 0 < n) {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (h : Associated (substTQ n p) (substTQ n q)) : Associated p q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hur⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp u.isUnit
  have hs : substTQ n (MvPolynomial.C r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = MvPolynomial.C r := by
    simp [substTQ]
  refine ⟨(Units.map (MvPolynomial.C : ℂ →+* MvPolynomial (ZX m₁ m₂ m₃) ℂ).toMonoidHom hr.unit), ?_⟩
  apply substTQ_injective hn
  rw [substTQ_mul]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, IsUnit.unit_spec]
  rw [hs, ← hur]
  exact hu

/-- windows of four digits for large `Q` -/
theorem fourDigits_large (T : Trio m₁ m₂ m₃) :
    ∃ Q₁ : ℕ, ∀ Q, Q₁ ≤ Q → ∀ b, 0 ≤ loQ T Q b ∧ loQ T Q b + 3 ≤ hiQ T Q b := by
  set Q₅ := ⌈∑ v, 5 / (T.endOf v - T.startOf v)⌉₊
  refine ⟨Q₅, fun Q hQ a => ?_⟩
  have hev := arc_len_pos T a
  have hQ5 : 5 ≤ (Q : ℝ) * (T.endOf a - T.startOf a) := by
    have h1' : 5 / (T.endOf a - T.startOf a) ≤ ∑ v, 5 / (T.endOf v - T.startOf v) :=
      Finset.single_le_sum (f := fun v => 5 / (T.endOf v - T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (arc_len_pos T v).le) (Finset.mem_univ a)
    have h2 := Nat.le_ceil (∑ v, 5 / (T.endOf v - T.startOf v))
    have h3 : (Q₅ : ℝ) ≤ Q := by exact_mod_cast hQ
    rw [← div_le_iff₀ hev]
    linarith
  have hs := shiftN_ge T Q a
  rw [mul_sub] at hQ5
  have h1 := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a)
  have h2 := Int.sub_one_lt_floor ((Q : ℝ) * T.endOf a)
  have h3 : ((⌈(Q : ℝ) * T.startOf a⌉ + 3 : ℤ) : ℝ) < (⌊(Q : ℝ) * T.endOf a⌋ : ℝ) := by
    push_cast; linarith
  have h4 : ⌈(Q : ℝ) * T.startOf a⌉ + 3 < ⌊(Q : ℝ) * T.endOf a⌋ := by exact_mod_cast h3
  simp only [loQ, hiQ]
  omega

/-- **`QSimplePoint` from the distinctness of the conjugate factors** -/
theorem qSimplePoint_of (hD : QPhasesDistinct) : QSimplePoint := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD habs
  have hdist := hD hQU QM S3 l hW d F hCD
  obtain ⟨hd, hOL, hF, hLP, hhom, -, -⟩ := hCD
  obtain ⟨Q₁, hQ₁⟩ := fourDigits_large QM.T
  refine ⟨1, Q₁, one_pos, fun Q hadm hdQ hQ j => ?_⟩
  have hQpos : 0 < Q := hadm.1
  have hQd : 4 ≤ Q / d := by
    obtain ⟨k, hk⟩ := hdQ
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    rw [hk, show 4 * d * k = d * (4 * k) by ring, Nat.mul_div_cancel_left _ hd]
    omega
  have hζ : ∀ k : Fin d, zetaD d k ≠ 0 := fun k => Complex.exp_ne_zero _
  have hirrk : ∀ k : Fin d, Irreducible (substTQ (Q / d) (rot (zetaD d k) F)) := fun k =>
    irreducible_substTQ_rot' (by omega) (hζ k) F (habs _ (by omega))
  have hna : ∀ k k' : Fin d, k ≠ k' → ¬ Associated (substTQ (Q / d) (rot (zetaD d k) F))
      (substTQ (Q / d) (rot (zetaD d k') F)) := fun k k' hkk h =>
    hdist k k' hkk (associated_of_substTQ (by omega) h)
  exact phaseSimplePoint_of QM.T l F hOL hLP hF hhom Q d (by omega) hirrk hna
    (fun b _ => hQ₁ Q hQ b) j

/-- **`Q36GaloisAbs` from (L.tensor) and the simple tangency of each phase** -/
theorem q36GaloisAbs_of (hL : LTensor) (hS : QSimplePoint) : Q36GaloisAbs := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD habs
  obtain ⟨q₀, Q₀, hq₀, hQ₀⟩ := hS hQU QM S3 l hW d F hCD habs
  obtain ⟨Q₁, hQ₁⟩ := fourDigits_large QM.T
  refine ⟨q₀, max Q₀ Q₁, hq₀, fun Q hadm hdQ hQ => ?_⟩
  have hsp := hQ₀ Q hadm hdQ (le_trans (le_max_left _ _) hQ)
  refine ⟨?_, phaseSwap_of_simplePoint _ hsp⟩
  have hd := hCD.1
  have hQpos : 0 < Q := hadm.1
  have hQd : 0 < Q / d := by
    obtain ⟨k, hk⟩ := hdQ
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    rw [hk, show 4 * d * k = d * (4 * k) by ring, Nat.mul_div_cancel_left _ hd]
    omega
  have h2d : TwoDigits l (loQ QM.T Q) (hiQ QM.T Q) := fun a _ => by
    have := hQ₁ Q (le_trans (le_max_right _ _) hQ) a
    omega
  have hirr : ∀ j, Irreducible (substTQ (Q / d) (rot (zetaD d j) F)) := fun j =>
    irreducible_substTQ_rot' hQd (Complex.exp_ne_zero _) F (habs _ hQd)
  have hne : ∀ j, genRoot QM.T Q (Q / d) (rot (zetaD d j) F) ≠ 0 := by
    intro j h0
    -- the product of the phases has a leading coefficient that does not vanish at a point
    obtain ⟨ξ₀, -, -, hlc, -⟩ := hsp j
    have hP : redPh QM.T Q d F j = 0 := by
      rw [show redPh QM.T Q d F j = redPoly (genRoot QM.T Q (Q / d) (rot (zetaD d j) F)) from rfl, h0]
      simp [redPoly]
    apply hlc
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hP, leadingCoeff_zero, map_zero]
  exact phaseTwoTransitive_of hL hCD hQd h2d hirr hne

/-- **`Q36GaloisAbs` from (L.tensor) and the distinctness of the conjugate factors** -/
theorem q36GaloisAbs_of_distinct (hL : LTensor) (hD : QPhasesDistinct) : Q36GaloisAbs :=
  q36GaloisAbs_of hL (qSimplePoint_of hD)

end Circle.Mono.QGal
