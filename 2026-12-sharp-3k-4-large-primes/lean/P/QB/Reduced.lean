import P.QB.ReducedFinal
import P.QB.WidthMul
import P.QB.LinForm
import P.QB.Euler
import P.QB.LogDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# QB/Reduced — Q39 reduced width at equality (quarter/reduced.md), skeleton

Definitions and steps of quarter/reduced.md; the assembly `quarter_reduced'` (=
`Circle.quarter_reduced`, same hypotheses) is in `QB/ReducedMain.lean`.

* `atOne_G` (S1, `G_v(1,x) = E`) — proved (`QB/LogDeriv.lean` for the logarithmic derivative);
* `G_shift` (reduced.md l.33–84) — proved as `RedCtx.G_shift'` in `QB/GShiftA`–`GShiftD`;
* `euler_G` (l.86–89: `Σ_v x_v G_v = F D`, from `deg F − Σ m_j deg D_j = 1`) — proved;
* `linForm_irreducible` (l.90–91: the linear form is prime) — proved (`QB/LinForm.lean`);
* `width_mul` (l.13–14: spanning intervals add in products) — proved (`QB/WidthMul.lean`);
* the rest (primality ⇒ the linear form divides `F` or `D`; width of a divisor; `inArc_of_linForm`) is proved.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `D = ∏ D_j` -/
def Dprod {n : ℕ} (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  ∏ j, D j

/-- `L_v = Σ_j m_j (D/D_j) ∂_v D_j` -/
def Lv {n : ℕ} (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ) (v : Idx m₁ m₂ m₃) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  ∑ j, C (e j : ℂ) * (∏ i ∈ Finset.univ.erase j, D i) * pderiv (some v) (D j)

/-- `G_v = D ∂_v F − F L_v` -/
def Gv {n : ℕ} (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (e : Fin n → ℤ) (v : Idx m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  Dprod D * pderiv (some v) F - F * Lv D e v

/-- the data of (6) as in `Eq6With`, unpacked -/
structure Eq6Data (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (P : ℝ → Prop) (n : ℕ) (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ) (c : ℂ) :
    Prop where
  hc : c ≠ 0
  hD : ∀ j, OnlyList l (D j) ∧ Irreducible (D j) ∧ LaurentPrimitive (D j) ∧ HomogX (D j)
  hDD : ∀ j j', j ≠ j' → ¬ Associated (D j) (D j')
  hu : uPoly l ∣ atOne F
  heq : atOne F * ∏ j, atOne (D j) ^ (-e j).toNat = uPoly l * C c * ∏ j, atOne (D j) ^ (e j).toNat
  hP : P (width T d (∏ j, D j))

/-- **(S1), first sub-step of `G_shift`** (reduced.md l.43): `G_v(1,x) = E = D(1,x) B(x)` for `v` on the
list, where `F(1,x) = u B`. Paper proof: `D₁ ∂_v B = B L_v(1,x)` (logarithmic derivative of
`B = c ∏ D_j(1,x)^{e_j}`, from `heq` after cancelling `u`), and `∂_v u = 1`; helper `atOne_pderiv` is proved.
-/
theorem atOne_G (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hFp : LaurentPrimitive F) {n : ℕ} (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ)
    (c : ℂ) (P : ℝ → Prop) (h6 : Eq6Data T d l F P n D e c) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne F = uPoly l * B) (v : Idx m₁ m₂ m₃) (hv : listOf v = l) :
    atOne (Gv F D e v) = atOne (Dprod D) * B := by
  classical
  set g : Fin n → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun j => atOne (D j)
  set δ := pderiv (R := ℂ) (σ := Idx m₁ m₂ m₃) v
  have hatOne_prod : ∀ (s : Finset (Fin n)) (h : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      atOne (∏ j ∈ s, h j) = ∏ j ∈ s, atOne (h j) := fun s h => by
    simp only [atOne, map_prod]
  have hatOne_mul : ∀ p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ, atOne (p * q) = atOne p * atOne q :=
    fun p q => by simp only [atOne, map_mul]
  have hatOne_sub : ∀ p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ, atOne (p - q) = atOne p - atOne q :=
    fun p q => by simp only [atOne, map_sub]
  have hatOne_C : ∀ a : ℂ, atOne (C a : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = C a := fun a => by
    simp [atOne]
  -- `w = 1` of the pieces
  have hD1 : atOne (Dprod D) = ∏ j, g j := hatOne_prod _ _
  have hL1 : atOne (Lv D e v) = ∑ j, (e j : ℂ) • ((∏ i ∈ Finset.univ.erase j, g i) * δ (g j)) := by
    simp only [Lv, atOne, map_sum, map_mul, map_prod, aeval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← atOne, atOne_pderiv, MvPolynomial.algebraMap_eq, smul_eq_C_mul]
    simp only [g, atOne, δ]; ring
  -- `u ≠ 0` and `B N = c P`
  have hF1 : atOne F ≠ 0 := atOne_ne_zero hFp
  have hu0 : uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l ≠ 0 := fun h => hF1 (by rw [hB, h, zero_mul])
  set N := ∏ j, g j ^ (-e j).toNat
  set P := ∏ j, g j ^ (e j).toNat
  have hBN : B * N = C c * P := by
    have h := h6.heq
    rw [hB] at h
    apply mul_left_cancel₀ hu0
    simp only [g, N, P] at h ⊢
    linear_combination h
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    pow_ne_zero _ (atOne_ne_zero (h6.hD j).2.2.1)
  -- logarithmic derivatives
  set Λ : (Fin n → ℕ) → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun k =>
    ∑ j, (k j : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * (∏ i ∈ Finset.univ.erase j, g i) * δ (g j)
  have hN := logDeriv_prod δ Finset.univ g (fun j => (-e j).toNat)
  have hP := logDeriv_prod δ Finset.univ g (fun j => (e j).toNat)
  have hδBN := congrArg δ hBN
  rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hδBN
  have hΛ : (∑ j, (e j : ℂ) • ((∏ i ∈ Finset.univ.erase j, g i) * δ (g j))) =
      Λ (fun j => (e j).toNat) - Λ (fun j => (-e j).toNat) := by
    simp only [Λ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((e j : ℤ) : ℂ) = ((e j).toNat : ℂ) - ((-e j).toNat : ℂ) := by
      have := Int.toNat_sub_toNat_neg (e j); exact_mod_cast this.symm
    rw [smul_eq_C_mul, this, map_sub, map_natCast, map_natCast]; ring
  have hkey : (∏ j, g j) * δ B = B * (Λ (fun j => (e j).toNat) - Λ (fun j => (-e j).toNat)) := by
    apply mul_left_cancel₀ hN0
    have e1 : (∏ j, g j) * (B * δ N + N * δ B) = (∏ j, g j) * (C c * δ P) := by rw [hδBN]
    simp only [N, P, Λ] at hN hP e1 hBN ⊢
    linear_combination e1 - B * hN + C c * hP - (Λ (fun j => (e j).toNat)) * hBN
  -- assemble
  have hu1 : pderiv v (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) = 1 := by
    simp only [uPoly, map_sum, pderiv_X]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) h
  rw [Gv, hatOne_sub, hatOne_mul, hatOne_mul, atOne_pderiv, hD1, hL1, hB, Derivation.leibniz,
    hu1, hΛ, smul_eq_mul, smul_eq_mul, mul_one]
  change (∏ j, g j) * (uPoly l * δ B + B) - uPoly l * B * _ = _
  linear_combination (uPoly l) * hkey

/-- **Euler** (reduced.md l.86–89): `Σ_{v ∈ l} x_v G_v = F D`. -/
theorem euler_G (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hF : OnlyList l F) (hFp : LaurentPrimitive F) (hFh : HomogX F) (hF0 : F ≠ 0) {n : ℕ}
    (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ) (c : ℂ) (P : ℝ → Prop)
    (h6 : Eq6Data T d l F P n D e c) :
    ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), X (some v) * Gv F D e v =
      F * Dprod D := by
  classical
  obtain ⟨nF, hnF⟩ := hFh
  choose nD hnD using fun j => (h6.hD j).2.2.2
  -- the degree identity `deg F − Σ e_j deg D_j = 1`
  have hdeg : (nF : ℤ) - ∑ j, e j * (nD j : ℤ) = 1 := by
    have hA := atOne_isHomogeneous hnF
    have hDj : ∀ j, (atOne (D j)).IsHomogeneous (nD j) := fun j => atOne_isHomogeneous (hnD j)
    have hL : (atOne F * ∏ j, atOne (D j) ^ (-e j).toNat).IsHomogeneous
        (nF + ∑ j, nD j * (-e j).toNat) :=
      hA.mul (IsHomogeneous.prod _ _ _ fun j _ => (hDj j).pow _)
    have hu : (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_X ℂ a
    have hR : (uPoly l * C c * ∏ j, atOne (D j) ^ (e j).toNat).IsHomogeneous
        (1 + 0 + ∑ j, nD j * (e j).toNat) :=
      (hu.mul (isHomogeneous_C _ c)).mul (IsHomogeneous.prod _ _ _ fun j _ => (hDj j).pow _)
    have hne : atOne F * ∏ j, atOne (D j) ^ (-e j).toNat ≠ 0 :=
      mul_ne_zero (atOne_ne_zero hFp) (Finset.prod_ne_zero_iff.2 fun j _ =>
        pow_ne_zero _ (atOne_ne_zero (h6.hD j).2.2.1))
    rw [h6.heq] at hL hne
    have := hL.inj_right hR hne
    have hz : ((nF + ∑ j, nD j * (-e j).toNat : ℕ) : ℤ) = ((1 + 0 + ∑ j, nD j * (e j).toNat : ℕ) : ℤ) :=
      congrArg _ this
    push_cast at hz
    have he : ∀ j, e j * (nD j : ℤ) = (nD j : ℤ) * ((e j).toNat : ℤ) - (nD j : ℤ) * ((-e j).toNat : ℤ) :=
      fun j => by rw [← mul_sub, Int.toNat_sub_toNat_neg, mul_comm]
    simp only [he, Finset.sum_sub_distrib]
    linarith
  have hFe := euler_list l F hF nF hnF
  have hDe : ∀ j, ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
      X (some v) * pderiv (some v) (D j) = nD j • D j := fun j =>
    euler_list l (D j) (h6.hD j).1 _ (hnD j)
  set S := Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l)
  have hL : ∑ v ∈ S, X (some v) * Lv D e v = C (∑ j, (e j : ℂ) * nD j) * Dprod D := by
    simp only [Lv, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ v ∈ S, X (some v) * (C (e j : ℂ) * (∏ i ∈ Finset.univ.erase j, D i) *
        pderiv (some v) (D j)) =
        C (e j : ℂ) * (∏ i ∈ Finset.univ.erase j, D i) * (X (some v) * pderiv (some v) (D j)) :=
      fun v _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hDe j, Dprod,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), nsmul_eq_mul, map_mul, map_natCast]
    ring
  calc ∑ v ∈ S, X (some v) * Gv F D e v
      = Dprod D * ∑ v ∈ S, X (some v) * pderiv (some v) F - F * ∑ v ∈ S, X (some v) * Lv D e v := by
        simp only [Gv, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = C ((nF : ℂ) - ∑ j, (e j : ℂ) * nD j) * (F * Dprod D) := by
        rw [hFe, hL, nsmul_eq_mul, map_sub, map_natCast]
        ring
    _ = F * Dprod D := by
        have : ((nF : ℂ) - ∑ j, (e j : ℂ) * nD j) = 1 := by exact_mod_cast hdeg
        rw [this, map_one, one_mul]

/-- the linear form with one exponent `0` is irreducible -/
theorem linForm_irreducible (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ) (hk : ∃ a, listOf a = l ∧ k a = 0) :
    Irreducible (linForm l k) :=
  linForm_irreducible' l k hk

/-- **spanning intervals add in products** (reduced.md l.13–14) -/
theorem width_mul (T : Trio m₁ m₂ m₃) (d : ℕ) (f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : f ≠ 0)
    (hg : g ≠ 0) : width T d (f * g) = width T d f + width T d g :=
  width_mul' T d f g hf hg

lemma width_nonneg (T : Trio m₁ m₂ m₃) (d : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    0 ≤ width T d f := by
  classical
  unfold width
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have h1 := Finset.inf'_le (monoWeight T.startOf d) hs
    have h2 := Finset.le_sup' (monoWeight T.endOf d) hs
    have h3 : monoWeight T.startOf d s ≤ monoWeight T.endOf d s := by
      unfold monoWeight
      have : ∀ a, (s (some a) : ℝ) * T.startOf a ≤ (s (some a) : ℝ) * T.endOf a := fun a => by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rcases a with i | j | k
        · exact (T.A.pos i).le
        · exact (T.B.pos j).le
        · exact (T.C.pos k).le
      have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => this a
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    linarith
  · exact le_rfl

/-- the width of a divisor is at most the width of the multiple -/
lemma width_le_of_dvd (T : Trio m₁ m₂ m₃) (d : ℕ) {f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : g ≠ 0)
    (h : f ∣ g) : width T d f ≤ width T d g := by
  obtain ⟨q, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [width_mul T d f q hf hq]
  linarith [width_nonneg T d q]

lemma linForm_not_dvd_X (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ) :
    ¬ linForm l k ∣ (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  rintro ⟨q, hq⟩
  have := congrArg (eval (fun o : ZX m₁ m₂ m₃ => Option.elim o (1 : ℂ) fun _ => 0)) hq
  simp [linForm] at this

end Circle.QB
