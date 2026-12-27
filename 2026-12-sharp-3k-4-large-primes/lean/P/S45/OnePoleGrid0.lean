import P.S45.OnePoleEmbed
import P.QC.SubstInj

/-!
# S45/OnePoleGrid0 — block G0: `GridNondeg` (w2-a7.tex l.652–664; `lem:w2-inputs`)

`gridNondeg : GridNondeg`: at a matched minimum (in fact for every trio and every closed pattern `cl`), for every
large `Q` (`q₀ = 1`, `Q₀ = Σ_a ⌈2 / |a|⌉`), `det G(T) ≠ 0` in `F = Frac ℂ(p)[T, T⁻¹]` and the substitution
`f ↦ f(T^Q, G(T)ᵗ p)` is injective.

Proof: the port of `QC/SubstInj.lean` to an arbitrary closed pattern. The digits of an arc are an integer run
`[B_a, E_a]` in both cases (`Ioo ⌊Qb⌋ ⌈Qe⌉ = Icc (⌊Qb⌋ + 1) (⌈Qe⌉ − 1)`), nonempty once `Q |a| ≥ 2`, in order and
inside a window of length `< Q` (`exists_LG`); so each list's matrix is the abstract grid matrix of
`QC/GridDetCore.lean`, whose determinant is `t^{ΣB} P(t)` with `P ≠ 0` (`top_coeff_ne_zero`). Hence for all but
finitely many `t ∈ ℂˣ` the map `p ↦ G(t)ᵗ p` is onto (`exists_bad`). The matrix and the substitution are defined
over `ℂ[p][T, T⁻¹]` (`g0c`, `subst0c`); evaluating at such `t` gives `det ≠ 0` (`ga_det_ne_zero`) and the
injectivity (`subst0c_injective`, `substA_injective`).
-/

open MvPolynomial Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle

namespace S45

namespace Sep

open Circle.QC

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- the digits of one list on the grid of order `Q`: runs `[B_a, E_a]` in order, inside one window of length `< Q` -/
def LG (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (l : Fin 3) : Prop :=
  ∃ (m : ℕ) (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ),
    (∀ a, B a ≤ E a) ∧ (∀ a a', e a < e a' → E a < B a') ∧ (∀ a a', E a' < B a + Q) ∧
    (∀ a : ListIdx m₁ m₂ m₃ l, T.digitsOfArc Q cl a.1 = Finset.Icc (B a) (E a)) ∧
    T.digitsOfList Q cl l = digU B E ∧ (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ))

/-- for every trio and every closed pattern, every large `Q` has the list grids -/
theorem exists_LG (T : Trio m₁ m₂ m₃) (cl : Fin 3 → Bool) :
    ∃ Q₀ : ℕ, ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → ∀ l : Fin 3, LG T Q cl l := by
  classical
  have hpos : ∀ a : Idx m₁ m₂ m₃, T.startOf a < T.endOf a := by
    rintro (i | j | k)
    exacts [T.A.pos i, T.B.pos j, T.C.pos k]
  refine ⟨∑ a : Idx m₁ m₂ m₃, ⌈2 / (T.endOf a - T.startOf a)⌉₊, fun Q _ hQ₀ l => ?_⟩
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlen : ∀ a, (Q : ℝ) * T.startOf a + 2 ≤ (Q : ℝ) * T.endOf a := by
    intro a
    have h1 : ⌈2 / (T.endOf a - T.startOf a)⌉₊ ≤ Q :=
      (Finset.single_le_sum (f := fun a => ⌈2 / (T.endOf a - T.startOf a)⌉₊) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans hQ₀
    have h2 : 2 / (T.endOf a - T.startOf a) ≤ (Q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 := sub_pos.2 (hpos a)
    rw [div_le_iff₀ h3] at h2
    linarith [mul_sub (Q : ℝ) (T.endOf a) (T.startOf a)]
  obtain ⟨m, e, hj, hord, hwrap, -, -⟩ := list_data T l
  have hord' : ∀ a a' : ListIdx m₁ m₂ m₃ l, e a < e a' → (Q : ℝ) * T.endOf a.1 < (Q : ℝ) * T.startOf a'.1 :=
    fun a a' h => mul_lt_mul_of_pos_left (hord a a' h) hQr
  have hwrap' : ∀ a a' : ListIdx m₁ m₂ m₃ l, (Q : ℝ) * T.endOf a'.1 < (Q : ℝ) * T.startOf a.1 + Q := by
    intro a a'
    have := mul_lt_mul_of_pos_left (hwrap a a') hQr
    rw [mul_add, mul_one] at this
    exact this
  have key : ∃ B E : ListIdx m₁ m₂ m₃ l → ℤ,
      (∀ a, B a ≤ E a) ∧ (∀ a a', e a < e a' → E a < B a') ∧ (∀ a a', E a' < B a + Q) ∧
      (∀ a : ListIdx m₁ m₂ m₃ l, T.digitsOfArc Q cl a.1 = Finset.Icc (B a) (E a)) := by
    by_cases hc : cl l = true
    · refine ⟨fun a => ⌈(Q : ℝ) * T.startOf a.1⌉, fun a => ⌊(Q : ℝ) * T.endOf a.1⌋, ?_, ?_, ?_, ?_⟩
      · intro a
        have : ((⌈(Q : ℝ) * T.startOf a.1⌉ : ℤ) : ℝ) ≤ ((⌊(Q : ℝ) * T.endOf a.1⌋ : ℤ) : ℝ) := by
          linarith [Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a.1), Int.lt_floor_add_one ((Q : ℝ) * T.endOf a.1),
            hlen a.1]
        exact_mod_cast this
      · intro a a' h
        have : ((⌊(Q : ℝ) * T.endOf a.1⌋ : ℤ) : ℝ) < ((⌈(Q : ℝ) * T.startOf a'.1⌉ : ℤ) : ℝ) := by
          linarith [Int.floor_le ((Q : ℝ) * T.endOf a.1), Int.le_ceil ((Q : ℝ) * T.startOf a'.1), hord' a a' h]
        exact_mod_cast this
      · intro a a'
        have : ((⌊(Q : ℝ) * T.endOf a'.1⌋ : ℤ) : ℝ) < ((⌈(Q : ℝ) * T.startOf a.1⌉ : ℤ) : ℝ) + (Q : ℝ) := by
          linarith [Int.floor_le ((Q : ℝ) * T.endOf a'.1), Int.le_ceil ((Q : ℝ) * T.startOf a.1), hwrap' a a']
        exact_mod_cast this
      · intro a
        rw [Trio.digitsOfArc, ite_eq_left (by rw [a.2]; exact hc)]
    · refine ⟨fun a => ⌊(Q : ℝ) * T.startOf a.1⌋ + 1, fun a => ⌈(Q : ℝ) * T.endOf a.1⌉ - 1, ?_, ?_, ?_, ?_⟩
      · intro a
        have : ((⌊(Q : ℝ) * T.startOf a.1⌋ : ℤ) : ℝ) + 1 ≤ ((⌈(Q : ℝ) * T.endOf a.1⌉ : ℤ) : ℝ) - 1 := by
          linarith [Int.floor_le ((Q : ℝ) * T.startOf a.1), Int.le_ceil ((Q : ℝ) * T.endOf a.1), hlen a.1]
        exact_mod_cast this
      · intro a a' h
        have : ((⌈(Q : ℝ) * T.endOf a.1⌉ : ℤ) : ℝ) - 1 < ((⌊(Q : ℝ) * T.startOf a'.1⌋ : ℤ) : ℝ) + 1 := by
          linarith [Int.ceil_lt_add_one ((Q : ℝ) * T.endOf a.1), Int.lt_floor_add_one ((Q : ℝ) * T.startOf a'.1),
            hord' a a' h]
        exact_mod_cast this
      · intro a a'
        have : ((⌈(Q : ℝ) * T.endOf a'.1⌉ : ℤ) : ℝ) - 1 < ((⌊(Q : ℝ) * T.startOf a.1⌋ : ℤ) : ℝ) + 1 + (Q : ℝ) := by
          linarith [Int.ceil_lt_add_one ((Q : ℝ) * T.endOf a'.1), Int.lt_floor_add_one ((Q : ℝ) * T.startOf a.1),
            hwrap' a a']
        exact_mod_cast this
      · intro a
        rw [Trio.digitsOfArc, ite_eq_right (by rw [a.2]; exact hc)]
        ext u
        simp only [Finset.mem_Ioo, Finset.mem_Icc]
        omega
  obtain ⟨B, E, hBE, hordI, hwrapI, hdig⟩ := key
  have hU : T.digitsOfList Q cl l = digU B E := by
    ext u
    simp only [Trio.digitsOfList, digU, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, hu⟩
      exact ⟨⟨a, ha⟩, by rw [← hdig]; exact hu⟩
    · rintro ⟨a, hu⟩
      exact ⟨a.1, a.2, by rw [hdig]; exact hu⟩
  exact ⟨m, e, B, E, hBE, hordI, hwrapI, hdig, hU, hj⟩

/-! ### the grid over `ℂ[p]` -/

/-- the grid coefficient -/
def gCc (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (a' a : Idx m₁ m₂ m₃) (u : ℤ) : ℂ :=
  zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl (listOf a) u

/-- `G_{a',a}(T)` over `ℂ[p]` -/
def g0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (a' a : Idx m₁ m₂ m₃) :
    LaurentPolynomial R₀ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q cl a, LaurentPolynomial.C (MvPolynomial.C (gCc T Q cl a' a u)) *
      LaurentPolynomial.T u
  else 0

/-- the substituted coordinates over `ℂ[p]` -/
def xs0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) : ZX m₁ m₂ m₃ → LaurentPolynomial R₀ :=
  fun o => Option.elim o (LaurentPolynomial.T (Q : ℤ)) fun a =>
    ∑ a', LaurentPolynomial.C (MvPolynomial.X a' : R₀) * g0c T Q cl a' a

/-- the substitution over `ℂ[p]` -/
def subst0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] LaurentPolynomial R₀ :=
  aeval (xs0c T Q cl)

theorem mapP_g0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (a' a : Idx m₁ m₂ m₃) :
    mapP (g0c T Q cl a' a) = gridL T Q cl a' a := by
  simp only [g0c, gridL]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, mapP_C, mapP_T]
    congr 2
  · rw [map_zero]

/-- `ℂ[p][T, T⁻¹] → F` -/
def toF : LaurentPolynomial R₀ →+* FTA m₁ m₂ m₃ :=
  (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp mapP

theorem toF_injective : Function.Injective (toF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
  (IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp mapP_injective

theorem toF_g0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (a' a : Idx m₁ m₂ m₃) :
    toF (g0c T Q cl a' a) = GA T Q cl a' a := by
  show (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)) (mapP (g0c T Q cl a' a)) =
    (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)) (gridL T Q cl a' a)
  rw [mapP_g0c]

theorem substA_eq (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : substA T Q cl f = toF (subst0c T Q cl f) := by
  have sA_C : ∀ c : ℂ, substA T Q cl (MvPolynomial.C c) = cC c := fun c => MvPolynomial.eval₂Hom_C _ _ _
  have sA_X : ∀ o, substA T Q cl (MvPolynomial.X o) = Option.elim o (TF ^ Q) (xA T Q cl) :=
    fun o => MvPolynomial.eval₂Hom_X' _ _ _
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [sA_C]
    simp only [subst0c, aeval_C]
    rw [LaurentPolynomial.algebraMap_apply, toF, RingHom.comp_apply, mapP_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rw [sA_X]
    simp only [subst0c, aeval_X]
    rcases o with _ | a
    · show TF ^ Q = toF (LaurentPolynomial.T (Q : ℤ))
      rw [toF, RingHom.comp_apply, mapP_T, TF, ← map_pow, LaurentPolynomial.T_pow, mul_one]
    · show xA T Q cl a = toF (∑ a', LaurentPolynomial.C (MvPolynomial.X a' : R₀) * g0c T Q cl a' a)
      rw [map_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_mul, toF_g0c]
      congr 1
      rw [toF, RingHom.comp_apply, mapP_C]
      rfl

/-! ### evaluation at points -/

/-- `G_{a',a}(t)` -/
def gvalc (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (t : ℂˣ) (a' a : Idx m₁ m₂ m₃) : ℂ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q cl a, gCc T Q cl a' a u * ((t : ℂˣ) ^ u : ℂˣ) else 0

theorem evTP_g0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (t : ℂˣ) (p : Idx m₁ m₂ m₃ → ℂ)
    (a' a : Idx m₁ m₂ m₃) : evTP t p (g0c T Q cl a' a) = gvalc T Q cl t a' a := by
  simp only [g0c, gvalc]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evTP, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, MvPolynomial.eval_C]
  · rw [map_zero]

/-- the point `(t^Q, G(t)ᵗ p)` -/
def ptTPc (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (t : ℂˣ) (p : Idx m₁ m₂ m₃ → ℂ) :
    ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o ((t : ℂ) ^ Q) fun a => ∑ a', p a' * gvalc T Q cl t a' a

theorem evTP_subst0c (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (t : ℂˣ)
    (p : Idx m₁ m₂ m₃ → ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evTP t p (subst0c T Q cl f) = MvPolynomial.eval (ptTPc T Q cl t p) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [subst0c, aeval_C, MvPolynomial.eval_C]
    rw [LaurentPolynomial.algebraMap_apply, evTP, LaurentPolynomial.eval₂_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f o hf =>
    have e1 : subst0c T Q cl (f * X o) = subst0c T Q cl f * xs0c T Q cl o := by
      rw [map_mul, subst0c, aeval_X]
    have e2 : evTP t p (xs0c T Q cl o) = ptTPc T Q cl t p o := by
      rcases o with _ | a
      · show evTP t p (LaurentPolynomial.T (Q : ℤ)) = (t : ℂ) ^ Q
        rw [evTP, LaurentPolynomial.eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val]
      · show evTP t p (∑ a', LaurentPolynomial.C (MvPolynomial.X a' : R₀) * g0c T Q cl a' a) = _
        simp only [ptTPc, Option.elim_some, map_sum, map_mul, evTP_g0c]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [evTP, LaurentPolynomial.eval₂_C, MvPolynomial.eval_X]
    rw [e1, map_mul, hf, MvPolynomial.eval_mul, MvPolynomial.eval_X, e2]

theorem gvalc_eq_gMat (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, T.digitsOfArc Q cl a.1 = Finset.Icc (B a) (E a))
    (hU : T.digitsOfList Q cl l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) (t : ℂˣ) :
    (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gvalc T Q cl t a'.1 a.1) =
      gMat (q := zeta Q) e B E (t : ℂ) := by
  ext a' a
  simp only [Matrix.of_apply, gvalc, gMat, gCc, a'.2, a.2, ite_true, hdig, hj, dPr, Trio.Dprime, hU]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  ring

/-- for all but finitely many `t`, the map `p ↦ G(t)ᵗ p` is onto -/
theorem exists_bad (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (hG : ∀ l, LG T Q cl l) :
    ∃ bad : Finset ℂ, ∀ t : ℂˣ, (t : ℂ) ∉ bad → ∀ x₀ : Idx m₁ m₂ m₃ → ℂ, ∃ p : Idx m₁ m₂ m₃ → ℂ,
      ∀ a, ∑ a', p a' * gvalc T Q cl t a' a = x₀ a := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq := isPrimitiveRoot_zeta Q
  choose m e B E hBE hord hwrap hdig hU hj using hG
  set P : Fin 3 → Polynomial ℂ := fun l => (gPol (q := zeta Q) (e l) (B l) (E l)).det
  have hP : ∀ l, P l ≠ 0 := fun l h =>
    top_coeff_ne_zero (e l) hq hQ (B l) (E l) (hBE l) (hord l) (hwrap l) (by
      rw [show (gPol (q := zeta Q) (e l) (B l) (E l)).det = 0 from h, Polynomial.coeff_zero])
  refine ⟨Finset.univ.biUnion fun l => (P l).roots.toFinset, fun t ht x₀ => ?_⟩
  have hdet : ∀ l, IsUnit (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gvalc T Q cl t a'.1 a.1).det := by
    intro l
    rw [gvalc_eq_gMat T Q cl l (e l) (B l) (E l) (hdig l) (hU l) (hj l), isUnit_iff_ne_zero,
      det_gMat (q := zeta Q) (e l) (B l) (E l) (hBE l) _ (Units.ne_zero t)]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (Units.ne_zero t))
    intro h0
    exact ht (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (hP l)).2 h0)⟩)
  have hsol : ∀ l, ∃ y : ListIdx m₁ m₂ m₃ l → ℂ, ∀ a : ListIdx m₁ m₂ m₃ l,
      ∑ a'' : ListIdx m₁ m₂ m₃ l, y a'' * gvalc T Q cl t a''.1 a.1 = x₀ a.1 := by
    intro l
    set G := Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gvalc T Q cl t a'.1 a.1
    refine ⟨Matrix.vecMul (fun a => x₀ a.1) G⁻¹, fun a => ?_⟩
    have h := congrFun (Matrix.vecMul_vecMul (fun a : ListIdx m₁ m₂ m₃ l => x₀ a.1) G⁻¹ G) a
    rw [Matrix.nonsing_inv_mul _ (hdet l), Matrix.vecMul_one] at h
    rw [← h]
    rfl
  choose y hy using hsol
  refine ⟨fun a' => y (listOf a') ⟨a', rfl⟩, fun a => ?_⟩
  rw [← hy (listOf a) ⟨a, rfl⟩]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a' => listOf a' = listOf a)]
  have h0 : ∑ a' ∈ Finset.univ.filter (fun a' => ¬ listOf a' = listOf a),
      y (listOf a') ⟨a', rfl⟩ * gvalc T Q cl t a' a = 0 :=
    Finset.sum_eq_zero fun a' ha' => by
      rw [gvalc, ite_eq_right (Finset.mem_filter.1 ha').2, mul_zero]
  rw [h0, add_zero, Finset.sum_subtype (Finset.univ.filter fun a' => listOf a' = listOf a)
    (p := fun a' => listOf a' = listOf a) (fun a' => by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨b, hb⟩ := x
  show y (listOf b) ⟨b, rfl⟩ * gvalc T Q cl t b a = y (listOf a) ⟨b, hb⟩ * gvalc T Q cl t b a
  rw [y_congr (β := fun _ => ℂ) y hb b rfl]

/-! ### the two conclusions -/

/-- **`det G(T) ≠ 0`** -/
theorem ga_det_ne_zero (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (hG : ∀ l, LG T Q cl l) :
    (GA T Q cl).det ≠ 0 := by
  classical
  obtain ⟨bad, hbad⟩ := exists_bad T Q cl hG
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (insert 0 bad)
  have ht0 : t₀ ≠ 0 := fun h => ht₀ (h ▸ Finset.mem_insert_self _ _)
  set t : ℂˣ := Units.mk0 t₀ ht0
  have htbad : (t : ℂ) ∉ bad := fun h => ht₀ (Finset.mem_insert_of_mem h)
  set M0 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial R₀) := Matrix.of (g0c T Q cl)
  set Gt : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := Matrix.of (gvalc T Q cl t)
  have h1 : GA T Q cl = toF.mapMatrix M0 := by
    ext a' a
    exact (toF_g0c T Q cl a' a).symm
  have h2 : Gt = (evTP t (0 : Idx m₁ m₂ m₃ → ℂ)).mapMatrix M0 := by
    ext a' a
    exact (evTP_g0c T Q cl t 0 a' a).symm
  have hsurj : Function.Surjective Gt.vecMul := by
    intro x₀
    obtain ⟨p, hp⟩ := hbad t htbad x₀
    exact ⟨p, funext hp⟩
  have hGt : Gt.det ≠ 0 :=
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.vecMul_surjective_iff_isUnit.1 hsurj))
  intro h0
  rw [h1, ← RingHom.map_det] at h0
  have h3 : M0.det = 0 := toF_injective (h0.trans (map_zero _).symm)
  apply hGt
  rw [h2, ← RingHom.map_det, h3, map_zero]

/-- the substitution over `ℂ[p]` is injective -/
theorem subst0c_injective (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (hG : ∀ l, LG T Q cl l) : Function.Injective (subst0c T Q cl) := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨bad, hgood⟩ := exists_bad T Q cl hG
  set badZ : Finset ℂ := insert 0 (bad.image fun t => t ^ Q)
  have hzero : ∀ f, subst0c T Q cl f = 0 → ∀ pt : ZX m₁ m₂ m₃ → ℂ, pt none ∉ badZ →
      MvPolynomial.eval pt f = 0 := by
    intro f hf pt hpt
    have hz0 : pt none ≠ 0 := fun h => hpt (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq (pt none) hQ
    have ht0 : t₀ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ht₀; exact hz0 ht₀.symm
    set t : ℂˣ := Units.mk0 t₀ ht0
    have htbad : (t : ℂ) ∉ bad := fun h => hpt (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t₀, h, ht₀⟩))
    obtain ⟨p, hp⟩ := hgood t htbad (fun a => pt (some a))
    have hpt' : pt = ptTPc T Q cl t p := by
      funext o
      rcases o with _ | a
      · simp [ptTPc, t, ht₀]
      · simp only [ptTPc, Option.elim_some]; exact (hp a).symm
    rw [hpt', ← evTP_subst0c, hf, map_zero]
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset badZ
  set U : Set (ZX m₁ m₂ m₃ → ℂ) := ((fun pt : ZX m₁ m₂ m₃ → ℂ => pt none) ⁻¹' (badZ : Set ℂ))ᶜ
  have hUo : IsOpen U := (badZ.finite_toSet.isClosed.preimage (continuous_apply none)).isOpen_compl
  have hUne : U.Nonempty := ⟨fun o => Option.elim o z fun _ => 0, by simpa [U] using hz⟩
  obtain ⟨pt, hptU, hpt⟩ := (S3.dense_eval_ne_zero hf0).inter_open_nonempty U hUo hUne
  exact hpt (hzero f hf pt (by simpa [U] using hptU))

/-- **the substitution `f ↦ f(T^Q, G(T)ᵗ p)` is injective** -/
theorem substA_injective (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (hG : ∀ l, LG T Q cl l) : Function.Injective (substA T Q cl) := by
  intro f g h
  rw [substA_eq, substA_eq] at h
  exact subst0c_injective T Q cl hG (toF_injective h)

/-- **G0, for every trio and every closed pattern** -/
theorem gridNondeg_trio (T : Trio m₁ m₂ m₃) (cl : Fin 3 → Bool) :
    ∃ Q₀ : ℕ, ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q →
      (GA T Q cl).det ≠ 0 ∧ Function.Injective (substA T Q cl) := by
  obtain ⟨Q₀, h⟩ := exists_LG T cl
  exact ⟨Q₀, fun Q _ hQ => ⟨ga_det_ne_zero T Q cl (h Q hQ), substA_injective T Q cl (h Q hQ)⟩⟩

/-- **G0: `GridNondeg`** -/
theorem gridNondeg : GridNondeg := by
  intro m₁ m₂ m₃ MM
  obtain ⟨Q₀, h⟩ := gridNondeg_trio MM.T clA
  exact ⟨1, Q₀, Nat.one_pos, fun Q _ hQ _ => h Q hQ⟩

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.gridNondeg
