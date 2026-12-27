import P.S45.NormGridCount
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Lagrange

/-!
# S45/NormGridLead — the substituted `L̂ = L(T^Q, x(T,p))`: first and last digits (`lem:w2-inputs`(a))

* digits: bounds, disjointness in a list, `u ↦ ζ^u` injective on the digits of a list (the lemmas `digit_bounds`,
  `arc_wrap`, `arc_sep`, `digits_disjoint`, `mem_digitsOfList`, `zeta_injOn` of `S3/InKernel.lean`,
  restated here for any digit convention `cl`); every arc has a digit for large `Q` (`exists_digitsNE`);
* `G(T)_{a' a} = T^{B_a} Ĝ_{a' a}(T)` with `Ĝ` polynomial, `B_a` the first digit of arc `a` (`Gc_eq`);
* `L̂ = T^{lo} Λ_p(T)` with `Λ_p` a polynomial in `T` and `p` (`subst_eq_Λ`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "cl₀" => (![true, true, false] : Fin 3 → Bool)

section Digits

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

theorem zeta_ne_zero : zeta Q ≠ 0 := Complex.exp_ne_zero _

theorem zeta_isPrim : IsPrimitiveRoot (zeta Q) Q := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)

theorem zeta_zpow_eq_one_iff (k : ℤ) : zeta Q ^ k = 1 ↔ (Q : ℤ) ∣ k :=
  (zeta_isPrim Q).zpow_eq_one_iff_dvd k

theorem digit_bounds {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q cl a) :
    (Q : ℝ) * T.startOf a ≤ u ∧ (u : ℝ) ≤ Q * T.endOf a := by
  unfold Trio.digitsOfArc at hu
  split_ifs at hu
  · rw [Finset.mem_Icc] at hu
    exact ⟨Int.ceil_le.1 hu.1, Int.le_floor.1 hu.2⟩
  · rw [Finset.mem_Ioo] at hu
    exact ⟨(Int.floor_lt.1 hu.1).le, (Int.lt_ceil.1 hu.2).le⟩

theorem arc_wrap (a a' : Idx m₁ m₂ m₃) (h : listOf a = listOf a') : T.endOf a < T.startOf a' + 1 := by
  rcases a with i | i | i <;> rcases a' with i' | i' | i' <;> simp [listOf] at h <;>
    simp only [Trio.endOf, Trio.startOf]
  · exact T.A.wrap i' i
  · exact T.B.wrap i' i
  · exact T.C.wrap i' i

theorem arc_sep (a a' : Idx m₁ m₂ m₃) (h : listOf a = listOf a') (hne : a ≠ a') :
    T.endOf a < T.startOf a' ∨ T.endOf a' < T.startOf a := by
  rcases a with i | i | i <;> rcases a' with i' | i' | i' <;> simp [listOf] at h <;>
    simp only [Trio.endOf, Trio.startOf]
  · rcases lt_or_gt_of_ne (fun e : i = i' => hne (by rw [e])) with hl | hl
    exacts [Or.inl (T.A.ordered _ _ hl), Or.inr (T.A.ordered _ _ hl)]
  · rcases lt_or_gt_of_ne (fun e : i = i' => hne (by rw [e])) with hl | hl
    exacts [Or.inl (T.B.ordered _ _ hl), Or.inr (T.B.ordered _ _ hl)]
  · rcases lt_or_gt_of_ne (fun e : i = i' => hne (by rw [e])) with hl | hl
    exacts [Or.inl (T.C.ordered _ _ hl), Or.inr (T.C.ordered _ _ hl)]

theorem digits_disjoint' {a a' : Idx m₁ m₂ m₃} (h : listOf a = listOf a') (hne : a ≠ a') {u : ℤ}
    (hu : u ∈ T.digitsOfArc Q cl a) (hu' : u ∈ T.digitsOfArc Q cl a') : False := by
  have h1 := digit_bounds T Q cl hu
  have h2 := digit_bounds T Q cl hu'
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  rcases arc_sep T a a' h hne with h | h
  · nlinarith
  · nlinarith

theorem mem_digitsOfList {l : Fin 3} {u : ℤ} (hu : u ∈ T.digitsOfList Q cl l) :
    ∃ a, listOf a = l ∧ u ∈ T.digitsOfArc Q cl a := by
  unfold Trio.digitsOfList at hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨a, ha, hu⟩ := hu
  exact ⟨a, (Finset.mem_filter.1 ha).2, hu⟩

theorem mem_digitsOfList_of {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q cl a) :
    u ∈ T.digitsOfList Q cl (listOf a) := by
  unfold Trio.digitsOfList
  exact Finset.mem_biUnion.2 ⟨a, by simp, hu⟩

theorem zeta_injOn (l : Fin 3) :
    Set.InjOn (fun u : ℤ => zeta Q ^ u) (T.digitsOfList Q cl l) := by
  intro u hu u' hu' he
  obtain ⟨a, ha, hua⟩ := mem_digitsOfList T Q cl hu
  obtain ⟨a', ha', hua'⟩ := mem_digitsOfList T Q cl hu'
  have h1 := digit_bounds T Q cl hua
  have h2 := digit_bounds T Q cl hua'
  have w1 := arc_wrap T a a' (ha.trans ha'.symm)
  have w2 := arc_wrap T a' a (ha'.trans ha.symm)
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hdvd : (Q : ℤ) ∣ u - u' := by
    have : zeta Q ^ (u - u') = 1 := by
      rw [zpow_sub₀ (zeta_ne_zero Q)]; simp only at he; rw [he, div_self (zpow_ne_zero _ (zeta_ne_zero Q))]
    exact (zeta_zpow_eq_one_iff Q _).1 this
  have hlt : |u - u'| < (Q : ℤ) := by
    rw [abs_lt]
    constructor
    · have : ((u' : ℝ) - u) < Q := by nlinarith
      have : ((u' - u : ℤ) : ℝ) < (Q : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      linarith
    · have : ((u : ℝ) - u') < Q := by nlinarith
      have : ((u - u' : ℤ) : ℝ) < (Q : ℤ) := by push_cast; linarith
      exact Int.cast_lt.1 this
  have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

theorem Dprime_ne_zero {l : Fin 3} {u : ℤ} (hu : u ∈ T.digitsOfList Q cl l) : T.Dprime Q cl l u ≠ 0 := by
  rw [Trio.Dprime]
  refine Finset.prod_ne_zero_iff.2 fun u' hu' => sub_ne_zero.2 fun he => ?_
  have := zeta_injOn T Q cl l hu (Finset.mem_of_mem_erase hu') he
  exact (Finset.ne_of_mem_erase hu') this.symm

theorem startOf_lt_endOf (a : Idx m₁ m₂ m₃) : T.startOf a < T.endOf a := by
  rcases a with i | i | i
  · exact T.A.pos i
  · exact T.B.pos i
  · exact T.C.pos i

/-- every arc has a digit -/
def DigitsNE : Prop := ∀ a, (T.digitsOfArc Q cl a).Nonempty

theorem mem_digits_iff {a : Idx m₁ m₂ m₃} {u : ℤ} :
    u ∈ T.digitsOfArc Q cl a ↔
      (cl (listOf a) = true → ⌈(Q : ℝ) * T.startOf a⌉ ≤ u ∧ u ≤ ⌊(Q : ℝ) * T.endOf a⌋) ∧
      (cl (listOf a) = false → ⌊(Q : ℝ) * T.startOf a⌋ < u ∧ u < ⌈(Q : ℝ) * T.endOf a⌉) := by
  unfold Trio.digitsOfArc
  split_ifs with h
  · simp [h, Finset.mem_Icc]
  · simp only [Finset.mem_Ioo, Bool.not_eq_true] at h ⊢
    simp [h]

end Digits

theorem exists_digitsNE (T : Trio m₁ m₂ m₃) (cl : Fin 3 → Bool) :
    ∃ Q₃ : ℕ, ∀ Q [NeZero Q], Q₃ ≤ Q → DigitsNE T Q cl := by
  classical
  refine ⟨Finset.univ.sup (fun a : Idx m₁ m₂ m₃ => ⌈2 / (T.endOf a - T.startOf a)⌉₊) + 1, ?_⟩
  intro Q _ hQ a
  have hδ : 0 < T.endOf a - T.startOf a := sub_pos.2 (startOf_lt_endOf T a)
  have h1 : ⌈2 / (T.endOf a - T.startOf a)⌉₊ < Q :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Idx m₁ m₂ m₃ =>
      ⌈2 / (T.endOf a - T.startOf a)⌉₊) (Finset.mem_univ a))) hQ
  have h2 : 2 / (T.endOf a - T.startOf a) < Q :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  have h3 : (2 : ℝ) < Q * T.endOf a - Q * T.startOf a := by
    rw [div_lt_iff₀ hδ] at h2; nlinarith
  by_cases hc : cl (listOf a) = true
  · refine ⟨⌈(Q : ℝ) * T.startOf a⌉, (mem_digits_iff T Q cl).2 ⟨fun _ => ⟨le_rfl, ?_⟩, fun h => ?_⟩⟩
    · have := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a)
      have := Int.sub_one_lt_floor ((Q : ℝ) * T.endOf a)
      have : (⌈(Q : ℝ) * T.startOf a⌉ : ℝ) < ⌊(Q : ℝ) * T.endOf a⌋ := by linarith
      exact_mod_cast this.le
    · rw [hc] at h; exact absurd h (by simp)
  · refine ⟨⌊(Q : ℝ) * T.startOf a⌋ + 1, (mem_digits_iff T Q cl).2 ⟨fun h => absurd h hc, fun _ => ⟨by omega, ?_⟩⟩⟩
    have := Int.floor_le ((Q : ℝ) * T.startOf a)
    have := Int.le_ceil ((Q : ℝ) * T.endOf a)
    have : ((⌊(Q : ℝ) * T.startOf a⌋ + 1 : ℤ) : ℝ) < ⌈(Q : ℝ) * T.endOf a⌉ := by push_cast; linarith
    exact_mod_cast this

section FirstLast

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}

/-- the first digit `B_a` -/
def firstD (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) : ℤ := (T.digitsOfArc Q cl a).min' (h a)

/-- the last digit `E_a` -/
def lastD (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) : ℤ := (T.digitsOfArc Q cl a).max' (h a)

theorem firstD_mem (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) : firstD h a ∈ T.digitsOfArc Q cl a :=
  Finset.min'_mem _ _

theorem lastD_mem (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) : lastD h a ∈ T.digitsOfArc Q cl a :=
  Finset.max'_mem _ _

theorem firstD_le (h : DigitsNE T Q cl) {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q cl a) :
    firstD h a ≤ u := Finset.min'_le _ _ hu

theorem le_lastD (h : DigitsNE T Q cl) {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q cl a) :
    u ≤ lastD h a := Finset.le_max' _ _ hu

theorem firstD_le_real (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) :
    (firstD h a : ℝ) ≤ Q * T.startOf a + 1 := by
  obtain ⟨u, hu⟩ := h a
  have hu' := (mem_digits_iff T Q cl).1 hu
  by_cases hc : cl (listOf a) = true
  · have hm : ⌈(Q : ℝ) * T.startOf a⌉ ∈ T.digitsOfArc Q cl a :=
      (mem_digits_iff T Q cl).2 ⟨fun _ => ⟨le_rfl, (hu'.1 hc).1.trans (hu'.1 hc).2⟩,
        fun h' => absurd h' (by simp [hc])⟩
    have := firstD_le h hm
    have := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a)
    have : (firstD h a : ℝ) ≤ ⌈(Q : ℝ) * T.startOf a⌉ := by exact_mod_cast firstD_le h hm
    linarith
  · have hc' : cl (listOf a) = false := by simpa using hc
    have hm : ⌊(Q : ℝ) * T.startOf a⌋ + 1 ∈ T.digitsOfArc Q cl a :=
      (mem_digits_iff T Q cl).2 ⟨fun h' => absurd h' hc,
        fun _ => ⟨by omega, by have := hu'.2 hc'; omega⟩⟩
    have : (firstD h a : ℝ) ≤ ((⌊(Q : ℝ) * T.startOf a⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast firstD_le h hm
    have := Int.floor_le ((Q : ℝ) * T.startOf a)
    push_cast at *
    linarith

theorem lastD_ge_real (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) :
    (Q : ℝ) * T.endOf a - 1 ≤ lastD h a := by
  obtain ⟨u, hu⟩ := h a
  have hu' := (mem_digits_iff T Q cl).1 hu
  by_cases hc : cl (listOf a) = true
  · have hm : ⌊(Q : ℝ) * T.endOf a⌋ ∈ T.digitsOfArc Q cl a :=
      (mem_digits_iff T Q cl).2 ⟨fun _ => ⟨(hu'.1 hc).1.trans (hu'.1 hc).2, le_rfl⟩,
        fun h' => absurd h' (by simp [hc])⟩
    have : (⌊(Q : ℝ) * T.endOf a⌋ : ℝ) ≤ lastD h a := by exact_mod_cast le_lastD h hm
    have := Int.sub_one_lt_floor ((Q : ℝ) * T.endOf a)
    linarith
  · have hc' : cl (listOf a) = false := by simpa using hc
    have hm : ⌈(Q : ℝ) * T.endOf a⌉ - 1 ∈ T.digitsOfArc Q cl a :=
      (mem_digits_iff T Q cl).2 ⟨fun h' => absurd h' hc,
        fun _ => ⟨by have := hu'.2 hc'; omega, by omega⟩⟩
    have : ((⌈(Q : ℝ) * T.endOf a⌉ - 1 : ℤ) : ℝ) ≤ lastD h a := by exact_mod_cast le_lastD h hm
    have := Int.le_ceil ((Q : ℝ) * T.endOf a)
    push_cast at *
    linarith

theorem firstD_le_lastD (h : DigitsNE T Q cl) (a : Idx m₁ m₂ m₃) : firstD h a ≤ lastD h a :=
  firstD_le h (lastD_mem h a)

end FirstLast

section Hat

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} (h : DigitsNE T Q cl)

/-- `ζ^{j(a') u} / D'(ζ^u)` -/
def cf (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (a' a : Idx m₁ m₂ m₃) (u : ℤ) : ℂ :=
  zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl (listOf a) u

/-- `Ĝ_{a' a}(T) = T^{−B_a} G_{a' a}(T)`, a polynomial -/
def gh (a' a : Idx m₁ m₂ m₃) : Polynomial ℂ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q cl a, Polynomial.C (cf T Q cl a' a u) * Polynomial.X ^ (u - firstD h a).toNat
  else 0

theorem zpow_toNat {u B : ℤ} (hB : B ≤ u) :
    (RatFunc.X : RF) ^ B * RatFunc.X ^ (u - B).toNat = RatFunc.X ^ u := by
  rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; congr 1; omega

theorem Gc_eq (a' a : Idx m₁ m₂ m₃) :
    Gc T Q cl a' a = RatFunc.X ^ (firstD h a) * algebraMap _ RF (gh h a' a) := by
  unfold Gc gh
  split_ifs
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, mul_left_comm,
      zpow_toNat (firstD_le h hu)]
    rfl
  · simp

/-- `x̂_a(T, p) = T^{−B_a} x_a(T, p)` -/
def xh (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : Polynomial ℂ := ∑ a', gh h a' a * Polynomial.C (p a')

theorem xT_eq (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    xT T Q cl p a = RatFunc.X ^ (firstD h a) * algebraMap _ RF (xh h p a) := by
  unfold xT xh
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Gc_eq h, map_mul, RatFunc.algebraMap_C]; ring

/-- `x̂` with `p` indeterminate -/
def xhG (a : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) (Polynomial ℂ) :=
  ∑ a', MvPolynomial.C (gh h a' a) * MvPolynomial.X a'

theorem eval_xhG (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    MvPolynomial.eval (fun a => Polynomial.C (p a)) (xhG h a) = xh h p a := by
  simp [xhG, xh, map_sum]

variable (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)

/-- the lowest exponent of a monomial after substitution -/
def wlo (m : ZX m₁ m₂ m₃ →₀ ℕ) : ℤ := (Q : ℤ) * m none + ∑ a, (m (some a) : ℤ) * firstD h a

/-- the highest exponent of a monomial after substitution -/
def whi (m : ZX m₁ m₂ m₃ →₀ ℕ) : ℤ := (Q : ℤ) * m none + ∑ a, (m (some a) : ℤ) * lastD h a

/-- `lo = min_m wlo` -/
def loL (hL : L ≠ 0) : ℤ := L.support.inf' (MvPolynomial.support_nonempty.2 hL) (wlo h)

/-- `hi = max_m whi` -/
def hiL (hL : L ≠ 0) : ℤ := L.support.sup' (MvPolynomial.support_nonempty.2 hL) (whi h)

/-- the exponent shift of a monomial -/
def eS (hL : L ≠ 0) (m : ZX m₁ m₂ m₃ →₀ ℕ) : ℕ := (wlo h m - loL h L hL).toNat

/-- `Λ̃ = T^{−lo} L(T^Q, x)` as a polynomial in `T` and `p` -/
def Λt (hL : L ≠ 0) : MvPolynomial (Idx m₁ m₂ m₃) (Polynomial ℂ) :=
  ∑ m ∈ L.support, MvPolynomial.C (Polynomial.C (L.coeff m) * Polynomial.X ^ eS h L hL m) *
    ∏ a, xhG h a ^ m (some a)

/-- `Λ_p` -/
def Λp (hL : L ≠ 0) (p : Idx m₁ m₂ m₃ → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval (fun a => Polynomial.C (p a)) (Λt h L hL)

theorem Λp_eq (hL : L ≠ 0) (p : Idx m₁ m₂ m₃ → ℂ) :
    Λp h L hL p = ∑ m ∈ L.support, Polynomial.C (L.coeff m) * (∏ a, xh h p a ^ m (some a)) *
      Polynomial.X ^ eS h L hL m := by
  unfold Λp Λt
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, eval_xhG]
  ring

theorem loL_le (hL : L ≠ 0) {m : ZX m₁ m₂ m₃ →₀ ℕ} (hm : m ∈ L.support) : loL h L hL ≤ wlo h m :=
  Finset.inf'_le _ hm

theorem le_hiL (hL : L ≠ 0) {m : ZX m₁ m₂ m₃ →₀ ℕ} (hm : m ∈ L.support) : whi h m ≤ hiL h L hL :=
  Finset.le_sup' _ hm

theorem wlo_le_whi (m : ZX m₁ m₂ m₃ →₀ ℕ) : wlo h m ≤ whi h m := by
  unfold wlo whi
  have : ∑ a, (m (some a) : ℤ) * firstD h a ≤ ∑ a, (m (some a) : ℤ) * lastD h a :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (firstD_le_lastD h a) (Nat.cast_nonneg _)
  linarith

theorem prod_zpow_X {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (RatFunc.X : RF) ^ f i = RatFunc.X ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ RatFunc.X_ne_zero]

/-- **`L̂ = T^{lo} Λ_p`** -/
theorem subst_eq_Λ (hL : L ≠ 0) (p : Idx m₁ m₂ m₃ → ℂ) :
    subst T Q cl p L = RatFunc.X ^ (loL h L hL) * algebraMap _ RF (Λp h L hL p) := by
  conv_lhs => rw [MvPolynomial.as_sum L]
  rw [Λp_eq, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [subst, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_option]
  simp only [Option.elim, xT_eq h, mul_pow, Finset.prod_mul_distrib]
  have e1 : ((RatFunc.X : RF) ^ Q) ^ m none = RatFunc.X ^ ((Q : ℤ) * m none) := by
    rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
  have e2 : ∏ a, ((RatFunc.X : RF) ^ firstD h a) ^ m (some a) =
      RatFunc.X ^ (∑ a, (m (some a) : ℤ) * firstD h a) := by
    rw [← prod_zpow_X]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have e3 : (RatFunc.X : RF) ^ (loL h L hL) * RatFunc.X ^ eS h L hL m = RatFunc.X ^ (wlo h m) := by
    rw [eS, zpow_toNat (loL_le h L hL hm)]
  rw [e1, e2]
  simp only [map_mul, map_pow, map_prod, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [show RatFunc.X ^ (loL h L hL) * (RatFunc.C (L.coeff m) * (∏ a, algebraMap (Polynomial ℂ) RF
      (xh h p a) ^ m (some a)) * RatFunc.X ^ eS h L hL m) =
      RatFunc.C (L.coeff m) * (∏ a, algebraMap (Polynomial ℂ) RF (xh h p a) ^ m (some a)) *
        (RatFunc.X ^ (loL h L hL) * RatFunc.X ^ eS h L hL m) by ring, e3, wlo,
    zpow_add₀ RatFunc.X_ne_zero]
  rw [show (algebraMap ℂ RF) (L.coeff m) = RatFunc.C (L.coeff m) from rfl]
  ring

end Hat

section Coeff

theorem coeff_mul_natDegree_le {p q : Polynomial ℂ} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_or_ge m i with hi | hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · have hj : n < j := by
        by_contra hj; push Not at hj
        exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]
  · intro h; simp at h

theorem coeff_prod_natDegree {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) ∧
      (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hfi := hf i (Finset.mem_insert_self _ _)
    exact ⟨by rw [coeff_mul_natDegree_le hfi ih2, ih1],
      Polynomial.natDegree_mul_le.trans (add_le_add hfi ih2)⟩

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} (h : DigitsNE T Q cl)

/-- `E_a − B_a` -/
def δ (a : Idx m₁ m₂ m₃) : ℕ := (lastD h a - firstD h a).toNat

theorem natDegree_gh (a' a : Idx m₁ m₂ m₃) : (gh h a' a).natDegree ≤ δ h a := by
  unfold gh; split_ifs
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := le_lastD h hu; have := firstD_le h hu; unfold δ; omega
  · simp

theorem natDegree_xh (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : (xh h p a).natDegree ≤ δ h a :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun a' _ =>
    (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_gh h a' a)

/-- the linear form `p ↦ Σ_{a'} ζ^{j(a') F_a}/D'(F_a) p_{a'}` (same list) -/
def ℓg (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (F : Idx m₁ m₂ m₃ → ℤ)
    (a : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a', MvPolynomial.C (if listOf a' = listOf a then cf T Q cl a' a (F a) else 0) * MvPolynomial.X a'

theorem coeff_xh_top (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    (xh h p a).coeff (δ h a) = MvPolynomial.eval p (ℓg T Q cl (lastD h) a) := by
  unfold xh ℓg
  rw [Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Polynomial.coeff_mul_C, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  unfold gh; split_ifs with hl
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (lastD h a)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_pos (show δ h a = (lastD h a - firstD h a).toNat from rfl), mul_one]
    · intro u hu hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
      have := le_lastD h hu; have := firstD_le h hu; unfold δ; omega
    · intro hn; exact absurd (lastD_mem h a) hn
  · simp

theorem eval_xh_zero (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    (xh h p a).eval 0 = MvPolynomial.eval p (ℓg T Q cl (firstD h) a) := by
  unfold xh ℓg
  rw [Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  unfold gh; split_ifs with hl
  · rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (firstD h a)]
    · simp
    · intro u hu hne
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow, mul_zero]
      have := firstD_le h hu; omega
    · intro hn; exact absurd (firstD_mem h a) hn
  · simp

variable (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)

/-- the top degree `hi − lo` -/
def Dtop (hL : L ≠ 0) : ℕ := (hiL h L hL - loL h L hL).toNat

theorem term_deg (hL : L ≠ 0) {m : ZX m₁ m₂ m₃ →₀ ℕ} (hm : m ∈ L.support) :
    (((∑ a, m (some a) * δ h a + eS h L hL m : ℕ) : ℤ)) = whi h m - loL h L hL := by
  have h1 := loL_le h L hL hm
  have h2 : ∀ a, ((δ h a : ℕ) : ℤ) = lastD h a - firstD h a := fun a => by
    unfold δ; have := firstD_le_lastD h a; omega
  push_cast
  rw [eS, Int.toNat_of_nonneg (by omega)]
  simp only [h2, wlo, whi]
  have : ∑ a, (m (some a) : ℤ) * (lastD h a - firstD h a) =
      ∑ a, (m (some a) : ℤ) * lastD h a - ∑ a, (m (some a) : ℤ) * firstD h a := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
  linarith

theorem coeff_Λp_top (hL : L ≠ 0) (p : Idx m₁ m₂ m₃ → ℂ) :
    (Λp h L hL p).coeff (Dtop h L hL) =
      ∑ m ∈ L.support.filter (fun m => whi h m = hiL h L hL),
        L.coeff m * ∏ a, MvPolynomial.eval p (ℓg T Q cl (lastD h) a) ^ m (some a) := by
  rw [Λp_eq, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hprod := coeff_prod_natDegree Finset.univ (fun a => xh h p a ^ m (some a))
    (fun a => m (some a) * δ h a) fun a _ => Polynomial.natDegree_pow_le.trans
      (Nat.mul_le_mul_left _ (natDegree_xh h p a))
  have hdeg := term_deg h L hL hm
  have hle := le_hiL h L hL hm
  split_ifs with hw
  · have hD : Dtop h L hL = (∑ a, m (some a) * δ h a) + eS h L hL m := by
      unfold Dtop; omega
    rw [hD, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow, hprod.1]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Polynomial.coeff_pow_of_natDegree_le (natDegree_xh h p a), coeff_xh_top]
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hlt : whi h m < hiL h L hL := lt_of_le_of_ne hle hw
    refine lt_of_le_of_lt ((Polynomial.natDegree_mul_le).trans (add_le_add
      ((Polynomial.natDegree_C_mul_le _ _).trans hprod.2) (Polynomial.natDegree_X_pow_le _))) ?_
    unfold Dtop; omega

theorem eval_Λp_zero (hL : L ≠ 0) (p : Idx m₁ m₂ m₃ → ℂ) :
    (Λp h L hL p).eval 0 =
      ∑ m ∈ L.support.filter (fun m => wlo h m = loL h L hL),
        L.coeff m * ∏ a, MvPolynomial.eval p (ℓg T Q cl (firstD h) a) ^ m (some a) := by
  rw [Λp_eq, Polynomial.eval_finsetSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_X, eval_xh_zero]
  have := loL_le h L hL hm
  split_ifs with hw
  · rw [eS, hw, sub_self, Int.toNat_zero, pow_zero, mul_one]
  · rw [zero_pow, mul_zero]
    unfold eS; omega

/-- the `x`-part of a monomial -/
def xpart (m : ZX m₁ m₂ m₃ →₀ ℕ) : Idx m₁ m₂ m₃ →₀ ℕ :=
  Finsupp.comapDomain some m (Option.some_injective _).injOn

theorem xpart_apply (m : ZX m₁ m₂ m₃ →₀ ℕ) (a : Idx m₁ m₂ m₃) : xpart m a = m (some a) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- the extreme part of `L` (monomials with `w m = v`), as a polynomial in `x` -/
def Pw (w : (ZX m₁ m₂ m₃ →₀ ℕ) → ℤ) (v : ℤ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ m ∈ L.support.filter (fun m => w m = v), MvPolynomial.monomial (xpart m) (L.coeff m)

theorem eval_aeval {σ : Type*} (ℓ : σ → MvPolynomial σ ℂ) (P : MvPolynomial σ ℂ) (p : σ → ℂ) :
    MvPolynomial.eval p (MvPolynomial.aeval ℓ P) = MvPolynomial.eval (fun a => MvPolynomial.eval p (ℓ a)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf => simp [hf]

theorem eval_aeval_Pw (ℓ : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (w : (ZX m₁ m₂ m₃ →₀ ℕ) → ℤ)
    (v : ℤ) (p : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval p (MvPolynomial.aeval ℓ (Pw L w v)) =
      ∑ m ∈ L.support.filter (fun m => w m = v),
        L.coeff m * ∏ a, MvPolynomial.eval p (ℓ a) ^ m (some a) := by
  rw [eval_aeval, Pw, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [xpart_apply]

theorem Pw_ne_zero (w : (ZX m₁ m₂ m₃ →₀ ℕ) → ℤ)
    (hw : ∀ m m', w m = w m' → xpart m = xpart m' → m = m') {m₀ : ZX m₁ m₂ m₃ →₀ ℕ}
    (hm₀ : m₀ ∈ L.support) : Pw L w (w m₀) ≠ 0 := by
  classical
  intro h0
  have := congrArg (fun F : MvPolynomial (Idx m₁ m₂ m₃) ℂ => F.coeff (xpart m₀)) h0
  simp only [Pw, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at this
  rw [Finset.sum_eq_single m₀] at this
  · rw [if_pos rfl] at this; exact (MvPolynomial.mem_support_iff.1 hm₀) this
  · intro m hm hne
    rw [if_neg]
    intro he
    exact hne (hw m m₀ (Finset.mem_filter.1 hm).2 he.symm)
  · intro hn; exact absurd (Finset.mem_filter.2 ⟨hm₀, (rfl : w m₀ = w m₀)⟩) hn

theorem eq_of_xpart {m m' : ZX m₁ m₂ m₃ →₀ ℕ} (hx : xpart m = xpart m')
    (hQ : (Q : ℤ) * m none = (Q : ℤ) * m' none) : m = m' := by
  have hQ0 : (Q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hn : m none = m' none := by exact_mod_cast mul_left_cancel₀ hQ0 hQ
  ext o
  cases o with
  | none => exact hn
  | some a => have := congrArg (fun f => f a) hx; simpa [xpart_apply] using this

theorem whi_inj : ∀ m m' : ZX m₁ m₂ m₃ →₀ ℕ, whi h m = whi h m' → xpart m = xpart m' → m = m' := by
  intro m m' hw hx
  refine eq_of_xpart (Q := Q) hx ?_
  have : ∑ a, (m (some a) : ℤ) * lastD h a = ∑ a, (m' (some a) : ℤ) * lastD h a :=
    Finset.sum_congr rfl fun a _ => by rw [← xpart_apply m a, ← xpart_apply m' a, hx]
  unfold whi at hw; linarith

theorem wlo_inj : ∀ m m' : ZX m₁ m₂ m₃ →₀ ℕ, wlo h m = wlo h m' → xpart m = xpart m' → m = m' := by
  intro m m' hw hx
  refine eq_of_xpart (Q := Q) hx ?_
  have : ∑ a, (m (some a) : ℤ) * firstD h a = ∑ a, (m' (some a) : ℤ) * firstD h a :=
    Finset.sum_congr rfl fun a _ => by rw [← xpart_apply m a, ← xpart_apply m' a, hx]
  unfold wlo at hw; linarith

end Coeff

section Vdm

/-- **Vandermonde systems are solvable** (Lagrange interpolation) -/
theorem solve_vdm {m : ℕ} (v : Fin m → ℂ) (hv : Function.Injective v) (w : Fin m → ℂ) :
    ∃ q : Fin m → ℂ, ∀ i, ∑ i' : Fin m, v i ^ (i' : ℕ) * q i' = w i := by
  classical
  set P := Lagrange.interpolate Finset.univ v w
  refine ⟨fun i' => P.coeff i', fun i => ?_⟩
  have hnode := Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := v) w hv.injOn (Finset.mem_univ i)
  have hdeg : P.natDegree < m := by
    by_cases hP : P = 0
    · rw [hP, Polynomial.natDegree_zero]; exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
    · rw [Polynomial.natDegree_lt_iff_degree_lt hP]
      have h' := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := v) (r := w) hv.injOn
      rwa [Finset.card_univ, Fintype.card_fin] at h'
  rw [← hnode, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i' _ => mul_comm _ _

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}

theorem list_solve {m : ℕ} (e : Fin m → Idx m₁ m₂ m₃) (l : Fin 3) (hl : ∀ i, listOf (e i) = l)
    (hj : ∀ i, jIndex (e i) = i) (F : Idx m₁ m₂ m₃ → ℤ) (hF : ∀ a, F a ∈ T.digitsOfArc Q cl a)
    (y : Fin m → ℂ) : ∃ q : Fin m → ℂ, ∀ i, ∑ i', cf T Q cl (e i') (e i) (F (e i)) * q i' = y i := by
  have he : Function.Injective e := fun i i' hii => by
    have := congrArg jIndex hii; rw [hj, hj] at this; exact Fin.ext this
  have hv : Function.Injective fun i => zeta Q ^ F (e i) := by
    intro i i' hii
    have hm := fun i => (hl i) ▸ mem_digitsOfList_of T Q cl (hF (e i))
    have := zeta_injOn T Q cl l (hm i) (hm i') hii
    by_contra hne
    exact digits_disjoint' T Q cl ((hl i).trans (hl i').symm) (fun h' => hne (he h')) (hF (e i))
      (this ▸ hF (e i'))
  obtain ⟨q, hq⟩ := solve_vdm _ hv fun i => y i * T.Dprime Q cl l (F (e i))
  refine ⟨q, fun i => ?_⟩
  have hD : T.Dprime Q cl l (F (e i)) ≠ 0 :=
    Dprime_ne_zero T Q cl ((hl i) ▸ mem_digitsOfList_of T Q cl (hF (e i)))
  have := hq i
  unfold cf
  rw [hl i]
  have e2 : ∀ i', zeta Q ^ ((jIndex (e i') : ℤ) * F (e i)) / T.Dprime Q cl l (F (e i)) * q i' =
      (zeta Q ^ F (e i)) ^ (i' : ℕ) * q i' / T.Dprime Q cl l (F (e i)) := by
    intro i'
    rw [hj, ← zpow_natCast, ← zpow_mul, mul_comm (F (e i))]; ring
  simp only [e2, ← Finset.sum_div, this]
  field_simp

/-- **the first/last-digit forms are jointly surjective** (`lem:w2-inputs`(a): `Ĝ(0)`, `Ĝ(∞)` invertible) -/
theorem surj_ℓg (F : Idx m₁ m₂ m₃ → ℤ) (hF : ∀ a, F a ∈ T.digitsOfArc Q cl a) :
    ∀ y : Idx m₁ m₂ m₃ → ℂ, ∃ p, ∀ a, MvPolynomial.eval p (ℓg T Q cl F a) = y a := by
  intro y
  obtain ⟨q₀, h₀⟩ := list_solve (T := T) (Q := Q) (cl := cl) (fun i : Fin m₁ => Sum.inl i) 0 (fun _ => rfl)
    (fun _ => rfl) F hF (fun i => y (Sum.inl i))
  obtain ⟨q₁, h₁⟩ := list_solve (T := T) (Q := Q) (cl := cl) (fun i : Fin m₂ => Sum.inr (Sum.inl i)) 1
    (fun _ => rfl) (fun _ => rfl) F hF (fun i => y (Sum.inr (Sum.inl i)))
  obtain ⟨q₂, h₂⟩ := list_solve (T := T) (Q := Q) (cl := cl) (fun i : Fin m₃ => Sum.inr (Sum.inr i)) 2
    (fun _ => rfl) (fun _ => rfl) F hF (fun i => y (Sum.inr (Sum.inr i)))
  refine ⟨Sum.elim q₀ (Sum.elim q₁ q₂), fun a => ?_⟩
  rcases a with i | i | i
  · rw [← h₀ i]
    simp [ℓg, Fintype.sum_sum_type, listOf]
  · rw [← h₁ i]
    simp [ℓg, Fintype.sum_sum_type, listOf]
  · rw [← h₂ i]
    simp [ℓg, Fintype.sum_sum_type, listOf]

theorem aeval_ne_zero_of_surj {σ : Type*} (ℓ : σ → MvPolynomial σ ℂ)
    (hs : ∀ y : σ → ℂ, ∃ p, ∀ a, MvPolynomial.eval p (ℓ a) = y a) {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    MvPolynomial.aeval ℓ P ≠ 0 := by
  intro h0
  apply hP
  apply MvPolynomial.funext
  intro y
  obtain ⟨p, hp⟩ := hs y
  have := congrArg (MvPolynomial.eval p) h0
  rw [eval_aeval, map_zero] at this
  have hy : (fun a => MvPolynomial.eval p (ℓ a)) = y := funext hp
  rw [hy] at this
  rw [map_zero]; exact this

end Vdm

section Lead

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} (h : DigitsNE T Q cl)
  (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)

omit [NeZero Q] in
theorem sum_x_le {m : ZX m₁ m₂ m₃ →₀ ℕ} (hm : m ∈ L.support) :
    (∑ a, (m (some a) : ℝ)) ≤ L.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hm
  have h2 : (∑ a, m (some a)) ≤ m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]; omega
  exact_mod_cast h2.trans h1

theorem width_bound (hL : L ≠ 0) :
    (Q : ℝ) * width T 1 L ≤ ((hiL h L hL - loL h L hL : ℤ) : ℝ) + 2 * L.totalDegree := by
  have hne := MvPolynomial.support_nonempty.2 hL
  unfold width; rw [dif_pos hne]
  obtain ⟨m₁, hm₁, he₁⟩ := Finset.exists_mem_eq_sup' hne (monoWeight T.endOf 1)
  obtain ⟨m₂, hm₂, he₂⟩ := Finset.exists_mem_eq_inf' hne (monoWeight T.startOf 1)
  rw [he₁, he₂]
  have hs₁ := sum_x_le L hm₁
  have hs₂ := sum_x_le L hm₂
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have k1 : ∑ a, (m₁ (some a) : ℝ) * ((Q : ℝ) * T.endOf a - 1) ≤ ∑ a, (m₁ (some a) : ℝ) * (lastD h a : ℝ) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (lastD_ge_real h a) (Nat.cast_nonneg _)
  have k2 : ∑ a, (m₂ (some a) : ℝ) * (firstD h a : ℝ) ≤ ∑ a, (m₂ (some a) : ℝ) * ((Q : ℝ) * T.startOf a + 1) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (firstD_le_real h a) (Nat.cast_nonneg _)
  have e1 : ∑ a, (m₁ (some a) : ℝ) * ((Q : ℝ) * T.endOf a - 1) =
      Q * ∑ a, (m₁ (some a) : ℝ) * T.endOf a - ∑ a, (m₁ (some a) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, (m₂ (some a) : ℝ) * ((Q : ℝ) * T.startOf a + 1) =
      Q * ∑ a, (m₂ (some a) : ℝ) * T.startOf a + ∑ a, (m₂ (some a) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have hhi : (whi h m₁ : ℝ) ≤ hiL h L hL := by exact_mod_cast le_hiL h L hL hm₁
  have hlo : (loL h L hL : ℝ) ≤ wlo h m₂ := by exact_mod_cast loL_le h L hL hm₂
  have w1 : (whi h m₁ : ℝ) = Q * m₁ none + ∑ a, (m₁ (some a) : ℝ) * (lastD h a : ℝ) := by
    unfold whi; push_cast; ring
  have w2 : (wlo h m₂ : ℝ) = Q * m₂ none + ∑ a, (m₂ (some a) : ℝ) * (firstD h a : ℝ) := by
    unfold wlo; push_cast; ring
  unfold monoWeight
  push_cast
  nlinarith

include h in
/-- **the second and third clauses of `LhatGood`** (for any digit convention): for generic `p`,
`Λ_p(0) ≠ 0` and `deg Λ_p ≥ Q w(L) − 2 deg L` -/
theorem lhat_lead (hL : L ≠ 0) :
    ∃ hh : MvPolynomial (Idx m₁ m₂ m₃) ℂ, hh ≠ 0 ∧
      ∀ p, MvPolynomial.eval p hh ≠ 0 →
        (Λp h L hL p).eval 0 ≠ 0 ∧
        (Q : ℝ) * width T 1 L ≤ (Λp h L hL p).natDegree + 2 * L.totalDegree := by
  have hne := MvPolynomial.support_nonempty.2 hL
  obtain ⟨mlo, hmlo, helo⟩ := Finset.exists_mem_eq_inf' hne (wlo h)
  obtain ⟨mhi, hmhi, hehi⟩ := Finset.exists_mem_eq_sup' hne (whi h)
  have hB : MvPolynomial.aeval (ℓg T Q cl (firstD h)) (Pw L (wlo h) (loL h L hL)) ≠ 0 := by
    refine aeval_ne_zero_of_surj _ (surj_ℓg _ (firstD_mem h)) ?_
    rw [loL, helo]; exact Pw_ne_zero L _ (wlo_inj h) hmlo
  have hE : MvPolynomial.aeval (ℓg T Q cl (lastD h)) (Pw L (whi h) (hiL h L hL)) ≠ 0 := by
    refine aeval_ne_zero_of_surj _ (surj_ℓg _ (lastD_mem h)) ?_
    rw [hiL, hehi]; exact Pw_ne_zero L _ (whi_inj h) hmhi
  refine ⟨_, mul_ne_zero hB hE, fun p hp => ?_⟩
  rw [map_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  rw [eval_aeval_Pw] at hp1 hp2
  refine ⟨?_, ?_⟩
  · rw [eval_Λp_zero h L hL p]; exact hp1
  · have htop := coeff_Λp_top h L hL p
    have hD : Dtop h L hL ≤ (Λp h L hL p).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact hp2)
    have hw := width_bound h L hL
    have : ((hiL h L hL - loL h L hL : ℤ) : ℝ) ≤ (Dtop h L hL : ℝ) := by
      unfold Dtop; exact_mod_cast Int.self_le_toNat _
    have : (Dtop h L hL : ℝ) ≤ (Λp h L hL p).natDegree := by exact_mod_cast hD
    linarith

end Lead

end NG

end S45

end Circle
