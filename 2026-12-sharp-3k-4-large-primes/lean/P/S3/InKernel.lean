import P.S3.LaurentRoots
import P.Circle.PositivePlane
import P.Linalg.Specialize

/-!
# S3/InKernel — B3.13 first half: the positive plane lies in the kernel (`𝒰_Q ≤ H`)

Source: w2-a6.tex, Lemma `lem:w2-inker` ("positive fields are kernel fields") and Lemma `lem:w2-inputs`(a).

For a section `c` of `GammaSet` (closed digits on lists `1, 2`, open on list `3`, twist `k`) and an
arc `v`, consider the Laurent polynomial in `T` with coefficients polynomial in `p`
`Φ_v(T) = Σ_{a,b} x_a(T,p) τ_{T^Q}(a,v,b) Y_b(T,p)`.
* At `T = ζ^n`, `τ_1 = J = u_A ∧ u_B ∧ u_C`, so `Φ_v(ζ^n)` is a `2 × 2` minor of (input sums, output sums): it
  vanishes on `Ω'` by the value condition, and on `S` because the input sums vanish there (Lagrange interpolation,
  `lsum_xAt_eq_zero`).
* On the band the source uses sections vanishing at the band points; here the polynomial
  `P(T) = ∏_{n ∈ band} (T − ζ^n)` is multiplied in instead (`P(T) ≠ 0`), so no bundle theory is needed.
* The exponents of `Φ_v P` lie in `[−Q b_v, Q − Q e_v − k + L]` (avoidance, carry bounds), an interval of length
  `< Q` once `k ≥ L`; so `Φ_v P = 0` (`LR.eq_zero_of_ev`).
* Mapping `p ↦ (Gᵀ)⁻¹ x`, `T ↦ T` gives `ι_x τ_{T^Q} · fieldX c = 0` over `ℂ(T, x)`; descending `z = T^Q` gives
  `posPlane ≤ Hgen`.

Hypotheses beyond the trio's: the endpoints times `Q` are integers (`QInt`), the masses are equal, `L ≥ 2 m₃ + 1`,
`k ≥ L`.
-/

open MvPolynomial LaurentPolynomial Finset Circle
open Circle.Trio (KT varT varX)
open Matrix (mulVec)
open scoped Matrix

noncomputable section

namespace S3

namespace IK

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-- coefficient of `T^u` in `x_a(T, p)` -/
def ellAt (a : Idx m₁ m₂ m₃) (u : ℤ) : Rp :=
  ∑ a', MvPolynomial.C (if listOf a' = listOf a then
    zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q closed (listOf a) u else 0) * X a'

/-- `x_a(T, p)` -/
def xL (a : Idx m₁ m₂ m₃) : Rp[T;T⁻¹] := ∑ u ∈ T.digitsOfArc Q closed a, 𝐂 (ellAt T Q closed a u) * 𝐓 u

/-- the output `Y_b(T, p)` of a section -/
def YL (c : Idx m₁ m₂ m₃ → ℤ → Rp) (b : Idx m₁ m₂ m₃) : Rp[T;T⁻¹] :=
  ∑ u ∈ T.digitsOfArc Q closed b, 𝐂 (c b u) * 𝐓 u

/-- `τ_{T^Q}` -/
def tauL : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Rp[T;T⁻¹] :=
  altExtendR fun i j k => 𝐓 (-(Q : ℤ) * T.K i j k)

/-- `Φ_v = (ι_x τ_{T^Q} · Y)_v` -/
def PhiL (c : Idx m₁ m₂ m₃ → ℤ → Rp) (v : Idx m₁ m₂ m₃) : Rp[T;T⁻¹] :=
  ∑ b, (∑ a, xL T Q closed a * tauL T Q a v b) * YL T Q closed c b

/-- `Σ_b (Σ_a x_a J(a,v,b)) y_b` -/
def jval (x y : Idx m₁ m₂ m₃ → Rp) (v : Idx m₁ m₂ m₃) : Rp :=
  ∑ b, (∑ a, x a * (altExtendR (fun _ _ _ => (1 : Rp)) a v b)) * y b

/-! ## evaluation at the roots of unity -/

theorem algebraMap_eq_C (z : ℂ) : algebraMap ℂ Rp z = MvPolynomial.C z := rfl

theorem ev_xL (n : ℕ) (a : Idx m₁ m₂ m₃) : LR.ev Q n (xL T Q closed a) = T.xAt Q closed n a := by
  classical
  simp only [xL, map_sum, map_mul, LR.ev_C, LR.ev_T, Trio.xAt, Trio.gAt, ellAt, Finset.sum_mul,
    algebraMap_eq_C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  split_ifs with h
  · rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_right_comm, ← map_mul]
    congr 2
    rw [zpow_mul (zeta Q) (n : ℤ) u]; ring
  · simp

theorem ev_YL (n : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) (b : Idx m₁ m₂ m₃) :
    LR.ev Q n (YL T Q closed c b) =
      ∑ u ∈ T.digitsOfArc Q closed b, c b u * MvPolynomial.C ((zeta Q ^ (n : ℤ)) ^ u) := by
  simp only [YL, map_sum, map_mul, LR.ev_C, LR.ev_T, algebraMap_eq_C]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [zpow_mul]

theorem ev_T_K (n : ℕ) (K : ℤ) : LR.ev Q n (𝐓 (-((Q : ℤ) * K)) : Rp[T;T⁻¹]) = 1 := by
  rw [LR.ev_T, show (n : ℤ) * (-((Q : ℤ) * K)) = (Q : ℤ) * (-(n * K)) by ring,
    (zeta_zpow_eq_one_iff _).2 (dvd_mul_right _ _), map_one]

theorem ev_tauL (n : ℕ) (a v b : Idx m₁ m₂ m₃) : LR.ev Q n (tauL T Q a v b) = (altExtendR (fun _ _ _ => (1 : Rp)) a v b) := by
  rcases a with a | a | a <;> rcases v with v | v | v <;> rcases b with b | b | b <;>
    simp [tauL, altExtendR, ev_T_K]

theorem ev_PhiL (n : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) (v : Idx m₁ m₂ m₃) :
    LR.ev Q n (PhiL T Q closed c v) =
      jval (T.xAt Q closed n) (fun b => LR.ev Q n (YL T Q closed c b)) v := by
  simp only [PhiL, jval, map_sum, map_mul, ev_xL, ev_tauL]

/-! ## the minor `J(x, e_v, y)` -/

theorem listOf_inl (i : Fin m₁) : listOf (Sum.inl i : Idx m₁ m₂ m₃) = 0 := rfl
theorem listOf_inr_inl (j : Fin m₂) : listOf (Sum.inr (Sum.inl j) : Idx m₁ m₂ m₃) = 1 := rfl
theorem listOf_inr_inr (k : Fin m₃) : listOf (Sum.inr (Sum.inr k) : Idx m₁ m₂ m₃) = 2 := rfl

theorem lsum0 (x : Idx m₁ m₂ m₃ → Rp) : lsum 0 x = ∑ i, x (Sum.inl i) := by
  classical
  rw [lsum, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf_inl, listOf_inr_inl, listOf_inr_inr]

theorem lsum1 (x : Idx m₁ m₂ m₃ → Rp) : lsum 1 x = ∑ j, x (Sum.inr (Sum.inl j)) := by
  classical
  rw [lsum, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf_inl, listOf_inr_inl, listOf_inr_inr]

theorem lsum2 (x : Idx m₁ m₂ m₃ → Rp) : lsum 2 x = ∑ k, x (Sum.inr (Sum.inr k)) := by
  classical
  rw [lsum, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf_inl, listOf_inr_inl, listOf_inr_inr]

theorem jval_eq (x y : Idx m₁ m₂ m₃ → Rp) (v : Idx m₁ m₂ m₃) :
    jval x y v = match listOf v with
      | 0 => lsum 2 x * lsum 1 y - lsum 1 x * lsum 2 y
      | 1 => lsum 0 x * lsum 2 y - lsum 2 x * lsum 0 y
      | 2 => lsum 1 x * lsum 0 y - lsum 0 x * lsum 1 y := by
  rcases v with v | v | v <;>
  · simp only [jval, Fintype.sum_sum_type, altExtendR, listOf, lsum0, lsum1, lsum2]
    simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_neg_distrib]
    ring

theorem jval_zero_of_prop (x y : Idx m₁ m₂ m₃ → Rp)
    (h : ∀ l l' : Fin 3, lsum l y * lsum l' x = lsum l' y * lsum l x) (v : Idx m₁ m₂ m₃) :
    jval x y v = 0 := by
  rw [jval_eq]
  rcases v with v | v | v <;> simp only [listOf]
  · rw [mul_comm (lsum 2 x), h 1 2]; ring
  · rw [mul_comm (lsum 0 x), h 2 0]; ring
  · rw [mul_comm (lsum 1 x), h 0 1]; ring

theorem jval_zero_of_sums (x y : Idx m₁ m₂ m₃ → Rp) (h : ∀ l : Fin 3, lsum l x = 0) (v : Idx m₁ m₂ m₃) :
    jval x y v = 0 := by
  rw [jval_eq]
  rcases v with v | v | v <;> simp [listOf, h]

/-! ## digits -/

theorem digit_bounds {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a) :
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

theorem digits_disjoint (l : Fin 3) :
    (↑(Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l) : Set (Idx m₁ m₂ m₃)).PairwiseDisjoint
      (T.digitsOfArc Q closed) := by
  intro a ha a' ha' hne
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at ha ha'
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu hu'
  have h1 := digit_bounds T Q closed hu
  have h2 := digit_bounds T Q closed hu'
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  rcases arc_sep T a a' (ha.trans ha'.symm) hne with h | h
  · nlinarith
  · nlinarith

theorem mem_digitsOfList {l : Fin 3} {u : ℤ} (hu : u ∈ T.digitsOfList Q closed l) :
    ∃ a, listOf a = l ∧ u ∈ T.digitsOfArc Q closed a := by
  unfold Trio.digitsOfList at hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨a, ha, hu⟩ := hu
  exact ⟨a, (Finset.mem_filter.1 ha).2, hu⟩

theorem zeta_injOn (l : Fin 3) :
    Set.InjOn (fun u : ℤ => zeta Q ^ u) (T.digitsOfList Q closed l) := by
  intro u hu u' hu' he
  obtain ⟨a, ha, hua⟩ := mem_digitsOfList T Q closed hu
  obtain ⟨a', ha', hua'⟩ := mem_digitsOfList T Q closed hu'
  have h1 := digit_bounds T Q closed hua
  have h2 := digit_bounds T Q closed hua'
  have w1 := arc_wrap T a a' (ha.trans ha'.symm)
  have w2 := arc_wrap T a' a (ha'.trans ha.symm)
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hdvd : (Q : ℤ) ∣ u - u' := by
    have : zeta Q ^ (u - u') = 1 := by
      rw [zpow_sub₀ zeta_ne_zero']; simp only at he; rw [he, div_self (zpow_ne_zero _ zeta_ne_zero')]
    exact (zeta_zpow_eq_one_iff _).1 this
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

/-- **input sums vanish** at `T_s` when the exponents stay below `#digits − 1` (Lemma `w2-inputs`(a)) -/
theorem lsum_xAt_eq_zero (l : Fin 3) (s : ℕ)
    (hs : ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + s + 1 < (T.digitsOfList Q closed l).card) :
    lsum l (T.xAt Q closed s) = 0 := by
  classical
  simp only [lsum, Trio.xAt]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [← Finset.sum_mul]
  convert zero_mul (X a' : Rp)
  rw [← map_sum]
  convert MvPolynomial.C_0
  by_cases ha' : listOf a' = l
  · have hsum : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), T.gAt Q closed s a' a =
        ∑ u ∈ T.digitsOfList Q closed l, (zeta Q ^ u) ^ (jIndex a' + s) /
          ∏ u' ∈ (T.digitsOfList Q closed l).erase u, (zeta Q ^ u - zeta Q ^ u') := by
      unfold Trio.digitsOfList
      rw [Finset.sum_biUnion (digits_disjoint T Q closed l)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hal : listOf a = l := (Finset.mem_filter.1 ha).2
      rw [Trio.gAt, if_pos (ha'.trans hal.symm), hal]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Trio.Dprime]
      unfold Trio.digitsOfList
      congr 1
      rw [pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        mul_comm u (jIndex a' : ℤ), mul_comm u (s : ℤ)]
    rw [hsum]
    exact lagrange_sum_zero _ (fun u : ℤ => zeta Q ^ u) (zeta_injOn T Q closed l) _ (hs a' ha')
  · refine Finset.sum_eq_zero fun a ha => ?_
    rw [Trio.gAt, if_neg]
    rw [(Finset.mem_filter.1 ha).2]; exact ha'

/-! ## counting digits -/

/-- `Q` times every endpoint is an integer -/
def QInt : Prop := ∀ a : Idx m₁ m₂ m₃, (∃ z : ℤ, (Q : ℝ) * T.startOf a = z) ∧ ∃ z : ℤ, (Q : ℝ) * T.endOf a = z

theorem startOf_lt_endOf (a : Idx m₁ m₂ m₃) : T.startOf a < T.endOf a := by
  rcases a with i | i | i
  exacts [T.A.pos i, T.B.pos i, T.C.pos i]

theorem card_digitsOfArc (hQ : QInt T Q) (a : Idx m₁ m₂ m₃) :
    ((T.digitsOfArc Q closed a).card : ℝ) =
      Q * (T.endOf a - T.startOf a) + (if closed (listOf a) then 1 else -1) := by
  obtain ⟨⟨zs, hs⟩, ⟨ze, he⟩⟩ := hQ a
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hlt : (zs : ℝ) < ze := by
    rw [← hs, ← he]; exact mul_lt_mul_of_pos_left (startOf_lt_endOf T a) hQ0
  have hlt' : zs < ze := by exact_mod_cast hlt
  unfold Trio.digitsOfArc
  rw [hs, he]
  split_ifs with hc
  · rw [Int.ceil_intCast, Int.floor_intCast, Int.card_Icc,
      show (((ze + 1 - zs).toNat : ℕ) : ℝ) = ((ze + 1 - zs : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ze + 1 - zs by omega)]
    push_cast
    rw [mul_sub, hs, he]; ring
  · rw [Int.floor_intCast, Int.ceil_intCast, Int.card_Ioo,
      show (((ze - zs - 1).toNat : ℕ) : ℝ) = ((ze - zs - 1 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ze - zs - 1 by omega)]
    push_cast
    rw [mul_sub, hs, he]; ring

theorem sum_filter_list {M : Type*} [AddCommMonoid M] (f : Idx m₁ m₂ m₃ → M) :
    (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0), f a = ∑ i, f (Sum.inl i)) ∧
    (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 1), f a = ∑ j, f (Sum.inr (Sum.inl j))) ∧
    (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 2), f a = ∑ k, f (Sum.inr (Sum.inr k))) := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [listOf_inl, listOf_inr_inl, listOf_inr_inr]

/-- the closed/open pattern of the main theorem -/
abbrev cl : Fin 3 → Bool := ![true, true, false]

theorem card_digitsOfList (hQ : QInt T Q) (l : Fin 3) :
    ((T.digitsOfList Q cl l).card : ℝ) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (Q * (T.endOf a - T.startOf a) + (if cl l then 1 else -1)) := by
  unfold Trio.digitsOfList
  rw [Finset.card_biUnion (digits_disjoint T Q cl l)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [card_digitsOfArc T Q cl hQ a, (Finset.mem_filter.1 ha).2]

theorem inputs_vanish (hQ : QInt T Q) (hbal : T.Balanced) {L : ℕ} (hL : 2 * m₃ + 1 ≤ L) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L)) (l : Fin 3) : lsum l (T.xAt Q cl n) = 0 := by
  apply lsum_xAt_eq_zero
  intro a' ha'
  rw [Finset.mem_Icc] at hn
  have hn1 : (n : ℝ) + L ≤ T.A.mass * Q := by
    have h1 : n + L ≤ ⌊T.A.mass * Q⌋₊ := by omega
    have h2 : (⌊T.A.mass * Q⌋₊ : ℝ) ≤ T.A.mass * Q :=
      Nat.floor_le (mul_nonneg (Finset.sum_nonneg fun i _ => (T.A.width_pos i).le) (Nat.cast_nonneg _))
    have : ((n + L : ℕ) : ℝ) ≤ ⌊T.A.mass * Q⌋₊ := by exact_mod_cast h1
    push_cast at this; linarith
  have hL' : (2 * m₃ + 1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcard := card_digitsOfList T Q hQ l
  obtain ⟨s0, s1, s2⟩ := sum_filter_list (M := ℝ) (fun a : Idx m₁ m₂ m₃ =>
    Q * (T.endOf a - T.startOf a) + (if cl l then 1 else -1))
  obtain ⟨hab, hbc⟩ := hbal
  suffices hR : ((jIndex a' + n + 1 : ℕ) : ℝ) < ((T.digitsOfList Q cl l).card : ℝ) by exact_mod_cast hR
  rw [hcard]
  push_cast
  rcases a' with i | i | i <;> simp only [listOf] at ha' <;> subst ha'
  · rw [s0]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show cl 0 = true from rfl, if_pos rfl]
    have hi : (i.val : ℝ) + 1 ≤ m₁ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₁, (T.A.e x - T.A.b x) = T.A.mass := rfl
    rw [this]; nlinarith
  · rw [s1]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show cl 1 = true from rfl, if_pos rfl]
    have hi : (i.val : ℝ) + 1 ≤ m₂ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₂, (T.B.e x - T.B.b x) = T.B.mass := rfl
    rw [this, ← hab]; nlinarith
  · rw [s2]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show cl 2 = false from rfl, if_neg (by decide)]
    have hi : (i.val : ℝ) + 1 ≤ m₃ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₃, (T.C.e x - T.C.b x) = T.C.mass := rfl
    rw [this, ← hbc, ← hab]; nlinarith


/-! ## exponents -/

theorem perm_case (hav : T.LiftAvoid) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) (σ : Rp[T;T⁻¹])
    (hσ : σ = 𝐓 (-(Q : ℤ) * T.K i j k) ∨ σ = -𝐓 (-(Q : ℤ) * T.K i j k)) (sa sv sb ea ev eb : ℝ)
    (hs : sa + sv + sb = T.A.b i + T.B.b j + T.C.b k) (he : ea + ev + eb = T.A.e i + T.B.e j + T.C.e k) :
    ∃ κ : ℤ, LR.SuppIn σ (-((Q : ℤ) * κ)) (-((Q : ℤ) * κ)) ∧ (κ : ℝ) ≤ sa + sv + sb ∧ ea + ev + eb ≤ κ + 1 := by
  obtain ⟨h1, -, h3⟩ := T.carry_bounds hav i j k
  refine ⟨T.K i j k, ?_, by linarith, by linarith⟩
  have e : -(Q : ℤ) * T.K i j k = -((Q : ℤ) * T.K i j k) := by ring
  rcases hσ with h | h <;> rw [h, e]
  exacts [LR.SuppIn.T _, (LR.SuppIn.T _).neg]

theorem tauL_supp (hav : T.LiftAvoid) (a v b : Idx m₁ m₂ m₃) :
    tauL T Q a v b = 0 ∨ ∃ κ : ℤ, LR.SuppIn (tauL T Q a v b) (-((Q : ℤ) * κ)) (-((Q : ℤ) * κ)) ∧
      (κ : ℝ) ≤ T.startOf a + T.startOf v + T.startOf b ∧ T.endOf a + T.endOf v + T.endOf b ≤ κ + 1 := by
  rcases a with a | a | a <;> rcases v with v | v | v <;> rcases b with b | b | b <;>
    simp only [tauL, altExtendR, true_or]
  all_goals first
    | exact Or.inr (perm_case T Q hav a v b _ (by simp) _ _ _ _ _ _
        (by simp only [Trio.startOf] <;> ring) (by simp only [Trio.endOf] <;> ring))
    | exact Or.inr (perm_case T Q hav a b v _ (by simp) _ _ _ _ _ _
        (by simp only [Trio.startOf] <;> ring) (by simp only [Trio.endOf] <;> ring))
    | exact Or.inr (perm_case T Q hav v a b _ (by simp) _ _ _ _ _ _
        (by simp only [Trio.startOf] <;> ring) (by simp only [Trio.endOf] <;> ring))
    | exact Or.inr (perm_case T Q hav v b a _ (by simp) _ _ _ _ _ _
        (by simp only [Trio.startOf] <;> ring) (by simp only [Trio.endOf] <;> ring))
    | exact Or.inr (perm_case T Q hav b a v _ (by simp) _ _ _ _ _ _
        (by simp only [Trio.startOf] <;> ring) (by simp only [Trio.endOf] <;> ring))
    | exact Or.inr (perm_case T Q hav b v a _ (by simp) _ _ _ _ _ _
        (by simp only [Trio.startOf] <;> ring) (by simp only [Trio.endOf] <;> ring))


theorem xL_supp (a : Idx m₁ m₂ m₃) :
    LR.SuppIn (xL T Q closed a) ⌈(Q : ℝ) * T.startOf a⌉ ⌊(Q : ℝ) * T.endOf a⌋ := by
  refine LR.SuppIn.sum _ _ fun u hu => (LR.SuppIn.C_mul_T _ u).mono ?_ ?_
  · exact Int.ceil_le.2 (digit_bounds T Q closed hu).1
  · exact Int.le_floor.2 (digit_bounds T Q closed hu).2

/-- the support condition of a section with twist `k` -/
def TwistSupp (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) : Prop :=
  ∀ a u, c a u ≠ 0 → u ∈ T.digitsOfArc Q closed a ∧ ∃ u' ∈ T.digitsOfArc Q closed a, u + k ≤ u'

theorem YL_supp {k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : TwistSupp T Q closed k c) (b : Idx m₁ m₂ m₃) :
    LR.SuppIn (YL T Q closed c b) ⌈(Q : ℝ) * T.startOf b⌉ (⌊(Q : ℝ) * T.endOf b⌋ - k) := by
  refine LR.SuppIn.sum _ _ fun u hu => ?_
  by_cases h0 : c b u = 0
  · rw [h0, map_zero, zero_mul]; exact LR.SuppIn.zero _ _
  obtain ⟨-, u', hu', hle⟩ := hc b u h0
  refine (LR.SuppIn.C_mul_T _ u).mono ?_ ?_
  · exact Int.ceil_le.2 (digit_bounds T Q closed hu).1
  · have := Int.le_floor.2 (digit_bounds T Q closed hu').2
    omega

theorem PhiL_supp (hav : T.LiftAvoid) {k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : TwistSupp T Q closed k c)
    (v : Idx m₁ m₂ m₃) :
    LR.SuppIn (PhiL T Q closed c v) (-⌊(Q : ℝ) * T.startOf v⌋) (Q - ⌈(Q : ℝ) * T.endOf v⌉ - k) := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  refine LR.SuppIn.sum _ _ fun b _ => ?_
  rw [Finset.sum_mul]
  refine LR.SuppIn.sum _ _ fun a _ => ?_
  rcases tauL_supp T Q hav a v b with h | ⟨κ, hκ, h1, h2⟩
  · rw [h, mul_zero, zero_mul]; exact LR.SuppIn.zero _ _
  refine (((xL_supp T Q closed a).mul hκ).mul (YL_supp T Q closed hc b)).mono ?_ ?_
  · have e1 : (Q : ℝ) * κ ≤ Q * (T.startOf a + T.startOf v + T.startOf b) := mul_le_mul_of_nonneg_left h1 hQ0
    have f1 := Int.le_ceil ((Q : ℝ) * T.startOf a)
    have f2 := Int.le_ceil ((Q : ℝ) * T.startOf b)
    have f3 := Int.lt_floor_add_one ((Q : ℝ) * T.startOf v)
    have : ((-⌊(Q : ℝ) * T.startOf v⌋ : ℤ) : ℝ) <
        ((⌈(Q : ℝ) * T.startOf a⌉ + -((Q : ℤ) * κ) + ⌈(Q : ℝ) * T.startOf b⌉ + 1 : ℤ) : ℝ) := by
      push_cast; nlinarith
    have := Int.cast_lt.1 this
    omega
  · have e2 : (Q : ℝ) * (T.endOf a + T.endOf v + T.endOf b) ≤ Q * (κ + 1) := mul_le_mul_of_nonneg_left h2 hQ0
    have f1 := Int.floor_le ((Q : ℝ) * T.endOf a)
    have f2 := Int.floor_le ((Q : ℝ) * T.endOf b)
    have f3 := Int.ceil_lt_add_one ((Q : ℝ) * T.endOf v)
    have : ((⌊(Q : ℝ) * T.endOf a⌋ + -((Q : ℤ) * κ) + (⌊(Q : ℝ) * T.endOf b⌋ - k) : ℤ) : ℝ) <
        ((Q - ⌈(Q : ℝ) * T.endOf v⌉ - k + 1 : ℤ) : ℝ) := by
      push_cast; nlinarith
    have := Int.cast_lt.1 this
    omega

/-! ## the band -/

variable (L : ℕ)

/-- the band `(⌊aQ⌋ − L, ⌊aQ⌋]` -/
def band : Finset ℕ := Finset.Ioc (⌊T.A.mass * Q⌋₊ - L) ⌊T.A.mass * Q⌋₊

/-- `P(T) = ∏_{n ∈ band} (T − ζ^n)` -/
def Pband : Rp[T;T⁻¹] := ∏ n ∈ band T Q L, (𝐓 1 - 𝐂 (algebraMap ℂ Rp (zeta Q ^ n)))

theorem band_card : (band T Q L).card ≤ L := by
  rw [band, Nat.card_Ioc]; omega

theorem Pband_supp : LR.SuppIn (Pband T Q L) 0 (band T Q L).card := by
  classical
  unfold Pband
  induction band T Q L using Finset.induction_on with
  | empty => simpa using LR.SuppIn.C (1 : Rp)
  | insert n s hn ih =>
    rw [Finset.prod_insert hn, Finset.card_insert_of_notMem hn]
    have hf : LR.SuppIn (𝐓 1 - 𝐂 (algebraMap ℂ Rp (zeta Q ^ n))) 0 1 := by
      rw [sub_eq_add_neg]
      exact ((LR.SuppIn.T 1).mono (by norm_num) le_rfl).add ((LR.SuppIn.C _).neg.mono le_rfl (by norm_num))
    refine (hf.mul ih).mono (by norm_num) ?_
    push_cast; omega

theorem ev_Pband {n : ℕ} (hn : n ∈ band T Q L) : LR.ev Q n (Pband T Q L) = 0 := by
  rw [Pband, map_prod]
  refine Finset.prod_eq_zero hn ?_
  rw [map_sub, LR.ev_T, LR.ev_C, mul_one, zpow_natCast, sub_self]

theorem zu_zero_eq : (LR.zu (R := Rp) Q 0) = LR.zu Q Q := by
  ext; simp [LR.zu, zeta_pow_self]

/-- **`Φ_v · P = 0`** -/
theorem PhiL_mul_P (Rsp : SeparatedResponse m₁ m₂ m₃) (dF k : ℕ) (hQ : QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (v : Idx m₁ m₂ m₃) :
    PhiL T Q cl c v * Pband T Q L = 0 := by
  obtain ⟨hc1, -, hc3, -⟩ := hc
  have hc1' : TwistSupp T Q cl k c := hc1
  have hsep : 1 ≤ ⌈(Q : ℝ) * T.endOf v⌉ - ⌊(Q : ℝ) * T.startOf v⌋ := by
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 := mul_lt_mul_of_pos_left (startOf_lt_endOf T v) hQ0
    have : ((⌊(Q : ℝ) * T.startOf v⌋ : ℤ) : ℝ) < ⌈(Q : ℝ) * T.endOf v⌉ :=
      lt_of_le_of_lt (Int.floor_le _) (lt_of_lt_of_le h1 (Int.le_ceil _))
    have := Int.cast_lt.1 this
    omega
  apply LR.eq_zero_of_ev (Q := Q) (lo := -⌊(Q : ℝ) * T.startOf v⌋)
  · refine ((PhiL_supp T Q cl hav hc1' v).mul (Pband_supp T Q L)).mono (by simp) ?_
    have := band_card T Q L
    omega
  intro n hn
  have hev : LR.ev Q n = LR.ev (R := Rp) Q (if n = 0 then Q else n) := by
    split_ifs with h0
    · rw [h0, LR.ev, LR.ev, zu_zero_eq]
    · rfl
  set n' := if n = 0 then Q else n with hn'
  have hn'1 : 1 ≤ n' ∧ n' ≤ Q := by
    rw [hn']; split_ifs with h0
    · exact ⟨Nat.pos_of_ne_zero (NeZero.ne Q), le_rfl⟩
    · omega
  rw [hev, map_mul]
  by_cases hS : n' ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L)
  · rw [ev_PhiL, jval_zero_of_sums _ _ (fun l => inputs_vanish T Q hQ hbal hL hS l), zero_mul]
  by_cases hO : n' ∈ Finset.Icc (⌊T.A.mass * Q⌋₊ + 1) Q
  · rw [ev_PhiL, jval_zero_of_prop, zero_mul]
    intro l l'
    have := hc3 n' hO l l'
    simp only [lsum, ev_YL]
    exact this
  · have hb : n' ∈ band T Q L := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hS hO
      rw [band, Finset.mem_Ioc]
      omega
    rw [ev_Pband T Q L hb, mul_zero]



/-! ## over `ℂ(T, x)` -/

theorem varT_ne_zero : (varT : KT m₁ m₂ m₃) ≠ 0 := by
  intro h
  have : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) (X none) = 0 := h
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
  exact X_ne_zero _ this

theorem varT_sub_ne_zero (z : ℂ) : (varT : KT m₁ m₂ m₃) - algebraMap ℂ _ z ≠ 0 := by
  intro h
  have e : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) (MvPolynomial.C z) = algebraMap ℂ _ z :=
    (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) z).symm
  have : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) (X none - MvPolynomial.C z) = 0 := by
    rw [map_sub, e]; exact h
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
  have h2 := congrArg (MvPolynomial.eval (fun _ => z + 1)) this
  simp at h2

/-- `p ↦ (Gᵀ)⁻¹ x`, `T ↦ T` -/
def phi : Rp[T;T⁻¹] →+* KT m₁ m₂ m₃ :=
  LaurentPolynomial.eval₂ (aeval (T.pOfX Q closed) : Rp →ₐ[ℂ] KT m₁ m₂ m₃).toRingHom
    (Units.mk0 varT varT_ne_zero)

theorem phi_T (e : ℤ) : phi T Q closed (𝐓 e) = (varT : KT m₁ m₂ m₃) ^ e := by
  rw [phi, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem phi_C (r : Rp) : phi T Q closed (𝐂 r) = aeval (T.pOfX Q closed) r := by
  rw [phi, LaurentPolynomial.eval₂_C]; rfl

theorem phi_xL (a : Idx m₁ m₂ m₃) :
    phi T Q closed (xL T Q closed a) = ((T.Gmat Q closed).transpose *ᵥ T.pOfX Q closed) a := by
  classical
  simp only [xL, map_sum, map_mul, phi_C, phi_T, ellAt, map_sum, map_mul, aeval_C, aeval_X, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Trio.Gmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  split_ifs with h
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  · simp

theorem phi_YL (c : Idx m₁ m₂ m₃ → ℤ → Rp) (b : Idx m₁ m₂ m₃) :
    phi T Q closed (YL T Q closed c b) = T.fieldX Q closed c b := by
  simp only [YL, map_sum, map_mul, phi_C, phi_T, Trio.fieldX, varT]

theorem phi_tauL (a v b : Idx m₁ m₂ m₃) :
    phi T Q closed (tauL T Q a v b) = T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q) a v b := by
  have hm := map_altExtendR (phi T Q closed).toAddMonoidHom (fun i j k => 𝐓 (-(Q : ℤ) * T.K i j k)) a v b
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at hm
  rw [tauL, hm, altExtendR_eq, Trio.tauZ]
  rcases a with a | a | a <;> rcases v with v | v | v <;> rcases b with b | b | b <;>
    simp only [altExtend, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, phi_T, neg_inj] <;>
    rw [← zpow_natCast, ← zpow_mul] <;> ring_nf

theorem phi_PhiL (c : Idx m₁ m₂ m₃ → ℤ → Rp) (v : Idx m₁ m₂ m₃) :
    phi T Q closed (PhiL T Q closed c v) =
      (contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) ((T.Gmat Q closed).transpose *ᵥ T.pOfX Q closed) *ᵥ
        T.fieldX Q closed c) v := by
  simp only [PhiL, map_sum, map_mul, phi_xL, phi_YL, phi_tauL, Matrix.mulVec, dotProduct, contract]

theorem phi_Pband_ne_zero (L : ℕ) : phi T Q closed (Pband T Q L) ≠ 0 := by
  rw [Pband, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun n _ => ?_
  rw [map_sub, phi_T, phi_C, AlgHom.commutes, zpow_one]
  exact varT_sub_ne_zero _

theorem fieldX_zero_of_not_unit (dF : ℕ) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : ∀ a u, MultiHomog (c a u) (fun l => if l = listOf a then dF + 1 else dF))
    (hG : ¬ IsUnit (T.Gmat Q closed).transpose.det) : T.fieldX Q closed c = 0 := by
  have hp : T.pOfX Q closed = 0 := by
    rw [Trio.pOfX, Matrix.nonsing_inv_apply_not_isUnit _ hG, Matrix.zero_mulVec]
  funext a
  simp only [Trio.fieldX, hp, Pi.zero_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [aeval_zero, MvPolynomial.constantCoeff_eq]
  by_cases h0 : (c a u).coeff 0 = 0
  · rw [h0, map_zero, zero_mul]
  · exfalso
    have := hc a u 0 (MvPolynomial.mem_support_iff.2 h0) (listOf a)
    simp at this

/-- **positive fields are kernel fields** (over `ℂ(T, x)`, before descent) -/
theorem fieldX_mem_ker (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ) (hQ : QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) :
    contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX *ᵥ T.fieldX Q cl c = 0 := by
  by_cases hG : IsUnit (T.Gmat Q cl).transpose.det
  · have hx : (T.Gmat Q cl).transpose *ᵥ T.pOfX Q cl = varX := by
      rw [Trio.pOfX, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
    funext v
    have h0 := congrArg (phi T Q cl) (PhiL_mul_P T Q L Rsp dF k hQ hbal hav hL hk hc v)
    rw [map_mul, map_zero, phi_PhiL, hx] at h0
    exact (mul_eq_zero.1 h0).resolve_right (phi_Pband_ne_zero T Q cl L)
  · rw [fieldX_zero_of_not_unit T Q cl dF hc.2.1 hG, Matrix.mulVec_zero]

theorem GammaSpan_le_ker (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ) (hQ : QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k) :
    T.GammaSpan Rsp Q cl L dF k ≤
      LinearMap.ker (contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX).mulVecLin := by
  rw [Trio.GammaSpan, Submodule.span_le]
  rintro _ ⟨c, hc, rfl⟩
  exact fieldX_mem_ker T Q Rsp L dF k hQ hbal hav hL hk hc



/-! ## descent `z = T^Q` -/

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `z ↦ z^Q` as an algebra map -/
def substAlg : Rx →ₐ[ℂ] Rx := aeval fun o => Option.elim o (X none ^ Q) (fun a => X (some a))

theorem substTQ_eq_alg (f : Rx) : substTQ Q f = substAlg Q f := rfl

theorem substTQ_eq (f : Rx) :
    substTQ Q f = (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm
      (Polynomial.expand _ Q (optionEquivLeft ℂ (Idx m₁ m₂ m₃) f)) := by
  let Φ : Rx →ₐ[ℂ] Rx := (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm.toAlgHom.comp
    (((Polynomial.expand (MvPolynomial (Idx m₁ m₂ m₃) ℂ) Q).restrictScalars ℂ).comp
      (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toAlgHom)
  have hΦ : ∀ f, Φ f = (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm
      (Polynomial.expand _ Q (optionEquivLeft ℂ (Idx m₁ m₂ m₃) f)) := fun f => rfl
  have h : substAlg Q = Φ := by
    apply MvPolynomial.algHom_ext
    intro o
    rw [hΦ]
    rcases o with _ | a
    · rw [substAlg, aeval_X]
      show X none ^ Q = _
      rw [optionEquivLeft_X_none, Polynomial.expand_X,
        ← optionEquivLeft_X_none (R := ℂ) (S₁ := Idx m₁ m₂ m₃), ← map_pow, AlgEquiv.symm_apply_apply]
    · rw [substAlg, aeval_X]
      show X (some a) = _
      rw [optionEquivLeft_X_some, Polynomial.expand_C,
        ← optionEquivLeft_X_some (R := ℂ), AlgEquiv.symm_apply_apply]
  rw [substTQ_eq_alg, h, hΦ]

theorem substTQ_injective : Function.Injective (substTQ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) := by
  intro f g h
  rw [substTQ_eq, substTQ_eq] at h
  have h1 := (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm.injective h
  have h2 := Polynomial.expand_injective (Nat.pos_of_ne_zero (NeZero.ne Q)) h1
  exact (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective h2

/-- the ring map underlying `z ↦ T^Q` -/
def gQ : Rx →+* KT m₁ m₂ m₃ := (algebraMap Rx (KT m₁ m₂ m₃)).comp (substAlg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q).toRingHom

theorem gQ_injective : Function.Injective (gQ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) :=
  (IsFractionRing.injective Rx (KT m₁ m₂ m₃)).comp (substTQ_injective (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)

/-- `ℂ(z, x) → ℂ(T, x)`, `z ↦ T^Q` -/
def psiQ : Kzx m₁ m₂ m₃ →+* KT m₁ m₂ m₃ := IsFractionRing.lift (gQ_injective Q)

theorem psiQ_algebraMap (f : Rx) : psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) f) = algebraMap Rx _ (substTQ Q f) :=
  IsFractionRing.lift_algebraMap _ _

theorem psiQ_z : psiQ Q (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) = (varT : KT m₁ m₂ m₃) ^ Q := by
  rw [show (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) = algebraMap Rx _ (X none) from rfl, psiQ_algebraMap,
    substTQ, aeval_X]
  simp [varT, genPt]

theorem psiQ_x (a : Idx m₁ m₂ m₃) : psiQ Q (genPt (some a) : Kzx m₁ m₂ m₃) = (varX a : KT m₁ m₂ m₃) := by
  rw [show (genPt (some a : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) = algebraMap Rx _ (X (some a)) from rfl, psiQ_algebraMap,
    substTQ, aeval_X]
  rfl

/-- **B3.13, first half: `𝒰_Q ≤ H`** for every admissible-type `Q` (all endpoints in `Q⁻¹ℤ`), band `L ≥ 2m₃ + 1`
and twist `k ≥ L` -/
theorem posPlane_le_Hgen (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ) (hQ : QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k) :
    T.posPlane Rsp Q cl L dF k ≤ Hgen T := by
  rw [Trio.posPlane, Submodule.span_le]
  rintro _ ⟨Y, rfl, hY⟩
  have hker := GammaSpan_le_ker T Q Rsp L dF k hQ hbal hav hL hk hY
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
  change omegaGen T *ᵥ _ = 0
  funext v
  apply RingHom.injective (psiQ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)
  rw [Pi.zero_apply, map_zero]
  have := congrFun hker v
  rw [Pi.zero_apply] at this
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, omegaGen, contract, map_sum, map_mul, psiQ_x, psiQ_algebraMap,
    Trio.tauZ, altExtend_map, map_zpow₀, psiQ_z]


end IK

end S3
