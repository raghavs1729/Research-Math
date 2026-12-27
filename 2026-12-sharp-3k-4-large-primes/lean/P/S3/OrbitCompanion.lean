import P.S3.GridDet
import P.Claim4.FourierFacts

/-!
# S3/OrbitCompanion — B3.11: the companion identity `G(ζT) = M(T) G(T)` (w2-a6.tex, Lemma `lem:w2-inputs`(c))

Source: "Put `R(Z) = ∏_α (Z − q^{B_α−1})/(Z − q^{E_α})`. Since the digits form the runs `B_α, …, E_α`,
`D_i(qZ) = q^N D_i(Z) R(Z)` … `∏_α(q^u − q^{B_α−1}) d_{u+1} = q^{1−N} 𝓔(q^u) d_u` … summing over the run,
`Σ_{w∈α} 𝓑(q^w) d_w T^w = q^{m+1−N} T Σ_{u∈α} 𝓔(q^u) d_u T^u`."

Here, for each list `l` (with `m` arcs and `N` digits, `d_u = 1/D'_l(ζ^u)`):
* `recurrence`: `ζ^{1−N} 𝓔(ζ^u) d_u = ζ^{−m} 𝓑(ζ^{u+1}) d_{u+1}` for `u, u+1` in one arc;
* `arc_sum`: the summed form, in any field `K` with `ι : ℂ →+* K` and `τ ≠ 0`;
* `companion`: the matrix form used by the transport `T ↦ ζT` (B3.12):
  `Σ_b G_{ba}(ζτ) Ñ_{bb'}(τ) = π(τ) G_{b'a}(τ)`, i.e. `G(ζτ)ᵀ Ñ(τ) = π(τ) G(τ)ᵀ`, with `Ñ` a matrix of polynomials of
  degree `≤ 3` in `τ` and `π` a product of three polynomials of degree `≤ 1` with nonzero constant terms. This is
  `G(qT)^{-ᵀ} = Ñ(T) G(T)^{-ᵀ} / π(T)`: the inverse companion matrix `M^{-1}` has its only pole at the zero of `π`.

The source writes `G(qT) = M(T) G(T)` with `M` regular except at `T = q^{L_i}`; the transport uses `M^{-ᵀ}`, whose
entries are `Ñ/π` (the source: "`M_i^{-1}` [regular] except at the zero of `T𝓔(0) − q^{L_i}𝓑(0)`").
-/

open Finset Circle

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

/-! ## digit sets are intervals -/

theorem eq_Icc_of_convex (S : Finset ℤ) (hS : S.Nonempty)
    (hc : ∀ u ∈ S, ∀ v ∈ S, ∀ w, u ≤ w → w ≤ v → w ∈ S) : S = Icc (S.min' hS) (S.max' hS) := by
  ext w
  rw [mem_Icc]
  exact ⟨fun h => ⟨min'_le _ _ h, le_max' _ _ h⟩,
    fun h => hc _ (min'_mem _ _) _ (max'_mem _ _) w h.1 h.2⟩

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)

theorem digitsOfArc_convex (a : Idx m₁ m₂ m₃) :
    ∀ u ∈ T.digitsOfArc Q closed a, ∀ v ∈ T.digitsOfArc Q closed a, ∀ w, u ≤ w → w ≤ v →
      w ∈ T.digitsOfArc Q closed a := by
  intro u hu v hv w h1 h2
  unfold Trio.digitsOfArc at *
  split_ifs at *
  · rw [mem_Icc] at *; constructor <;> omega
  · rw [mem_Ioo] at *; constructor <;> omega

variable (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

/-- the last digit `E_a` -/
def lastDigit (a : Idx m₁ m₂ m₃) : ℤ := (T.digitsOfArc Q closed a).max' (hne a)

theorem digitsOfArc_eq (a : Idx m₁ m₂ m₃) :
    T.digitsOfArc Q closed a = Icc (IK.firstDigit T Q closed hne a) (lastDigit T Q closed hne a) :=
  eq_Icc_of_convex _ (hne a) (digitsOfArc_convex T Q closed a)

theorem first_le_last (a : Idx m₁ m₂ m₃) : IK.firstDigit T Q closed hne a ≤ lastDigit T Q closed hne a :=
  min'_le_max' _ (hne a)

/-! ## the recurrence of the weights `d_u = 1/D'(ζ^u)` -/

/-- arcs of list `l` -/
abbrev arcsOf (l : Fin 3) : Finset (Idx m₁ m₂ m₃) := univ.filter fun a => listOf a = l

/-- `d_u = 1 / D'_l(ζ^u)` -/
def dd (l : Fin 3) (u : ℤ) : ℂ := 1 / T.Dprime Q closed l u

/-- `𝓑(Z) = ∏_α (Z − ζ^{B_α})` -/
def Bp (l : Fin 3) : Polynomial ℂ :=
  ∏ a ∈ arcsOf l, (Polynomial.X - Polynomial.C (zeta Q ^ IK.firstDigit T Q closed hne a))

/-- `𝓔(Z) = ∏_α (Z − ζ^{E_α})` -/
def Ep (l : Fin 3) : Polynomial ℂ :=
  ∏ a ∈ arcsOf l, (Polynomial.X - Polynomial.C (zeta Q ^ lastDigit T Q closed hne a))

/-- `∏_α (Z − ζ^{B_α − 1})` -/
def Bm (l : Fin 3) : Polynomial ℂ :=
  ∏ a ∈ arcsOf l, (Polynomial.X - Polynomial.C (zeta Q ^ (IK.firstDigit T Q closed hne a + -1)))

/-- `∏_{w ∈ S} (Z − ζ^w)` -/
def prodP (S : Finset ℤ) : Polynomial ℂ := ∏ w ∈ S, (Polynomial.X - Polynomial.C (zeta Q ^ w))

/-- the digits of list `l` shifted by `−1` -/
def Dm1 (l : Fin 3) : Finset ℤ := (T.digitsOfList Q closed l).map (addRightEmbedding (-1))

theorem prodP_map (S : Finset ℤ) :
    prodP Q (S.map (addRightEmbedding (-1))) = ∏ w ∈ S, (Polynomial.X - Polynomial.C (zeta Q ^ (w + -1))) := by
  rw [prodP, prod_map]; rfl

/-- per run: `∏_{B−1}^{E−1} · (Z − ζ^E) = ∏_B^E · (Z − ζ^{B−1})` -/
theorem run_telescope (B E : ℤ) (h : B ≤ E) :
    prodP Q ((Icc B E).map (addRightEmbedding (-1))) * (Polynomial.X - Polynomial.C (zeta Q ^ E)) =
      prodP Q (Icc B E) * (Polynomial.X - Polynomial.C (zeta Q ^ (B + -1))) := by
  rw [map_add_right_Icc]
  have h1 : Icc (B + -1) E = insert E (Icc (B + -1) (E + -1)) := by
    ext w; simp only [mem_insert, mem_Icc]; omega
  have h2 : Icc (B + -1) E = insert (B + -1) (Icc B E) := by
    ext w; simp only [mem_insert, mem_Icc]; omega
  have e1 : prodP Q (Icc (B + -1) E) =
      (Polynomial.X - Polynomial.C (zeta Q ^ E)) * prodP Q (Icc (B + -1) (E + -1)) := by
    rw [prodP, h1, prod_insert (by simp only [mem_Icc]; omega)]; rfl
  have e2 : prodP Q (Icc (B + -1) E) =
      (Polynomial.X - Polynomial.C (zeta Q ^ (B + -1))) * prodP Q (Icc B E) := by
    rw [prodP, h2, prod_insert (by simp only [mem_Icc]; omega)]; rfl
  rw [mul_comm, ← e1, e2, mul_comm]

theorem digitsOfList_eq (l : Fin 3) :
    T.digitsOfList Q closed l = (arcsOf l).biUnion (T.digitsOfArc Q closed) := rfl

theorem Dm1_eq (l : Fin 3) :
    Dm1 T Q closed l = (arcsOf l).biUnion fun a => (T.digitsOfArc Q closed a).map (addRightEmbedding (-1)) := by
  rw [Dm1, digitsOfList_eq]
  ext w
  simp only [mem_map, mem_biUnion]
  constructor
  · rintro ⟨w', ⟨a, ha, hw'⟩, rfl⟩; exact ⟨a, ha, w', hw', rfl⟩
  · rintro ⟨a, ha, w', hw', rfl⟩; exact ⟨w', ⟨a, ha, hw'⟩, rfl⟩

theorem shifted_disjoint (l : Fin 3) :
    (↑(arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) : Set (Idx m₁ m₂ m₃)).PairwiseDisjoint
      fun a => (T.digitsOfArc Q closed a).map (addRightEmbedding (-1)) := by
  intro a ha a' ha' hne'
  have := IK.digits_disjoint T Q closed l ha ha' hne'
  simp only [Function.onFun] at this ⊢
  exact (disjoint_map _).2 this

/-- the polynomial identity `∏_{D−1}(Z − ζ^w) · 𝓔 = ∏_D(Z − ζ^w) · ∏_α(Z − ζ^{B_α−1})` -/
theorem poly_identity (l : Fin 3) :
    prodP Q (Dm1 T Q closed l) * Ep T Q closed hne l = prodP Q (T.digitsOfList Q closed l) * Bm T Q closed hne l := by
  rw [Dm1_eq, digitsOfList_eq, prodP, prodP, prod_biUnion (shifted_disjoint T Q closed l),
    prod_biUnion (IK.digits_disjoint T Q closed l), Ep, Bm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  have := run_telescope Q _ _ (first_le_last T Q closed hne a)
  rw [← digitsOfArc_eq T Q closed hne a] at this
  simpa only [prodP] using this

theorem X_sub_C_ne_zero (c : ℂ) : (Polynomial.X - Polynomial.C c) ≠ 0 := Polynomial.X_sub_C_ne_zero c

theorem eval_prodP_erase (S : Finset ℤ) (u : ℤ) :
    (∏ w ∈ S.erase u, (Polynomial.X - Polynomial.C (zeta Q ^ w))).eval (zeta Q ^ u) =
      ∏ w ∈ S.erase u, (zeta Q ^ u - zeta Q ^ w) := by
  rw [Polynomial.eval_prod]
  refine prod_congr rfl fun w _ => ?_
  simp

/-- the cancelled identity, evaluated at `ζ^u` -/
theorem erase_identity (l : Fin 3) {u : ℤ} (hu : u ∈ T.digitsOfList Q closed l) (hu' : u ∈ Dm1 T Q closed l) :
    (∏ w ∈ (Dm1 T Q closed l).erase u, (zeta Q ^ u - zeta Q ^ w)) * (Ep T Q closed hne l).eval (zeta Q ^ u) =
      T.Dprime Q closed l u * (Bm T Q closed hne l).eval (zeta Q ^ u) := by
  have h := poly_identity T Q closed hne l
  rw [prodP, prodP, ← mul_prod_erase _ _ hu', ← mul_prod_erase _ _ hu, mul_assoc, mul_assoc] at h
  have h2 := mul_left_cancel₀ (X_sub_C_ne_zero _) h
  have h3 := congrArg (Polynomial.eval (zeta Q ^ u)) h2
  rw [Polynomial.eval_mul, Polynomial.eval_mul, eval_prodP_erase, eval_prodP_erase] at h3
  rw [h3, Trio.Dprime]

/-- `D'(u+1) = ζ^{N−1} ∏_{w ∈ (D−1)∖{u}} (ζ^u − ζ^w)` -/
theorem Dprime_succ (l : Fin 3) {u : ℤ} (hu1 : u + 1 ∈ T.digitsOfList Q closed l) :
    T.Dprime Q closed l (u + 1) =
      zeta Q ^ ((T.digitsOfList Q closed l).card - 1) *
        ∏ w ∈ (Dm1 T Q closed l).erase u, (zeta Q ^ u - zeta Q ^ w) := by
  have he : (Dm1 T Q closed l).erase u = ((T.digitsOfList Q closed l).erase (u + 1)).map (addRightEmbedding (-1)) := by
    rw [Dm1]
    ext w
    simp only [mem_erase, mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨hw, w', hw', rfl⟩
      exact ⟨w', ⟨fun h => hw (by rw [h]; ring), hw'⟩, rfl⟩
    · rintro ⟨w', ⟨h1, h2⟩, rfl⟩
      exact ⟨fun h => h1 (by rw [← h]; ring), w', h2, rfl⟩
  rw [he, prod_map, Trio.Dprime, ← card_erase_of_mem hu1, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  simp only [addRightEmbedding_apply]
  rw [mul_sub, ← zpow_one_add₀ zeta_ne_zero', ← zpow_one_add₀ zeta_ne_zero']
  ring_nf

/-- `∏_α (ζ^u − ζ^{B_α−1}) = ζ^{−m} 𝓑(ζ^{u+1})` -/
theorem Bm_eval (l : Fin 3) (u : ℤ) :
    (Bm T Q closed hne l).eval (zeta Q ^ u) =
      zeta Q ^ (-((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card : ℤ)) *
        (Bp T Q closed hne l).eval (zeta Q ^ (u + 1)) := by
  have hf : ∀ a, (Polynomial.X - Polynomial.C (zeta Q ^ (IK.firstDigit T Q closed hne a + -1))).eval
      (zeta Q ^ u) = (zeta Q)⁻¹ *
        (Polynomial.X - Polynomial.C (zeta Q ^ IK.firstDigit T Q closed hne a)).eval (zeta Q ^ (u + 1)) := by
    intro a
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_sub, zpow_add₀ zeta_ne_zero', zpow_add₀ zeta_ne_zero', zpow_one, zpow_neg, zpow_one]
    have := zeta_ne_zero' (Q := Q)
    field_simp
  rw [Bm, Bp, Polynomial.eval_prod, Polynomial.eval_prod, prod_congr rfl (fun a _ => hf a), prod_mul_distrib,
    prod_const, zpow_neg, zpow_natCast, inv_pow]

/-- **the recurrence** `ζ^{1−N} 𝓔(ζ^u) d_u = ζ^{−m} 𝓑(ζ^{u+1}) d_{u+1}`, for `u, u + 1` digits of one arc -/
theorem recurrence {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a)
    (hu1 : u + 1 ∈ T.digitsOfArc Q closed a) :
    zeta Q ^ (1 - ((T.digitsOfList Q closed (listOf a)).card : ℤ)) *
        (Ep T Q closed hne (listOf a)).eval (zeta Q ^ u) * dd T Q closed (listOf a) u =
      zeta Q ^ (-((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card : ℤ)) *
        (Bp T Q closed hne (listOf a)).eval (zeta Q ^ (u + 1)) * dd T Q closed (listOf a) (u + 1) := by
  set l := listOf a
  have hu' := IK.mem_digitsOfList_of T Q closed hu
  have hu1' := IK.mem_digitsOfList_of T Q closed hu1
  have huD : u ∈ Dm1 T Q closed l := by
    rw [Dm1, mem_map]; exact ⟨u + 1, hu1', by simp⟩
  have h1 := erase_identity T Q closed hne l hu' huD
  have h2 := Dprime_succ T Q closed l hu1'
  have hD0 := IK.Dprime_ne_zero T Q closed l hu'
  have hD1 := IK.Dprime_ne_zero T Q closed l hu1'
  rw [Bm_eval] at h1
  have hN : 1 ≤ (T.digitsOfList Q closed l).card := card_pos.2 ⟨u, hu'⟩
  set P := ∏ w ∈ (Dm1 T Q closed l).erase u, (zeta Q ^ u - zeta Q ^ w)
  have hP : P = zeta Q ^ (1 - ((T.digitsOfList Q closed l).card : ℤ)) * T.Dprime Q closed l (u + 1) := by
    rw [h2, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ zeta_ne_zero', Nat.cast_sub hN]
    simp
  rw [hP] at h1
  rw [dd, dd]
  field_simp
  linear_combination h1

/-! ## the summed recurrence over one arc -/

theorem sum_Icc_eq_range {M : Type*} [AddCommMonoid M] (B E : ℤ) (h : B ≤ E) (f : ℤ → M) :
    ∑ u ∈ Icc B E, f u = ∑ i ∈ range ((E - B).toNat + 1), f (B + i) := by
  rw [Int.Icc_eq_finset_map, sum_map, show (E + 1 - B).toNat = (E - B).toNat + 1 by omega]
  rfl

/-- `ζ^{m+1−N}` for list `l` -/
def cc (l : Fin 3) : ℂ :=
  zeta Q ^ (((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card : ℤ) + 1 -
    ((T.digitsOfList Q closed l).card : ℤ))

theorem Bp_eval_first (a : Idx m₁ m₂ m₃) :
    (Bp T Q closed hne (listOf a)).eval (zeta Q ^ IK.firstDigit T Q closed hne a) = 0 := by
  rw [Bp, Polynomial.eval_prod]
  exact prod_eq_zero (mem_filter.2 ⟨mem_univ a, rfl⟩) (by simp)

theorem Ep_eval_last (a : Idx m₁ m₂ m₃) :
    (Ep T Q closed hne (listOf a)).eval (zeta Q ^ lastDigit T Q closed hne a) = 0 := by
  rw [Ep, Polynomial.eval_prod]
  exact prod_eq_zero (mem_filter.2 ⟨mem_univ a, rfl⟩) (by simp)

/-- the recurrence in the form `𝓑(ζ^{u+1}) d_{u+1} = ζ^{m+1−N} 𝓔(ζ^u) d_u` -/
theorem recurrence' {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a)
    (hu1 : u + 1 ∈ T.digitsOfArc Q closed a) :
    (Bp T Q closed hne (listOf a)).eval (zeta Q ^ (u + 1)) * dd T Q closed (listOf a) (u + 1) =
      cc T Q closed (listOf a) * ((Ep T Q closed hne (listOf a)).eval (zeta Q ^ u) * dd T Q closed (listOf a) u) := by
  have h := recurrence T Q closed hne hu hu1
  have hz := zeta_ne_zero' (Q := Q)
  rw [cc]
  have e : zeta Q ^ (((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card : ℤ) + 1 -
      ((T.digitsOfList Q closed (listOf a)).card : ℤ)) =
      zeta Q ^ (((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card : ℤ)) *
        zeta Q ^ (1 - ((T.digitsOfList Q closed (listOf a)).card : ℤ)) := by
    rw [← zpow_add₀ hz]; ring_nf
  rw [e]
  have e2 : (Bp T Q closed hne (listOf a)).eval (zeta Q ^ (u + 1)) * dd T Q closed (listOf a) (u + 1) =
      zeta Q ^ (((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card : ℤ)) *
        (zeta Q ^ (-((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card : ℤ)) *
          (Bp T Q closed hne (listOf a)).eval (zeta Q ^ (u + 1)) * dd T Q closed (listOf a) (u + 1)) := by
    rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hz]; simp
  rw [e2, ← h]; ring

/-- **summed recurrence** over one arc, in any field `K`: `Σ_w 𝓑(ζ^w) d_w τ^w = ζ^{m+1−N} τ Σ_u 𝓔(ζ^u) d_u τ^u` -/
theorem arc_sum {K : Type*} [Field K] (ι : ℂ →+* K) {τ : K} (hτ : τ ≠ 0) (a : Idx m₁ m₂ m₃) :
    ∑ u ∈ T.digitsOfArc Q closed a, ι ((Bp T Q closed hne (listOf a)).eval (zeta Q ^ u) *
        dd T Q closed (listOf a) u) * τ ^ u =
      ι (cc T Q closed (listOf a)) * τ * ∑ u ∈ T.digitsOfArc Q closed a,
        ι ((Ep T Q closed hne (listOf a)).eval (zeta Q ^ u) * dd T Q closed (listOf a) u) * τ ^ u := by
  rw [digitsOfArc_eq T Q closed hne a]
  have hBE := first_le_last T Q closed hne a
  rw [sum_Icc_eq_range _ _ hBE, sum_Icc_eq_range _ _ hBE, Finset.sum_range_succ', Finset.sum_range_succ]
  have hB : (Bp T Q closed hne (listOf a)).eval (zeta Q ^ (IK.firstDigit T Q closed hne a + ((0 : ℕ) : ℤ))) = 0 := by
    simpa using Bp_eval_first T Q closed hne a
  have hE : (Ep T Q closed hne (listOf a)).eval (zeta Q ^ (IK.firstDigit T Q closed hne a + (((lastDigit T Q closed hne a - IK.firstDigit T Q closed hne a).toNat : ℕ) : ℤ))) = 0 := by
    rw [show IK.firstDigit T Q closed hne a + (((lastDigit T Q closed hne a - IK.firstDigit T Q closed hne a).toNat : ℕ) : ℤ) = lastDigit T Q closed hne a by omega]; exact Ep_eval_last T Q closed hne a
  simp only [hB, hE, zero_mul, map_zero, add_zero, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : (i : ℤ) < (lastDigit T Q closed hne a - IK.firstDigit T Q closed hne a).toNat := by exact_mod_cast mem_range.1 hi
  have hu : IK.firstDigit T Q closed hne a + (i : ℤ) ∈ T.digitsOfArc Q closed a := by
    rw [digitsOfArc_eq T Q closed hne a, mem_Icc]; constructor <;> omega
  have hu1 : IK.firstDigit T Q closed hne a + (i : ℤ) + 1 ∈ T.digitsOfArc Q closed a := by
    rw [digitsOfArc_eq T Q closed hne a, mem_Icc]; constructor <;> omega
  have hr := recurrence' T Q closed hne hu hu1
  rw [show IK.firstDigit T Q closed hne a + ((i + 1 : ℕ) : ℤ) = IK.firstDigit T Q closed hne a + (i : ℤ) + 1 by push_cast; ring, hr, map_mul, zpow_add_one₀ hτ]
  ring

/-! ## rows of `G` and the relation among them -/

/-- row `k` of `G(τ)` at the arc `a`: `Σ_u ζ^{k u} d_u τ^u` -/
def Rk {K : Type*} [Field K] (ι : ℂ →+* K) (τ : K) (k : ℕ) (a : Idx m₁ m₂ m₃) : K :=
  ∑ u ∈ T.digitsOfArc Q closed a, ι (zeta Q ^ ((k : ℤ) * u) * dd T Q closed (listOf a) u) * τ ^ u

/-- `G(τ)` over a field `K` (`G(varT)` is `Gmat`) -/
def Gt {K : Type*} [Field K] (ι : ℂ →+* K) (τ : K) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) K := fun b a =>
  if listOf b = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a, ι (zeta Q ^ ((jIndex b : ℤ) * u) / T.Dprime Q closed (listOf a) u) * τ ^ u
  else 0

theorem Gt_eq_Rk {K : Type*} [Field K] (ι : ℂ →+* K) (τ : K) {b a : Idx m₁ m₂ m₃} (h : listOf b = listOf a) :
    Gt T Q closed ι τ b a = Rk T Q closed ι τ (jIndex b) a := by
  rw [Gt, if_pos h, Rk]
  refine sum_congr rfl fun u _ => ?_
  rw [dd, mul_one_div]

theorem Gmat_eq_Gt : T.Gmat Q closed = Gt T Q closed (algebraMap ℂ (Trio.KT m₁ m₂ m₃)) Trio.varT := rfl

theorem Rk_shift {K : Type*} [Field K] (ι : ℂ →+* K) (τ : K) (k : ℕ) (a : Idx m₁ m₂ m₃) :
    Rk T Q closed ι (ι (zeta Q) * τ) k a = Rk T Q closed ι τ (k + 1) a := by
  rw [Rk, Rk]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_zpow, ← map_zpow₀, ← mul_assoc, ← map_mul]
  congr 2
  rw [mul_comm _ (zeta Q ^ u), ← mul_assoc, ← zpow_add₀ zeta_ne_zero']
  push_cast; ring_nf

theorem natDegree_Bp (l : Fin 3) : (Bp T Q closed hne l).natDegree = (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card := by
  rw [Bp, Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
  simp [Polynomial.natDegree_X_sub_C]

theorem natDegree_Ep (l : Fin 3) : (Ep T Q closed hne l).natDegree = (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card := by
  rw [Ep, Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
  simp [Polynomial.natDegree_X_sub_C]

/-- `P_k(τ) = 𝓑_k − ζ^{m+1−N} τ 𝓔_k`, the coefficients of `P(Z) = 𝓑(Z) − ζ^{m+1−N} τ 𝓔(Z)` -/
def Pk (l : Fin 3) (k : ℕ) : Polynomial ℂ :=
  Polynomial.C ((Bp T Q closed hne l).coeff k) -
    Polynomial.C (cc T Q closed l) * Polynomial.X * Polynomial.C ((Ep T Q closed hne l).coeff k)

theorem eval₂_Pk {K : Type*} [Field K] (ι : ℂ →+* K) (τ : K) (l : Fin 3) (k : ℕ) :
    (Pk T Q closed hne l k).eval₂ ι τ =
      ι ((Bp T Q closed hne l).coeff k) - ι (cc T Q closed l) * τ * ι ((Ep T Q closed hne l).coeff k) := by
  simp [Pk]

/-- **the relation among the rows**: `Σ_{k ≤ m} P_k(τ) R_k(τ) = 0` -/
theorem rows_relation {K : Type*} [Field K] (ι : ℂ →+* K) {τ : K} (hτ : τ ≠ 0) (a : Idx m₁ m₂ m₃) :
    ∑ k ∈ range ((arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a)).card + 1),
      (Pk T Q closed hne (listOf a) k).eval₂ ι τ * Rk T Q closed ι τ k a = 0 := by
  set l := listOf a
  set m := (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card
  have hB : ∀ z : ℂ, (Bp T Q closed hne l).eval z = ∑ k ∈ range (m + 1), (Bp T Q closed hne l).coeff k * z ^ k :=
    fun z => Polynomial.eval_eq_sum_range' (by rw [natDegree_Bp]; omega) z
  have hE : ∀ z : ℂ, (Ep T Q closed hne l).eval z = ∑ k ∈ range (m + 1), (Ep T Q closed hne l).coeff k * z ^ k :=
    fun z => Polynomial.eval_eq_sum_range' (by rw [natDegree_Ep]; omega) z
  have key := arc_sum T Q closed hne ι hτ a
  simp only [Rk, mul_sum, eval₂_Pk]
  rw [sum_comm]
  have : ∀ u ∈ T.digitsOfArc Q closed a, ∑ k ∈ range (m + 1),
      (ι ((Bp T Q closed hne l).coeff k) - ι (cc T Q closed l) * τ * ι ((Ep T Q closed hne l).coeff k)) *
        (ι (zeta Q ^ ((k : ℤ) * u) * dd T Q closed l u) * τ ^ u) =
      ι ((Bp T Q closed hne l).eval (zeta Q ^ u) * dd T Q closed l u) * τ ^ u -
        ι (cc T Q closed l) * τ * (ι ((Ep T Q closed hne l).eval (zeta Q ^ u) * dd T Q closed l u) * τ ^ u) := by
    intro u _
    rw [hB, hE]
    simp only [sum_mul, map_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e : zeta Q ^ ((k : ℤ) * u) = (zeta Q ^ u) ^ k := by
      rw [mul_comm, zpow_mul, zpow_natCast]
    simp only [e, map_mul]
    ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, key, sub_self]

/-! ## the matrix `Ñ` and the companion identity -/

/-- `π_l(τ) = P_0(τ)` -/
def piL (l : Fin 3) : Polynomial ℂ := Pk T Q closed hne l 0

/-- `Ñ` (block diagonal): column `0` is `−P_{j+1}`, column `j' ≥ 1` is `π · δ_{j+1, j'}` -/
def Ntil (b b' : Idx m₁ m₂ m₃) : Polynomial ℂ :=
  if listOf b = listOf b' then
    (if jIndex b' = 0 then -Pk T Q closed hne (listOf b) (jIndex b + 1)
     else if jIndex b + 1 = jIndex b' then piL T Q closed hne (listOf b) else 0)
  else 0

/-- the common denominator `π = π_0 π_1 π_2` -/
def piP : Polynomial ℂ := ∏ l : Fin 3, piL T Q closed hne l

/-- `Ñ'` with the common denominator: `Ñ'_{bb'} = Ñ_{bb'} ∏_{l ≠ list b} π_l` -/
def Nmat (b b' : Idx m₁ m₂ m₃) : Polynomial ℂ :=
  Ntil T Q closed hne b b' * ∏ l ∈ univ.erase (listOf b), piL T Q closed hne l

theorem jIndex_lt (b : Idx m₁ m₂ m₃) : jIndex b < (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf b)).card := by
  have h := (IK.sum_filter_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (fun _ => (1 : ℕ)))
  rcases b with i | i | i
  · have : (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0).card = m₁ := by
      rw [card_eq_sum_ones, h.1]; simp
    change (i : ℕ) < _
    rw [show listOf _ = (0 : Fin 3) from rfl, this]; exact i.2
  · have : (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1).card = m₂ := by
      rw [card_eq_sum_ones, h.2.1]; simp
    change (i : ℕ) < _
    rw [show listOf _ = (1 : Fin 3) from rfl, this]; exact i.2
  · have : (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 2).card = m₃ := by
      rw [card_eq_sum_ones, h.2.2]; simp
    change (i : ℕ) < _
    rw [show listOf _ = (2 : Fin 3) from rfl, this]; exact i.2

/-- sums over the arcs of a list, by position -/
theorem sum_arcs {M : Type*} [AddCommMonoid M] (l : Fin 3) (f : ℕ → M) :
    ∑ b ∈ arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l, f (jIndex b) =
      ∑ k ∈ range (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card, f k := by
  have h := IK.sum_filter_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (fun b => f (jIndex b))
  have hc := IK.sum_filter_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (fun _ => (1 : ℕ))
  fin_cases l
  · have : (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0).card = m₁ := by rw [card_eq_sum_ones, hc.1]; simp
    simp only [Fin.zero_eta, Fin.isValue] at *
    rw [h.1, this, ← Fin.sum_univ_eq_sum_range]; rfl
  · have : (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1).card = m₂ := by rw [card_eq_sum_ones, hc.2.1]; simp
    simp only [Fin.mk_one, Fin.isValue] at *
    rw [h.2.1, this, ← Fin.sum_univ_eq_sum_range]; rfl
  · have : (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 2).card = m₃ := by rw [card_eq_sum_ones, hc.2.2]; simp
    simp only [Fin.reduceFinMk, Fin.isValue] at *
    rw [h.2.2, this, ← Fin.sum_univ_eq_sum_range]; rfl

/-- the block form of the companion identity -/
theorem companion_block {K : Type*} [Field K] (ι : ℂ →+* K) {τ : K} (hτ : τ ≠ 0) {a b' : Idx m₁ m₂ m₃}
    (h : listOf b' = listOf a) :
    ∑ b ∈ arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a),
      Rk T Q closed ι (ι (zeta Q) * τ) (jIndex b) a * (Ntil T Q closed hne b b').eval₂ ι τ =
      (piL T Q closed hne (listOf a)).eval₂ ι τ * Rk T Q closed ι τ (jIndex b') a := by
  set l := listOf a
  set m := (arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l).card
  have hjb' : jIndex b' < m := by have := jIndex_lt b'; rwa [h] at this
  have hN : ∀ b ∈ arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l, (Ntil T Q closed hne b b').eval₂ ι τ =
      (if jIndex b' = 0 then -(Pk T Q closed hne l (jIndex b + 1)).eval₂ ι τ
       else if jIndex b + 1 = jIndex b' then (piL T Q closed hne l).eval₂ ι τ else 0) := by
    intro b hb
    have hbl : listOf b = l := (mem_filter.1 hb).2
    rw [Ntil, if_pos (hbl.trans h.symm), hbl]
    split_ifs <;> simp
  rw [sum_congr rfl fun b hb => by rw [hN b hb, Rk_shift]]
  rw [sum_arcs l (fun j => Rk T Q closed ι τ (j + 1) a *
    (if jIndex b' = 0 then -(Pk T Q closed hne l (j + 1)).eval₂ ι τ
     else if j + 1 = jIndex b' then (piL T Q closed hne l).eval₂ ι τ else 0))]
  by_cases h0 : jIndex b' = 0
  · simp only [h0, if_true]
    have hr := rows_relation T Q closed hne ι hτ a
    rw [sum_range_succ'] at hr
    rw [Rk, piL]
    rw [← Rk]
    have : ∑ k ∈ range m, Rk T Q closed ι τ (k + 1) a * -(Pk T Q closed hne l (k + 1)).eval₂ ι τ =
        -∑ k ∈ range m, (Pk T Q closed hne l (k + 1)).eval₂ ι τ * Rk T Q closed ι τ (k + 1) a := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ => ?_; ring
    rw [this]
    linear_combination -hr
  · simp only [h0, if_false]
    have hc : ∀ k, (k + 1 = jIndex b') = (k = jIndex b' - 1) := fun k => propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [hc, mul_ite, mul_zero]
    rw [sum_ite_eq' (range m) (jIndex b' - 1), if_pos (mem_range.2 (by omega)),
      show jIndex b' - 1 + 1 = jIndex b' by omega]
    ring

/-- **companion identity** `G(ζτ)ᵀ Ñ'(τ) = π(τ) G(τ)ᵀ`:
`Σ_b G_{ba}(ζτ) Ñ'_{bb'}(τ) = π(τ) G_{b'a}(τ)` -/
theorem companion {K : Type*} [Field K] (ι : ℂ →+* K) {τ : K} (hτ : τ ≠ 0) (a b' : Idx m₁ m₂ m₃) :
    ∑ b, Gt T Q closed ι (ι (zeta Q) * τ) b a * (Nmat T Q closed hne b b').eval₂ ι τ =
      (piP T Q closed hne).eval₂ ι τ * Gt T Q closed ι τ b' a := by
  by_cases h : listOf b' = listOf a
  · have hsplit : (piP T Q closed hne).eval₂ ι τ = (piL T Q closed hne (listOf a)).eval₂ ι τ *
        ∏ l ∈ univ.erase (listOf a), (piL T Q closed hne l).eval₂ ι τ := by
      rw [piP, Polynomial.eval₂_finsetProd, (mul_prod_erase _ _ (mem_univ _)).symm]
    set E := ∏ l ∈ univ.erase (listOf a), (piL T Q closed hne l).eval₂ ι τ
    calc ∑ b, Gt T Q closed ι (ι (zeta Q) * τ) b a * (Nmat T Q closed hne b b').eval₂ ι τ
        = ∑ b ∈ arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a),
            Rk T Q closed ι (ι (zeta Q) * τ) (jIndex b) a * (Ntil T Q closed hne b b').eval₂ ι τ * E := by
          rw [arcsOf, sum_filter]
          refine sum_congr rfl fun b _ => ?_
          split_ifs with hb
          · rw [Gt_eq_Rk T Q closed ι _ hb, Nmat, Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd, hb]
            ring
          · rw [Gt, if_neg hb, zero_mul]
      _ = (∑ b ∈ arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf a),
            Rk T Q closed ι (ι (zeta Q) * τ) (jIndex b) a * (Ntil T Q closed hne b b').eval₂ ι τ) * E := by
          rw [sum_mul]
      _ = _ := by
          rw [companion_block T Q closed hne ι hτ h, hsplit, Gt_eq_Rk T Q closed ι τ h]
          ring
  · rw [Gt, if_neg h, mul_zero]
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : listOf b = listOf a
    · rw [Nmat, Ntil, if_neg (fun e => h (e.symm.trans hb)), zero_mul, Polynomial.eval₂_zero, mul_zero]
    · rw [Gt, if_neg hb, zero_mul]

end S3.Orb
