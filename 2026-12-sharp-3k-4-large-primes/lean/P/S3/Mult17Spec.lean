import Mathlib

/-!
# S3/Mult17Spec — the transfer from the generic point to generic complex points (`specTransfer`)

Replaces the source's embedding of `𝕂 = ℂ(z,x)` into a field of meromorphic germs (w2-a6.tex l.1000–1005) by
specialization at complex points: a factorization `P = c ∏_i Q_i^{m_i}` in `𝕂[ε]` with `∏_i Q_i` separable keeps its
root multiplicities at every complex point `p` off a nonzero polynomial `D`: the specialized `P_p` has every root of
the specialized `Q_{i,p}` with multiplicity exactly `m_i`.

Here `𝕂 = FractionRing R`, `R = ℂ[σ]` (`σ` any type of variables; for the project `σ = ZX m₁ m₂ m₃`, `𝕂 = Kzx`).
* `RegAt p a v`: `a ∈ 𝕂` is regular at `p` with value `v` (`a = num/den`, `den(p) ≠ 0`, `v = num(p)/den(p)`);
  `RegAt.unique`: the value is well defined;
* `PolyAt p P Pp`: coefficientwise;
* **`specTransfer`** (named for reuse by B3.16's pointwise form).
-/

open Polynomial

noncomputable section

namespace S3.M17

variable {σ : Type*}

local notation "R" => MvPolynomial σ ℂ
local notation "𝕂" => FractionRing (MvPolynomial σ ℂ)

/-- `a` is regular at `p` with value `v` -/
def RegAt (p : σ → ℂ) (a : 𝕂) (v : ℂ) : Prop :=
  ∃ num den : R, MvPolynomial.eval p den ≠ 0 ∧ algebraMap R 𝕂 num = a * algebraMap R 𝕂 den ∧
    MvPolynomial.eval p num = v * MvPolynomial.eval p den

theorem RegAt.unique {p : σ → ℂ} {a : 𝕂} {v v' : ℂ} (h : RegAt p a v) (h' : RegAt p a v') : v = v' := by
  obtain ⟨n, d, hd, e, ev⟩ := h
  obtain ⟨n', d', hd', e', ev'⟩ := h'
  have hR : n * d' = n' * d := by
    apply IsFractionRing.injective R 𝕂
    rw [map_mul, map_mul, e, e']; ring
  have := congrArg (MvPolynomial.eval p) hR
  rw [map_mul, map_mul, ev, ev'] at this
  have : (v - v') * (MvPolynomial.eval p d * MvPolynomial.eval p d') = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hd hd'))

/-- coefficientwise specialization -/
def PolyAt (p : σ → ℂ) (P : 𝕂[X]) (Pp : ℂ[X]) : Prop := ∀ n, RegAt p (P.coeff n) (Pp.coeff n)

theorem clear_denom (P : 𝕂[X]) : ∃ b : R, b ≠ 0 ∧ ∃ q : R[X],
    q.map (algebraMap R 𝕂) = C (algebraMap R 𝕂 b) * P := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) P
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors R) P, ?_⟩
  rw [h, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.C_mul']

theorem rootMult_Cprod {ι : Type*} [Fintype ι] (k : ℂ) (hk : k ≠ 0) (f : ι → ℂ[X]) (hf : ∀ i, f i ≠ 0)
    (e : ι → ℕ) (r : ℂ) :
    (C k * ∏ i, f i ^ e i).rootMultiplicity r = ∑ i, e i * (f i).rootMultiplicity r := by
  classical
  have hne : ∏ i, f i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf i)
  rw [← count_roots, roots_C_mul _ hk, roots_prod _ _ hne, Multiset.count_bind]
  simp only [roots_pow, Multiset.count_nsmul, count_roots]
  rfl

/-- **transfer to generic complex points**: a factorization `P = c ∏ Q_i^{m_i}` over `𝕂` with `∏ Q_i` separable
specializes, off a nonzero polynomial `D`, to `P_p` in which every root of `Q_{i,p}` has multiplicity `m_i` -/
theorem specTransfer {ι : Type*} [Fintype ι] (P : 𝕂[X]) (c : 𝕂) (Q : ι → 𝕂[X]) (m : ι → ℕ)
    (hP : P = C c * ∏ i, Q i ^ m i) (hc : c ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hsep : (∏ i, Q i).Separable) :
    ∃ D : R, D ≠ 0 ∧ ∀ p : σ → ℂ, MvPolynomial.eval p D ≠ 0 → ∃ (Pp : ℂ[X]) (Qp : ι → ℂ[X]),
      PolyAt p P Pp ∧ (∀ i, PolyAt p (Q i) (Qp i)) ∧ (∀ i, Qp i ≠ 0) ∧
        ∀ i r, (Qp i).IsRoot r → Pp.rootMultiplicity r = m i := by
  classical
  choose b hb q hq using fun i => clear_denom (Q i)
  obtain ⟨a, bc, hbc, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have hbc0 : bc ≠ 0 := nonZeroDivisors.ne_zero hbc
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hc (by simp)
  obtain ⟨A, B, hAB⟩ := (separable_def' _).1 hsep
  obtain ⟨bA, hbA, qA, hqA⟩ := clear_denom A
  obtain ⟨bB, hbB, qB, hqB⟩ := clear_denom B
  set j := algebraMap R 𝕂 with hjdef
  have hj : Function.Injective j := IsFractionRing.injective R 𝕂
  set S : R[X] := ∏ i, q i
  set β : R := ∏ i, b i
  have hβ : β ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have hS : S.map j = C (j β) * ∏ i, Q i := by
    simp only [S, β, Polynomial.map_prod, map_prod]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hq i
  have hS' : (derivative S).map j = C (j β) * derivative (∏ i, Q i) := by
    rw [← Polynomial.derivative_map, hS, derivative_C_mul]
  set δ : R := bA * bB * β
  have hδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero hbA hbB) hβ
  have hbez : C bB * qA * S + C bA * qB * derivative S = C δ := by
    apply Polynomial.map_injective j hj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hqA, hqB, hS, hS', δ, map_mul]
    linear_combination (C (j bA) * C (j bB) * C (j β)) * hAB
  have hq0 : ∀ i, q i ≠ 0 := fun i h => by
    have := hq i; rw [h, Polynomial.map_zero] at this
    exact (mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff j hj).2 (hb i))) (hQ i)) this.symm
  set lc : R := ∏ i, (q i).leadingCoeff
  have hlc : lc ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => leadingCoeff_ne_zero.2 (hq0 i)
  refine ⟨a * bc * β * lc * δ, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hbc0) hβ) hlc) hδ,
    fun p hp => ?_⟩
  set ev := MvPolynomial.eval p with hev
  simp only [map_mul] at hp
  have hpa : ev a ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpbc : ev bc ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpβ : ev β ≠ 0 := fun h => hp (by rw [h]; ring)
  have hplc : ev lc ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpδ : ev δ ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpb : ∀ i, ev (b i) ≠ 0 := fun i => by
    have : ev β = ∏ i, ev (b i) := map_prod ev _ _
    exact (Finset.prod_ne_zero_iff.1 (this ▸ hpβ)) i (Finset.mem_univ i)
  have hplci : ∀ i, ev (q i).leadingCoeff ≠ 0 := fun i => by
    have : ev lc = ∏ i, ev (q i).leadingCoeff := map_prod ev _ _
    exact (Finset.prod_ne_zero_iff.1 (this ▸ hplc)) i (Finset.mem_univ i)
  set φ : R[X] →+* ℂ[X] := Polynomial.mapRingHom ev
  have hφq0 : ∀ i, φ (q i) ≠ 0 := fun i h => by
    have := Polynomial.ext_iff.1 h (q i).natDegree
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hplci i this
  set k : ℂ := ev a / (ev bc * ∏ i, ev (b i) ^ m i)
  have hk : k ≠ 0 := div_ne_zero hpa (mul_ne_zero hpbc (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hpb i)))
  refine ⟨C k * ∏ i, φ (q i) ^ m i, fun i => C (ev (b i))⁻¹ * φ (q i), ?_, ?_, ?_, ?_⟩
  · -- `P` specializes
    intro n
    have hPq : (∏ i, q i ^ m i).map j = C (j (∏ i, b i ^ m i)) * ∏ i, Q i ^ m i := by
      simp only [Polynomial.map_prod, Polynomial.map_pow, hq, mul_pow, Finset.prod_mul_distrib, map_prod,
        map_pow]
    refine ⟨a * (∏ i, q i ^ m i).coeff n, bc * ∏ i, b i ^ m i, ?_, ?_, ?_⟩
    · rw [map_mul, map_prod]
      exact mul_ne_zero hpbc (Finset.prod_ne_zero_iff.2 fun i _ => by rw [map_pow]; exact pow_ne_zero _ (hpb i))
    · have e1 := Polynomial.ext_iff.1 hPq n
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at e1
      rw [hP, Polynomial.coeff_C_mul, map_mul, e1, map_mul]
      have hjbc : j bc ≠ 0 := (map_ne_zero_iff j hj).2 hbc0
      simp only [← hjdef]
      field_simp
    · have e2 : (∏ i, φ (q i) ^ m i).coeff n = ev ((∏ i, q i ^ m i).coeff n) := by
        rw [show (∏ i, φ (q i) ^ m i) = φ (∏ i, q i ^ m i) by simp only [map_prod, map_pow]]
        simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      rw [Polynomial.coeff_C_mul, e2, map_mul, map_mul, map_prod]
      simp only [map_pow, k, ← hev]
      have : ∏ i, ev (b i) ^ m i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hpb i)
      field_simp
  · -- each `Q i` specializes
    intro i n
    refine ⟨(q i).coeff n, b i, hpb i, ?_, ?_⟩
    · have e1 := Polynomial.ext_iff.1 (hq i) n
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at e1
      rw [e1, mul_comm]
    · rw [Polynomial.coeff_C_mul]
      simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      simp only [← hev]
      field_simp [hpb i]
  · intro i
    exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero (hpb i))) (hφq0 i)
  · -- multiplicities
    intro i r hr
    have hr' : (φ (q i)).IsRoot r := by
      rw [IsRoot, eval_mul, eval_C] at hr
      exact (mul_eq_zero.1 hr).resolve_left (inv_ne_zero (hpb i))
    have hsepp : (φ S).Separable := by
      rw [separable_def']
      have h := congrArg φ hbez
      simp only [map_add, map_mul, φ, Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.derivative_map] at h
      refine ⟨C (ev δ)⁻¹ * (C (ev bB) * qA.map ev), C (ev δ)⁻¹ * (C (ev bA) * qB.map ev), ?_⟩
      have : C (ev δ)⁻¹ * C (ev δ) = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hpδ, C_1]
      rw [← this, ← h]; simp only [φ, Polynomial.coe_mapRingHom]; ring
    have hφS : φ S = ∏ i, φ (q i) := map_prod φ _ _
    have hsum := rootMult_Cprod 1 one_ne_zero (fun i => φ (q i)) hφq0 (fun _ => 1) r
    simp only [pow_one, C_1, one_mul] at hsum
    have hle := rootMultiplicity_le_one_of_separable hsepp r
    rw [hφS, hsum] at hle
    have hpos : 0 < (φ (q i)).rootMultiplicity r := (rootMultiplicity_pos (hφq0 i)).2 hr'
    have hone : ∀ i', (φ (q i')).rootMultiplicity r = if i' = i then 1 else 0 := by
      intro i'
      have hsplit := Finset.add_sum_erase Finset.univ (fun i' => (φ (q i')).rootMultiplicity r) (Finset.mem_univ i)
      by_cases h : i' = i
      · subst h; rw [if_pos rfl]; omega
      · rw [if_neg h]
        have hmem : i' ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
        have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem (f := fun i' => (φ (q i')).rootMultiplicity r)
        omega
    rw [rootMult_Cprod k hk (fun i => φ (q i)) hφq0 m r]
    simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **transfer to generic complex points, one factor**: `P = c Q^e W` over `𝕂` with `Q` separable and coprime to `W`;
off a nonzero polynomial `D`, every root of `Q_p` has multiplicity `e` in `P_p` -/
theorem specTransfer1 (P Q W : 𝕂[X]) (c : 𝕂) (e : ℕ) (hP : P = C c * Q ^ e * W) (hc : c ≠ 0) (hQ : Q ≠ 0)
    (hW : W ≠ 0) (hsep : Q.Separable) (hcop : IsCoprime Q W) :
    ∃ D : R, D ≠ 0 ∧ ∀ p : σ → ℂ, MvPolynomial.eval p D ≠ 0 → ∃ (Pp Qp : ℂ[X]),
      PolyAt p P Pp ∧ PolyAt p Q Qp ∧ Qp ≠ 0 ∧ ∀ r, Qp.IsRoot r → Pp.rootMultiplicity r = e := by
  classical
  obtain ⟨bQ, hbQ, q, hq⟩ := clear_denom Q
  obtain ⟨bW, hbW, w, hw⟩ := clear_denom W
  obtain ⟨a, bc, hbc, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have hbc0 : bc ≠ 0 := nonZeroDivisors.ne_zero hbc
  have ha0 : a ≠ 0 := by rintro rfl; exact hc (by simp)
  obtain ⟨A, B, hAB⟩ := (separable_def' _).1 hsep
  obtain ⟨A2, B2, hAB2⟩ := hcop
  obtain ⟨bA, hbA, qA, hqA⟩ := clear_denom A
  obtain ⟨bB, hbB, qB, hqB⟩ := clear_denom B
  obtain ⟨bA2, hbA2, qA2, hqA2⟩ := clear_denom A2
  obtain ⟨bB2, hbB2, qB2, hqB2⟩ := clear_denom B2
  set j := algebraMap R 𝕂 with hjdef
  have hj : Function.Injective j := IsFractionRing.injective R 𝕂
  have hq' : (derivative q).map j = C (j bQ) * derivative Q := by
    rw [← Polynomial.derivative_map, hq, derivative_C_mul]
  set δ : R := bA * bB * bQ
  have hδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero hbA hbB) hbQ
  have hbez : C bB * qA * q + C bA * qB * derivative q = C δ := by
    apply Polynomial.map_injective j hj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hqA, hqB, hq, hq', δ, map_mul]
    linear_combination (C (j bA) * C (j bB) * C (j bQ)) * hAB
  set δ2 : R := bA2 * bB2 * bQ * bW
  have hδ2 : δ2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hbA2 hbB2) hbQ) hbW
  have hbez2 : C (bB2 * bW) * qA2 * q + C (bA2 * bQ) * qB2 * w = C δ2 := by
    apply Polynomial.map_injective j hj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hqA2, hqB2, hq, hw, δ2, map_mul]
    linear_combination (C (j bA2) * C (j bB2) * C (j bQ) * C (j bW)) * hAB2
  have hq0 : q ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hq
    exact (mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff j hj).2 hbQ)) hQ) hq.symm
  have hw0 : w ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hw
    exact (mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff j hj).2 hbW)) hW) hw.symm
  set D : R := a * bc * bQ * bW * q.leadingCoeff * w.leadingCoeff * δ * δ2
  have hD : D ≠ 0 := by
    simp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hbc0)
      hbQ) hbW) (leadingCoeff_ne_zero.2 hq0)) (leadingCoeff_ne_zero.2 hw0)) hδ) hδ2
  refine ⟨D, hD, fun p hp => ?_⟩
  set ev := MvPolynomial.eval p with hev
  simp only [D, map_mul] at hp
  have hpa : ev a ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpbc : ev bc ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpbQ : ev bQ ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpbW : ev bW ≠ 0 := fun h => hp (by rw [h]; ring)
  have hplq : ev q.leadingCoeff ≠ 0 := fun h => hp (by rw [h]; ring)
  have hplw : ev w.leadingCoeff ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpδ : ev δ ≠ 0 := fun h => hp (by rw [h]; ring)
  have hpδ2 : ev δ2 ≠ 0 := fun h => hp (by rw [h]; ring)
  set φ : R[X] →+* ℂ[X] := Polynomial.mapRingHom ev
  have hφ0 : ∀ f : R[X], ev f.leadingCoeff ≠ 0 → φ f ≠ 0 := fun f hf h => by
    have := Polynomial.ext_iff.1 h f.natDegree
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hf this
  have hφq0 := hφ0 q hplq
  have hφw0 := hφ0 w hplw
  set k : ℂ := ev a / (ev bc * ev bQ ^ e * ev bW)
  have hk : k ≠ 0 := div_ne_zero hpa (mul_ne_zero (mul_ne_zero hpbc (pow_ne_zero _ hpbQ)) hpbW)
  refine ⟨C k * φ q ^ e * φ w, C (ev bQ)⁻¹ * φ q, ?_, ?_, ?_, ?_⟩
  · intro n
    have hPq : (q ^ e * w).map j = C (j (bQ ^ e * bW)) * (Q ^ e * W) := by
      simp only [Polynomial.map_mul, Polynomial.map_pow, hq, hw, map_mul, map_pow, C_pow]; ring
    refine ⟨a * (q ^ e * w).coeff n, bc * (bQ ^ e * bW), ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero hpbc (mul_ne_zero (pow_ne_zero _ hpbQ) hpbW)
    · have e1 := Polynomial.ext_iff.1 hPq n
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at e1
      rw [hP, mul_assoc, Polynomial.coeff_C_mul, map_mul, e1, map_mul]
      have hjbc : j bc ≠ 0 := (map_ne_zero_iff j hj).2 hbc0
      simp only [← hjdef]
      field_simp
      simp only [map_mul, map_pow]
      ring
    · have e2 : (φ q ^ e * φ w).coeff n = ev ((q ^ e * w).coeff n) := by
        rw [show φ q ^ e * φ w = φ (q ^ e * w) by simp only [map_mul, map_pow]]
        simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      rw [mul_assoc, Polynomial.coeff_C_mul, e2, map_mul, map_mul, map_mul, map_pow]
      simp only [k, ← hev]
      field_simp
  · intro n
    refine ⟨q.coeff n, bQ, hpbQ, ?_, ?_⟩
    · have e1 := Polynomial.ext_iff.1 hq n
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at e1
      rw [e1, mul_comm]
    · rw [Polynomial.coeff_C_mul]
      simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, ← hev]
      field_simp [hpbQ]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero hpbQ)) hφq0
  · intro r hr
    have hr' : (φ q).IsRoot r := by
      rw [IsRoot, eval_mul, eval_C] at hr
      exact (mul_eq_zero.1 hr).resolve_left (inv_ne_zero hpbQ)
    have hsepp : (φ q).Separable := by
      rw [separable_def']
      have h := congrArg φ hbez
      simp only [map_add, map_mul, φ, Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.derivative_map] at h
      refine ⟨C (ev δ)⁻¹ * (C (ev bB) * qA.map ev), C (ev δ)⁻¹ * (C (ev bA) * qB.map ev), ?_⟩
      have : C (ev δ)⁻¹ * C (ev δ) = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hpδ, C_1]
      rw [← this, ← h]; simp only [φ, Polynomial.coe_mapRingHom]; ring
    have hwr : ¬ (φ w).IsRoot r := by
      intro hw'
      have h := congrArg (fun f => Polynomial.eval r (φ f)) hbez2
      simp only [map_add, map_mul, eval_add, eval_mul, φ, Polynomial.coe_mapRingHom, Polynomial.map_C, eval_C] at h
      rw [IsRoot.def] at hr' hw'
      simp only [φ, Polynomial.coe_mapRingHom] at hr' hw'
      rw [hr', hw'] at h
      simp at h
      exact hpδ2 h.symm
    have h1 : (φ q).rootMultiplicity r = 1 :=
      le_antisymm (rootMultiplicity_le_one_of_separable hsepp r) ((rootMultiplicity_pos hφq0).2 hr')
    have h0 : (φ w).rootMultiplicity r = 0 := rootMultiplicity_eq_zero hwr
    have hpow : (φ q ^ e).rootMultiplicity r = e * (φ q).rootMultiplicity r := by
      rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hk) (pow_ne_zero _ hφq0)) hφw0),
      rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hk) (pow_ne_zero _ hφq0)), rootMultiplicity_C,
      hpow, h1, h0]
    ring

end S3.M17
