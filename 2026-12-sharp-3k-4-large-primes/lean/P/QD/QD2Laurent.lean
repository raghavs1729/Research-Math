import P.QD.QD2Spec

/-!
# QD/QD2Laurent — Laurent elements of `ℂ(T, x)` and the section in the variables `x`

For the reduction of `QuarterSectionNormInput` to Q29 (sections given by coefficients `c a u ∈ ℂ[p]`,
`Y_a = Σ_u c a u (p(T,x)) T^u`, `p = (Gᵗ)⁻¹ x`): an element `e` of `ℂ(T,x)` is *Laurent* if `T^M e` is a polynomial for
some `M`. Laurent elements form a subring containing `T⁻¹`; the entries of `G`, its adjugate and its determinant are
Laurent; so `det(G)^C · c(p(T,x))` is Laurent when `deg c ≤ C` (`laurent_pOfX_mul`), and `T^M (det G)^C Y_a` is a
polynomial representative of the section (`exists_poly_rep`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kf" => Kzx m₁ m₂ m₃

/-- `e ∈ ℂ(T,x)` is a Laurent polynomial in `T` with polynomial coefficients in `x` -/
def IsLaurentElt (e : Kf) : Prop := ∃ M : ℕ, ∃ f : 𝒜, (Trio.varT : Kf) ^ M * e = algebraMap 𝒜 Kf f

theorem varT_ne_zero : (Trio.varT : Kf) ≠ 0 := by
  rw [Trio.varT, genPt]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero _)

theorem isLaurentElt_algebraMap (f : 𝒜) : IsLaurentElt (algebraMap 𝒜 Kf f) := ⟨0, f, by rw [pow_zero, one_mul]⟩

theorem isLaurentElt_add {e e' : Kf} (h : IsLaurentElt e) (h' : IsLaurentElt e') : IsLaurentElt (e + e') := by
  obtain ⟨M, f, hf⟩ := h
  obtain ⟨M', f', hf'⟩ := h'
  refine ⟨M + M', X none ^ M' * f + X none ^ M * f', ?_⟩
  have hT : (Trio.varT : Kf) = algebraMap 𝒜 Kf (X none) := rfl
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hT, mul_add, pow_add]
  calc Trio.varT ^ M * Trio.varT ^ M' * e + Trio.varT ^ M * Trio.varT ^ M' * e'
      = Trio.varT ^ M' * (Trio.varT ^ M * e) + Trio.varT ^ M * (Trio.varT ^ M' * e') := by ring
    _ = _ := by rw [hf, hf']

theorem isLaurentElt_mul {e e' : Kf} (h : IsLaurentElt e) (h' : IsLaurentElt e') : IsLaurentElt (e * e') := by
  obtain ⟨M, f, hf⟩ := h
  obtain ⟨M', f', hf'⟩ := h'
  refine ⟨M + M', f * f', ?_⟩
  rw [map_mul, ← hf, ← hf', pow_add]
  ring

theorem isLaurentElt_neg {e : Kf} (h : IsLaurentElt e) : IsLaurentElt (-e) := by
  obtain ⟨M, f, hf⟩ := h
  exact ⟨M, -f, by rw [map_neg, ← hf, mul_neg]⟩

theorem isLaurentElt_sum {ι : Type*} (s : Finset ι) {e : ι → Kf} (h : ∀ i ∈ s, IsLaurentElt (e i)) :
    IsLaurentElt (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurentElt_algebraMap (0 : 𝒜)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isLaurentElt_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isLaurentElt_prod {ι : Type*} (s : Finset ι) {e : ι → Kf} (h : ∀ i ∈ s, IsLaurentElt (e i)) :
    IsLaurentElt (∏ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurentElt_algebraMap (1 : 𝒜)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isLaurentElt_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isLaurentElt_zpow (u : ℤ) : IsLaurentElt ((Trio.varT : Kf) ^ u) := by
  rcases le_or_gt 0 u with hu | hu
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu
    exact ⟨0, X none ^ n, by rw [pow_zero, one_mul, zpow_natCast, map_pow]; rfl⟩
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (le_of_lt hu)
    refine ⟨n, 1, ?_⟩
    rw [hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ varT_ne_zero), map_one]

theorem isLaurentElt_const (c : ℂ) : IsLaurentElt (algebraMap ℂ Kf c) := by
  rw [IsScalarTower.algebraMap_apply ℂ 𝒜 Kf]; exact isLaurentElt_algebraMap _

/-- the entries of `G(T)` are Laurent -/
theorem isLaurentElt_Gmat (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
    (a' a : Idx m₁ m₂ m₃) : IsLaurentElt (T.Gmat Q closed a' a) := by
  simp only [Trio.Gmat]
  split_ifs
  · exact isLaurentElt_sum _ fun u _ => isLaurentElt_mul (isLaurentElt_const _) (isLaurentElt_zpow u)
  · exact isLaurentElt_algebraMap 0 |>.elim fun M ⟨f, hf⟩ => ⟨M, f, by rw [← hf]; simp⟩

/-- determinants and adjugates of Laurent matrices are Laurent -/
theorem isLaurentElt_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Kf)
    (h : ∀ i j, IsLaurentElt (M i j)) : IsLaurentElt M.det := by
  rw [Matrix.det_apply]
  refine isLaurentElt_sum _ fun σ _ => ?_
  rw [Units.smul_def]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs]; simp only [Units.val_one, one_smul]; exact isLaurentElt_prod _ fun i _ => h _ _
  · rw [hs]; simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact isLaurentElt_neg (isLaurentElt_prod _ fun i _ => h _ _)

theorem isLaurentElt_adjugate {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Kf)
    (h : ∀ i j, IsLaurentElt (M i j)) (i j : n) : IsLaurentElt (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine isLaurentElt_det _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · simpa using isLaurentElt_algebraMap (1 : 𝒜)
    · simpa using isLaurentElt_algebraMap (0 : 𝒜)
  · exact h _ _

theorem isLaurentElt_varX (a : Idx m₁ m₂ m₃) : IsLaurentElt (Trio.varX a : Kf) :=
  isLaurentElt_algebraMap (X (some a))

/-- `det(Gᵗ) · p(T,x)` is Laurent -/
theorem isLaurentElt_det_mul_pOfX (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
    (a : Idx m₁ m₂ m₃) :
    IsLaurentElt ((T.Gmat Q closed).transpose.det * T.pOfX Q closed a) := by
  classical
  set M := (T.Gmat Q closed).transpose
  have hM : ∀ i j, IsLaurentElt (M i j) := fun i j => isLaurentElt_Gmat T Q closed j i
  by_cases hd : M.det = 0
  · rw [hd, zero_mul]; exact isLaurentElt_algebraMap 0 |>.elim fun K ⟨f, hf⟩ => ⟨K, f, by rw [← hf]; simp⟩
  · have : M.det * T.pOfX Q closed a = (M.adjugate.mulVec Trio.varX) a := by
      simp only [Trio.pOfX, M, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    rw [this]
    simp only [Matrix.mulVec, dotProduct]
    exact isLaurentElt_sum _ fun b _ => isLaurentElt_mul (isLaurentElt_adjugate M hM a b) (isLaurentElt_varX b)

/-- `det(Gᵗ)^C · c(p(T,x))` is Laurent when `deg c ≤ C` -/
theorem isLaurentElt_det_pow_mul_aeval (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
    {C : ℕ} (c : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hc : c.totalDegree ≤ C) :
    IsLaurentElt ((T.Gmat Q closed).transpose.det ^ C * aeval (T.pOfX Q closed) c) := by
  classical
  set δ := (T.Gmat Q closed).transpose.det
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine isLaurentElt_sum _ fun d hd => ?_
  have hdeg : ∑ i, d i ≤ C := by
    refine le_trans ?_ hc
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have e1 : δ ^ C * (algebraMap ℂ Kf (c.coeff d) * ∏ i, T.pOfX Q closed i ^ d i) =
      algebraMap ℂ Kf (c.coeff d) * δ ^ (C - ∑ i, d i) * ∏ i, (δ * T.pOfX Q closed i) ^ d i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow δ (T.pOfX Q closed i) (d i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    calc δ ^ C * (algebraMap ℂ Kf (c.coeff d) * ∏ i, T.pOfX Q closed i ^ d i)
        = algebraMap ℂ Kf (c.coeff d) * (δ ^ (C - ∑ i, d i) * δ ^ (∑ i, d i)) *
            ∏ i, T.pOfX Q closed i ^ d i := by
          rw [← pow_add, Nat.sub_add_cancel hdeg]; ring
      _ = _ := by ring
  rw [e1]
  refine isLaurentElt_mul (isLaurentElt_mul (isLaurentElt_const _) ?_) (isLaurentElt_prod _ fun i _ => ?_)
  · exact isLaurentElt_det _ (fun i j => isLaurentElt_Gmat T Q closed j i) |>.elim fun K ⟨f, hf⟩ =>
      ⟨K * (C - ∑ i, d i), f ^ (C - ∑ i, d i), by rw [map_pow, ← hf, mul_pow, pow_mul]; rfl⟩
  · obtain ⟨K, f, hf⟩ := isLaurentElt_det_mul_pOfX T Q closed i
    exact ⟨K * d i, f ^ d i, by rw [map_pow, ← hf, mul_pow, mul_pow, pow_mul, mul_pow]⟩

/-- **a polynomial representative of a section** `Y_a = Σ_{u ∈ [lo, hi]} c a u (p(T,x)) T^u` with `deg c ≤ C`:
`T^M det(Gᵗ)^C Y_a` is a polynomial in `(T, x)` -/
theorem exists_poly_rep (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) {C : ℕ} (hc : ∀ a u, (c a u).totalDegree ≤ C)
    (a : Idx m₁ m₂ m₃) :
    IsLaurentElt ((T.Gmat Q (fun _ => true)).transpose.det ^ C * fieldXRange T Q lo hi c a) := by
  rw [fieldXRange, Finset.mul_sum]
  refine isLaurentElt_sum _ fun u _ => ?_
  rw [← mul_assoc]
  exact isLaurentElt_mul (isLaurentElt_det_pow_mul_aeval T Q _ (c a u) (hc a u)) (isLaurentElt_zpow u)

end Circle.QD2
