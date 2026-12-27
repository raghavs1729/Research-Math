import P.Mono.SimpleHermite

/-!
# Mono/SimpleFamily — the affine family `W = {X(t₀) = v, P'(t₀) = 0}` of the simple tangency

w2-a89.tex, proof of the focal roots lemma, "Monodromy": "fix `(t,v) ∈ Z` with `d_x f_Q(t,v) ≠ 0` and
impose `X(t) = v`, `P'(t) = 0` (an affine linear system)". Parametrization over `ℂ[ξ]`, list `l`:
`X_b = v_b e₀ + w_b e₁ + (T − t₀)^2 Y_b`, with `e₀, e₁` the Hermite basis at `t₀` on the digits
`lo+1, lo+2`, `Y_b` generic on the digits `[lo, hi − 2]`, `w_b = ξ_{b, hi}` free for `b ≠ a` and `w_a` solving
`P'(t₀) = 0` (`∂_{x_a} f(t₀^Q, v) ≠ 0`). The substitution `ψ` of the coefficients sends the generic
`X_b = Σ_{u ∈ [lo, hi]} ξ_{b,u} T^u` to this family.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- the data of the simple tangency -/
structure SD (m₁ m₂ m₃ : ℕ) where
  Q : ℕ
  l : Fin 3
  f : MvPolynomial (ZX m₁ m₂ m₃) ℂ
  lo : Idx m₁ m₂ m₃ → ℤ
  hi : Idx m₁ m₂ m₃ → ℤ
  t₀ : ℂ
  v : Idx m₁ m₂ m₃ → ℂ
  a : Idx m₁ m₂ m₃

namespace SD

variable (D : SD m₁ m₂ m₃)

/-- the point `(t₀^Q, v)` -/
def pt : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o (D.t₀ ^ D.Q) D.v

/-- `∂_o f` at the point -/
def cf (o : ZX m₁ m₂ m₃) : ℂ := MvPolynomial.eval D.pt (MvPolynomial.pderiv o D.f)

/-- the derivative values `w_b = X_b'(t₀)` -/
def w (b : Idx m₁ m₂ m₃) : Rξ m₁ m₂ m₃ :=
  if b = D.a then
    MvPolynomial.C (-(D.cf none * ((D.Q : ℂ) * D.t₀ ^ (D.Q - 1))) / D.cf (some D.a)) -
      ∑ b' ∈ univ.filter (fun b' => listOf b' = D.l ∧ b' ≠ D.a),
        MvPolynomial.C (D.cf (some b') / D.cf (some D.a)) * MvPolynomial.X (b', D.hi b')
  else MvPolynomial.X (b, D.hi b)

/-- the window of the free part `Y_b` -/
def lo' (b : Idx m₁ m₂ m₃) : ℤ := if listOf b = D.l then D.lo b else 1

def hi' (b : Idx m₁ m₂ m₃) : ℤ := if listOf b = D.l then D.hi b - 2 else 0

/-- the Hermite digit `n_b = lo b + 1` -/
def n (b : Idx m₁ m₂ m₃) : ℕ := (D.lo b + 1).toNat

/-- the fixed part `v_b e₀ + w_b e₁` -/
def A (b : Idx m₁ m₂ m₃) : (Rξ m₁ m₂ m₃)[X] :=
  if listOf b = D.l then
    C (MvPolynomial.C (D.v b)) * (herm0 D.t₀ (D.n b)).map MvPolynomial.C +
      C (D.w b) * (herm1 D.t₀ (D.n b)).map MvPolynomial.C
  else 0

/-- `(T − t₀)` -/
abbrev Tt : (Rξ m₁ m₂ m₃)[X] := X - C (MvPolynomial.C D.t₀)

/-- the family `X_b = A_b + (T − t₀)^2 Y_b` -/
def XW (b : Idx m₁ m₂ m₃) : (Rξ m₁ m₂ m₃)[X] := D.A b + D.Tt ^ 2 * S5.genX D.lo' D.hi' b

/-- the substitution of the coefficients -/
def ψ : Rξ m₁ m₂ m₃ →ₐ[ℂ] Rξ m₁ m₂ m₃ :=
  MvPolynomial.aeval fun p => if listOf p.1 = D.l ∧ p.2 ∈ Icc (D.lo p.1) (D.hi p.1) then
    (D.XW p.1).coeff p.2.toNat else 0

/-- `f(T^Q, X_W(T))` -/
def FW : (Rξ m₁ m₂ m₃)[X] := aevalQ D.Q D.XW D.f

/-- the hypotheses -/
structure Good : Prop where
  ht : D.t₀ ≠ 0
  hwin : ∀ b, listOf b = D.l → 0 ≤ D.lo b ∧ D.lo b + 3 ≤ D.hi b
  hv : ∀ b, listOf b ≠ D.l → D.v b = 0
  hla : listOf D.a = D.l
  hf0 : MvPolynomial.eval D.pt D.f = 0
  hca : D.cf (some D.a) ≠ 0

end SD

/-- a polynomial supported on the digits `[lo, hi]` -/
theorem eq_sum_Icc {R : Type*} [CommSemiring R] (p : R[X]) (lo hi : ℤ) (h0 : 0 ≤ lo) (h1 : lo ≤ hi)
    (hdeg : p.natDegree ≤ hi.toNat) (hdvd : X ^ lo.toNat ∣ p) :
    p = ∑ u ∈ Icc lo hi, C (p.coeff u.toNat) * X ^ u.toNat := by
  have e1 : ∑ u ∈ Icc lo hi, C (p.coeff u.toNat) * X ^ u.toNat =
      ∑ k ∈ Icc lo.toNat hi.toNat, C (p.coeff k) * X ^ k := by
    refine Finset.sum_nbij' (fun u => u.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [mem_Icc] at hu ⊢
      omega
    · intro k hk
      simp only [mem_Icc] at hk ⊢
      omega
    · intro u hu
      simp only [mem_Icc] at hu
      omega
    · intro k _
      simp
    · intro u _; rfl
  rw [e1]
  ext k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · simp only [mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk | hk
    · exact (X_pow_dvd_iff.mp hdvd) k hk
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)

namespace SD

variable {D : SD m₁ m₂ m₃}

theorem lo'_of (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) : D.lo' b = D.lo b := by simp [lo', hb]
theorem hi'_of (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) : D.hi' b = D.hi b - 2 := by simp [hi', hb]

theorem genX'_off (b : Idx m₁ m₂ m₃) (hb : listOf b ≠ D.l) : S5.genX D.lo' D.hi' b = 0 := by
  rw [S5.genX, Finset.Icc_eq_empty (by simp [lo', hi', hb]), Finset.sum_empty]

theorem XW_off (b : Idx m₁ m₂ m₃) (hb : listOf b ≠ D.l) : D.XW b = 0 := by
  rw [XW, genX'_off b hb, A, if_neg hb]; ring

theorem natDegree_map_C_le' (c : Rξ m₁ m₂ m₃) (p : ℂ[X]) :
    (C c * p.map (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃)).natDegree ≤ p.natDegree :=
  (natDegree_C_mul_le _ _).trans (natDegree_map_le)

theorem natDegree_A_le (b : Idx m₁ m₂ m₃) : (D.A b).natDegree ≤ D.n b + 1 := by
  unfold A
  split_ifs
  · exact (natDegree_add_le _ _).trans (max_le ((natDegree_map_C_le' _ _).trans (herm0_natDegree_le _))
      ((natDegree_map_C_le' _ _).trans (herm1_natDegree_le _)))
  · simp

theorem X_pow_dvd_A (b : Idx m₁ m₂ m₃) : X ^ D.n b ∣ D.A b := by
  unfold A
  split_ifs
  · refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
    · have := Polynomial.map_dvd (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃) (X_pow_dvd_herm0 (t₀ := D.t₀) (D.n b))
      simpa using this
    · have := Polynomial.map_dvd (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃) (X_pow_dvd_herm1 (t₀ := D.t₀) (D.n b))
      simpa using this
  · exact dvd_zero _

theorem natDegree_Tt_sq : (D.Tt ^ 2).natDegree = 2 := by
  rw [natDegree_pow, natDegree_X_sub_C]

theorem coeff_Tt_sq_two : (D.Tt ^ 2).coeff 2 = 1 := by
  have h := (monic_X_sub_C (MvPolynomial.C D.t₀ : Rξ m₁ m₂ m₃)).pow 2
  have := h.coeff_natDegree
  rwa [natDegree_Tt_sq] at this

theorem coeff_Tt_sq_zero : (D.Tt ^ 2).coeff 0 = MvPolynomial.C (D.t₀ ^ 2) := by
  rw [coeff_zero_eq_eval_zero]
  simp

variable (hD : D.Good)
include hD

theorem natDegree_XW_le (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) :
    (D.XW b).natDegree ≤ (D.hi b).toNat := by
  obtain ⟨h0, h3⟩ := hD.hwin b hb
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_A_le b).trans ?_) ?_)
  · simp only [n]; omega
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_Tt_sq]
    have := natDegree_gX_le D.lo' D.hi' b
    rw [hi'_of b hb] at this
    omega

theorem coeff_XW_hi (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) :
    (D.XW b).coeff (D.hi b).toNat = MvPolynomial.X (b, D.hi b - 2) := by
  obtain ⟨h0, h3⟩ := hD.hwin b hb
  rw [XW, coeff_add, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_A_le b)
    (by simp only [n]; omega)), zero_add]
  have e : (D.hi b).toNat = 2 + (D.hi' b).toNat := by rw [hi'_of b hb]; omega
  rw [e, coeff_mul_of_le (le_of_eq natDegree_Tt_sq) (natDegree_gX_le _ _ _), coeff_Tt_sq_two, one_mul,
    coeff_gX _ _ b _ (by rw [lo'_of b hb]; exact h0)
      (by rw [mem_Icc, lo'_of b hb, hi'_of b hb]; omega), hi'_of b hb]

theorem X_pow_dvd_XW (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) : X ^ (D.lo b).toNat ∣ D.XW b := by
  obtain ⟨h0, h3⟩ := hD.hwin b hb
  refine dvd_add ((pow_dvd_pow X (by simp only [n]; omega)).trans (X_pow_dvd_A b)) ?_
  have := X_pow_dvd_gX D.lo' D.hi' b
  rw [lo'_of b hb] at this
  exact dvd_mul_of_dvd_right this _

theorem coeff_XW_lo (b : Idx m₁ m₂ m₃) (hb : listOf b = D.l) :
    (D.XW b).coeff (D.lo b).toNat = MvPolynomial.C (D.t₀ ^ 2) * MvPolynomial.X (b, D.lo b) := by
  obtain ⟨h0, h3⟩ := hD.hwin b hb
  have hn : (D.lo b).toNat < D.n b := by simp only [n]; omega
  rw [XW, coeff_add, (X_pow_dvd_iff.mp (X_pow_dvd_A b)) _ hn, zero_add]
  have := X_pow_dvd_gX D.lo' D.hi' b
  rw [lo'_of b hb] at this
  obtain ⟨G, hG⟩ := this
  have hG0 : G.coeff 0 = MvPolynomial.X (b, D.lo b) := by
    have := coeff_gX D.lo' D.hi' b (D.lo b) (by rw [lo'_of b hb]; exact h0)
      (by rw [mem_Icc, lo'_of b hb, hi'_of b hb]; omega)
    rwa [hG, coeff_X_pow_mul_self] at this
  rw [hG, mul_left_comm, coeff_X_pow_mul_self, mul_coeff_zero, coeff_Tt_sq_zero, hG0]

/-- `ψ` sends the generic digit family to `X_W` -/
theorem map_ψ_genX (b : Idx m₁ m₂ m₃) : (S5.genX D.lo D.hi b).map D.ψ = D.XW b := by
  by_cases hb : listOf b = D.l
  · obtain ⟨h0, h3⟩ := hD.hwin b hb
    rw [eq_sum_Icc (D.XW b) (D.lo b) (D.hi b) h0 (by omega) (natDegree_XW_le hD b hb)
      (X_pow_dvd_XW hD b hb), S5.genX, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    simp only [ψ, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    rw [if_pos ⟨hb, hu⟩]
  · rw [XW_off b hb, S5.genX, Polynomial.map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, ψ, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
      hb, false_and, if_false, map_zero, zero_mul]

end SD

end Circle.Mono
