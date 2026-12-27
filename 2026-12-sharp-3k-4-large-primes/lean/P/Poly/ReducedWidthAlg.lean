import P.Poly.Euler

/-!
# B5.1, algebraic identities

The identities of reducedwidth.md l.36–58 and l.86–92, in the polynomial model
`A = k[w][x] = MvPolynomial (Option V) k` (`none` is `w`), with the specialization `atOne : w ↦ 1`.

* `derivation_prod_pow` — logarithmic derivative of a product of powers, without denominators;
* `atOne_pderiv` — specialization commutes with `∂/∂x_v`;
* `mul_theta_B` — `D(1) θ_v B = B Λ_v` (`B = C ∏ D_j(1)^{m_j}`, `Λ_v` the logarithmic derivative);
* `atOne_Gs` — `G_v(1, x) = E` with `G_v = D ∂_v F − F L_v`, `E = D(1) B`;
* `theta_E` — identity (3): `D(1) θ_v E = E (θ_v D(1) + Λ_v)`;
* `sum_X_mul_Gs` — Euler: `Σ_v x_v G_v = F D`.
-/

open MvPolynomial

namespace CirclePlan.Poly.ReducedWidth

/-- Logarithmic derivative of `∏ f_j^{n_j}`, multiplied by `∏ f_j`. -/
theorem derivation_prod_pow {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (δ : Derivation k S S) {J : Type*} [DecidableEq J] (s : Finset J) (f : J → S) (n : J → ℕ) :
    δ (∏ j ∈ s, f j ^ n j) * ∏ j ∈ s, f j =
      (∏ j ∈ s, f j ^ n j) * ∑ j ∈ s, (n j : S) * (∏ i ∈ s.erase j, f i) * δ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha, Derivation.leibniz, Derivation.leibniz_pow]
    have hs : ∀ j ∈ s, ∏ i ∈ (insert a s).erase j, f i = f a * ∏ i ∈ s.erase j, f i := by
      intro j hj
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hj), Finset.prod_insert
        (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_congr rfl fun j hj => by rw [hs j hj]]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (n a) with h0 | hpos
    · rw [h0]; simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, one_mul]
      have : ∀ j ∈ s, (n j : S) * (f a * ∏ i ∈ s.erase j, f i) * δ (f j) =
          f a * ((n j : S) * (∏ i ∈ s.erase j, f i) * δ (f j)) := fun j _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      linear_combination f a * ih
    · have hp : f a ^ n a = f a ^ (n a - 1) * f a := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      have : ∀ j ∈ s, (n j : S) * (f a * ∏ i ∈ s.erase j, f i) * δ (f j) =
          f a * ((n j : S) * (∏ i ∈ s.erase j, f i) * δ (f j)) := fun j _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hp]
      linear_combination f a ^ (n a - 1) * f a * f a * ih

variable {k V : Type*} [Field k]

/-- specialization `w = 1` -/
noncomputable def atOne : MvPolynomial (Option V) k →ₐ[k] MvPolynomial V k :=
  aeval fun o => o.elim 1 X

@[simp] theorem atOne_X_none : atOne (X none : MvPolynomial (Option V) k) = 1 := by
  simp [atOne]

@[simp] theorem atOne_X_some (v : V) : atOne (X (some v) : MvPolynomial (Option V) k) = X v := by
  simp [atOne]

theorem atOne_pderiv (v : V) (P : MvPolynomial (Option V) k) :
    atOne (pderiv (some v) P) = pderiv v (atOne P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [atOne]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hp]
    congr 1
    rcases o with _ | w
    · simp
    · simp only [pderiv_X, atOne_X_some]
      by_cases h : v = w
      · subst h; simp
      · rw [Pi.single_eq_of_ne (by simpa using Ne.symm h), Pi.single_eq_of_ne (Ne.symm h)]
        simp

/-- the Euler operator `θ_v = x_v ∂_v` as a derivation -/
noncomputable def theta (v : V) : Derivation k (MvPolynomial V k) (MvPolynomial V k) :=
  (X v : MvPolynomial V k) • pderiv v

theorem theta_apply (v : V) (P : MvPolynomial V k) : theta v P = X v * pderiv v P := rfl

section Identities

variable {J : Type*} [Fintype J] [DecidableEq J]
  (F : MvPolynomial (Option V) k) (D : J → MvPolynomial (Option V) k) (m : J → ℤ)

/-- `Λ_v = Σ_j m_j (∏_{i ≠ j} D_i(1)) θ_v D_j(1)` -/
noncomputable def Lam (v : V) : MvPolynomial V k :=
  ∑ j, (m j : MvPolynomial V k) * (∏ i ∈ Finset.univ.erase j, atOne (D i)) * theta v (atOne (D j))

/-- `L_v = Σ_j m_j (∏_{i ≠ j} D_i) ∂_v D_j` -/
noncomputable def Ls (v : V) : MvPolynomial (Option V) k :=
  ∑ j, (m j : MvPolynomial (Option V) k) * (∏ i ∈ Finset.univ.erase j, D i) * pderiv (some v) (D j)

/-- `G_v = D ∂_v F − F L_v` -/
noncomputable def Gs (v : V) : MvPolynomial (Option V) k :=
  (∏ j, D j) * pderiv (some v) F - F * Ls D m v

theorem X_mul_atOne_Ls (v : V) : X v * atOne (Ls D m v) = Lam D m v := by
  simp only [Ls, Lam, map_sum, map_mul, map_intCast, atOne_pderiv, map_prod, Finset.mul_sum,
    theta_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mul_theta_B (B : MvPolynomial V k) (C0 : k) (hD1 : ∀ j, atOne (D j) ≠ 0)
    (hBD : B * ∏ j, atOne (D j) ^ (-m j).toNat = C C0 * ∏ j, atOne (D j) ^ (m j).toNat)
    (v : V) : (∏ j, atOne (D j)) * theta v B = B * Lam D m v := by
  set δ := theta (k := k) v
  set Nn := ∏ j, atOne (D j) ^ (-m j).toNat
  set Np := ∏ j, atOne (D j) ^ (m j).toNat
  set P := ∏ j, atOne (D j)
  have h1 := congrArg δ hBD
  have hC : δ (C C0) = 0 := by rw [← MvPolynomial.algebraMap_eq]; exact δ.map_algebraMap C0
  rw [Derivation.leibniz, Derivation.leibniz] at h1
  simp only [smul_eq_mul, hC, mul_zero, add_zero] at h1
  have hn := derivation_prod_pow δ Finset.univ (fun j => atOne (D j)) (fun j => (-m j).toNat)
  have hp := derivation_prod_pow δ Finset.univ (fun j => atOne (D j)) (fun j => (m j).toNat)
  beta_reduce at hn hp
  have hNn : Nn ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hD1 j)
  have hLam : Lam D m v = ∑ j, ((m j).toNat : MvPolynomial V k) *
        (∏ i ∈ Finset.univ.erase j, atOne (D i)) * δ (atOne (D j)) -
      ∑ j, ((-m j).toNat : MvPolynomial V k) *
        (∏ i ∈ Finset.univ.erase j, atOne (D i)) * δ (atOne (D j)) := by
    rw [Lam, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((m j : ℤ) : MvPolynomial V k) = ((m j).toNat : MvPolynomial V k) - ((-m j).toNat) := by
      conv_lhs => rw [← Int.toNat_sub_toNat_neg (m j)]
      push_cast; ring
    rw [this]; ring
  apply mul_left_cancel₀ hNn
  rw [hLam]
  linear_combination P * h1 - B * hn + C C0 * hp -
    (∑ j, ((m j).toNat : MvPolynomial V k) * (∏ i ∈ Finset.univ.erase j, atOne (D i)) *
      δ (atOne (D j))) * hBD

theorem pderiv_sum_X [Fintype V] [DecidableEq V] (v : V) :
    pderiv v (∑ w : V, (X w : MvPolynomial V k)) = 1 := by
  simp [map_sum, pderiv_X]

theorem atOne_Gs [Fintype V] [DecidableEq V] (B : MvPolynomial V k) (C0 : k)
    (hD1 : ∀ j, atOne (D j) ≠ 0)
    (hBD : B * ∏ j, atOne (D j) ^ (-m j).toNat = C C0 * ∏ j, atOne (D j) ^ (m j).toNat)
    (hB : atOne F = (∑ w, X w) * B) (v : V) :
    atOne (Gs F D m v) = (∏ j, atOne (D j)) * B := by
  have hθB := mul_theta_B D m B C0 hD1 hBD v
  have hLs := X_mul_atOne_Ls D m v
  rw [theta_apply] at hθB
  apply mul_left_cancel₀ (X_ne_zero v : (X v : MvPolynomial V k) ≠ 0)
  simp only [Gs, map_sub, map_mul, map_prod, atOne_pderiv, hB]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_sum_X]
  linear_combination (∑ w, (X w : MvPolynomial V k)) * hθB -
    (∑ w, (X w : MvPolynomial V k)) * B * hLs

theorem theta_E (B : MvPolynomial V k) (C0 : k) (hD1 : ∀ j, atOne (D j) ≠ 0)
    (hBD : B * ∏ j, atOne (D j) ^ (-m j).toNat = C C0 * ∏ j, atOne (D j) ^ (m j).toNat)
    (v : V) :
    (∏ j, atOne (D j)) * theta v ((∏ j, atOne (D j)) * B) =
      ((∏ j, atOne (D j)) * B) * (theta v (∏ j, atOne (D j)) + Lam D m v) := by
  have hθB := mul_theta_B D m B C0 hD1 hBD v
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (∏ j, atOne (D j)) * hθB

/-- the weight "degree in `x`" (`w` has weight `0`) -/
def xWeight : Option V → ℕ := fun o => o.elim 0 1

theorem euler_x [Fintype V] {P : MvPolynomial (Option V) k} {n : ℕ}
    (h : IsWeightedHomogeneous xWeight P n) :
    ∑ v : V, X (some v) * pderiv (some v) P = (n : MvPolynomial (Option V) k) * P := by
  have := h.sum_weight_X_mul_pderiv
  rw [Fintype.sum_option] at this
  simpa [xWeight, nsmul_eq_mul] using this

/-- **Euler's identity** `Σ_v x_v G_v = F D` (reducedwidth.md l.86–92). -/
theorem sum_X_mul_Gs [CharZero k] [Fintype V] [DecidableEq V] (B : MvPolynomial V k) (C0 : k)
    (hD1 : ∀ j, atOne (D j) ≠ 0)
    (hBD : B * ∏ j, atOne (D j) ^ (-m j).toNat = C C0 * ∏ j, atOne (D j) ^ (m j).toNat)
    (hB : atOne F = (∑ w, X w) * B) (hF1 : atOne F ≠ 0) (nF : ℕ) (nD : J → ℕ)
    (hFhom : IsWeightedHomogeneous xWeight F nF)
    (hDhom : ∀ j, IsWeightedHomogeneous xWeight (D j) (nD j)) :
    ∑ v : V, X (some v) * Gs F D m v = F * ∏ j, D j := by
  set N : ℤ := (nF : ℤ) - ∑ j, m j * nD j with hN
  have hsum : ∑ v : V, X (some v) * Gs F D m v = (N : MvPolynomial (Option V) k) * (F * ∏ j, D j) := by
    have hL : ∑ v : V, X (some v) * Ls D m v =
        ((∑ j, m j * nD j : ℤ) : MvPolynomial (Option V) k) * ∏ j, D j := by
      simp only [Ls, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ v : V, X (some v) * ((m j : MvPolynomial (Option V) k) *
            (∏ i ∈ Finset.univ.erase j, D i) * pderiv (some v) (D j)) =
          (m j * nD j : ℤ) * ∏ i, D i := by
        intro j
        have he := euler_x (hDhom j)
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        calc _ = (m j : MvPolynomial (Option V) k) * (∏ i ∈ Finset.univ.erase j, D i) *
              ∑ v : V, X (some v) * pderiv (some v) (D j) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          _ = _ := by rw [he]; push_cast; ring
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul]
      push_cast; rfl
    have hFe := euler_x hFhom
    simp only [Gs, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ v : V, X (some v) * ((∏ j, D j) * pderiv (some v) F) =
        (∏ j, D j) * ((nF : MvPolynomial (Option V) k) * F) := by
      rw [← hFe, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ v : V, X (some v) * (F * Ls D m v) = F * (((∑ j, m j * nD j : ℤ) :
        MvPolynomial (Option V) k) * ∏ j, D j) := by
      rw [← hL, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1, h2, hN]; push_cast; ring
  have hN1 : N = 1 := by
    have h := congrArg atOne hsum
    simp only [map_sum, map_mul, atOne_X_some, map_intCast, map_prod, hB] at h
    rw [Finset.sum_congr rfl fun v _ => by rw [atOne_Gs F D m B C0 hD1 hBD hB v],
      ← Finset.sum_mul] at h
    have hu : (∑ w, (X w : MvPolynomial V k)) * B ≠ 0 := hB ▸ hF1
    have hP : (∏ j, atOne (D j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hD1 j
    have h2 : ((N : MvPolynomial V k) - 1) * ((∑ w, (X w : MvPolynomial V k)) * B *
        ∏ j, atOne (D j)) = 0 := by linear_combination -h
    have h3 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hu hP)
    have h4 : C (N : k) = (C 1 : MvPolynomial V k) := by
      rw [map_intCast, map_one]; exact sub_eq_zero.mp h3
    have h5 : (N : k) = 1 := C_injective _ _ h4
    exact_mod_cast h5
  rw [hsum, hN1, Int.cast_one, one_mul]

end Identities

end CirclePlan.Poly.ReducedWidth
