import P.Claim4.ColBasis2
import P.Claim4.DegreeCount

/-!
# The two-sided degree count (secondsections.md l.184–212: `n_L + n_R`)

As DegreeCount.lean, without assuming that the left and right kernels of `L` agree: with `𝒴_L` (`Yᵀ L = 0`) and
`𝒴_R` (`L Y = 0`) the bounded polynomial sections of the two kernels, if `g` divides every order-`q` minor `𝒫_{I,J}`
and `deg 𝒫_{I,J} + ∑_I W + ∑_J W ≤ qQ`, then

  `dim 𝒴_L + dim 𝒴_R ≥ deg g + 2 ∑_v W_v − q Q`                    (`degree_count₂`).

`kernel_side`: for a polynomial `n × q` matrix `U` with independent columns and coprime maximal minors, there is a
position `I'` with `det U_{I'} ≠ 0` and `∑_v W_v − ∑_{I'} W − deg det U_{I'} ≤ dim {Y : deg Y_v ≤ W_v, Uᵀ Y = 0}`
(reduced basis of `ker Uᵀ`, Plücker duality, shifted vectors).
-/

open Polynomial Matrix Module

noncomputable section

namespace Claim4

variable {F : Type*} [Field F]

local notation "Rt" => FractionRing F[X]

local notation "φ" => algebraMap F[X] (FractionRing F[X])

/-- bounded polynomial vectors in the kernel of `Uᵀ` -/
def kerY {n q : ℕ} (U : Matrix (Fin n) (Fin q) F[X]) (W : Fin n → ℕ) : Submodule F (Fin n → F[X]) where
  carrier := {Y | (∀ v, (Y v).natDegree ≤ W v) ∧ Uᵀ *ᵥ Y = 0}
  zero_mem' := ⟨fun v => by simp, Matrix.mulVec_zero _⟩
  add_mem' := by
    rintro Y Y' ⟨hd, hk⟩ ⟨hd', hk'⟩
    exact ⟨fun v => (natDegree_add_le _ _).trans (max_le (hd v) (hd' v)), by
      rw [Matrix.mulVec_add, hk, hk', add_zero]⟩
  smul_mem' := by
    rintro c Y ⟨hd, hk⟩
    refine ⟨fun v => (natDegree_smul_le _ _).trans (hd v), ?_⟩
    rw [show c • Y = Polynomial.C c • Y by funext v; simp [Polynomial.smul_eq_C_mul],
      Matrix.mulVec_smul, hk, smul_zero]

instance kerY_finite {n q : ℕ} (U : Matrix (Fin n) (Fin q) F[X]) (W : Fin n → ℕ) :
    Module.Finite F (kerY U W) := by
  classical
  set B := Finset.univ.sup W
  let f : kerY U W →ₗ[F] (Fin n × Fin (B + 1) → F) :=
    { toFun := fun Y p => (Y.1 p.1).coeff p.2
      map_add' := fun Y Y' => by funext p; simp
      map_smul' := fun c Y => by funext p; simp }
  refine Module.Finite.of_injective f fun Y Y' h => ?_
  apply Subtype.ext
  funext v
  ext k
  by_cases hk : k ≤ B
  · exact congrFun h (v, ⟨k, Nat.lt_succ_of_le hk⟩)
  · have hv : W v ≤ B := Finset.le_sup (f := W) (Finset.mem_univ v)
    rw [coeff_eq_zero_of_natDegree_lt (by have := Y.2.1 v; omega),
      coeff_eq_zero_of_natDegree_lt (by have := Y'.2.1 v; omega)]

/-- **one side of the count** -/
theorem kernel_side {n q : ℕ} (U : Matrix (Fin n) (Fin q) F[X]) (hindU : LinearIndependent Rt (U.map φ).col)
    (hcopU : ∀ p : F[X], (∀ I : Fin q → Fin n, p ∣ (U.submatrix I id).det) → IsUnit p) (W : Fin n → ℕ) :
    ∃ I' : Fin q → Fin n, (U.submatrix I' id).det ≠ 0 ∧
      (∑ v, (W v : ℤ)) - ∑ j, (W (I' j) : ℤ) - ((U.submatrix I' id).det.natDegree : ℤ) ≤
        finrank F (kerY U W) := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  set p : (Fin q → Fin n) → F[X] := fun I => (U.submatrix I id).det
  have hpφ : ∀ I, ((U.map φ).submatrix I id).det = φ (p I) := fun I => by
    simp only [p, RingHom.map_det]; rfl
  obtain ⟨κ, Yb, hindYb, hUY, hsatY, hspY, hindYb'⟩ := exists_satBasis Uᵀ
  have hn : q + κ = n := by
    have h := card_add_rank ((Uᵀ).map φ) (Yb.map φ) (by rw [← Matrix.map_mul, hUY,
      Matrix.map_zero _ (map_zero φ)]) hspY hindYb'
    have hr : ((Uᵀ).map φ).rank = q := by
      rw [Matrix.transpose_map, Matrix.rank_transpose, ← Matrix.finrank_span_range_col,
        finrank_span_eq_card hindU, Fintype.card_fin]
    omega
  obtain ⟨V, c, hV, hred⟩ := PolyBasis.exists_reduced Yb (fun v => (W v : ℤ)) hindYb
  set Y := Yb * V
  have hindY : LinearIndependent F[X] Y.col := linIndep_mul_unit Yb V hindYb hV
  have hUY' : Uᵀ * Y = 0 := by simp only [Y, ← Matrix.mul_assoc, hUY, Matrix.zero_mul]
  have hsatY' : ∀ y, Uᵀ *ᵥ y = 0 → ∃ b, y = Y *ᵥ b := by
    intro y hy
    obtain ⟨b, rfl⟩ := hsatY y hy
    refine ⟨V⁻¹ *ᵥ b, ?_⟩
    simp only [Y, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
  have hcopY : ∀ r : F[X], (∀ K : Fin κ → Fin n, r ∣ (Y.submatrix K id).det) → IsUnit r :=
    fun r hr => PolyBasis.minors_coprime_of_saturated Uᵀ Y hindY hUY' hsatY' r hr
  set y : (Fin κ → Fin n) → F[X] := fun K => (Y.submatrix K id).det
  obtain ⟨K, hKinj, hK⟩ := PolyBasis.exists_minor_lead_ne_zero hred
  obtain ⟨e, he⟩ := exists_equiv_inr hn K hKinj
  have heK : e ∘ Sum.inr = K := funext he
  obtain ⟨I₀, hI₀inj, hI₀⟩ := PolyBasis.exists_det_submatrix_ne_zero (U.map φ) hindU
  obtain ⟨e₁, he₁⟩ := exists_equiv_inl (κ := κ) hn I₀ hI₀inj
  have he₁I : e₁ ∘ Sum.inl = I₀ := funext he₁
  have hYU : (Y.map φ)ᵀ * U.map φ = 0 := by
    have : (Y.map φ)ᵀ * U.map φ = ((Uᵀ * Y)ᵀ).map φ := by
      clear_value Y
      ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, map_sum, mul_comm]
    rw [this, hUY', Matrix.transpose_zero, Matrix.map_zero _ (map_zero φ)]
  have hyφ : ∀ K' : Fin κ → Fin n, ((Y.map φ).submatrix K' id).det = φ (y K') := fun K' => by
    simp only [y, RingHom.map_det]; rfl
  set p₀ := p I₀
  set y₁ := y (e₁ ∘ Sum.inr)
  have hp₀ : p₀ ≠ 0 := fun h => hI₀ (by rw [hpφ, show p I₀ = p₀ from rfl, h, map_zero])
  have hdual : ∀ e' : Fin q ⊕ Fin κ ≃ Fin n,
      ((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) * p (e' ∘ Sum.inl) * y₁ = p₀ * y (e' ∘ Sum.inr) := by
    intro e'
    have h := plucker_dual (U.map φ) (Y.map φ) hYU e₁ (by rw [he₁I]; exact isUnit_iff_ne_zero.2 hI₀) e'
    rw [hpφ, hpφ, hyφ, hyφ, he₁I] at h
    apply hinj
    simpa only [map_mul, map_intCast] using h
  have hsq : ∀ s : ℤˣ, ((s : ℤ) : F[X]) * ((s : ℤ) : F[X]) = 1 := fun s => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hyK : y K ≠ 0 := by
    intro h0
    have := PolyBasis.det_icoeff_top hred.1 K
    rw [show (Y.submatrix K id).det = y K from rfl, h0] at this
    apply hK; rw [← this]; simp [PolyBasis.icoeff]
  have hy₁ : y₁ ≠ 0 := by
    intro h0; have := hdual e; rw [h0, mul_zero, heK] at this
    exact mul_ne_zero hp₀ hyK this.symm
  have hd1 : y₁ ∣ p₀ := by
    obtain ⟨b, hb⟩ := exists_sum_eq_one y hcopY
    have : ∀ K', y₁ ∣ p₀ * y K' := by
      intro K'
      by_cases hK' : Function.Injective K'
      · obtain ⟨e', he'⟩ := exists_equiv_inr hn K' hK'
        rw [show K' = e' ∘ Sum.inr from (funext he').symm, ← hdual e']
        exact dvd_mul_left _ _
      · rw [show y K' = 0 from det_eq_zero_of_not_injective Y K' hK', mul_zero]; exact dvd_zero _
    have h2 : p₀ = ∑ K', b K' * (p₀ * y K') := by
      calc p₀ = p₀ * ∑ K', b K' * y K' := by rw [hb, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ => by ring
    rw [h2]; exact Finset.dvd_sum fun K' _ => dvd_mul_of_dvd_right (this K') _
  have hd2 : p₀ ∣ y₁ := by
    obtain ⟨b, hb⟩ := exists_sum_eq_one p hcopU
    have : ∀ I', p₀ ∣ y₁ * p I' := by
      intro I'
      by_cases hI' : Function.Injective I'
      · obtain ⟨e', he'⟩ := exists_equiv_inl (κ := κ) hn I' hI'
        have h3 := hdual e'
        rw [show e' ∘ Sum.inl = I' from funext he'] at h3
        refine ⟨((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) * y (e' ∘ Sum.inr), ?_⟩
        calc y₁ * p I' = ((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) *
              (((Equiv.Perm.sign (e'.trans e₁.symm) : ℤ) : F[X]) * p I' * y₁) := by
                rw [← mul_assoc, ← mul_assoc, hsq, one_mul, mul_comm]
          _ = _ := by rw [h3]; ring
      · rw [show p I' = 0 from det_eq_zero_of_not_injective U I' hI', mul_zero]; exact dvd_zero _
    have h2 : y₁ = ∑ I', b I' * (y₁ * p I') := by
      calc y₁ = y₁ * ∑ I', b I' * p I' := by rw [hb, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I' _ => by ring
    rw [h2]; exact Finset.dvd_sum fun I' _ => dvd_mul_of_dvd_right (this I') _
  have hdeg01 : p₀.natDegree = y₁.natDegree :=
    le_antisymm (natDegree_le_of_dvd hd2 hy₁) (natDegree_le_of_dvd hd1 hp₀)
  set I' := e ∘ Sum.inl
  have hpI' : p I' ≠ 0 := by
    intro h0; have := hdual e; rw [h0, mul_zero, zero_mul, heK] at this
    exact mul_ne_zero hp₀ hyK this.symm
  have hdegI' : (p I').natDegree = (y K).natDegree := by
    have h3 := congrArg natDegree (hdual e)
    rw [heK, mul_assoc, natDegree_intCast_mul, natDegree_mul hpI' hy₁, natDegree_mul hp₀ hyK, hdeg01] at h3
    omega
  have hlow : ∑ j, (W (K j) : ℤ) + ∑ j, c j ≤ (y K).natDegree := by
    have htop := PolyBasis.det_icoeff_top hred.1 K
    rw [show (Y.submatrix K id).det = y K from rfl] at htop
    have hne : PolyBasis.icoeff (y K) (∑ j, (W (K j) : ℤ) + ∑ j, c j) ≠ 0 := by rw [htop]; exact hK
    unfold PolyBasis.icoeff at hne
    split_ifs at hne with h0
    · have := le_natDegree_of_ne_zero hne
      omega
    · exact absurd rfl hne
  have hsum : ∑ v, (W v : ℤ) = ∑ j, (W (I' j) : ℤ) + ∑ j, (W (K j) : ℤ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [I', Function.comp, he]
  have hcount : -∑ j, c j ≤ (finrank F (kerY U W) : ℤ) := by
    have hmem : ∀ s, PolyBasis.shiftVec Y c s ∈ kerY U W := by
      intro s
      refine ⟨fun v => ?_, ?_⟩
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        exact PolyBasis.shiftVec_deg hred.1 s v N (by exact_mod_cast hN)
      · have : PolyBasis.shiftVec Y c s = (X : F[X]) ^ (s.2 : ℕ) • Y.col s.1 := by
          funext v; simp [PolyBasis.shiftVec, Matrix.col_apply]
        rw [this, Matrix.mulVec_smul]
        have h0 : Uᵀ *ᵥ Y.col s.1 = 0 := by
          funext i; have := congrFun (congrFun hUY' i) s.1
          simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using this
        rw [h0, smul_zero]
    have hli : LinearIndependent F (fun s => (⟨PolyBasis.shiftVec Y c s, hmem s⟩ : kerY U W)) :=
      LinearIndependent.of_comp (kerY U W).subtype (PolyBasis.shifts_linearIndependent c hindY)
    have h1 := hli.fintype_card_le_finrank
    rw [PolyBasis.card_shiftIdx] at h1
    have h2 : -∑ j, c j ≤ ∑ j, ((1 - c j).toNat : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => by omega
    have h3 : (∑ j, ((1 - c j).toNat : ℤ)) ≤ (finrank F (kerY U W) : ℤ) := by exact_mod_cast h1
    linarith
  refine ⟨I', hpI', ?_⟩
  rw [show (U.submatrix I' id).det = p I' from rfl, hdegI']
  linarith

/-- right sections: bounded polynomial vectors with `L Y = 0` -/
def secR {n : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (W : Fin n → ℕ) : Submodule F (Fin n → F[X]) :=
  secY Lᵀ W

/-- **the two-sided degree count** -/
theorem degree_count₂ {n q : ℕ} (L : Matrix (Fin n) (Fin n) Rt) (hrank : L.rank = q)
    (P : (Fin q → Fin n) → (Fin q → Fin n) → F[X]) (hP : ∀ I J, φ (P I J) = (L.submatrix I J).det)
    (g : F[X]) (hg : ∀ I J, g ∣ P I J) (W : Fin n → ℕ) (Qd : ℕ)
    (hdeg : ∀ I J, P I J ≠ 0 → (P I J).natDegree + ∑ j, W (I j) + ∑ j, W (J j) ≤ q * Qd) :
    (g.natDegree : ℤ) + 2 * ∑ v, (W v : ℤ) - q * Qd ≤
      finrank F (secY L W) + finrank F (secR L W) := by
  classical
  have hinj := IsFractionRing.injective F[X] Rt
  obtain ⟨U, V, C, hindU, hindV, hC, hLC, hcopU, hcopV, hkerU, hkerV⟩ := exists_colRowBasis L q hrank
  set p : (Fin q → Fin n) → F[X] := fun I => (U.submatrix I id).det
  set p' : (Fin q → Fin n) → F[X] := fun I => (V.submatrix I id).det
  have hpφ : ∀ I, ((U.map φ).submatrix I id).det = φ (p I) := fun I => by
    simp only [p, RingHom.map_det]; rfl
  have hpφ' : ∀ I, ((V.map φ).submatrix I id).det = φ (p' I) := fun I => by
    simp only [p', RingHom.map_det]; rfl
  obtain ⟨a, ha⟩ := exists_sum_eq_one p hcopU
  obtain ⟨a', ha'⟩ := exists_sum_eq_one p' hcopV
  have hPm : ∀ I J, φ (P I J) = φ (p I) * C.det * φ (p' J) := fun I J => by
    rw [hP, hLC, minor_eq₂, hpφ, hpφ']
  set m : F[X] := ∑ I, ∑ J, a I * a' J * P I J
  have hm : φ m = C.det := by
    have h0 : ∑ I, ∑ J, a I * a' J * (p I * p' J) = 1 := by
      calc ∑ I, ∑ J, a I * a' J * (p I * p' J) = (∑ I, a I * p I) * (∑ J, a' J * p' J) := by
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
        _ = 1 := by rw [ha, ha', one_mul]
    have h1 : ∑ I, ∑ J, φ (a I) * φ (a' J) * (φ (p I) * φ (p' J)) = 1 := by
      have := congrArg φ h0; simpa only [map_sum, map_mul, map_one] using this
    simp only [m, map_sum, map_mul, hPm]
    calc ∑ I, ∑ J, φ (a I) * φ (a' J) * (φ (p I) * C.det * φ (p' J))
        = C.det * ∑ I, ∑ J, φ (a I) * φ (a' J) * (φ (p I) * φ (p' J)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
      _ = C.det := by rw [h1, mul_one]
  have hm0 : m ≠ 0 := fun h => hC (by rw [← hm, h, map_zero])
  have hPpoly : ∀ I J, P I J = p I * m * p' J := fun I J => hinj (by rw [hPm, map_mul, map_mul, hm])
  have hgm : g ∣ m := Finset.dvd_sum fun I _ => Finset.dvd_sum fun J _ => dvd_mul_of_dvd_right (hg I J) _
  -- the two sides
  obtain ⟨I', hI', hL⟩ := kernel_side U hindU hcopU W
  obtain ⟨J', hJ', hR⟩ := kernel_side V hindV hcopV W
  have heqL : secY L W = kerY U W := by
    ext Y
    simp only [secY, kerY, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    rw [hkerU, ← Matrix.transpose_map, map_mulVec_poly]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · funext i; exact hinj ((congrFun h i).trans (map_zero φ).symm)
    · funext i; rw [h]; simp
  have heqR : secR L W = kerY V W := by
    ext Y
    simp only [secR, secY, kerY, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq]
    rw [Matrix.vecMul_transpose, hkerV, ← Matrix.transpose_map, map_mulVec_poly]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · funext i; exact hinj ((congrFun h i).trans (map_zero φ).symm)
    · funext i; rw [h]; simp
  rw [heqL, heqR]
  have hPI : P I' J' ≠ 0 := by rw [hPpoly]; exact mul_ne_zero (mul_ne_zero hI' hm0) hJ'
  have hb := hdeg I' J' hPI
  rw [hPpoly, natDegree_mul (mul_ne_zero hI' hm0) hJ', natDegree_mul hI' hm0] at hb
  have hgdeg : (g.natDegree : ℤ) ≤ m.natDegree := by exact_mod_cast natDegree_le_of_dvd hgm hm0
  have hb' : ((p I').natDegree : ℤ) + m.natDegree + (p' J').natDegree + ∑ j, (W (I' j) : ℤ) +
      ∑ j, (W (J' j) : ℤ) ≤ q * Qd := by exact_mod_cast hb
  have e1 : (U.submatrix I' id).det = p I' := rfl
  have e2 : (V.submatrix J' id).det = p' J' := rfl
  rw [e1] at hL; rw [e2] at hR
  linarith

end Claim4
