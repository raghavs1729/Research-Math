import P.QD.QD3Iter

/-!
# QD/QD3Conv — back to form (stage 4 of `QuarterTranslatesForm`)

If `w_i = Δ(T)⁻¹ Σ_j Ã_ij(T) p_j` (`Δ`, `Ã` of degree `≤ D`) and `c ∈ ℂ[p]` has degree `≤ C`, then
`Δ(T)^C c(w) = Σ_{v ≤ C D} F_v(p) T^v` with `F_v ∈ ℂ[p]` of degree `≤ C` (`conv_poly`): homogenize in `ℂ[p][X]`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Kf" => Kzx m₁ m₂ m₃

/-- coefficients of total degree `≤ s` -/
def CoeffDeg (f : Polynomial R₀) (s : ℕ) : Prop := ∀ v, (f.coeff v).totalDegree ≤ s

theorem coeffDeg_mul {f g : Polynomial R₀} {s t : ℕ} (hf : CoeffDeg f s) (hg : CoeffDeg g t) :
    CoeffDeg (f * g) (s + t) := by
  intro v
  rw [Polynomial.coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hf _) (hg _))

theorem coeffDeg_pow {f : Polynomial R₀} {s : ℕ} (hf : CoeffDeg f s) (k : ℕ) : CoeffDeg (f ^ k) (k * s) := by
  induction k with
  | zero => intro v; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact coeffDeg_mul ih hf

theorem coeffDeg_mono {f : Polynomial R₀} {s t : ℕ} (hf : CoeffDeg f s) (h : s ≤ t) : CoeffDeg f t :=
  fun v => (hf v).trans h

theorem coeffDeg_sum {ι : Type*} (S : Finset ι) {f : ι → Polynomial R₀} {s : ℕ} (hf : ∀ i ∈ S, CoeffDeg (f i) s) :
    CoeffDeg (∑ i ∈ S, f i) s := by
  intro v
  rw [Polynomial.finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => hf i hi v)

theorem coeffDeg_prod {ι : Type*} (S : Finset ι) {f : ι → Polynomial R₀} {s : ι → ℕ}
    (hf : ∀ i ∈ S, CoeffDeg (f i) (s i)) : CoeffDeg (∏ i ∈ S, f i) (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro v; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact coeffDeg_mul (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem coeffDeg_mapC (P : Polynomial ℂ) : CoeffDeg (P.map (MvPolynomial.C : ℂ →+* R₀)) 0 := by
  intro v; rw [Polynomial.coeff_map]; simp

theorem coeffDeg_C (r : R₀) : CoeffDeg (Polynomial.C r) r.totalDegree := by
  intro v; rw [Polynomial.coeff_C]; split_ifs <;> simp

/-- evaluation `X ↦ T`, `p ↦ v` -/
def evTv (v : Idx m₁ m₂ m₃ → Kf) : Polynomial R₀ →+* Kf :=
  Polynomial.eval₂RingHom (aeval v).toRingHom (Trio.varT : Kf)

theorem evTv_mapC (v : Idx m₁ m₂ m₃ → Kf) (P : Polynomial ℂ) :
    evTv v (P.map (MvPolynomial.C : ℂ →+* R₀)) = Polynomial.aeval (Trio.varT : Kf) P := by
  rw [evTv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.aeval_def]
  congr 1
  ext c; simp [MvPolynomial.algebraMap_eq]

theorem evTv_C (v : Idx m₁ m₂ m₃ → Kf) (r : R₀) : evTv v (Polynomial.C r) = aeval v r := by
  rw [evTv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl

/-- **the conversion** -/
theorem conv_poly (v w : Idx m₁ m₂ m₃ → Kf) (Δ : Polynomial ℂ) (hΔ : Polynomial.aeval (Trio.varT : Kf) Δ ≠ 0)
    (A : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Polynomial ℂ) {D : ℕ} (hΔd : Δ.natDegree ≤ D)
    (hAd : ∀ i j, (A i j).natDegree ≤ D)
    (hw : ∀ i, w i = (Polynomial.aeval (Trio.varT : Kf) Δ)⁻¹ * ∑ j, Polynomial.aeval (Trio.varT : Kf) (A i j) * v j)
    (c : R₀) {C : ℕ} (hc : c.totalDegree ≤ C) :
    ∃ F : ℕ → R₀, (∀ k, (F k).totalDegree ≤ C) ∧
      Polynomial.aeval (Trio.varT : Kf) Δ ^ C * aeval w c =
        ∑ k ∈ Finset.range (C * D + 1), aeval v (F k) * (Trio.varT : Kf) ^ k := by
  classical
  set ℓ : Idx m₁ m₂ m₃ → Polynomial R₀ := fun i =>
    ∑ j, (A i j).map (MvPolynomial.C : ℂ →+* R₀) * Polynomial.C (MvPolynomial.X j)
  set Δp := Δ.map (MvPolynomial.C : ℂ →+* R₀)
  set Φ : Polynomial R₀ := ∑ d ∈ c.support,
    Polynomial.C (MvPolynomial.C (c.coeff d)) * Δp ^ (C - d.sum fun _ e => e) * ∏ i, ℓ i ^ d i
  have hℓ : ∀ i, evTv v (ℓ i) = Polynomial.aeval (Trio.varT : Kf) Δ * w i := by
    intro i
    rw [hw i, ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
    simp only [ℓ, map_sum, map_mul, evTv_mapC, evTv_C, aeval_X]
  have hdeg_d : ∀ d ∈ c.support, (d.sum fun _ e => e) ≤ C := fun d hd => (le_totalDegree hd).trans hc
  -- the value of `Φ`
  have hval : evTv v Φ = Polynomial.aeval (Trio.varT : Kf) Δ ^ C * aeval w c := by
    have hΔp : evTv v Δp = Polynomial.aeval (Trio.varT : Kf) Δ := evTv_mapC v Δ
    simp only [Φ, map_sum, map_mul, map_pow, map_prod, evTv_C, aeval_C, hΔp, hℓ]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : (d.sum fun _ e => e) = ∑ i, d i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [Finset.prod_congr rfl fun i _ => mul_pow (Polynomial.aeval (Trio.varT : Kf) Δ) (w i) (d i),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h1]
    have h2 : Polynomial.aeval (Trio.varT : Kf) Δ ^ (C - d.sum fun _ e => e) *
        Polynomial.aeval (Trio.varT : Kf) Δ ^ (d.sum fun _ e => e) = Polynomial.aeval (Trio.varT : Kf) Δ ^ C := by
      rw [← pow_add, Nat.sub_add_cancel (hdeg_d d hd)]
    calc algebraMap ℂ Kf (c.coeff d) * Polynomial.aeval (Trio.varT : Kf) Δ ^ (C - d.sum fun _ e => e) *
          (Polynomial.aeval (Trio.varT : Kf) Δ ^ (d.sum fun _ e => e) * ∏ i, w i ^ d i)
        = (Polynomial.aeval (Trio.varT : Kf) Δ ^ (C - d.sum fun _ e => e) *
            Polynomial.aeval (Trio.varT : Kf) Δ ^ (d.sum fun _ e => e)) *
          (algebraMap ℂ Kf (c.coeff d) * ∏ i, w i ^ d i) := by ring
      _ = _ := by rw [h2]
  -- degrees
  have hℓdeg : ∀ i, (ℓ i).natDegree ≤ D := fun i =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]; exact (Polynomial.natDegree_map_le).trans (hAd i j))
  have hℓc : ∀ i, CoeffDeg (ℓ i) 1 := fun i => coeffDeg_sum _ fun j _ => by
    have := coeffDeg_mul (coeffDeg_mapC (A i j)) (coeffDeg_C (MvPolynomial.X j : R₀))
    refine coeffDeg_mono this ?_
    rw [MvPolynomial.totalDegree_X]
  have hΦdeg : Φ.natDegree < C * D + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add (Polynomial.natDegree_mul_le) (Polynomial.natDegree_prod_le _ _)).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    have e1 : (Δp ^ (C - d.sum fun _ e => e)).natDegree ≤ (C - d.sum fun _ e => e) * D :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ ((Polynomial.natDegree_map_le).trans hΔd))
    have e2 : ∑ i, (ℓ i ^ d i).natDegree ≤ (∑ i, d i) * D := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hℓdeg i))
    have h1 : (d.sum fun _ e => e) = ∑ i, d i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    have h3 := hdeg_d d hd
    rw [h1] at e1 h3 ⊢
    calc (Δp ^ (C - ∑ i, d i)).natDegree + ∑ i, (ℓ i ^ d i).natDegree ≤ (C - ∑ i, d i) * D + (∑ i, d i) * D :=
          add_le_add e1 e2
      _ = C * D := by rw [← add_mul, Nat.sub_add_cancel h3]
  have hΦc : CoeffDeg Φ C := coeffDeg_sum _ fun d hd => by
    have h1 : (d.sum fun _ e => e) = ∑ i, d i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    have := coeffDeg_mul (coeffDeg_mul (coeffDeg_C (MvPolynomial.C (c.coeff d) : R₀))
      (coeffDeg_pow (coeffDeg_mapC Δ) (C - d.sum fun _ e => e)))
      (coeffDeg_prod Finset.univ fun i _ => coeffDeg_pow (hℓc i) (d i))
    refine coeffDeg_mono this ?_
    rw [MvPolynomial.totalDegree_C, mul_zero, zero_add, zero_add]
    simp only [mul_one]
    rw [← h1]; exact hdeg_d d hd
  refine ⟨fun k => Φ.coeff k, fun k => hΦc k, ?_⟩
  rw [← hval, evTv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ hΦdeg]
  rfl

end Circle.QD3
