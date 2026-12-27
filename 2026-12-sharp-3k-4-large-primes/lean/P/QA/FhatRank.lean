import P.QA.FhatAlg
import P.QA.Pcov

/-!
# QA/FhatRank — the contractions of `s F_loc` have rank at most `2r`, formally, and are alternating

`Fhat_minors`: over every field `L ⊇ ℂ`, all minors of order `> 2r` of `ι_x F̂` vanish for every `x` with entries in
`L⟦X⟧` (they vanish for every small `s ≠ 0` and every constant `x`, hence as polynomials in `x` over `ℂ⟦X⟧`).
`FhL_swap`: `F̂(a, d, b) = −F̂(a, b, d)`.
-/

open Matrix Circle PowerSeries Filter Topology

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ}
  {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}

theorem fS_rank {s : ℂ} (h1 : 1 + s ^ 4 ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) :
    (Fuchs.ctrS (fS T W s) x).rank ≤ twoR T := by
  have e : Fuchs.ctrS (fS T W s) x = (s * (s ^ 4)⁻¹) • ((W (s ^ 4) * DS T s)ᵀ *
      contract (T.tauZ (1 + s ^ 4)) ((W (s ^ 4) * DS T s) *ᵥ x) * (W (s ^ 4) * DS T s)) := by
    have h2 := Fuchs.ctr_transform (T.tauZ (1 + s ^ 4)) (W (s ^ 4) * DS T s) x
    rw [← show Fuchs.ctr _ _ = contract (T.tauZ (1 + s ^ 4)) _ from ctr_eq_contract _ _, ← h2]
    ext v w
    simp only [Fuchs.ctrS, fS, transform_smul', Pi.smul_apply, smul_eq_mul, Fuchs.ctr, Matrix.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine (Fuchs.rank_smul_le' _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_))
  exact rank_tauZ_le_gen T h1 _

theorem fS_swap (s : ℂ) (a b d : Idx m₁ m₂ m₃) : fS T W s a d b = (-1) * fS T W s a b d := by
  simp only [fS, Pi.smul_apply, smul_eq_mul, Fuchs.transform]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have := altExtend_swap23 (fun i j k => (1 + s ^ 4 : ℂ) ^ (-(T.K i j k))) u v w
  simp only [Trio.tauZ]
  rw [this]; ring

theorem Fh_swap (hA : ∀ a b d, Asym (fun s => fS T W s a b d) (Fh a b d)) (a b d : Idx m₁ m₂ m₃) :
    Fh a d b = -Fh a b d := by
  have h1 := (asym_const (-1)).mul (hA a b d)
  have h2 := (hA a d b).congr (g := fun s => -1 * fS T W s a b d) (Eventually.of_forall fun s => (fS_swap s a b d).symm)
  have := h2.unique h1
  simpa using this

theorem det_ctrS_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R) {t : ℕ}
    (r c : Fin t → Idx m₁ m₂ m₃) :
    f ((Fuchs.ctrS τ x).submatrix r c).det =
      ((Fuchs.ctrS (fun a b d => f (τ a b d)) fun i => f (x i)).submatrix r c).det := by
  rw [Fuchs.ctrS_map, RingHom.map_det]; rfl

theorem Fhat_minors (hA : ∀ a b d, Asym (fun s => fS T W s a b d) (Fh a b d)) {L : Type} [Field L] [Algebra ℂ L]
    (x : Idx m₁ m₂ m₃ → L⟦X⟧) {t : ℕ} (ht : twoR T < t) (r c : Fin t → Idx m₁ m₂ m₃) :
    ((Fuchs.ctrS (FhL Fh L) x).submatrix r c).det = 0 := by
  -- as a polynomial in `x` over `ℂ⟦X⟧`
  set P : MvPolynomial (Idx m₁ m₂ m₃) ℂ⟦X⟧ :=
    ((Fuchs.ctrS (fun a b d => MvPolynomial.C (Fh a b d)) MvPolynomial.X).submatrix r c).det with hP
  have hP0 : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (C (R := ℂ))) (fun _ => ?_) fun y hy => ?_
    · exact Set.infinite_range_of_injective (PowerSeries.C_injective)
    · choose y₀ hy₀ using fun i => hy i (Set.mem_univ _)
      obtain rfl : (fun i => C (y₀ i)) = y := funext hy₀
      obtain ⟨p, e1⟩ : ∃ p : MvPolynomial (Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃) ℂ,
          ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ → R),
          MvPolynomial.aeval g p =
            ((Fuchs.ctrS (fun a b d => g (a, b, d)) fun i => algebraMap ℂ R (y₀ i)).submatrix r c).det := by
        refine ⟨((Fuchs.ctrS (fun a b d => MvPolynomial.X (a, b, d)) fun i => MvPolynomial.C (y₀ i)).submatrix r c).det,
          fun R _ _ g => ?_⟩
        have := det_ctrS_map (MvPolynomial.aeval g : _ →ₐ[ℂ] R).toRingHom (fun a b d => MvPolynomial.X (a, b, d))
          (fun i => MvPolynomial.C (y₀ i)) r c
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this
        exact this
      have h1 := asym_aeval3 (fun a b d s => fS T W s a b d) Fh hA p
      have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (0 : ℂ) = MvPolynomial.aeval (fun i => fS T W s i.1 i.2.1 i.2.2) p := by
        have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 1 + s ^ 4 ≠ 0 := by
          have : Continuous fun s : ℂ => 1 + s ^ 4 := by fun_prop
          have h4 := (this.tendsto 0).eventually_ne (show (1 + (0 : ℂ) ^ 4) ≠ 0 by simp)
          exact h4.filter_mono nhdsWithin_le_nhds
        filter_upwards [h3] with s hs
        rw [e1]
        by_contra hne
        have h5 := Matrix.le_rank_of_submatrix_det_ne_zero _ r c (Ne.symm hne)
        exact absurd (h5.trans (fS_rank hs y₀)) (not_le.mpr ht)
      have h6 := (h1.congr h2).unique (asym_const 0)
      rw [e1, map_zero] at h6
      rw [map_zero, hP, det_ctrS_map (MvPolynomial.eval fun i => C (y₀ i))]
      simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact h6
  have h7 := congrArg (MvPolynomial.eval₂Hom (PowerSeries.map (algebraMap ℂ L)) x) hP0
  rw [map_zero, hP, det_ctrS_map] at h7
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] at h7
  exact h7

end QA
