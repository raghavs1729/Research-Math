import P.S3.DegreeSteps
import P.S3.Principal

/-!
# S45/AlgBranchDeg1 — step 1 of the degree argument: `S3.O15.CoeffPolyInput`

Source: w2-a6.tex l.940–941. For an orbit `Λ` of joint eigenforms the elementary symmetric functions `e_j(λ(h))`,
`λ ∈ Λ`, are on `H` polynomials in `h` with coefficients in `K = ℂ(z,x)`.

Proof. Let `pr` be a `K`-linear projection of `K^D` onto `H` and `L_t = Σ_a λ_t(pr e_a) X_a`. By `perm_global` every
`σ ∈ Gal(K̄/K)` permutes the `L_t`, `t ∈ Λ`; so the coefficients of `e_j(L_t : t ∈ Λ)` are fixed, hence in `K`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `altExtend` is antisymmetric in the last two slots -/
theorem altExtend_swap {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃) :
    altExtend g u w v = -altExtend g u v w := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;> simp [altExtend]

/-- contractions of `altExtend` are skew -/
theorem contract_skew {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (x : Idx m₁ m₂ m₃ → F)
    (v w : Idx m₁ m₂ m₃) : contract (altExtend g) x w v = -contract (altExtend g) x v w := by
  simp only [contract, altExtend_swap g _ v w, mul_neg, Finset.sum_neg_distrib]

/-- a principal minor of `ω` of maximal size that does not vanish -/
theorem exists_minorJ (T : Trio m₁ m₂ m₃) : ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  obtain ⟨J, hJ, h⟩ := exists_principal_det_ne_zero (omegaGen T) (fun a b => contract_skew _ _ _ _)
  exact ⟨J, hJ, h⟩

/-- the linear form of `t` extended from `H` by the projection `pr` -/
def Lf {T : Trio m₁ m₂ m₃} (ED : EigenData T) (pr : (Idx m₁ m₂ m₃ → K) →ₗ[K] (Idx m₁ m₂ m₃ → K)) (t : Fin ED.n) :
    MvPolynomial (Idx m₁ m₂ m₃) Kb :=
  ∑ a, C (ED.lam t (toBar (pr (Pi.single a 1)))) * X a

theorem eval_Lf {T : Trio m₁ m₂ m₃} (ED : EigenData T) (pr : (Idx m₁ m₂ m₃ → K) →ₗ[K] (Idx m₁ m₂ m₃ → K))
    (t : Fin ED.n) (h : Idx m₁ m₂ m₃ → K) (hh : pr h = h) :
    eval (toBar h) (Lf ED pr t) = ED.lam t (toBar h) := by
  have h1 : ED.lam t (toBar (pr h)) = ∑ a, algebraMap K Kb (h a) * ED.lam t (toBar (pr (Pi.single a 1))) := by
    have h2 : (lamK ED t ∘ₗ pr) h = ∑ a, h a • (lamK ED t ∘ₗ pr) (Pi.single a 1) := by
      conv_lhs => rw [← Finset.univ_sum_single h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← map_smul]
      congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simpa [lamK_apply, Algebra.smul_def] using h2
  rw [← hh, h1, hh, Lf, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, eval_C, eval_X, mul_comm]
  rfl

/-- **step 1**: `S3.O15.CoeffPolyInput`, verbatim -/
theorem coeffPolyInput : CoeffPolyInput := by
  classical
  intro m₁ m₂ m₃ T ED hd s j
  obtain ⟨J, hJ, hdet⟩ := exists_minorJ T
  obtain ⟨p, hp⟩ := (Hgen T).subtype.exists_leftInverse_of_injective (Hgen T).ker_subtype
  let pr : (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) →ₗ[Kzx m₁ m₂ m₃] (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) := (Hgen T).subtype ∘ₗ p
  have hprH : ∀ v, pr v ∈ Hgen T := fun v => (p v).2
  have hpr : ∀ h ∈ Hgen T, pr h = h := fun h hh => congrArg Subtype.val (LinearMap.congr_fun hp ⟨h, hh⟩)
  let P : MvPolynomial (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) := ((orbitFinset ED s).val.map (Lf ED pr)).esymm j
  -- the Galois group fixes `P`
  have hfix : ∀ σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
      MvPolynomial.map (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) P = P := by
    intro σ
    choose π _ hπ using fun t => perm_global ED hd J hJ hdet σ t
    have hL : ∀ t, MvPolynomial.map (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Lf ED pr t) = Lf ED pr (π t) := fun t => by
      rw [Lf, Lf, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_C, map_X, hπ t _ (hprH _)]
      rfl
    have hπi : Function.Injective π := fun t t' h => eq_of_lam_eq ED fun h' hh' => by
      have h1 := hπ t h' hh'
      rw [h, hπ t' h' hh'] at h1
      exact (σ.injective h1).symm
    have hπm : ∀ t ∈ orbitFinset ED s, π t ∈ orbitFinset ED s := fun t ht => by
      rw [← Finset.mem_coe, coe_orbitFinset] at ht ⊢
      exact orbit_trans ht ⟨σ, hπ t⟩
    have him : (orbitFinset ED s).map ⟨π, hπi⟩ = orbitFinset ED s :=
      Finset.eq_of_subset_of_card_le (fun t ht => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 ht; exact hπm u hu) (by rw [Finset.card_map])
    have h2 : MvPolynomial.map (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) P =
        ((orbitFinset ED s).val.map fun t => Lf ED pr (π t)).esymm j := by
      simp only [P, Finset.esymm_map_val, map_sum, map_prod, hL]
    rw [h2]
    have h3 : (orbitFinset ED s).val.map (fun t => Lf ED pr (π t)) = (orbitFinset ED s).val.map (Lf ED pr) := by
      conv_rhs => rw [← him]
      rw [Finset.map_val, Multiset.map_map]
      rfl
    rw [h3]
  -- so its coefficients lie in `K`
  have hco : ∀ m, ∃ y : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y = P.coeff m := fun m => by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (P.coeff m)).2 fun σ => ?_
    have h := congrArg (fun R => R.coeff m) (hfix σ)
    simp only [MvPolynomial.coeff_map] at h
    exact h
  choose y hy using hco
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.map (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) c = P := by
    refine ⟨∑ m ∈ P.support, monomial m (y m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_monomial, hy]
  refine ⟨c, fun h hh => ?_⟩
  have h1 : algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (eval h c) = eval (toBar h) P := by
    rw [← hc, eval_map, ← eval₂_id, hom_eval₂]
    rfl
  rw [h1, orbEsymm]
  simp only [P, Finset.esymm_map_val, map_sum, map_prod]
  exact Finset.sum_congr rfl fun A _ => Finset.prod_congr rfl fun t _ => eval_Lf ED pr t h (hpr h hh)

end S3.O15.AlgB
