import P.S45.RootChartOne
import P.S45.ChartOneZ1

/-!
# S45/RootChartZero — zero test along curves of branches ending on `z = 1`
-/

open MvPolynomial Filter Topology
noncomputable section
namespace Circle
namespace S45

variable {m₁ m₂ m₃ : ℕ}
local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the embedding `ℂ[z, x] → K̄` as a ring homomorphism -/
abbrev polyHom (m₁ m₂ m₃ : ℕ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Kbar m₁ m₂ m₃ :=
  (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp
    (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))

/-- a polynomial in the coordinates lies in `specAlg f`; its value under a homomorphism is the value of the
polynomial -/
theorem polyHom_spec {k : ℕ} (f : Fin k → 𝕂) (a : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ∃ t : specAlg f, (t : 𝕂) = polyHom m₁ m₂ m₃ a ∧ ∀ (φ : specAlg f →ₐ[ℂ] ℂ) (p : ZX m₁ m₂ m₃ → ℂ),
      (∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) → φ t = MvPolynomial.eval p a := by
  let g' : ZX m₁ m₂ m₃ → specAlg f := fun o => ⟨gco o, gco_mem f o⟩
  refine ⟨aeval g' a, ?_, ?_⟩
  · have e : (polyHom m₁ m₂ m₃ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂) =
        ((specAlg f).val : specAlg f →+* 𝕂).comp
          ((aeval g' : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] specAlg f) : _ →+* specAlg f) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq,
          AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      · intro o
        simp only [RingHom.comp_apply, RingHom.coe_coe, aeval_X]
        rfl
    have := congrArg (fun F : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 => F a) e
    simpa using this.symm
  · intro φ p hφ
    have e : φ.comp (aeval g') = (aeval p : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] ℂ) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X]
      exact hφ o
    have := congrArg (fun F : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] ℂ => F a) e
    simp only [AlgHom.comp_apply] at this
    rw [this]
    rfl

/-- a nonzero element of `K̄` is a root of a polynomial over `ℂ[z, x]` with nonzero constant coefficient -/
theorem exists_poly_coeff_zero_ne {r : 𝕂} (hr : r ≠ 0) :
    ∃ p : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ), p.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ (polyHom m₁ m₂ m₃) r p = 0 := by
  have halg : IsAlgebraic (MvPolynomial (ZX m₁ m₂ m₃) ℂ) r :=
    (IsFractionRing.isAlgebraic_iff (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) 𝕂).2
      (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨p, hp, hpr⟩ := halg
  have hpr' : Polynomial.eval₂ (polyHom m₁ m₂ m₃) r p = 0 := by
    rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) 𝕂]
      at hpr
    exact hpr
  obtain ⟨n, q, hnq, hpq⟩ := WfDvdMonoid.max_power_factor' hp
    (Polynomial.not_isUnit_X (R := MvPolynomial (ZX m₁ m₂ m₃) ℂ))
  refine ⟨q, fun h0 => hnq (Polynomial.X_dvd_iff.2 h0), ?_⟩
  rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hpr'
  exact (mul_eq_zero.1 hpr').resolve_left (pow_ne_zero _ hr)

theorem eval₂_polyHom_mem {k : ℕ} (f : Fin k → 𝕂) {r : 𝕂} (hr : r ∈ specAlg f)
    (q : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) :
    Polynomial.eval₂ (polyHom m₁ m₂ m₃) r q ∈ specAlg f := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (pow_mem hr i)
  obtain ⟨t, ht, -⟩ := polyHom_spec f (q.coeff i)
  rw [← ht]
  exact t.2

/-- **zero test along curves**: an element of `specAlg f` whose branches vanish along curves (off `z = 1`) ending at
points `(1, x₀)` off every hypersurface is zero -/
theorem eq_zero_of_curveHom {k : ℕ} (f : Fin k → 𝕂) (r : specAlg f)
    (h : ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 →
      ∃ (γ : ℝ → (ZX m₁ m₂ m₃ → ℂ)) (ε : ℝ) (H : CurveHom f γ ε) (x₀ : Idx m₁ m₂ m₃ → ℂ),
        0 < ε ∧ (∀ s ∈ Set.Ioo 0 ε, γ s none ≠ 1) ∧
        Tendsto γ (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) ∧
        MvPolynomial.eval x₀ c ≠ 0 ∧ ∀ s ∈ Set.Ioo 0 ε, H.hom s r = 0) :
    r = 0 := by
  by_contra hr
  have hr' : (r : 𝕂) ≠ 0 := fun h0 => hr (Subtype.ext h0)
  obtain ⟨p, hp0, hpr⟩ := exists_poly_coeff_zero_ne hr'
  obtain ⟨m, a₁, ha, hne⟩ := exists_z1_factor (p.coeff 0) hp0
  obtain ⟨γ, ε, H, x₀, hε, hz, hγ, hx, hH⟩ := h (atZ1 a₁) hne
  obtain ⟨t, ht, hv⟩ := polyHom_spec f (p.coeff 0)
  -- `a₀ = r * q`
  have hq := eval₂_polyHom_mem f r.2 p.divX
  have ht' : t = r * (-⟨_, hq⟩) := by
    apply Subtype.ext
    rw [ht]
    have e : Polynomial.eval₂ (polyHom m₁ m₂ m₃) (r : 𝕂) (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) = 0 := by
      rw [Polynomial.divX_mul_X_add]; exact hpr
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at e
    simp only [MulMemClass.coe_mul, NegMemClass.coe_neg]
    linear_combination e
  have h0 : ∀ s ∈ Set.Ioo 0 ε, MvPolynomial.eval (γ s) a₁ = 0 := by
    intro s hs
    have h1 := hv (H.hom s) (γ s) (H.coord s hs)
    rw [ht', map_mul, hH s hs, zero_mul, ha, map_mul, map_pow] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ ?_)
    simpa [sub_eq_zero] using hz s hs
  apply hx
  rw [eval_atZ1]
  have htend : Tendsto (fun s => MvPolynomial.eval (γ s) a₁) (𝓝[>] 0)
      (𝓝 (MvPolynomial.eval (fun o => Option.elim o 1 x₀) a₁)) :=
    ((MvPolynomial.continuous_eval a₁).tendsto _).comp hγ
  refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs using (h0 s hs).symm

end S45
end Circle
