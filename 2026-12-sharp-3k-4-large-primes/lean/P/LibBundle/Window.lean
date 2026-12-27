import P.LibBundle.Laurent

/-!
# LibBundle/Window — window tuples from polynomial vectors

`winKer` is a copy (same body) of `QB.winKer`. `card_le_winKer`: `ℂ`-independent polynomial vectors `z`
with `deg z_v ≤ hi_v − lo_v` and `A(t) (t^{lo_v} z_v(t))_v = 0` give as many independent window kernel
tuples.
-/

open Polynomial Matrix

noncomputable section

namespace LibBundle

/-- window tuples in the kernel of `A(t)` for all `t ≠ 0` (copy of `QB.winKer`) -/
def winKer {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ) :
    Submodule ℂ (winIdx lo hi → ℂ) where
  carrier := {y | ∀ t : ℂ, t ≠ 0 → A t *ᵥ winEval y t = 0}
  zero_mem' := fun t _ => by
    have : winEval (0 : winIdx lo hi → ℂ) t = 0 := by funext i; simp [winEval]
    rw [this, mulVec_zero]
  add_mem' := fun {y y'} hy hy' t ht => by
    have : winEval (y + y') t = winEval y t + winEval y' t := by
      funext i; simp [winEval, add_mul, Finset.sum_add_distrib]
    rw [this, mulVec_add, hy t ht, hy' t ht, add_zero]
  smul_mem' := fun c y hy t ht => by
    have : winEval (c • y) t = c • winEval y t := by
      funext i; simp [winEval, Finset.mul_sum, mul_assoc]
    rw [this, mulVec_smul, hy t ht, smul_zero]

/-- coefficients above the window vanish -/
def Bd {ι : Type} (lo hi : ι → ℤ) (q : ι → ℂ[X]) : Prop :=
  ∀ v (k : ℕ), hi v - lo v < (k : ℤ) → (q v).coeff k = 0

theorem Bd.natDegree {ι : Type} {lo hi : ι → ℤ} {q : ι → ℂ[X]} (h : Bd lo hi q) (v : ι) :
    q v ≠ 0 → ((q v).natDegree : ℤ) ≤ hi v - lo v := by
  intro hq
  by_contra h0
  push Not at h0
  exact (leadingCoeff_ne_zero.mpr hq) (h v _ h0)

theorem card_le_winKer {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ)
    {κ : Type} [Fintype κ] (z : κ → ι → ℂ[X]) (hli : LinearIndependent ℂ z)
    (hdeg : ∀ i, Bd lo hi (z i))
    (hker : ∀ i, ∀ t : ℂ, t ≠ 0 → A t *ᵥ (fun v => t ^ lo v * (z i v).eval t) = 0) :
    Fintype.card κ ≤ Module.finrank ℂ (winKer A lo hi) := by
  classical
  let R : (ι → ℂ[X]) →ₗ[ℂ] (winIdx lo hi → ℂ) :=
    { toFun := fun q x => (q x.1.1).coeff (x.1.2 - lo x.1.1).toNat
      map_add' := by intro q r; funext x; simp
      map_smul' := by intro c q; funext x; simp }
  have hR : ∀ q : ι → ℂ[X], Bd lo hi q → ∀ t : ℂ, t ≠ 0 →
      winEval (R q) t = fun v => t ^ lo v * (q v).eval t := by
    intro q hq t ht
    funext v
    show ∑ u ∈ (Finset.Icc (lo v) (hi v)).attach, (q v).coeff ((u : ℤ) - lo v).toNat * t ^ (u : ℤ) = _
    rw [Finset.sum_attach (Finset.Icc (lo v) (hi v))
      (fun u => (q v).coeff (u - lo v).toNat * t ^ u)]
    exact window_sum (q v) (lo v) (hi v) (hq.natDegree v) ht
  have hR0 : ∀ q : ι → ℂ[X], Bd lo hi q → R q = 0 → q = 0 := by
    intro q hq h0
    funext v
    ext k
    rw [Pi.zero_apply, coeff_zero]
    by_cases hk : hi v - lo v < (k : ℤ)
    · exact hq v k hk
    · push Not at hk
      have hmem : (⟨v, lo v + k⟩ : Σ _ : ι, ℤ) ∈ winIdx lo hi := by
        simp only [winIdx, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and]
        omega
      have := congrFun h0 ⟨_, hmem⟩
      simp only [R, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [show (lo v + (k : ℤ) - lo v).toNat = k by omega] at this
      exact this
  let w : κ → winKer A lo hi := fun i =>
    ⟨R (z i), fun t ht => by rw [hR _ (hdeg i) t ht]; exact hker i t ht⟩
  have hw : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (winKer A lo hi).subtype
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hBd : Bd lo hi (∑ i, g i • z i) := by
      intro v k hk
      simp only [Finset.sum_apply, Pi.smul_apply, finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_smul, hdeg i v k hk, smul_zero]
    have : ∑ i, g i • z i = 0 := by
      refine hR0 _ hBd ?_
      rw [map_sum]
      simpa using hg
    exact (Fintype.linearIndependent_iff.mp hli) g this
  exact hw.fintype_card_le_finrank

end LibBundle
