import P.Fuchs.Continuation

/-!
# Matrix solutions of `Φ' = A Φ`

`IsSol A Φ U`: every column of `Φ` is holomorphic on `U` and solves the system there.
Uniqueness, connection matrices, invertibility along connected sets, existence on half-planes and
balls with a prescribed initial matrix, and the Frobenius-to-solution conversion with a branch of
the logarithm.
-/

open Matrix Metric Set

noncomputable section

namespace Fuchs

variable {n : ℕ}

/-- `Φ` is a matrix solution of `Φ' = A Φ` on `U` -/
def IsSol (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → Matrix (Fin n) (Fin n) ℂ) (U : Set ℂ) :
    Prop :=
  ∀ j, DifferentiableOn ℂ (fun z => (Φ z)ᵀ j) U ∧
    ∀ z ∈ U, deriv (fun z => (Φ z)ᵀ j) z = A z *ᵥ (Φ z)ᵀ j

variable {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {Φ Ψ : ℂ → Matrix (Fin n) (Fin n) ℂ} {U V : Set ℂ}

theorem IsSol.mono (h : IsSol A Φ U) (hVU : V ⊆ U) : IsSol A Φ V := fun j =>
  ⟨(h j).1.mono hVU, fun z hz => (h j).2 z (hVU hz)⟩

theorem IsSol.congr (h : IsSol A Φ U) (hU : IsOpen U) (he : EqOn Φ Ψ U) : IsSol A Ψ U := by
  intro j
  have he' : EqOn (fun z => (Φ z)ᵀ j) (fun z => (Ψ z)ᵀ j) U := fun z hz => by
    simp only [he hz]
  refine ⟨(h j).1.congr fun z hz => (he' hz).symm, fun z hz => ?_⟩
  have hev : (fun z => (Ψ z)ᵀ j) =ᶠ[nhds z] (fun z => (Φ z)ᵀ j) := by
    filter_upwards [hU.mem_nhds hz] with w hw using (he' hw).symm
  rw [hev.deriv_eq, (h j).2 z hz, he hz]

theorem IsSol.differentiableOn_entry (h : IsSol A Φ U) (i j : Fin n) :
    DifferentiableOn ℂ (fun z => Φ z i j) U :=
  (differentiableOn_pi.mp (h j).1) i

theorem IsSol.hasDerivAt_col (h : IsSol A Φ U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (j : Fin n) :
    HasDerivAt (fun z => (Φ z)ᵀ j) (A z *ᵥ (Φ z)ᵀ j) z := by
  have := ((h j).1.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  rwa [(h j).2 z hz] at this

theorem col_mul (M T : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (M * T)ᵀ j = ∑ k, T k j • Mᵀ k := by
  ext i
  rw [transpose_apply, Matrix.mul_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, transpose_apply, smul_eq_mul, mul_comm]

theorem IsSol.mul_const (h : IsSol A Φ U) (hU : IsOpen U) (T : Matrix (Fin n) (Fin n) ℂ) :
    IsSol A (fun z => Φ z * T) U := by
  intro j
  have hd : ∀ z ∈ U, HasDerivAt (fun z => (Φ z * T)ᵀ j) (A z *ᵥ (Φ z * T)ᵀ j) z := by
    intro z hz
    simp_rw [col_mul]
    have := HasDerivAt.sum (u := Finset.univ) (fun k _ => (h.hasDerivAt_col hU hz k).const_smul (T k j))
    convert this using 1
    · ext w; simp
    · rw [mulVec_sum]; simp [mulVec_smul]
  exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
    fun z hz => (hd z hz).deriv⟩

theorem IsSol.eqOn (h₁ : IsSol A Φ U) (h₂ : IsSol A Ψ U) (hU : IsPreconnected U) (ho : IsOpen U)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : Φ z₀ = Ψ z₀) : EqOn Φ Ψ U := by
  intro z hz
  have : ∀ j, (Φ z)ᵀ j = (Ψ z)ᵀ j := fun j =>
    solution_unique hU ho hA (h₁ j).1 (h₂ j).1 (h₁ j).2 (h₂ j).2 hz₀ (by rw [h]) hz
  ext i j
  have := congrFun (this j) i
  simpa using this

theorem IsSol.connection (h₁ : IsSol A Φ U) (h₂ : IsSol A Ψ U) (hU : IsPreconnected U)
    (ho : IsOpen U) (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hinv : IsUnit (Ψ z₀).det) : ∃ T : Matrix (Fin n) (Fin n) ℂ, ∀ z ∈ U, Φ z = Ψ z * T :=
  exists_connection hU ho hA (fun j => (h₁ j).1) (fun j => (h₂ j).1) (fun j => (h₁ j).2)
    (fun j => (h₂ j).2) hz₀ hinv

theorem IsSol.isUnit_det (h : IsSol A Φ U) (hU : IsPreconnected U) (ho : IsOpen U)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hinv : IsUnit (Φ z₀).det) {z : ℂ} (hz : z ∈ U) : IsUnit (Φ z).det := by
  by_contra hz1
  rw [isUnit_iff_ne_zero, not_not] at hz1
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz1
  set T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i _ => v i
  have hs := h.mul_const ho T
  have hcol : ∀ w, (Φ w * T)ᵀ = fun _ => Φ w *ᵥ v := by
    intro w; ext j i
    simp [T, Matrix.mul_apply, mulVec, dotProduct]
  -- pick any column (the matrix is nonempty since `v ≠ 0`)
  obtain ⟨j⟩ : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact hv0 (funext fun i => (hn.false i).elim)
  have hY : ∀ w, (Φ w * T)ᵀ j = Φ w *ᵥ v := fun w => by rw [hcol]
  have h0 : ∀ j, ((0 : Matrix (Fin n) (Fin n) ℂ)ᵀ j) = 0 := fun j => rfl
  have hzero : IsSol A (fun _ => (0 : Matrix (Fin n) (Fin n) ℂ)) U := fun j =>
    ⟨differentiableOn_const _, fun z _ => by simp only [h0, mulVec_zero]; simp⟩
  have := solution_unique hU ho hA (hs j).1 (hzero j).1 (hs j).2 (hzero j).2 hz
    (by simp only [hY, h0, hv]) hz₀
  simp only [hY, h0] at this
  exact (isUnit_iff_ne_zero.mp hinv) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, this⟩)

/-- assemble a matrix from its columns -/
def ofCols (Y : Fin n → ℂ → Fin n → ℂ) : ℂ → Matrix (Fin n) (Fin n) ℂ :=
  fun z => Matrix.of fun i j => Y j z i

theorem ofCols_col (Y : Fin n → ℂ → Fin n → ℂ) (z : ℂ) (j : Fin n) : (ofCols Y z)ᵀ j = Y j z := by
  ext i; rfl

theorem isSol_ofCols {Y : Fin n → ℂ → Fin n → ℂ} (hd : ∀ j, DifferentiableOn ℂ (Y j) U)
    (hY : ∀ j, ∀ z ∈ U, deriv (Y j) z = A z *ᵥ Y j z) : IsSol A (ofCols Y) U := by
  intro j
  simp only [ofCols_col]
  exact ⟨hd j, hY j⟩

theorem exists_isSol_upper (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z | 0 < z.im})
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (Φ₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Φ, IsSol A Φ {z | 0 < z.im} ∧ Φ z₀ = Φ₀ := by
  choose Y hYd hY0 hY using fun j => exists_solution_upperHalfPlane hA hz₀ (Φ₀ᵀ j)
  refine ⟨ofCols Y, isSol_ofCols hYd fun j z hz => hY j z hz, ?_⟩
  ext i j; simp [ofCols, hY0]

theorem exists_isSol_lower (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z | z.im < 0})
    {z₀ : ℂ} (hz₀ : z₀.im < 0) (Φ₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Φ, IsSol A Φ {z | z.im < 0} ∧ Φ z₀ = Φ₀ := by
  choose Y hYd hY0 hY using fun j => exists_solution_lowerHalfPlane hA hz₀ (Φ₀ᵀ j)
  refine ⟨ofCols Y, isSol_ofCols hYd fun j z hz => hY j z hz, ?_⟩
  ext i j; simp [ofCols, hY0]

theorem exists_isSol_ball {R : ℝ} (hR : 0 < R) {z₀ : ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball z₀ R))
    (Φ₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Φ, IsSol A Φ (ball z₀ R) ∧ Φ z₀ = Φ₀ := by
  choose Y hYd hY0 hY using fun j => exists_solution_ball hR A hA (Φ₀ᵀ j)
  refine ⟨ofCols Y, isSol_ofCols hYd fun j z hz => hY j z hz, ?_⟩
  ext i j; simp [ofCols, hY0]

theorem IsSol.congr_A {A' : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : IsSol A Φ U) (he : EqOn A A' U) :
    IsSol A' Φ U := fun j => ⟨(h j).1, fun z hz => by rw [(h j).2 z hz, he hz]⟩

/-- From Frobenius data `ξY' + eY = C(ξ)Y` to a matrix solution `exp(e L(z)) Y(φ(z))` of
`Φ' = (φ'/φ) C(φ) Φ`, with `L` a branch of `log φ`. -/
theorem isSol_frob {S D : Set ℂ} (hD : IsOpen D) (hS : IsOpen S) {φ dφ L : ℂ → ℂ}
    {C : ℂ → Matrix (Fin n) (Fin n) ℂ} {e : Fin n → ℂ} {Y : Fin n → ℂ → Fin n → ℂ}
    (hφ : ∀ z ∈ D, HasDerivAt φ (dφ z) z) (hφS : MapsTo φ D S) (hφ0 : ∀ z ∈ D, φ z ≠ 0)
    (hL : ∀ z ∈ D, HasDerivAt L (dφ z / φ z) z)
    (hYd : ∀ j, DifferentiableOn ℂ (Y j) S)
    (hY : ∀ j, ∀ ξ ∈ S, ξ • deriv (Y j) ξ + e j • Y j ξ = C ξ *ᵥ Y j ξ) :
    IsSol (fun z => (dφ z / φ z) • C (φ z))
      (ofCols fun j z => Complex.exp (e j * L z) • Y j (φ z)) D := by
  refine isSol_ofCols (U := D) (fun j z hz => ?_) (fun j z hz => ?_)
  all_goals
    have hYz : HasDerivAt (Y j) (deriv (Y j) (φ z)) (φ z) :=
      ((hYd j).differentiableAt (hS.mem_nhds (hφS hz))).hasDerivAt
    have hcomp : HasDerivAt (fun z => Y j (φ z)) (dφ z • deriv (Y j) (φ z)) z :=
      hYz.scomp z (hφ z hz)
    have hexp : HasDerivAt (fun z => Complex.exp (e j * L z))
        (Complex.exp (e j * L z) * (e j * (dφ z / φ z))) z :=
      ((hL z hz).const_mul (e j)).cexp
    have htot : HasDerivAt (fun z => Complex.exp (e j * L z) • Y j (φ z))
        (Complex.exp (e j * L z) • dφ z • deriv (Y j) (φ z) +
          (Complex.exp (e j * L z) * (e j * (dφ z / φ z))) • Y j (φ z)) z := hexp.smul hcomp
  · exact htot.differentiableAt.differentiableWithinAt
  · rw [htot.deriv, smul_mulVec, mulVec_smul, ← hY j (φ z) (hφS hz)]
    have h0 := hφ0 z hz
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

end Fuchs
