import P.Grid.GridMatrix
import P.Grid.Triple

/-!
# Grid/GridRun — the grid matrix vanishes at the run roots (the base order of (O2))

w1-second.tex (O2), first sentence: at `ξ = ζ^s`, `s ∈ S`, all inputs have list sums zero, so
`𝓛(ξ, δ) = 0` (`J` sees only list sums) and every minor of order `q` of `𝓛(T, δ)` is divisible by
`(T − ξ)^q` (`gridL_minor_dvd_run`, `gridL_minor_dvd_run_grid`). The additional order `(b_D − g)ν` of the
`δ^{2b_Dν}`-coefficients (second half of (O2)) is not proved here.
-/

open Matrix Polynomial Kronecker

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

theorem pureTensor_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (X : Idx m₁ m₂ m₃ → Matrix ι ι K) :
    (∑ v, contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K)
      (Pi.single v 1) ⊗ₖ X v) =
      (crossBlock (listMat X)).submatrix (fun p => (listOf p.1, p.2)) (fun p => (listOf p.1, p.2)) := by
  classical
  ext ⟨a, α⟩ ⟨b, β⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, submatrix_apply, crossBlock]
  rw [crossBlocks_apply]
  have hcon : ∀ v, contract (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → K)
      (Pi.single v 1) a b = Jform v a b := by
    intro v
    simp only [contract, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  simp only [hcon, Jform_eq, listMat, Matrix.sum_apply, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun v : Idx m₁ m₂ m₃ => listOf v)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.1 hv).2]

theorem crossBlock_zero {ι : Type*} {R : Type*} [CommRing R] :
    crossBlock (fun _ : Fin 3 => (0 : Matrix ι ι R)) = 0 := by
  ext ⟨i, α⟩ ⟨j, β⟩
  fin_cases i <;> fin_cases j <;> simp [crossBlock, crossBlocks]

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem listMat_rootX {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ)
    (ξ δ₀ : ℂ) (l : Fin 3) :
    listMat (rootX T Q c y ξ δ₀) l = listSum l (Vz T Q c ξ) • (1 : Matrix (ι n₀) (ι n₀) ℂ) +
      ∑ j, δ₀ • (listSum l (Vz T Q (y j 0) ξ) • pairP j + listSum l (Vz T Q (y j 1) ξ) • pairQ j) := by
  simp only [listMat, rootX, listSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
    Finset.sum_smul, Finset.smul_sum]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]

/-- **the base order of (O2)**: if all inputs have list sums zero at `ξ`, every minor of order `q`
of `𝓛(T, δ)` is divisible by `(T − ξ)^q` -/
theorem gridL_minor_dvd_run (hL : T.LiftAvoid) {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ : ξ ^ Q = 1)
    (hc0 : ∀ l, listSum l (Vz T Q c ξ) = 0) (hy0 : ∀ j k l, listSum l (Vz T Q (y j k) ξ) = 0)
    {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × ι n₀) :
    (X - Polynomial.C (Polynomial.C ξ)) ^ q ∣ ((gridL T Q c y).submatrix I J).det := by
  apply dvd_of_forall_specδ
  intro δ₀
  have e : specδ δ₀ ((gridL T Q c y).submatrix I J).det =
      (((gridL T Q c y).map (specδ δ₀)).submatrix I J).det := by
    rw [RingHom.map_det]; rfl
  rw [e]
  have hzero : ((gridL T Q c y).map (specδ δ₀)).map (Polynomial.eval ξ) = 0 := by
    rw [gridL_root T Q hL c y hξ0 hξ δ₀, pureTensor_eq]
    have hl : listMat (rootX T Q c y ξ δ₀) = fun _ => 0 := by
      funext l
      rw [listMat_rootX, hc0, zero_smul, zero_add]
      exact Finset.sum_eq_zero fun j _ => by rw [hy0, hy0, zero_smul, zero_smul, add_zero, smul_zero]
    rw [hl, crossBlock_zero]
    ext p p'
    simp
  have hrank : (((gridL T Q c y).map (specδ δ₀)).map (Polynomial.eval ξ)).rank ≤ 0 := by
    rw [hzero, rank_zero]
  have := pow_dvd_minor_of_rank _ ξ 0 hrank I J
  simpa using this

/-- **the base order of (O2) at the grid data**: at a run frequency `s`, for base and direction
inputs supported on the digits and vanishing at `s` (as all inputs of `W_l` do) -/
theorem gridL_minor_dvd_run_grid (MM : MatchedMinimum m₁ m₂ m₃) {n₀ : ℕ}
    (c : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) (s : ZMod Q)
    (hc : ∀ l u, u ∉ digits MM Q l → c l u = 0) (hcs : ∀ l, transformOf Q (c l) s = 0)
    (hy : ∀ j k l u, u ∉ digits MM Q l → y j k l u = 0) (hys : ∀ j k l, transformOf Q (y j k l) s = 0)
    {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × ι n₀) :
    (X - Polynomial.C (Polynomial.C (ell Q s))) ^ q ∣ ((gridL MM.T Q c y).submatrix I J).det := by
  refine gridL_minor_dvd_run MM.T Q MM.liftAvoid c y (pow_ne_zero _ (zeta_ne_zero Q))
    (by show (zeta Q ^ s.val) ^ Q = 1
        rw [← pow_mul, mul_comm, pow_mul, (zeta_prim Q).pow_eq_one, one_pow]) ?_ ?_ I J
  · intro l
    show listSum l (Vz MM.T Q c (ell Q s)) = 0
    rw [listSum_Vz Q MM c hc l s]
    exact hcs l
  · intro j k l
    show listSum l (Vz MM.T Q (y j k) (ell Q s)) = 0
    rw [listSum_Vz Q MM (y j k) (hy j k) l s]
    exact hys j k l

end Circle.Grid
