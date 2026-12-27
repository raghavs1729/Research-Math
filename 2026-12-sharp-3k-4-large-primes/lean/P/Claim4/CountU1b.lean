import P.Claim4.CountU1
import P.Claim4.R1

/-!
# `count`, (U1), part 2: `rank Γ ≤ b_D ν` over `ℂ(T)` (paper Lemma gridgeneric, upper bound)

`Trio.rank_Γ_le_of_block`: for grid inputs `x` whose matrix `𝖬_x(T)` has a nonsingular block `r₀ × c₀` of size the
generic rank `ρ` of `ι_x τ_z`, and any direction inputs, every adapted basis `D` of the grid pencil has
`rank D.Γ ≤ b_D 2^N`: `rank D.Γ = Σ_ε rank gMat(𝖬_x, σ_ε, 𝖬_{y_{j,0}}, −𝖬_{y_{j,1}})` (`kron_rank_Γ`), and
`𝖬_y(T) = Δ (ι_{ỹ} τ_{T^Q}) Δ` (`gridMat_map_eq`), so each term is `tau_point_le` at `z₀ = T^Q`, after removing `Δ`
(`rank_gMat_diag_conj`).

`Trio.u1_generic`: generically in the inputs (large band, admissible order), such a block exists (`generic_of_spec`
with the specialization `psiF` of (R1)), so `rank D.Γ ≤ b_D 2^N` for every adapted basis.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "φ" => algebraMap ℂ[X] Trio.RatT

namespace Trio

/-- the input on one list -/
def onL {Q : ℕ} (l : Fin 3) (y : ZMod Q → ℂ) : Fin 3 → ZMod Q → ℂ := fun l' => if l' = l then y else 0

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- the input vector `x̃_u = T^{shift u} x_u(T)` over `ℂ(T)` -/
def tilIn (x : Fin 3 → ZMod Q → ℂ) : Idx m₁ m₂ m₃ → RatT :=
  fun u => (φ X) ^ T.shiftOf Q u * φ (T.inputVec Q x (fun _ => True) u)


theorem tilIn_onL (l : Fin 3) (y : ZMod Q → ℂ) : T.tilIn Q (onL l y) ∈ onList l := by
  intro v hv
  simp only [tilIn, inputVec, true_implies, if_true, onL, if_neg hv, arcPoly_zero, map_zero, mul_zero]

theorem X_ne_zero' : (φ X : RatT) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] RatT)).2 Polynomial.X_ne_zero

/-- **(U1) at one input**: a nonsingular block of the generic size bounds `rank Γ` by `b_D ν` -/
theorem rank_Γ_le_of_block (ok : T.GridOK Q) {N : ℕ} (lj : Fin N → Fin 3) {ρ : ℕ}
    (hρ : (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank = ρ) (r₀ c₀ : Fin ρ → Idx m₁ m₂ m₃)
    (x : Fin 3 → ZMod Q → ℂ) (y : Fin N → Fin 2 → ZMod Q → ℂ)
    (hdet : (((T.gridMat Q x).map φ).submatrix r₀ c₀).det ≠ 0)
    (D : Claim4.Adapted (T.secBase Q N x) (T.secDir Q N lj y)) :
    D.Γ.rank ≤ T.bGen * 2 ^ N := by
  classical
  set Δ : Idx m₁ m₂ m₃ → RatT := fun v => (φ X) ^ T.shiftOf Q v
  have hΔ : ∀ v, Δ v ≠ 0 := fun v => zpow_ne_zero _ X_ne_zero'
  set z₀ : RatT := (φ X) ^ Q
  have hz₀ : z₀ ≠ 0 := pow_ne_zero _ X_ne_zero'
  set gm : (Fin 3 → ZMod Q → ℂ) → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) RatT :=
    fun x' => contract (T.tauZ z₀) (T.tilIn Q x')
  have hgm : ∀ x', (T.gridMat Q x').map φ = diagonal Δ * gm x' * diagonal Δ := fun x' =>
    T.gridMat_map_eq Q ok x'
  set M₀ := (T.gridMat Q x).map φ
  have hM₀ : M₀ = diagonal Δ * gm x * diagonal Δ := hgm x
  set A : Fin N → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) RatT := fun j => (T.gridMatOn Q (lj j) (y j 0)).map φ
  set B : Fin N → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) RatT := fun j => (T.gridMatOn Q (lj j) (y j 1)).map φ
  have hA : ∀ j, A j = diagonal Δ * gm (onL (lj j) (y j 0)) * diagonal Δ := fun j => by
    simp only [A]; rw [gridMatOn_eq_gridMat, hgm]; rfl
  have hB : ∀ j, B j = diagonal Δ * gm (onL (lj j) (y j 1)) * diagonal Δ := fun j => by
    simp only [B]; rw [gridMatOn_eq_gridMat, hgm]; rfl
  have hM₀alt : M₀ᵀ = -M₀ := map_alt (T.gridMat_alt Q x)
  have hAalt : ∀ j, (A j)ᵀ = -A j := fun j => map_alt (T.gridMatOn_alt Q _ _)
  have hBalt : ∀ j, (B j)ᵀ = -B j := fun j => map_alt (T.gridMatOn_alt Q _ _)
  have hDu : IsUnit (diagonal Δ).det := by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => hΔ v)
  have hgen : ∀ x₁ : Idx m₁ m₂ m₃ → RatT, (contract (T.tauZ z₀) x₁).rank ≤ ρ := fun x₁ =>
    (T.rank_tauZ_le_gen hz₀ x₁).trans hρ.le
  have hrk : M₀.rank = Fintype.card (Fin ρ) := by
    rw [Fintype.card_fin]
    refine le_antisymm ?_ (Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r₀ c₀ hdet)
    rw [hM₀, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hDu, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hDu]
    exact hgen _
  have hdirOf : ∀ z : Fin N × Fin 2, ∃ x₁ : Idx m₁ m₂ m₃ → RatT,
      Claim4.dirOf A B z = diagonal Δ * contract (T.tauZ z₀) x₁ * diagonal Δ := by
    rintro ⟨j, t⟩
    fin_cases t
    · exact ⟨_, show (if (0 : Fin 2) = 0 then A j else B j) = _ by rw [if_pos rfl, hA j]⟩
    · exact ⟨_, show (if (1 : Fin 2) = 0 then A j else B j) = _ by rw [if_neg (by decide), hB j]⟩
  have hpair : ∀ (z w : Fin N × Fin 2) (s : RatT), (M₀ + s • (Claim4.dirOf A B z + Claim4.dirOf A B w)).rank ≤
      M₀.rank := by
    intro z w s
    obtain ⟨a, ha⟩ := hdirOf z
    obtain ⟨b, hb⟩ := hdirOf w
    have e : M₀ + s • (Claim4.dirOf A B z + Claim4.dirOf A B w) =
        diagonal Δ * contract (T.tauZ z₀) (T.tilIn Q x + s • (a + b)) * diagonal Δ := by
      rw [ha, hb, hM₀, contract_add_C4, contract_smul_C4, contract_add_C4]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hDu, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hDu, hrk,
      Fintype.card_fin]
    exact hgen _
  have hsb : T.secBase Q N x = M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) RatT) := rfl
  have hsd : T.secDir Q N lj y = ∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) RatT) +
      B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) RatT)) := rfl
  have hkr := Claim4.kron_rank_Γ M₀ A B hM₀alt hAalt hBalt r₀ c₀ hdet hrk hpair (hsb ▸ hsd ▸ D)
  have hΓ : D.Γ.rank = (hsb ▸ hsd ▸ D : Claim4.Adapted (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) RatT))
      (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) RatT) +
        B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) RatT)))).Γ.rank := by
    rfl
  rw [hΓ, hkr]
  have hterm : ∀ ε : Aux N, (Claim4.gMat M₀ r₀ c₀ (Claim4.sgnAux ε) A (fun j => -B j)).rank ≤ T.bGen := by
    intro ε
    set σ : Fin N → ℂ := fun j => if ε j = 0 then 1 else -1
    have hσ : (Claim4.sgnAux ε : Fin N → RatT) = fun j => algebraMap ℂ RatT (σ j) := by
      funext j; simp only [Claim4.sgnAux, σ]; split_ifs <;> simp
    have hnegB : (fun j => -B j) = fun j => diagonal Δ * (-gm (onL (lj j) (y j 1))) * diagonal Δ := by
      funext j; rw [hB j]; simp
    have hA' : A = fun j => diagonal Δ * gm (onL (lj j) (y j 0)) * diagonal Δ := funext hA
    have hdet' : ((gm x).submatrix r₀ c₀).det ≠ 0 := by
      intro h0; apply hdet
      rw [hM₀, Claim4.det_diag_conj _ hΔ, h0, mul_zero]
    rw [hσ, hnegB, hA', hM₀,
      Claim4.rank_gMat_diag_conj Δ hΔ]
    exact T.tau_point_le hρ lj σ r₀ c₀ z₀ hz₀ (T.tilIn Q x) (fun j => T.tilIn Q (onL (lj j) (y j 0)))
      (fun j => T.tilIn Q (onL (lj j) (y j 1))) (fun j => T.tilIn_onL Q _ _) (fun j => T.tilIn_onL Q _ _) hdet'
  have := Finset.sum_le_sum fun ε (_ : ε ∈ (Finset.univ : Finset (Aux N))) => hterm ε
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, mul_comm] at this
  exact this

/-- **(U1), generically**: `rank Γ ≤ b_D ν` for every adapted basis of the grid pencil, for every direction inputs -/
theorem u1_generic (MM : MatchedMinimum m₁ m₂ m₃) {N : ℕ} (lj : Fin N → Fin 3) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) N → ℂ =>
        ∀ y : Fin N → Fin 2 → ZMod Q → ℂ,
        ∀ D : Claim4.Adapted (MM.T.secBase Q N (Trio.baseIn Q _ (digits MM Q) c)) (MM.T.secDir Q N lj y),
          D.Γ.rank ≤ MM.T.bGen * 2 ^ N := by
  classical
  obtain ⟨L₁, q₁, hq₁, hone⟩ := hone_of_grid MM
  refine ⟨L₁, q₁, hq₁, fun L hL Q _ hqQ ok => ?_⟩
  set T := MM.T
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  set X0 := digits MM Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hon := hone L hL Q hqQ
  set ψ := T.psiF Q R X0 N hQ hon
  set M := contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen
  obtain ⟨r₀, c₀, hδ⟩ := Circle.GenRank.exists_submatrix_det_ne_zero M
  set d := ((T.univB Q R X0 N).submatrix r₀ c₀).det
  have hdetM0 : ((T.M0F Q N hQ).submatrix r₀ c₀).det ≠ 0 := by
    rw [M0F_eq, show (M.map ((embed m₁ m₂ m₃ N).comp (powHom Q hQ))).submatrix r₀ c₀ =
      (M.submatrix r₀ c₀).map ((embed m₁ m₂ m₃ N).comp (powHom Q hQ)) from rfl,
      show ((M.submatrix r₀ c₀).map ((embed m₁ m₂ m₃ N).comp (powHom Q hQ))).det =
        ((embed m₁ m₂ m₃ N).comp (powHom Q hQ)) (M.submatrix r₀ c₀).det from (RingHom.map_det _ _).symm]
    exact (_root_.map_ne_zero _).2 hδ
  have hψd : ψ d ≠ 0 := by
    rw [show ψ d = (((T.univB Q R X0 N).map ψ).submatrix r₀ c₀).det from RingHom.map_det _ _,
      T.psiF_univB Q R X0 N hQ hon ok, Claim4.det_diag_conj _ (T.DeltaF_ne_zero Q N)]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hdetM0 <;>
      exact Finset.prod_ne_zero_iff.2 fun i _ => T.DeltaF_ne_zero Q N _
  have hgen := Claim4.generic_of_spec (T.univB Q R X0 N) d ψ 0 hψd (Nat.zero_le _)
  refine hgen.mono fun c ⟨hdc, _⟩ y D => ?_
  have hdet : (((T.gridMat Q (baseIn Q R X0 c)).map φ).submatrix r₀ c₀).det ≠ 0 := by
    rw [← univB_spec, show (((T.univB Q R X0 N).map (specC c)).map φ).submatrix r₀ c₀ =
      (((T.univB Q R X0 N).submatrix r₀ c₀).map (specC c)).map φ from rfl,
      show ((((T.univB Q R X0 N).submatrix r₀ c₀).map (specC c)).map φ).det =
        φ (((T.univB Q R X0 N).submatrix r₀ c₀).map (specC c)).det from (RingHom.map_det _ _).symm,
      show (((T.univB Q R X0 N).submatrix r₀ c₀).map (specC c)).det = specC c d from (RingHom.map_det _ _).symm]
    exact hdc
  exact T.rank_Γ_le_of_block Q ok lj rfl r₀ c₀ _ y hdet D

end Trio


end Circle
