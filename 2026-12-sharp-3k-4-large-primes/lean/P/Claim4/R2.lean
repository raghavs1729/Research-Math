import P.Claim4.R2Root

/-!
# (R2) proved, in the corrected form (full-rank blocks): `γ ≤ g ν` at the run roots

**Statement finding.** (R2) of `Trio.RankHyps2` quantifies over principal blocks `b` of `N₁(ζ^s)` of every size `m`
with `N₁(ζ^s)[b,b]` nonsingular. For `m < rank N₁(ζ^s)` the matrix `ΓB` in those block coordinates is not the quadratic
coefficient `Γ(0)` of the simultaneous test (the Schur complement of `N₁(ζ^s)` off `b` is not zero, `adaptedBlock`
does not apply), and the source (w1-second.tex, (O2): "eliminating a fixed nonsingular block", with the scalar part of
rank `2r`) bounds only `rank Γ(0)`. The only use (`minorP_dvd_run_extra`) takes `m = rank N₁(ζ^s)`
(`exists_principal_block`). `Trio.R2Full` is (R2) restricted to `m = rank N₁(ζ^s)`; `Trio.r2_full` proves it.

Proof at generic inputs and a run root `ξ`: by B2.8 genericity (`generic_btest`) and the scalar test the simultaneous
test `B(V(s), P(s))` has the generic rank `ρ_g = rank M₀ = ρ₀` (`M₀` the scalar test's matrix); `N₁(ξ) = 𝖬¹_x(ξ) ⊗ I`
with `𝖬¹_x(ξ) = (Q/ξ) Δ B(V(s),P(s)) Δ` (`G1_root_eq`), maximal in all pencils (`rank_G1_le`); `γ = rank ΓB = rank Γ`
of the explicit adapted basis (`rank_ΓB_eq`), `= Σ_ε rank gMat(…)` (`kron_rank_Γ`), and each sign pattern is a
combination of second forms of the simultaneous test at a complex point of generic rank, `≤ g` (`sim_point_le`).
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "φ" => algebraMap ℂ[X] Trio.RatT

/-- the rank of `𝖬¹_c(ξ)` at a run root is at most the generic rank of `ι_x τ_z` -/
theorem rank_G1_le (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ok : MM.T.GridOK Q)
    (c : Fin 3 → ZMod Q → ℂ) (s : ZMod Q) (hc : ∀ l u, u ∉ digits MM Q l → c l u = 0)
    (hcs : ∀ l, transformOf Q (c l) s = 0) :
    ((MM.T.G1 Q (Grid.ell Q s) c).map (eval (Grid.ell Q s))).rank ≤
      (contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank := by
  have h0 := gridMat_eval_run MM Q c s hc hcs
  refine (Claim4.rank_eval_le _ _).trans ?_
  have e1 := MM.T.gridMat_eq_G1 Q h0
  have hX : IsUnit (φ (X - Polynomial.C (Grid.ell Q s))) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_sub_C_ne_zero _))
  have e2 : (Grid.gridMat MM.T Q c).map φ = φ (X - Polynomial.C (Grid.ell Q s)) • (MM.T.G1 Q (Grid.ell Q s) c).map φ := by
    rw [e1]; ext; simp
  have e3 : Grid.gridMat MM.T Q c = MM.T.gridMat Q (fun l => transformOf Q (c l)) := by
    rw [← Trio.gridMat_eq MM.T Q ok]
    congr 1
    funext l u
    exact (Grid.coefL_transformOf Q (hc l) u).symm
  calc ((MM.T.G1 Q (Grid.ell Q s) c).map φ).rank = ((Grid.gridMat MM.T Q c).map φ).rank := by
        rw [e2, Claim4.rank_smul_of_isUnit hX]
    _ ≤ _ := by rw [e3]; exact MM.T.rank_gridMat_le_gen Q ok _

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- **(R2), corrected**: `γ ≤ g ν` at the run roots, for principal blocks of size `rank N₁(ζ^s)` -/
def R2Full (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    ∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀)
      (hb : Function.Injective b),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).submatrix b b).map (eval (Grid.ell Q s))).det ≠ 0 →
      m = ((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).map (eval (Grid.ell Q s))).rank →
        gamRoot Q MM.T (Grid.ell Q s) lj (baseIn Q _ (digits MM Q) c) (dirIn Q _ (digits MM Q) lj c) b hb ≤
          MM.T.gGen * 2 ^ n₀

theorem exists_block_of_rank {F : Type*} [Field F] {ι : Type*} [Fintype ι] (A : Matrix ι ι F) {ρ : ℕ}
    (h : A.rank = ρ) : ∃ r c : Fin ρ → ι, (A.submatrix r c).det ≠ 0 := by
  subst h; exact Circle.GenRank.exists_submatrix_det_ne_zero A

end Trio

end Circle
