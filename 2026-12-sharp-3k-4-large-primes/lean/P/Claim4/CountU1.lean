import P.Claim4.R2Sim

/-!
# `count`, (U1), part 1: combinations of second forms of the D-test at any point are bounded by `b_D`

`Trio.tau_point_le`: over any field `F ⊇ ℂ`, at a point `(z₀, x₀)` (`z₀ ≠ 0`) where `ι_{x₀} τ_{z₀}` has a nonsingular
block of size the generic rank, for directions `p_j, q_j` on the list `lj j` and complex coefficients `σ_j`,
`rank gMat(ι_{x₀} τ_{z₀}, σ, ι_p τ_{z₀}, −ι_q τ_{z₀}) ≤ b_D` (the generic value `bGen`).

Proof as `sim_point_le`: the universal matrix over `ℂ[directions, z, x]` (with `τ̃_z = z^{Kmax} τ_z`) specializes to
the point (up to a unit, `gMat_smul`); its rank over the fraction field is attained by a minor that survives a
specialization of the direction variables in `ℂ(z, x)`, `(z, x) ↦` the generic point, where it is a combination of
second forms of the D-test at the generic point, of rank `≤ b_D` (`rank_gMat_le_bMax`, `isMax_tauZ_gen`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- the direction variables of the D-test: `(pair, side, coordinate)` -/
abbrev DVar (m₁ m₂ m₃ N : ℕ) := Fin N × Fin 2 × Idx m₁ m₂ m₃

/-- the universal ring `ℂ[directions, z, x]` -/
abbrev RD (m₁ m₂ m₃ N : ℕ) := MvPolynomial (DVar m₁ m₂ m₃ N ⊕ Option (Idx m₁ m₂ m₃)) ℂ

variable {N : ℕ}

/-- the universal base `ι_x τ̃_z` -/
def baseD : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RD m₁ m₂ m₃ N) :=
  contr (T.tauPow (MvPolynomial.X (Sum.inr none))) fun v => MvPolynomial.X (Sum.inr (some v))

/-- the universal directions -/
def dirD (lj : Fin N → Fin 3) (j : Fin N) (k : Fin 2) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RD m₁ m₂ m₃ N) :=
  contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (restr (lj j) fun v => MvPolynomial.X (Sum.inl (j, k, v)))

/-- **the universal combination** -/
def GD (lj : Fin N → Fin 3) (σ : Fin N → ℂ) {ρ : ℕ} (r c : Fin ρ → Idx m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RD m₁ m₂ m₃ N) :=
  Claim4.gMat (T.baseD (N := N)) r c (fun j => MvPolynomial.C (σ j)) (fun j => T.dirD lj j 0)
    (fun j => -T.dirD lj j 1)

theorem contr_tauPow_map {F : Type*} [Field F] {A : Type*} [CommRing A] (f : A →+* F) (Z : A) (hZ : f Z ≠ 0)
    (x : Idx m₁ m₂ m₃ → A) :
    (contr (T.tauPow Z) x).map f = (f Z) ^ T.Kmax • contract (T.tauZ (f Z)) (fun v => f (x v)) := by
  rw [contr_map, ← contract_tauPow T hZ]
  simp only [map_tauPow]
  rfl

/-- **the D-test at any point: combinations of second forms are bounded by `b_D`** -/
theorem tau_point_le {ρ : ℕ} (hrkg : (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank = ρ)
    (lj : Fin N → Fin 3) (σ : Fin N → ℂ) (r c : Fin ρ → Idx m₁ m₂ m₃)
    {F : Type*} [Field F] [Algebra ℂ F] (z₀ : F) (hz₀ : z₀ ≠ 0) (x₀ : Idx m₁ m₂ m₃ → F)
    (p q : Fin N → Idx m₁ m₂ m₃ → F) (hp : ∀ j, p j ∈ onList (lj j)) (hq : ∀ j, q j ∈ onList (lj j))
    (hδ : ((contract (T.tauZ z₀) x₀).submatrix r c).det ≠ 0) :
    (Claim4.gMat (contract (T.tauZ z₀) x₀) r c (fun j => algebraMap ℂ F (σ j))
      (fun j => contract (T.tauZ z₀) (p j)) (fun j => -contract (T.tauZ z₀) (q j))).rank ≤ T.bGen := by
  classical
  set G := T.GD lj σ r c with hGdef
  set val : DVar m₁ m₂ m₃ N ⊕ Option (Idx m₁ m₂ m₃) → F :=
    Sum.elim (fun d => if d.2.1 = 0 then p d.1 d.2.2 else q d.1 d.2.2) (fun o => Option.elim o z₀ x₀)
  set ev : RD m₁ m₂ m₃ N →+* F := MvPolynomial.eval₂Hom (algebraMap ℂ F) val
  have hevZ : ev (MvPolynomial.X (Sum.inr none)) = z₀ := MvPolynomial.eval₂Hom_X' _ _ _
  have hu : IsUnit (z₀ ^ T.Kmax) := (isUnit_iff_ne_zero.2 hz₀).pow _
  have hbase : (T.baseD (N := N)).map ev = z₀ ^ T.Kmax • contract (T.tauZ z₀) x₀ := by
    rw [baseD, contr_tauPow_map T ev _ (by rw [hevZ]; exact hz₀), hevZ]
    congr 2
    funext v; exact MvPolynomial.eval₂Hom_X' _ _ _
  have hdir : ∀ j k, (T.dirD lj j k).map ev =
      z₀ ^ T.Kmax • contract (T.tauZ z₀) (if k = 0 then p j else q j) := by
    intro j k
    rw [dirD, contr_tauPow_map T ev _ (by rw [hevZ]; exact hz₀), hevZ, restr_map _ (map_zero _)]
    congr 2
    have e1 : (fun v => ev (MvPolynomial.X (Sum.inl (j, k, v)))) = if k = 0 then p j else q j := by
      funext v
      simp only [ev, MvPolynomial.eval₂Hom_X', val, Sum.elim_inl]
      split_ifs <;> rfl
    rw [e1]
    split_ifs
    · exact restr_of_onList (hp j)
    · exact restr_of_onList (hq j)
  have hGev : G.map ev = Claim4.gMat (z₀ ^ T.Kmax • contract (T.tauZ z₀) x₀) r c (fun j => algebraMap ℂ F (σ j))
      (fun j => z₀ ^ T.Kmax • contract (T.tauZ z₀) (p j))
      (fun j => z₀ ^ T.Kmax • -contract (T.tauZ z₀) (q j)) := by
    rw [hGdef, GD, Claim4.gMat_map, hbase]
    congr 1
    · funext j; simp [ev]
    · funext j; rw [hdir j 0, if_pos rfl]
    · funext j; rw [Claim4.mapR_neg, hdir j 1, if_neg (by decide), smul_neg]
  obtain ⟨u, hu', hsm⟩ := Claim4.gMat_smul (z₀ ^ T.Kmax) hu (contract (T.tauZ z₀) x₀) r c
    (fun j => algebraMap ℂ F (σ j)) (fun j => contract (T.tauZ z₀) (p j))
    (fun j => -contract (T.tauZ z₀) (q j))
  rw [← Claim4.rank_smul_of_isUnit hu', ← hsm, ← hGev]
  refine (Claim4.rank_map_le_rank_fraction ev G).trans ?_
  -- the generic point
  obtain ⟨r', c', hm⟩ := Claim4.exists_det_ne_zero_of_rank_fraction G
  set d := ((T.baseD (N := N)).submatrix r c).det
  have hd : d ≠ 0 := by
    intro h0; apply hδ
    have h1 : ev d = (((T.baseD (N := N)).map ev).submatrix r c).det := RingHom.map_det _ _
    rw [h0, map_zero, hbase, show (z₀ ^ T.Kmax • contract (T.tauZ z₀) x₀).submatrix r c =
      z₀ ^ T.Kmax • (contract (T.tauZ z₀) x₀).submatrix r c from rfl, det_smul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hu.ne_zero)
  obtain ⟨c₁, hc₁⟩ := exists_spec_ne_zero_gen (mul_ne_zero hm hd)
  set gen : RD m₁ m₂ m₃ N →+* K1 m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (K1 m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  rw [map_mul] at hc₁
  have hG' := left_ne_zero_of_mul hc₁
  have hd' := right_ne_zero_of_mul hc₁
  refine (Claim4.le_rank_map_of_det gen G r' c' hG').trans ?_
  have hgZ : gen (MvPolynomial.X (Sum.inr none)) = zGen := MvPolynomial.eval₂Hom_X' _ _ _
  have hgu : IsUnit ((zGen : K1 m₁ m₂ m₃) ^ T.Kmax) := (isUnit_iff_ne_zero.2 zGen_ne_zero).pow _
  set pD : Fin N → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃ := fun j => restr (lj j) fun v => c₁ (j, 0, v)
  set qD : Fin N → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃ := fun j => restr (lj j) fun v => c₁ (j, 1, v)
  have hbaseg : (T.baseD (N := N)).map gen = (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • contract (T.tauZ zGen) xGen := by
    rw [baseD, contr_tauPow_map T gen _ (by rw [hgZ]; exact zGen_ne_zero), hgZ]
    congr 2
    funext v; exact MvPolynomial.eval₂Hom_X' _ _ _
  have hdirg : ∀ j k, (T.dirD lj j k).map gen = (zGen : K1 m₁ m₂ m₃) ^ T.Kmax •
      contract (T.tauZ zGen) (restr (lj j) fun v => c₁ (j, k, v)) := by
    intro j k
    rw [dirD, contr_tauPow_map T gen _ (by rw [hgZ]; exact zGen_ne_zero), hgZ, restr_map _ (map_zero _)]
    congr 3
    funext v; exact MvPolynomial.eval₂Hom_X' _ _ _
  have hGg : G.map gen = Claim4.gMat ((zGen : K1 m₁ m₂ m₃) ^ T.Kmax • contract (T.tauZ zGen) xGen) r c
      (fun j => algebraMap ℂ (K1 m₁ m₂ m₃) (σ j))
      (fun j => (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • contract (T.tauZ zGen) (pD j))
      (fun j => (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • -contract (T.tauZ zGen) (qD j)) := by
    rw [hGdef, GD, Claim4.gMat_map, hbaseg]
    congr 1
    · funext j; simp [gen]
    · funext j; exact hdirg j 0
    · funext j; rw [Claim4.mapR_neg, hdirg j 1, smul_neg]
  obtain ⟨u₂, hu₂, hsm₂⟩ := Claim4.gMat_smul ((zGen : K1 m₁ m₂ m₃) ^ T.Kmax) hgu
    (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen) r c
    (fun j => algebraMap ℂ (K1 m₁ m₂ m₃) (σ j)) (fun j => contract (T.tauZ zGen) (pD j))
    (fun j => -contract (T.tauZ zGen) (qD j))
  rw [hGg, hsm₂, Claim4.rank_smul_of_isUnit hu₂]
  -- the bound by `b_D`
  set M₀ := contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen
  have halt : M₀ᵀ = -M₀ := by
    rw [show M₀ = contr (altE fun i j k => (zGen : K1 m₁ m₂ m₃) ^ (-(T.K i j k))) xGen from rfl,
      contr_altE_transpose]
  have hδg : (M₀.submatrix r c).det ≠ 0 := by
    intro h0; apply hd'
    rw [show gen d = (((T.baseD (N := N)).map gen).submatrix r c).det from RingHom.map_det _ _, hbaseg,
      show ((zGen : K1 m₁ m₂ m₃) ^ T.Kmax • M₀).submatrix r c = (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • M₀.submatrix r c
        from rfl, det_smul, h0, mul_zero]
  have hrk : M₀.rank = Fintype.card (Fin ρ) := by rw [Fintype.card_fin]; exact hrkg
  have hpq : ∀ a, (pD a, -qD a) ∈ (pairsD : Set ((Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃) × (Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃))) := by
    intro a
    refine ⟨lj a, fun v hv => if_neg hv, ?_⟩
    have h1 : qD a ∈ (onList (lj a) : Submodule (K1 m₁ m₂ m₃) (Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃)) :=
      fun v hv => if_neg hv
    exact Submodule.neg_mem _ h1
  have hb := Claim4.rank_gMat_le_bMax (tri (T.tauZ (zGen : K1 m₁ m₂ m₃))) (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)))
    (fun ξ => rfl) (fun ξ u => tri_altExtend_self₂₃ _ ξ u) T.isMax_tauZ_gen pairsD r c hδg hrk halt pD
    (fun j => -qD j) hpq (fun j => algebraMap ℂ (K1 m₁ m₂ m₃) (σ j))
  have e3 : (fun a => contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (-qD a)) =
      fun j => -contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (qD j) := by
    funext j; ext a b; simp [contract]
  rw [e3] at hb
  exact hb

end Trio

end Circle
