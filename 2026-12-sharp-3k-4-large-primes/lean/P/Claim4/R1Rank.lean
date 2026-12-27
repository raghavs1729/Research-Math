import P.Claim4.R1Psi2

/-!
# (R1): the rank at `ψ`

* `eps_bound`: for every sign pattern `ε`, the combination `gMat(Δ M0F Δ, …, σ_ε, Δ DirF₀ Δ, −Δ DirF₁ Δ)` has rank
  `≥ b_D`: remove `Δ` (`rank_gMat_diag_conj`), write the matrices over `ℂ(z,x)[U]`, specialize
  `U_{j,0} ↦ σ_ε(j) coef_j p_j^Q`, `U_{j,1} ↦ −q_j^Q` (`rank_map_le_rank_fraction`), absorb the signs (`gMat_sign`):
  one gets the image under `z ↦ z^Q`, `x ↦ x^Q` of the `b_D`-attaining combination;
* `hpair_F`: maximal rank of `Δ M0F Δ` in all pencils (`rank_tauZ_le_gen`).
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (N : ℕ) (lj : Fin N → Fin 3) (hQ : 0 < Q)

/-- the base matrix over `ℂ(z,x)[U]` -/
def MR : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RF m₁ m₂ m₃ N) :=
  (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).map ((MvPolynomial.C).comp (powHom Q hQ))

/-- the direction matrices over `ℂ(z,x)[U]` -/
def DR (j : Fin N) (k : Fin 2) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RF m₁ m₂ m₃ N) :=
  contr (fun u v w => MvPolynomial.C (T.tauZ ((zGen : K1 m₁ m₂ m₃) ^ Q) u v w))
    (fun u => if listOf u = lj j then MvPolynomial.X (j, k, u) else 0)

/-- the signs over a ring -/
def sgnR {S : Type*} [Ring S] {N : ℕ} (ε : Aux N) (j : Fin N) : S := if ε j = 0 then 1 else -1

theorem MR_map : (T.MR Q N hQ).map (algebraMap (RF m₁ m₂ m₃ N) (FF m₁ m₂ m₃ N)) = T.M0F Q N hQ := by
  rw [M0F_eq, MR, Matrix.map_map]; rfl

theorem DR_map (j : Fin N) (k : Fin 2) :
    (T.DR Q N lj j k).map (algebraMap (RF m₁ m₂ m₃ N) (FF m₁ m₂ m₃ N)) = T.DirF Q N lj j k := by
  rw [DR, contr_map, DirF, ← contr_eq]
  congr 1
  · funext u v w
    rw [show algebraMap (RF m₁ m₂ m₃ N) (FF m₁ m₂ m₃ N) (MvPolynomial.C (T.tauZ ((zGen : K1 m₁ m₂ m₃) ^ Q) u v w)) =
      embed m₁ m₂ m₃ N (T.tauZ ((zGen : K1 m₁ m₂ m₃) ^ Q) u v w) from rfl, tauZ_map, map_pow]
    rfl
  · funext u
    simp only [dirF, Uvar]
    split_ifs <;> simp

theorem sgnR_map (ε : Aux N) (f : RF m₁ m₂ m₃ N →+* FF m₁ m₂ m₃ N) :
    ⇑f ∘ (sgnR ε : Fin N → RF m₁ m₂ m₃ N) = Claim4.sgnAux ε := by
  funext j; simp only [Function.comp_apply, sgnR, Claim4.sgnAux]; split_ifs <;> simp

theorem sgnR_map' (ε : Aux N) (f : RF m₁ m₂ m₃ N →+* K1 m₁ m₂ m₃) :
    ⇑f ∘ (sgnR ε : Fin N → RF m₁ m₂ m₃ N) = Claim4.sgnAux ε := by
  funext j; simp only [Function.comp_apply, sgnR, Claim4.sgnAux]; split_ifs <;> simp

/-- **every sign pattern reaches `b_D`** -/
theorem eps_bound {ρ : ℕ} (r₀ c₀ : Fin ρ → Idx m₁ m₂ m₃)
    (coef : Fin N → K1 m₁ m₂ m₃) (p q : Fin N → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃)
    (hp : ∀ j, p j ∈ onList (lj j)) (hq : ∀ j, q j ∈ onList (lj j))
    (hG : (Claim4.gMat (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen) r₀ c₀ coef
      (fun a => contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (p a))
      (fun a => contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (q a))).rank = T.bGen) (ε : Aux N) :
    T.bGen ≤ (Claim4.gMat (diagonal (T.DeltaF Q N) * T.M0F Q N hQ * diagonal (T.DeltaF Q N)) r₀ c₀
      (Claim4.sgnAux ε) (fun j => diagonal (T.DeltaF Q N) * T.DirF Q N lj j 0 * diagonal (T.DeltaF Q N))
      (fun j => -(diagonal (T.DeltaF Q N) * T.DirF Q N lj j 1 * diagonal (T.DeltaF Q N)))).rank := by
  classical
  set D := diagonal (T.DeltaF Q N)
  -- remove `Δ`
  have hneg : (fun j => -(D * T.DirF Q N lj j 1 * D)) = fun j => D * (-T.DirF Q N lj j 1) * D := by
    funext j; simp
  rw [hneg, Claim4.rank_gMat_diag_conj _ (T.DeltaF_ne_zero Q N)]
  -- the matrices over `ℂ(z,x)[U]`
  set α := algebraMap (RF m₁ m₂ m₃ N) (FF m₁ m₂ m₃ N)
  set GR := Claim4.gMat (T.MR Q N hQ) r₀ c₀ (sgnR ε) (fun j => T.DR Q N lj j 0) (fun j => -T.DR Q N lj j 1)
  have hGR : GR.map α = Claim4.gMat (T.M0F Q N hQ) r₀ c₀ (Claim4.sgnAux ε) (fun j => T.DirF Q N lj j 0)
      (fun j => -T.DirF Q N lj j 1) := by
    rw [Claim4.gMat_map, MR_map, sgnR_map N ε α]
    congr 1
    · funext j; exact T.DR_map Q N lj j 0
    · funext j; rw [Claim4.mapR_neg, DR_map]
  rw [← hGR]
  -- the specialization
  set g : DirIdx m₁ m₂ m₃ N → K1 m₁ m₂ m₃ := fun d =>
    if d.2.1 = 0 then Claim4.sgnAux ε d.1 * powHom Q hQ (coef d.1) * powHom Q hQ (p d.1 d.2.2)
    else -powHom Q hQ (q d.1 d.2.2)
  set spec : RF m₁ m₂ m₃ N →+* K1 m₁ m₂ m₃ := MvPolynomial.eval g
  refine le_trans (le_of_eq ?_) (Claim4.rank_map_le_rank_fraction spec GR)
  have hspecC : spec.comp MvPolynomial.C = RingHom.id _ := by ext a; simp [spec]
  have hM : (T.MR Q N hQ).map spec = (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).map (powHom Q hQ) := by
    rw [MR, Matrix.map_map, ← RingHom.coe_comp, ← RingHom.comp_assoc, hspecC, RingHom.id_comp]
  have hD0 : ∀ j, (T.DR Q N lj j 0).map spec =
      (Claim4.sgnAux ε j * powHom Q hQ (coef j)) •
        (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (p j)).map (powHom Q hQ) := by
    intro j
    rw [DR, contr_map, contract_tauZ_map, powHom_zGen, ← contract_smul_C4, ← contr_eq]
    congr 1
    · funext u v w; simp [spec]
    · funext u
      by_cases hl : listOf u = lj j
      · simp [hl, spec, g, mul_assoc]
      · have : p j u = 0 := hp j u hl
        simp [hl, this]
  have hD1 : ∀ j, (-T.DR Q N lj j 1).map spec =
      (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) (q j)).map (powHom Q hQ) := by
    intro j
    have h1 : (T.DR Q N lj j 1).map spec =
        contract (T.tauZ ((zGen : K1 m₁ m₂ m₃) ^ Q)) (-(fun u => powHom Q hQ (q j u))) := by
      rw [DR, contr_map, ← contr_eq]
      congr 1
      · funext u v w; simp [spec]
      · funext u
        by_cases hl : listOf u = lj j
        · simp [hl, spec, g]
        · have : q j u = 0 := hq j u hl
          simp [hl, this]
    rw [Claim4.mapR_neg, h1, contract_neg, neg_neg, contract_tauZ_map, powHom_zGen]
  have hsσ : ⇑spec ∘ (sgnR ε : Fin N → RF m₁ m₂ m₃ N) = Claim4.sgnAux ε := sgnR_map' N ε spec
  have hsq : ∀ j, (Claim4.sgnAux ε j : K1 m₁ m₂ m₃) * Claim4.sgnAux ε j = 1 := fun j => by
    simp only [Claim4.sgnAux]; split_ifs <;> norm_num
  rw [Claim4.gMat_map, hM, hsσ]
  simp only [hD0, hD1]
  rw [Claim4.gMat_sign _ _ _ _ _ hsq, ← hG, ← Claim4.rank_map_field (powHom Q hQ), Claim4.gMat_map]
  rfl

/-- **maximal rank of `Δ M0F Δ` in every pencil** -/
theorem hpair_F {ρ : ℕ} (hρ : (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank = ρ)
    (x y : Fin N × Fin 2) (s : FF m₁ m₂ m₃ N) :
    (diagonal (T.DeltaF Q N) * T.M0F Q N hQ * diagonal (T.DeltaF Q N) +
      s • (Claim4.dirOf (fun j => diagonal (T.DeltaF Q N) * T.DirF Q N lj j 0 * diagonal (T.DeltaF Q N))
        (fun j => diagonal (T.DeltaF Q N) * T.DirF Q N lj j 1 * diagonal (T.DeltaF Q N)) x +
       Claim4.dirOf (fun j => diagonal (T.DeltaF Q N) * T.DirF Q N lj j 0 * diagonal (T.DeltaF Q N))
        (fun j => diagonal (T.DeltaF Q N) * T.DirF Q N lj j 1 * diagonal (T.DeltaF Q N)) y)).rank ≤
    (diagonal (T.DeltaF Q N) * T.M0F Q N hQ * diagonal (T.DeltaF Q N)).rank := by
  letI : Algebra ℂ (FF m₁ m₂ m₃ N) := (cF m₁ m₂ m₃ N).toAlgebra
  set D := diagonal (T.DeltaF Q N)
  have hD : IsUnit D.det := by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => T.DeltaF_ne_zero Q N v)
  have hdir : ∀ z : Fin N × Fin 2, Claim4.dirOf (fun j => D * T.DirF Q N lj j 0 * D)
      (fun j => D * T.DirF Q N lj j 1 * D) z = D * T.DirF Q N lj z.1 z.2 * D := by
    intro z
    obtain ⟨j, t⟩ := z
    fin_cases t <;> simp [Claim4.dirOf]
  rw [hdir, hdir]
  have e : D * T.M0F Q N hQ * D + s • (D * T.DirF Q N lj x.1 x.2 * D + D * T.DirF Q N lj y.1 y.2 * D) =
      D * contract (T.tauZ ((wF m₁ m₂ m₃ N) ^ Q))
        (xF Q N hQ + s • (dirF N lj x.1 x.2 + dirF N lj y.1 y.2)) * D := by
    rw [contract_add_C4, contract_smul_C4, contract_add_C4]
    simp only [M0F, DirF, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD, M0F_eq,
    Claim4.rank_map_field]
  exact T.rank_tauZ_le_gen (pow_ne_zero _ (wF_ne_zero N)) _

end Trio

end Circle
