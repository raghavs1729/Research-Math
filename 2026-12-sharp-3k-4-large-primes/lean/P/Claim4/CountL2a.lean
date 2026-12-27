import P.Claim4.R2Sim2

/-!
# `count`, (L2), part 1: the `g`-attaining data and the universal lower bound

* `Trio.GData lj`: at the generic point `(genE4, genPt)` of the simultaneous test, a block `r₀ × c₀` of size the generic
  rank and directions `(v_{j,k}, w_{j,k}) ∈ E_{lj j} × D_{lj j}` with coefficients whose combination of second forms has
  rank `g`; `Trio.exists_GData` (`exists_rank_gMat_eq_bMax`, `isMax_simFamily`); `Trio.GData.prepend` (pairs with zero
  directions in front keep the data).
* `Trio.le_rank_GU`: then for every sign pattern `σ` (`σ_j = ±1`) the universal combination `GU lj σ r₀ c₀` has rank
  `≥ g` over the fraction field (specialize the direction variables to `σ_j coef_j (v_{j,0}, w_{j,0})` and
  `−(v_{j,1}, w_{j,1})`; `gMat_sign`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- the base matrix of the simultaneous test at the generic point -/
def Mg : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃) :=
  contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)

/-- `ι_v S + ι_w J` over `ℂ(x)` -/
def Bg (v w : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃) :=
  contract (T.Sexp (F := KE m₁ m₂ m₃)) v + contract Jform w

/-- **the `g`-attaining data** for the pairs `lj` -/
def GData {N : ℕ} (lj : Fin N → Fin 3) : Prop :=
  ∃ (r₀ c₀ : Fin (T.Mg).rank → Idx m₁ m₂ m₃) (coef : Fin N → KE m₁ m₂ m₃)
    (v w : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃),
    ((T.Mg).submatrix r₀ c₀).det ≠ 0 ∧
    (∀ j k, v j k ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _)) ∧ (∀ j k, v j k ∈ onList (lj j)) ∧
    (∀ j k, w j k ∈ onList (lj j)) ∧
    (Claim4.gMat T.Mg r₀ c₀ coef (fun j => T.Bg (v j 0) (w j 0)) (fun j => T.Bg (v j 1) (w j 1))).rank = T.gGen

theorem Mg_alt : (T.Mg)ᵀ = -T.Mg := by
  unfold Mg
  show (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))ᵀ =
    -(contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))
  rw [Matrix.transpose_add, neg_add, Sexp, Jform, ← altE_eq, ← altE_eq, ← contr_eq, ← contr_eq,
    contr_altE_transpose, contr_altE_transpose]

/-- **the data exist** -/
theorem exists_GData : ∃ (N : ℕ) (lj : Fin N → Fin 3), T.GData lj := by
  classical
  obtain ⟨r₀, c₀, hδ⟩ := Circle.GenRank.exists_submatrix_det_ne_zero T.Mg
  set Lm : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) →
      Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃) :=
    fun ξ => contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + contract Jform ξ.2
  have hLm : ∀ ξ, T.simFamily ξ = Matrix.toLinearMap₂' (KE m₁ m₂ m₃) (Lm ξ) := fun ξ => by
    rw [map_add]; rfl
  have hL : ∀ ξ (u : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃), T.simFamily ξ u u = 0 := fun ξ u => T.simFamily_alt ξ u
  set ξ₀ : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := (xE, genPt)
  have hM₀ : Lm ξ₀ = T.Mg := rfl
  have hδ' : ((Lm ξ₀).submatrix r₀ c₀).det ≠ 0 := by rw [hM₀]; exact hδ
  have hrk' : (Lm ξ₀).rank = Fintype.card (Fin (T.Mg).rank) := by rw [hM₀, Fintype.card_fin]
  have halt' : (Lm ξ₀)ᵀ = -Lm ξ₀ := by rw [hM₀]; exact T.Mg_alt
  obtain ⟨N, p, q, coef, hpq, hG⟩ := Claim4.exists_rank_gMat_eq_bMax (L := T.simFamily) (Lm := Lm) (ξ₀ := ξ₀)
    (k := Fin (T.Mg).rank) (n := Idx m₁ m₂ m₃) (K := KE m₁ m₂ m₃)
    (X := ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) hLm hL T.isMax_simFamily pairsG r₀ c₀
    hδ' hrk' halt'
  choose lj hlj using hpq
  refine ⟨N, lj, r₀, c₀, coef, fun j k => if k = 0 then ((p j).1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) else (q j).1,
    fun j k => if k = 0 then (p j).2 else (q j).2, hδ, fun j k => ?_, fun j k => ?_, fun j k => ?_, ?_⟩
  · show (if k = 0 then _ else _) ∈ _
    split_ifs
    · exact (p j).1.2
    · exact (q j).1.2
  · show (if k = 0 then _ else _) ∈ _
    split_ifs
    · exact (hlj j).1
    · exact (hlj j).2.2.1
  · show (if k = 0 then _ else _) ∈ _
    split_ifs
    · exact (hlj j).2.1
    · exact (hlj j).2.2.2
  · exact hG

/-- **pairs with zero directions in front keep the data** -/
theorem GData.prepend {N₁ N₂ : ℕ} (l₁ : Fin N₁ → Fin 3) {l₂ : Fin N₂ → Fin 3} (h : T.GData l₂) :
    T.GData (Fin.append l₁ l₂) := by
  classical
  obtain ⟨r₀, c₀, coef, v, w, hδ, hvE, hvL, hwL, hG⟩ := h
  refine ⟨r₀, c₀, Fin.append (fun _ => 0) coef, Fin.append (fun _ _ => 0) v, Fin.append (fun _ _ => 0) w,
    hδ, fun j k => ?_, fun j k => ?_, fun j k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact Submodule.zero_mem _
    · simp only [Fin.append_right]; exact hvE i k
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact (onList _).zero_mem
    · simp only [Fin.append_right]; exact hvL i k
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact (onList _).zero_mem
    · simp only [Fin.append_right]; exact hwL i k
  · rw [← hG]
    congr 1
    simp only [Claim4.gMat]
    congr 3
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, zero_smul, Finset.sum_const_zero, zero_add]

/-- **the universal lower bound**: every sign pattern of the universal combination has rank `≥ g` -/
theorem le_rank_GU {N : ℕ} (lj : Fin N → Fin 3) (r₀ c₀ : Fin (T.Mg).rank → Idx m₁ m₂ m₃)
    (coef : Fin N → KE m₁ m₂ m₃) (v w : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)
    (hvE : ∀ j k, v j k ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _)) (hvL : ∀ j k, v j k ∈ onList (lj j))
    (hwL : ∀ j k, w j k ∈ onList (lj j))
    (hG : (Claim4.gMat T.Mg r₀ c₀ coef (fun j => T.Bg (v j 0) (w j 0))
      (fun j => T.Bg (v j 1) (w j 1))).rank = T.gGen)
    (σ : Fin N → ℂ) (hσ : ∀ j, σ j * σ j = 1) :
    T.gGen ≤ ((T.GU lj σ r₀ c₀).map (algebraMap (RS m₁ m₂ m₃ N) (FractionRing (RS m₁ m₂ m₃ N)))).rank := by
  classical
  set a : Fin N → Fin 2 → KE m₁ m₂ m₃ := fun j k => if k = 0 then algebraMap ℂ (KE m₁ m₂ m₃) (σ j) * coef j else -1
  set c₁ : SVar m₁ m₂ m₃ N → KE m₁ m₂ m₃ := fun d => a d.1 d.2.1 * (if d.2.2.1 then w d.1 d.2.1 d.2.2.2 else
    v d.1 d.2.1 d.2.2.2)
  set gen : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  refine le_trans ?_ (Claim4.rank_map_le_rank_fraction gen _)
  set genA : RS m₁ m₂ m₃ N →ₐ[ℂ] KE m₁ m₂ m₃ := MvPolynomial.aeval (Sum.elim c₁ fun o => genPt o)
  have hgenA : (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) = gen := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [genA, gen]
  have hBPg : ∀ e p : Idx m₁ m₂ m₃ → RS m₁ m₂ m₃ N, (T.BP e p).map gen =
      contract (T.Sexp (F := KE m₁ m₂ m₃)) (fun v => gen (e v)) + contract Jform (fun v => gen (p v)) := by
    intro e p
    rw [BP]
    ext a b
    simp only [contr, contract, Matrix.map_apply, Matrix.add_apply, map_add, map_sum, map_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Sexp T u a b
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Jform u a b
  have hbaseg : (T.baseS (N := N)).map gen = T.Mg := by
    rw [baseS, hBPg, ← hgenA]
    rw [show (fun v => (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) (projEP (fun v => MvPolynomial.X (Sum.inr v)) v)) =
      fun v => genA (projEP (fun v => (MvPolynomial.X (Sum.inr v) : RS m₁ m₂ m₃ N)) v) from rfl,
      projEP_map genA]
    simp only [genA, MvPolynomial.aeval_X, Sum.elim_inr, RingHom.coe_coe]
    rw [projEP_eq_projE4, ← genE4_eq_projE]
    rfl
  have hdirg : ∀ j k, (T.dirS lj j k).map gen = a j k • T.Bg (v j k) (w j k) := by
    intro j k
    rw [dirS, hBPg, ← hgenA]
    rw [show (fun v => (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) (projEP (restr (lj j)
        (fun v => (MvPolynomial.X (Sum.inl (j, k, false, v)) : RS m₁ m₂ m₃ N))) v)) =
      fun v => genA (projEP (restr (lj j) (fun v => (MvPolynomial.X (Sum.inl (j, k, false, v)) :
        RS m₁ m₂ m₃ N))) v) from rfl, projEP_map genA, restr_map _ (map_zero _),
      show (fun v => (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) (restr (lj j)
        (fun v => (MvPolynomial.X (Sum.inl (j, k, true, v)) : RS m₁ m₂ m₃ N)) v)) =
      fun v => genA (restr (lj j) (fun v => (MvPolynomial.X (Sum.inl (j, k, true, v)) :
        RS m₁ m₂ m₃ N)) v) from rfl, restr_map _ (map_zero _)]
    simp only [genA, MvPolynomial.aeval_X, Sum.elim_inl, c₁, if_true, if_false, Bool.false_eq_true]
    rw [projEP_eq_projE4]
    have hv' : (fun x => a j k * v j k x) = a j k • v j k := rfl
    have hw' : (fun x => a j k * w j k x) = a j k • w j k := rfl
    rw [hv', hw', restr_of_onList (Submodule.smul_mem _ _ (hvL j k)),
      restr_of_onList (Submodule.smul_mem _ _ (hwL j k)),
      projE_of_mem (Submodule.smul_mem _ _ (hvE j k)), contract_smul_C4, contract_smul_C4, Bg, smul_add]
  have hGg : (T.GU lj σ r₀ c₀).map gen = Claim4.gMat T.Mg r₀ c₀ (fun j => algebraMap ℂ (KE m₁ m₂ m₃) (σ j))
      (fun j => (algebraMap ℂ (KE m₁ m₂ m₃) (σ j) * coef j) • T.Bg (v j 0) (w j 0))
      (fun j => T.Bg (v j 1) (w j 1)) := by
    rw [GU, Claim4.gMat_map, hbaseg]
    congr 1
    · funext j; simp [gen]
    · funext j; rw [hdirg j 0]; simp [a]
    · funext j
      rw [Claim4.mapR_neg, hdirg j 1]
      simp only [a, if_neg (show (1 : Fin 2) ≠ 0 by decide), neg_smul, one_smul, neg_neg]
  rw [hGg, Claim4.gMat_sign _ _ _ _ _ (fun j => by rw [← map_mul, hσ j, map_one]), hG]

end Trio

end Circle
