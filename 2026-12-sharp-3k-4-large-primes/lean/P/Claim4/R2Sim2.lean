import P.Claim4.R2Sim

/-!
# (R2): `Trio.sim_point_le` (see R2Sim.lean)
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃)

theorem projEP_complex (y : Idx m₁ m₂ m₃ → ℂ) : projEP y = projE' y := by
  funext v; simp [projEP, projE', div_eq_mul_inv]

theorem projE'_restr_of_mem {l : Fin 3} {y : Idx m₁ m₂ m₃ → ℂ} (hE : y ∈ zeroSum) (hl : y ∈ onList l) :
    projE' (restr l y) = y := by
  rw [restr_of_onList hl]; exact Grid.projE'_of_mem hE

/-- **the simultaneous test at a complex point: combinations of second forms are bounded by `g`** -/
theorem sim_point_le {ρ : ℕ}
    (hrkg : (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank = ρ)
    {N : ℕ} (lj : Fin N → Fin 3) (σ : Fin N → ℂ) (r c : Fin ρ → Idx m₁ m₂ m₃)
    (V P : Idx m₁ m₂ m₃ → ℂ) (hV : V ∈ zeroSum) (Vd Pd : Fin N → Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (hVdE : ∀ j k, Vd j k ∈ zeroSum) (hVdL : ∀ j k, Vd j k ∈ onList (lj j))
    (hPd : ∀ j k, Pd j k ∈ onList (lj j)) (hδ : ((Grid.Btest T V P).submatrix r c).det ≠ 0) :
    (Claim4.gMat (Grid.Btest T V P) r c σ (fun j => Grid.Btest T (Vd j 0) (Pd j 0))
      (fun j => -Grid.Btest T (Vd j 1) (Pd j 1))).rank ≤ T.gGen := by
  classical
  set G := T.GU lj σ r c with hGdef
  -- the complex point
  set x₀ : Idx m₁ m₂ m₃ → ℂ := V + (P - projE' P)
  set val : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ :=
    Sum.elim (fun d => if d.2.2.1 then Pd d.1 d.2.1 d.2.2.2 else Vd d.1 d.2.1 d.2.2.2) x₀
  set ev : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ := MvPolynomial.aeval val
  have hBP : ∀ e p : Idx m₁ m₂ m₃ → RS m₁ m₂ m₃ N, (T.BP e p).map ev =
      Grid.Btest T (fun v => ev (e v)) (fun v => ev (p v)) := by
    intro e p
    rw [BP, Grid.Btest]
    ext a b
    simp [contr, contract, Matrix.map_apply, map_sum, map_mul, MvPolynomial.aeval_C]
  have hx₀ : projE' x₀ = V := by
    rw [show x₀ = V + (P - projE' P) from rfl, Grid.projE'_add, Grid.projE'_sub, Grid.projE'_of_mem hV,
      Grid.projE'_of_mem (Grid.projE'_mem P), sub_self, add_zero]
  have hbase : (T.baseS (N := N)).map ev = Grid.Btest T V P := by
    rw [baseS, hBP, projEP_map ev]
    simp only [ev, MvPolynomial.aeval_X, val, Sum.elim_inr]
    rw [projEP_complex, hx₀]
    exact Grid.Btest_eq_of_sub_mem T V (show x₀ - P ∈ zeroSum by
      rw [show x₀ - P = V - projE' P by simp only [x₀]; ring]
      exact Submodule.sub_mem (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) hV (Grid.projE'_mem P))
  have hdir : ∀ j k, (T.dirS lj j k).map ev = Grid.Btest T (Vd j k) (Pd j k) := by
    intro j k
    rw [dirS, hBP, projEP_map ev, restr_map _ (map_zero _), restr_map _ (map_zero _)]
    simp only [ev, MvPolynomial.aeval_X, val, Sum.elim_inl, if_true, if_false,
      Bool.false_eq_true]
    rw [projEP_complex, projE'_restr_of_mem (hVdE j k) (hVdL j k), restr_of_onList (hPd j k)]
  have hGev : G.map ev = Claim4.gMat (Grid.Btest T V P) r c σ (fun j => Grid.Btest T (Vd j 0) (Pd j 0))
      (fun j => -Grid.Btest T (Vd j 1) (Pd j 1)) := by
    rw [show G.map ev = G.map (ev : RS m₁ m₂ m₃ N →+* ℂ) from rfl, hGdef, GU, Claim4.gMat_map]
    congr 1
    · funext j; simp [ev]
    · funext j; exact hdir j 0
    · funext j; rw [Claim4.mapR_neg]; exact congrArg Neg.neg (hdir j 1)
  rw [← hGev]
  refine (Claim4.rank_map_le_rank_fraction (ev : RS m₁ m₂ m₃ N →+* ℂ) G).trans ?_
  -- the generic point
  obtain ⟨r', c', hm⟩ := Claim4.exists_det_ne_zero_of_rank_fraction G
  set d := ((T.baseS (N := N)).submatrix r c).det
  have hd : d ≠ 0 := by
    intro h0; apply hδ
    rw [← hbase, show ((T.baseS (N := N)).map ev).submatrix r c = ((T.baseS (N := N)).submatrix r c).map
      (ev : RS m₁ m₂ m₃ N →+* ℂ) from rfl,
      show (((T.baseS (N := N)).submatrix r c).map (ev : RS m₁ m₂ m₃ N →+* ℂ)).det =
        (ev : RS m₁ m₂ m₃ N →+* ℂ) d from (RingHom.map_det _ _).symm, h0, map_zero]
  obtain ⟨c₁, hc₁⟩ := exists_spec_ne_zero_gen (mul_ne_zero hm hd)
  set gen : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  rw [map_mul] at hc₁
  have hG' := left_ne_zero_of_mul hc₁
  have hd' := right_ne_zero_of_mul hc₁
  refine (Claim4.le_rank_map_of_det gen G r' c' hG').trans ?_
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
  -- the directions at the generic point
  set vD : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ :=
    fun j k => projE4 (restr (lj j) fun v => c₁ (j, k, false, v))
  set wD : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ := fun j k => restr (lj j) fun v => c₁ (j, k, true, v)
  have hbaseg : (T.baseS (N := N)).map gen =
      contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := by
    rw [baseS, hBPg, ← hgenA]
    rw [show (fun v => (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) (projEP (fun v => MvPolynomial.X (Sum.inr v)) v)) =
      fun v => genA (projEP (fun v => (MvPolynomial.X (Sum.inr v) : RS m₁ m₂ m₃ N)) v) from rfl,
      projEP_map genA]
    simp only [genA, MvPolynomial.aeval_X, Sum.elim_inr, RingHom.coe_coe]
    rw [projEP_eq_projE4, ← genE4_eq_projE]
  have hdirg : ∀ j k, (T.dirS lj j k).map gen =
      contract (T.Sexp (F := KE m₁ m₂ m₃)) (vD j k) + contract Jform (wD j k) := by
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
    simp only [genA, MvPolynomial.aeval_X, Sum.elim_inl]
    rw [projEP_eq_projE4]
  have hGg : G.map gen = Claim4.gMat (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) r c (fun j => algebraMap ℂ (KE m₁ m₂ m₃) (σ j))
      (fun j => contract (T.Sexp (F := KE m₁ m₂ m₃)) (vD j 0) + contract Jform (wD j 0))
      (fun j => contract (T.Sexp (F := KE m₁ m₂ m₃)) (-vD j 1) + contract Jform (-wD j 1)) := by
    rw [hGdef, GU, Claim4.gMat_map, hbaseg]
    congr 1
    · funext j; simp [gen]
    · funext j; exact hdirg j 0
    · funext j
      rw [Claim4.mapR_neg, hdirg j 1, neg_add]
      congr 1 <;> ext a b <;> simp [contract]
  rw [hGg]
  -- the bound by `g`
  set M₀ := contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)
  have hLm : ∀ ξ : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃),
      T.simFamily ξ = Matrix.toLinearMap₂' (KE m₁ m₂ m₃)
        (contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + contract Jform ξ.2) := fun ξ => by
    rw [map_add]; rfl
  have hL : ∀ ξ (u : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃), T.simFamily ξ u u = 0 := fun ξ u => by
    show tri T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) u u + tri Jform ξ.2 u u = 0
    rw [Sexp, Jform, tri_altExtend_self₂₃, tri_altExtend_self₂₃, add_zero]
  have halt : M₀ᵀ = -M₀ := by
    rw [Matrix.transpose_add, neg_add, Sexp, Jform, ← altE_eq, ← altE_eq, ← contr_eq, ← contr_eq,
      contr_altE_transpose, contr_altE_transpose]
  have hδg : (M₀.submatrix r c).det ≠ 0 := by
    intro h0; apply hd'
    rw [show gen d = (((T.baseS (N := N)).map gen).submatrix r c).det from RingHom.map_det _ _, hbaseg]
    exact h0
  have hrk : M₀.rank = Fintype.card (Fin ρ) := by rw [Fintype.card_fin]; exact hrkg
  set Lm : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) →
      Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃) :=
    fun ξ => contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + contract Jform ξ.2
  have hvE : ∀ j k, vD j k ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _) := fun j k => projE_mem _
  set p' : Fin N → ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) :=
    fun j => (⟨vD j 0, hvE j 0⟩, wD j 0)
  set q' : Fin N → ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) :=
    fun j => (⟨-vD j 1, (zeroSum : Submodule (KE m₁ m₂ m₃) _).neg_mem (hvE j 1)⟩, -wD j 1)
  have hpq : ∀ a, (p' a, q' a) ∈ (pairsG : Set ((ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) ×
      (ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)))) := by
    intro a
    refine ⟨lj a, ?_, ?_, ?_, ?_⟩
    · show vD a 0 ∈ onList (lj a); exact projE4_restr_onList _ _
    · show wD a 0 ∈ onList (lj a); exact fun v hv => if_neg hv
    · have h1 : vD a 1 ∈ (onList (lj a) : Submodule (KE m₁ m₂ m₃) (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) :=
        projE4_restr_onList _ _
      exact Submodule.neg_mem _ h1
    · have h1 : wD a 1 ∈ (onList (lj a) : Submodule (KE m₁ m₂ m₃) (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) :=
        fun v hv => if_neg hv
      exact Submodule.neg_mem _ h1
  set ξ₀ : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := (xE, genPt)
  have hM₀ : Lm ξ₀ = M₀ := rfl
  have hδ' : ((Lm ξ₀).submatrix r c).det ≠ 0 := by rw [hM₀]; exact hδg
  have hrk' : (Lm ξ₀).rank = Fintype.card (Fin ρ) := by rw [hM₀]; exact hrk
  have halt' : (Lm ξ₀)ᵀ = -Lm ξ₀ := by rw [hM₀]; exact halt
  have hb := Claim4.rank_gMat_le_bMax (L := T.simFamily) (Lm := Lm) (ξ₀ := ξ₀) (k := Fin ρ)
    (n := Idx m₁ m₂ m₃) (K := KE m₁ m₂ m₃) (X := ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))
    hLm hL T.isMax_simFamily pairsG r c hδ' hrk' halt' p' q' hpq (fun j => algebraMap ℂ (KE m₁ m₂ m₃) (σ j))
  have e2 : (fun a => Lm (p' a)) = fun j => contract (T.Sexp (F := KE m₁ m₂ m₃)) (vD j 0) +
      contract Jform (wD j 0) := rfl
  have e3 : (fun a => Lm (q' a)) = fun j => contract (T.Sexp (F := KE m₁ m₂ m₃)) (-vD j 1) +
      contract Jform (-wD j 1) := rfl
  rw [hM₀, e2, e3] at hb
  exact hb

end Trio

end Circle
