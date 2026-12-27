import P.Grid.Derivative
import P.Grid.Claim2

/-!
# Grid/GenericMax — maximal rank of the system at generic inputs (B2.7, l.55–65)

The system matrix at the inputs `inputsOf c` is the evaluation of one polynomial matrix
`sysPoly`; generically its rank is the generic rank (`Circle.generically_rank_eval_eq_genRank`),
which bounds the rank at every input in `Π_l W_l` (`Circle.rank_eval_le_genRank`). Moving one input
inside its `W_i` stays in that family, so `hmax` of `quad_derivative` holds generically for every
direction `w ∈ W_i`. `quad_derivative_generic`: identity (4) at generic inputs.
-/

open Finset Matrix Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))

/-- the variables: basis coefficients of the three inputs -/
abbrev InVar := Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))

/-- the system matrix as a polynomial matrix in the input coefficients -/
def sysPoly : Matrix (Fin 3 × Omega Q R) (DomI Q R X0) (MvPolynomial (InVar Q R X0) ℂ) :=
  Matrix.of fun p col => match col with
    | Sum.inl t' => if p.2 = t' then -(∑ i, X ⟨p.1, i⟩ *
        C (((Module.finBasis ℂ (Wspace Q (X0 p.1) R) i : Wspace Q (X0 p.1) R) :
          ZMod Q → ℂ) p.2.1)) else 0
    | Sum.inr ⟨l', u⟩ => if p.1 = l' then C (zeta Q ^ (p.2.1.val * u.1.val)) else 0

theorem sysPoly_eval (c : InVar Q R X0 → ℂ) :
    (sysPoly Q R X0).map (eval c) = sysMat Q R X0 (inputsOf Q R X0 c) := by
  ext p col
  rcases col with t' | ⟨l', u⟩
  · simp only [sysPoly, sysMat, map_apply, of_apply]
    split_ifs
    · simp [inputsOf_apply]
    · simp
  · simp only [sysPoly, sysMat, map_apply, of_apply]
    split_ifs <;> simp

/-- every input tuple in `Π W_l` is `inputsOf` of its coefficients -/
theorem exists_inputsOf (x' : Fin 3 → ZMod Q → ℂ) (hx' : ∀ l, x' l ∈ Wspace Q (X0 l) R) :
    ∃ c, inputsOf Q R X0 c = x' := by
  refine ⟨fun p => (Module.finBasis ℂ (Wspace Q (X0 p.1) R)).repr ⟨x' p.1, hx' p.1⟩ p.2, ?_⟩
  funext l
  show (((Module.finBasis ℂ (Wspace Q (X0 l) R)).equivFun.symm
    (fun k => (Module.finBasis ℂ (Wspace Q (X0 l) R)).repr ⟨x' l, hx' l⟩ k) :
      Wspace Q (X0 l) R) : ZMod Q → ℂ) = x' l
  rw [show (fun k => (Module.finBasis ℂ (Wspace Q (X0 l) R)).repr ⟨x' l, hx' l⟩ k) =
    (Module.finBasis ℂ (Wspace Q (X0 l) R)).equivFun ⟨x' l, hx' l⟩ from rfl,
    LinearEquiv.symm_apply_apply]

/-- **maximal rank at generic inputs**, in every direction of every `W_i` -/
theorem generic_max :
    Generically (σ := InVar Q R X0) (K := ℂ) (fun c => ∀ i, ∀ w ∈ Wspace Q (X0 i) R, ∀ t : ℂ,
      (sysMat Q R X0 (inputsOf Q R X0 c) + t • pertMat Q R X0 i w).rank ≤
        (sysMat Q R X0 (inputsOf Q R X0 c)).rank) := by
  refine (generically_rank_eval_eq_genRank (sysPoly Q R X0)).mono fun c hc i w hw t => ?_
  rw [← sysMat_update]
  obtain ⟨c', hc'⟩ := exists_inputsOf Q R X0
    (Function.update (inputsOf Q R X0 c) i (inputsOf Q R X0 c i + t • w)) (by
      intro l
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        exact add_mem (inputsOf_mem Q R X0 c l) (Submodule.smul_mem _ t hw)
      · rw [Function.update_of_ne hl]; exact inputsOf_mem Q R X0 c l)
  rw [← hc', ← sysPoly_eval, ← sysPoly_eval, hc]
  exact rank_eval_le_genRank _ _

/-- **B2.7 (4) at generic inputs**: for distinct lists `i, j, k`, every `w ∈ W_i`, `v ∈ V_k` and
every presentation `H = Σ_b f_b g_b` satisfying (2) on the run, `Σ_{t∈Ω} H x_j w v = 0`. -/
theorem quad_derivative_generic (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) :
    Generically (σ := InVar Q R X0) (K := ℂ) (fun c =>
      let x := inputsOf Q R X0 c
      ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → ∀ w ∈ Wspace Q (X0 i) R,
      ∀ {nb : ℕ} (f g : Fin nb → ZMod Q → ℂ), (∀ b, f b ∈ multipliers Q R X0 x) →
        (∀ b, g b ∈ multipliers Q R X0 x) →
        (∀ s ∈ Srun Q R, ∀ l, ∑ b, extOf Q R X0 x l (f b) s * extOf Q R X0 x l (g b) s = 0) →
        ∀ v ∈ Vspace Q (X0 k), ∑ t : Omega Q R, (∑ b, f b t * g b t) * x j t * w t * v t = 0) :=
  (generic_max Q R X0).mono fun c hc _ _ _ hij hjk hik w hw _ f g hf hg h2 v hv =>
    quad_derivative Q R X0 _ hav hbig hij hjk hik w (hc _ w hw) f g hf hg h2 v hv

end Circle.Grid
