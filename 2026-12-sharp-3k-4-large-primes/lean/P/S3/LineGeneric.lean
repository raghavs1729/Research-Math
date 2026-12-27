import P.S3.Slice
import P.S3.Adapted

/-!
# The line property on the slice `p = e p₃` (B3.1)

`IsLineResponse` is generic in `(x, p)` with `p ∈ D`. Since `ι_p J` depends only on the list sums
`u(p)` (`contract_Jform_listSum`), it transfers to `p = e p₃`, `p₃ ∈ ℂ³`: for generic `x` there is a
nonzero polynomial `q₃` in `p₃` off whose zeros the line property holds (`lineResponse_slice`).
-/

open Matrix MvPolynomial Circle Fuchs

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

theorem contract_Jform_listSum (p : Idx m₁ m₂ m₃ → ℂ) (a b : Idx m₁ m₂ m₃) :
    contract (Jform (F := ℂ)) p a b = ∑ l, listSum l p * lcF l (listOf a) (listOf b) := by
  classical
  simp only [contract, Jform_eq_lcF]
  rw [← Finset.sum_fiberwise Finset.univ listOf]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show listSum l p = ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), p v
    from rfl, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]

theorem listSum_single (l : Fin 3) (a : Idx m₁ m₂ m₃) :
    listSum l (Pi.single a (1 : ℂ) : Idx m₁ m₂ m₃ → ℂ) = if listOf a = l then 1 else 0 := by
  classical
  show ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), Pi.single a (1 : ℂ) v = _
  rw [Finset.sum_filter]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem listSum_eOf (hn : Nonempty3 m₁ m₂ m₃) (p₃ : Fin 3 → ℂ) (l : Fin 3) :
    listSum l (eOf p₃ : Idx m₁ m₂ m₃ → ℂ) = p₃ l := by
  simp only [eOf, eVec_eq_single hn, map_sum, map_smul, listSum_single, listOf_rep, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

theorem contract_Jform_eOf (hn : Nonempty3 m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → ℂ) :
    contract (Jform (F := ℂ)) p = contract (Jform (F := ℂ)) (eOf fun l => listSum l p) := by
  ext a b
  rw [contract_Jform_listSum, contract_Jform_listSum]
  simp only [listSum_eOf hn]

/-- adapted coordinates with prescribed values `p₃` at the representatives -/
def zvec (hn : Nonempty3 m₁ m₂ m₃) (y : Idx m₁ m₂ m₃ → ℂ) (p₃ : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun b => if IsRep hn b then p₃ (listOf b) else y b

theorem zvec_rep (hn : Nonempty3 m₁ m₂ m₃) (y : Idx m₁ m₂ m₃ → ℂ) (p₃ : Fin 3 → ℂ) (l : Fin 3) :
    zvec hn y p₃ (rep hn l) = p₃ l := by
  have : IsRep hn (rep hn l) := by unfold IsRep; rw [listOf_rep]
  simp [zvec, this, listOf_rep]

/-- **the line property on the slice** `p = e p₃`, generically in `x` -/
theorem lineResponse_slice (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse T Rsp) (hn : Nonempty3 m₁ m₂ m₃) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, eval x c ≠ 0 →
      ∃ q₃ : MvPolynomial (Fin 3) ℂ, q₃ ≠ 0 ∧ ∀ p₃, eval p₃ q₃ ≠ 0 →
        (∀ l, eval (projE' x) (Rsp.den l) ≠ 0) ∧
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' x) +
            contract (Jform (F := ℂ)) (eOf p₃)))) =
        Submodule.span ℂ {fun l => p₃ l + Rsp.F l (projE' x)} := by
  classical
  obtain ⟨q, hq, hQ⟩ := hR
  set q₁ := rename Sum.swap q
  have hq₁ : q₁ ≠ 0 := fun h => hq (rename_injective _ Sum.swap_injective (by
    rw [map_zero]; exact h))
  have hq₁e : ∀ p x, eval (Sum.elim p x) q₁ = eval (Sum.elim x p) q := fun p x => by
    rw [eval_rename]
    have : (Sum.elim p x) ∘ Sum.swap = Sum.elim x p := by
      funext i; rcases i with i | i <;> rfl
    rw [this]
  obtain ⟨c, hc, hcs⟩ := exists_slice hq₁
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨q', hq', hq'e⟩ := hcs x hx
  set Zv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun b =>
    if IsRep hn b then X (Sum.inr (listOf b)) else X (Sum.inl b)
  set φ : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun a =>
    ∑ b, MvPolynomial.C (Bm hn a b) * Zv b
  have hφ : ∀ y p₃ a, eval (Sum.elim y p₃) (φ a) = (Bm hn *ᵥ zvec hn y p₃) a := by
    intro y p₃ a
    simp only [φ, Zv, map_sum, map_mul, eval_C, mulVec, dotProduct, zvec]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : IsRep hn b <;> simp [hb]
  set Q₂ := aeval φ q'
  have hQ₂ : Q₂ ≠ 0 := aeval_ne_zero φ hq' fun p => by
    set zv := (1 + Nmat hn) *ᵥ p
    refine ⟨Sum.elim zv (fun l => zv (rep hn l)), fun a => ?_⟩
    have hz : zvec hn zv (fun l => zv (rep hn l)) = zv := funext fun b => by
      by_cases hb : IsRep hn b
      · simp only [zvec, if_pos hb]; exact congrArg zv hb.symm
      · simp [zvec, hb]
    rw [hφ, hz, mulVec_mulVec, Bm_mul_inv, one_mulVec]
  obtain ⟨c₃, hc₃, hc₃s⟩ := exists_slice hQ₂
  refine ⟨c₃, hc₃, fun p₃ hp₃ => ?_⟩
  obtain ⟨q'', hq'', hq''e⟩ := hc₃s p₃ hp₃
  obtain ⟨y, hy⟩ := exists_eval_ne_zero hq''
  set pf := Bm hn *ᵥ zvec hn y p₃
  have hqp : eval (Sum.elim x pf) q ≠ 0 := by
    rw [← hq₁e, ← hq'e]
    have : eval pf q' = eval y q'' := by
      rw [hq''e, eval_aeval']
      have : (fun a => eval (Sum.elim y p₃) (φ a)) = pf := funext fun a => hφ y p₃ a
      rw [this]
    rw [this]; exact hy
  obtain ⟨hden, hline⟩ := hQ _ hqp
  simp only [Sum.elim_inl, Sum.elim_inr] at hden hline
  have hls : (fun l => listSum l pf) = p₃ := funext fun l => by
    rw [listSum_Bm, zvec_rep]
  have hJ : contract (Jform (F := ℂ)) pf = contract (Jform (F := ℂ)) (eOf p₃) := by
    rw [contract_Jform_eOf hn, hls]
  refine ⟨hden, ?_⟩
  have hx : (fun a => x a) = x := rfl
  rw [← hJ]
  convert hline using 3
  funext l; rw [← congrFun hls l]

end S3
