import P.S3.Chart0Diff

/-!
# S3/Chart0Gen — genericity polynomial, the equation at `s = 0`, its partial derivative

* `cPoly T hn J ∈ ℂ[v, t]`: `cPoly(vt) = det A_J(πv)` (the eliminated block at `t = 0`, `eval_cPoly`), nonzero for the
  `J` of `generic_block` (`cPoly_ne_zero`).
* At `s = 0` the equation is affine in the unknown (`Psi_base`); its derivative in the unknown is
  `(dṽ, db̃) ↦ (−dṽ − Σ db̃_l U_l, (listSum dṽ)_l)` (`fderiv_Psi_base`), injective when `us U_l = Δ e_l`, `Δ ≠ 0`
  (`injective_base`).
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

/-- the genericity polynomial in `(v, t)` -/
def cPoly (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) :
    MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ :=
  ((((Bm hn).map MvPolynomial.C)ᵀ * G16.MbM T * (Bm hn).map MvPolynomial.C).submatrix (jv J) (jv J)).det

theorem eval_cPoly (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) :
    MvPolynomial.eval vt (cPoly T hn J) = (blkA J (Nm T hn 0 (G16.wOf vt) 0)).det := by
  have hB : ((Bm hn).map MvPolynomial.C).map (MvPolynomial.eval vt) = Bm hn := by
    ext a b; simp
  have e : (((Bm hn).map MvPolynomial.C)ᵀ * G16.MbM T * (Bm hn).map MvPolynomial.C).map (MvPolynomial.eval vt) =
      Mt T hn (0, G16.wOf vt) (G16.pOf T vt) := by
    rw [Matrix.map_mul, Matrix.map_mul, G16.eval_Mbar T hn, Mt, Matrix.transpose_map, hB]
  rw [cPoly, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, e, Mt_zero_sub T hn hJ]

theorem wOf_elim {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    G16.wOf (Sum.elim v (0 : Fin 3 → ℂ)) = v := by
  rw [wOf_baseQ]
  funext a
  have h0 : listSum (listOf a) v = 0 := (Submodule.mem_iInf _).1 hv (listOf a)
  show v a - listSum (listOf a) v * eVec (listOf a) a = v a
  rw [h0, zero_mul, sub_zero]

theorem cPoly_ne_zero (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) {c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₁ : c₁ ≠ 0)
    (hcA : ∀ x, MvPolynomial.eval x c₁ ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) :
    cPoly T hn J ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := Fuchs.exists_eval_ne_zero hc₁
  intro h0
  have h := eval_cPoly T hn hJ (Sum.elim (projE' x₀) 0)
  rw [h0, map_zero, wOf_elim (projE'_mem x₀)] at h
  exact hcA x₀ hx₀ h.symm

variable {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))

/-- the frame at the base point -/
def U0 (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (l : Fin 3) : Idx m₁ m₂ m₃ → ℂ :=
  uz T hn J (pu G) (0, piQ (G16.baseQ vt)) l

theorem Psi_base (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : XS m₁ m₂ m₃) :
    Psi T hn J G (G16.baseQ vt, x) =
      (Aq T (G16.baseQ vt) - x.1 - eOf (pu G (0, piQ (G16.baseQ vt))) - ∑ l, x.2 l • U0 (T := T) (G := G) hn J vt l,
        fun l => listSum l x.1) := by
  simp only [Psi, Wc, zOf_base, sOf_baseQ, hS_zero, one_smul, U0]

/-- the derivative in the unknown at `s = 0` -/
def Lbase (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (dx : XS m₁ m₂ m₃) : XS m₁ m₂ m₃ :=
  (-dx.1 - ∑ l, dx.2 l • U0 (T := T) (G := G) hn J vt l, fun l => listSum l dx.1)

theorem fderiv_Psi_base (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x₀ : XS m₁ m₂ m₃)
    (hd : DifferentiableAt ℂ (Psi T hn J G) (G16.baseQ vt, x₀)) (dx : XS m₁ m₂ m₃) :
    fderiv ℂ (Psi T hn J G) (G16.baseQ vt, x₀) (0, dx) = Lbase (T := T) (G := G) hn J vt dx := by
  have hline : (fun c : ℂ => Psi T hn J G (G16.baseQ vt, x₀ + c • dx)) =
      fun c => Psi T hn J G (G16.baseQ vt, x₀) + c • Lbase (T := T) (G := G) hn J vt dx := by
    funext c
    rw [Psi_base, Psi_base, Lbase]
    refine Prod.ext ?_ ?_
    · funext a
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Finset.sum_apply, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    · funext l
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, map_add, map_smul]
  have h1 : HasDerivAt (fun c : ℂ => Psi T hn J G (G16.baseQ vt, x₀) + c • Lbase (T := T) (G := G) hn J vt dx)
      (Lbase (T := T) (G := G) hn J vt dx) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Lbase (T := T) (G := G) hn J vt dx)).const_add
      (Psi T hn J G (G16.baseQ vt, x₀))
  have hγ : HasDerivAt (fun c : ℂ => (G16.baseQ vt, x₀ + c • dx)) ((0 : QS m₁ m₂ m₃), dx) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const dx).const_add x₀
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hγ (by simp)
  have h2' : HasDerivAt (fun c : ℂ => Psi T hn J G (G16.baseQ vt, x₀ + c • dx))
      (fderiv ℂ (Psi T hn J G) (G16.baseQ vt, x₀) (0, dx)) 0 := h2
  rw [hline] at h2'
  exact h2'.unique h1

theorem injective_base (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) {Δ : ℂ} (hΔ : Δ ≠ 0)
    (hus : ∀ l, us (U0 (T := T) (G := G) hn J vt l) = Δ • Pi.single l 1) (dx : XS m₁ m₂ m₃)
    (h : Lbase (T := T) (G := G) hn J vt dx = 0) : dx = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Lbase, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hs : ∀ l, listSum l dx.1 = 0 := fun l => congrFun h2 l
  have hb : dx.2 = 0 := by
    funext m
    have := congrArg (listSum m) h1
    rw [map_sub, map_neg, map_sum, hs m, map_zero] at this
    simp only [map_smul, smul_eq_mul] at this
    have hU : ∀ l, listSum m (U0 (T := T) (G := G) hn J vt l) = Δ * (Pi.single l 1 : Fin 3 → ℂ) m := fun l => by
      have := congrFun (hus l) m
      simpa [us] using this
    simp only [hU, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at this
    have : dx.2 m * Δ = 0 := by linear_combination -this
    simpa [hΔ] using this
  have ha : dx.1 = 0 := by
    rw [hb] at h1
    simpa using h1
  exact Prod.ext ha hb

end S3.CZ
