import P.Claim4.R1Psi

/-!
# (R1): the specialization `ψ` of the universal grid matrices

`psiF : (ℂ[c])[T] → FF`: `T ↦ z`, the base coefficients solve "arc values = `x^Q`" (`solB`), the direction
coefficients of `(j, k)` solve "arc values = `U_{j,k}`" (`solD`) — possible because the arc polynomials are onto
after `T ↦ z` (`arcMat_surj_map`, from the frequency-`0` surjectivity). Then (`psiF_univB`, `psiF_univD`)
`ψ(𝖬_x) = Δ (ι_{x^Q} τ_{z^Q}) Δ` and `ψ(𝖬_{y_{j,k}}) = Δ (ι_{U_{j,k}} τ_{z^Q}) Δ` (`U_{j,k}` on list `lj j`).
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (N : ℕ)
  (lj : Fin N → Fin 3) (hQ : 0 < Q)

/-- the base target `x^Q` -/
def xF : Idx m₁ m₂ m₃ → FF m₁ m₂ m₃ N := fun u => embed m₁ m₂ m₃ N (powHom Q hQ (xGen u))

/-- the direction variables -/
def Uvar (d : DirIdx m₁ m₂ m₃ N) : FF m₁ m₂ m₃ N :=
  algebraMap (RF m₁ m₂ m₃ N) (FF m₁ m₂ m₃ N) (MvPolynomial.X d)

/-- the direction target of `(j, k)`: `U_{j,k}` on list `lj j` -/
def dirF (j : Fin N) (k : Fin 2) : Idx m₁ m₂ m₃ → FF m₁ m₂ m₃ N :=
  fun u => if listOf u = lj j then Uvar N (j, k, u) else 0

variable (hone : ∀ t : Idx m₁ m₂ m₃ → ℂ, ∃ c, (T.arcMat Q R X0).map (Polynomial.eval 1) *ᵥ c = t)

/-- the base coefficients at `ψ` -/
def solB : InVar Q R X0 → FF m₁ m₂ m₃ N :=
  (T.arcMat_surj_map Q R X0 (psiTF m₁ m₂ m₃ N) (psiTF_injective N) hone
    (fun u => (wF m₁ m₂ m₃ N) ^ (-(T.shiftOf Q u)) * xF Q N hQ u)).choose

theorem solB_spec : (T.arcMat Q R X0).map (psiTF m₁ m₂ m₃ N) *ᵥ T.solB Q R X0 N hQ hone =
    fun u => (wF m₁ m₂ m₃ N) ^ (-(T.shiftOf Q u)) * xF Q N hQ u :=
  (T.arcMat_surj_map Q R X0 (psiTF m₁ m₂ m₃ N) (psiTF_injective N) hone _).choose_spec

/-- the direction coefficients at `ψ` -/
def solD (j : Fin N) (k : Fin 2) : InVar Q R X0 → FF m₁ m₂ m₃ N :=
  (T.arcMat_surj_map Q R X0 (psiTF m₁ m₂ m₃ N) (psiTF_injective N) hone
    (fun u => (wF m₁ m₂ m₃ N) ^ (-(T.shiftOf Q u)) * Uvar N (j, k, u))).choose

theorem solD_spec (j : Fin N) (k : Fin 2) :
    (T.arcMat Q R X0).map (psiTF m₁ m₂ m₃ N) *ᵥ T.solD Q R X0 N hone j k =
      fun u => (wF m₁ m₂ m₃ N) ^ (-(T.shiftOf Q u)) * Uvar N (j, k, u) :=
  (T.arcMat_surj_map Q R X0 (psiTF m₁ m₂ m₃ N) (psiTF_injective N) hone _).choose_spec

/-- all coefficients at `ψ` -/
def valF : SecVar Q R X0 N → FF m₁ m₂ m₃ N :=
  Sum.elim (T.solB Q R X0 N hQ hone) (fun p => T.solD Q R X0 N hone p.1 p.2.1 p.2.2)

/-- **the specialization `ψ`** -/
def psiF : UA Q R X0 N →+* FF m₁ m₂ m₃ N :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (cF m₁ m₂ m₃ N) (T.valF Q R X0 N hQ hone)) (wF m₁ m₂ m₃ N)

theorem psiF_X : T.psiF Q R X0 N hQ hone X = wF m₁ m₂ m₃ N := by simp [psiF]

theorem psiF_CX (s : SecVar Q R X0 N) :
    T.psiF Q R X0 N hQ hone (Polynomial.C (MvPolynomial.X s)) = T.valF Q R X0 N hQ hone s := by
  simp [psiF]

theorem psiF_mapC (p : ℂ[X]) : T.psiF Q R X0 N hQ hone (p.map MvPolynomial.C) = psiTF m₁ m₂ m₃ N p := by
  simp only [psiF, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, psiTF]
  congr 1
  ext a; simp

theorem shift_cancel (s : ℤ) (y : FF m₁ m₂ m₃ N) :
    (wF m₁ m₂ m₃ N) ^ s * ((wF m₁ m₂ m₃ N) ^ (-s) * y) = y := by
  rw [← mul_assoc, ← zpow_add₀ (wF_ne_zero N), add_neg_cancel, zpow_zero, one_mul]

theorem psiF_univArc (u : Idx m₁ m₂ m₃) :
    (wF m₁ m₂ m₃ N) ^ T.shiftOf Q u * T.psiF Q R X0 N hQ hone (T.univArc Q R X0 N u) = xF Q N hQ u := by
  have h := congrFun (T.solB_spec Q R X0 N hQ hone) u
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
  have e : T.psiF Q R X0 N hQ hone (T.univArc Q R X0 N u) =
      ∑ i, psiTF m₁ m₂ m₃ N (T.arcMat Q R X0 u i) * T.solB Q R X0 N hQ hone i := by
    simp only [univArc, map_sum, map_mul, psiF_CX, psiF_mapC, valF, Sum.elim_inl]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e, h, shift_cancel]

theorem psiF_univDirArc (j : Fin N) (k : Fin 2) (u : Idx m₁ m₂ m₃) :
    (wF m₁ m₂ m₃ N) ^ T.shiftOf Q u * T.psiF Q R X0 N hQ hone (T.univDirArc Q R X0 N lj j k u) =
      dirF N lj j k u := by
  simp only [univDirArc, dirF]
  split_ifs with hl
  · have h := congrFun (T.solD_spec Q R X0 N hone j k) u
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    have e : T.psiF Q R X0 N hQ hone (∑ i, Polynomial.C (MvPolynomial.X (Sum.inr (j, k, i))) *
        (T.arcMat Q R X0 u i).map MvPolynomial.C) =
        ∑ i, psiTF m₁ m₂ m₃ N (T.arcMat Q R X0 u i) * T.solD Q R X0 N hone j k i := by
      simp only [map_sum, map_mul, psiF_CX, psiF_mapC, valF, Sum.elim_inr]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e, h, shift_cancel]
  · rw [map_zero, mul_zero]

/-- the base matrix at `ψ`, without the diagonal scalings -/
def M0F : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FF m₁ m₂ m₃ N) :=
  contract (T.tauZ ((wF m₁ m₂ m₃ N) ^ Q)) (xF Q N hQ)

/-- the direction matrices at `ψ`, without the diagonal scalings -/
def DirF (j : Fin N) (k : Fin 2) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FF m₁ m₂ m₃ N) :=
  contract (T.tauZ ((wF m₁ m₂ m₃ N) ^ Q)) (dirF N lj j k)

/-- the diagonal scaling `Δ = diag(z^{s_v})` -/
def DeltaF : Idx m₁ m₂ m₃ → FF m₁ m₂ m₃ N := fun v => (wF m₁ m₂ m₃ N) ^ T.shiftOf Q v

theorem DeltaF_ne_zero (v : Idx m₁ m₂ m₃) : T.DeltaF Q N v ≠ 0 := zpow_ne_zero _ (wF_ne_zero N)

/-- **`ψ(𝖬_x) = Δ M0F Δ`** -/
theorem psiF_univB (ok : T.GridOK Q) :
    (T.univB Q R X0 N).map (T.psiF Q R X0 N hQ hone) =
      diagonal (T.DeltaF Q N) * T.M0F Q N hQ * diagonal (T.DeltaF Q N) := by
  rw [T.univB_map Q R X0 N _ ok (by rw [psiF_X]; exact wF_ne_zero N)]
  simp only [psiF_X, psiF_univArc]
  rfl

/-- **`ψ(𝖬_{y_{j,k}}) = Δ DirF Δ`** -/
theorem psiF_univD (ok : T.GridOK Q) (j : Fin N) (k : Fin 2) :
    (T.univD Q R X0 N lj j k).map (T.psiF Q R X0 N hQ hone) =
      diagonal (T.DeltaF Q N) * T.DirF Q N lj j k * diagonal (T.DeltaF Q N) := by
  rw [T.univD_map Q R X0 N _ ok (by rw [psiF_X]; exact wF_ne_zero N)]
  simp only [psiF_X, psiF_univDirArc]
  rfl

/-- `M0F` is the image of the generic `ι_x τ_z` under `z ↦ z^Q`, `x ↦ x^Q` and `embed` -/
theorem M0F_eq : T.M0F Q N hQ = (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).map
    ((embed m₁ m₂ m₃ N).comp (powHom Q hQ)) := by
  rw [contract_tauZ_map, M0F]
  congr 2
  rw [RingHom.comp_apply, powHom_zGen, map_pow, wF]

end Trio

end Circle
