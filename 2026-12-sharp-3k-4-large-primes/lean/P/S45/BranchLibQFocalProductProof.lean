import P.S45.BranchLibQBase
import P.S45.BranchLibQFocalDeriv
import P.S45.BranchLibQFocalExists

/-!
# B3.3–B3.4 `focalGraph_product` (w2-a6.tex Lemma `w2-product`; focalpole.md, focallocus.md l.94–109)

* `GraphNormal`: the structure of the graph at one point; `local_normal`: it holds near `(0, v₁)`, `t ≠ 0`, at a base
  point `v₁ ∈ E` generic for the `J`-block and for `b_E`; `GraphNormal.deriv`: then the derivative of `p_j(t, ·)`
  vanishes in the directions of `E` that are zero on list `j`;
* `focalProduct_proof`: the product statement for every focal chart. The chart's own base point need not be
  generic; the local statement holds at some `v₁` in the chart, and the identity theorem in one complex
  variable along `s ↦ (s t, v₁ + s (v − v₁))` carries it to the whole chart;
* `focalGraph_product_statement`: `Circle.focalGraph_product`, verbatim.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

/-- restriction to one list -/
def restr (i : Fin 3) (d : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a => if listOf a = i then d a else 0

theorem restr_onList (i : Fin 3) (d : Idx m₁ m₂ m₃ → ℂ) : restr i d ∈ onList i := fun a ha => by
  simp [restr, ha]

theorem restr_mem {d : Idx m₁ m₂ m₃ → ℂ} (hd : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (i : Fin 3) :
    restr i d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  rw [mem_zeroSum_iff'] at hd ⊢
  intro l
  by_cases h : l = i
  · subst h
    rw [← hd l]
    exact Finset.sum_congr rfl fun a ha => by simp [restr, (Finset.mem_filter.1 ha).2]
  · exact Finset.sum_eq_zero fun a ha => by simp [restr, (Finset.mem_filter.1 ha).2, h]

theorem sum_restr (d : Idx m₁ m₂ m₃ → ℂ) : d = ∑ i, restr i d := by
  funext a
  rw [Finset.sum_apply]
  simp [restr]

theorem eVec_onList (i : Fin 3) : (eVec i : Idx m₁ m₂ m₃ → ℂ) ∈ onList i := by
  intro a ha
  rcases a with a | a | a <;> fin_cases i <;> simp_all [eVec, listOf]

section center

variable {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)

include hn in
/-- the normal map at `t = 0` for vectors with list sums `Δ e_l` -/
theorem nrm_J {u : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {Δ : ℂ} (hu : ∀ l, us (u l) = Δ • Pi.single l 1)
    (x : Idx m₁ m₂ m₃ → ℂ) : nrm (tri (T.tauExp 0)) u x = (Δ * Δ) • us x := by
  rw [tauExp_zero]
  funext l
  fin_cases l
  · show tri (Jform (F := ℂ)) x (u 1) (u 2) = _
    rw [tri_Jform_eq hn, hu, hu]; simp [det3]; ring
  · show tri (Jform (F := ℂ)) x (u 2) (u 0) = _
    rw [tri_Jform_eq hn, hu, hu]; simp [det3]; ring
  · show tri (Jform (F := ℂ)) x (u 0) (u 1) = _
    rw [tri_Jform_eq hn, hu, hu]; simp [det3]; ring

include hn in
theorem us_eVec (m : Fin 3) : us (eVec m : Idx m₁ m₂ m₃ → ℂ) = Pi.single m 1 := by
  have h : (eVec m : Idx m₁ m₂ m₃ → ℂ) = eOf (Pi.single m 1) := by
    simp [eOf, Pi.single_apply]
  funext l
  show listSum l (eVec m : Idx m₁ m₂ m₃ → ℂ) = _
  rw [h, listSum_eOf hn]

include hJ in
theorem us_uz (p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (l : Fin 3) :
    us (uz T hn J p z l) = ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det • Pi.single l 1 := by
  rw [uz, us_kv T hn hJ]
  congr 1
  funext m
  simp only [Pi.single_apply]
  by_cases h : m = l
  · simp [h]
  · rw [ite_eq_right (fun h' => h (rep_injective hn h')), ite_eq_right h]

include hJ in
theorem Mt_zero_sub (v : Idx m₁ m₂ m₃ → ℂ) (q : Fin 3 → ℂ) :
    (Mt T hn (0, v) q).submatrix (jv J) (jv J) = blkA J (Nm T hn 0 v 0) := by
  have h := blkA_adapted_M T hn hJ 0 v q
  rw [zero_smul] at h
  exact h

end center

/-- `γ_a`: coordinates of the projection of `kv e_a` to `H₀` -/
def gam (J : Finset (Idx m₁ m₂ m₃)) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) (a : Idx m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  Pi.single a 1 - ∑ l, ((tri (T.tauExp z.1) (uz T hn J p z 0) (uz T hn J p z 1) (uz T hn J p z 2))⁻¹ *
    nrm (tri (T.tauExp z.1)) (uz T hn J p z) (kv T hn J z (p z) (Pi.single a 1)) l) • Pi.single (rep hn l) 1

theorem kv_gam {J : Finset (Idx m₁ m₂ m₃)} {p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ}
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} {y : Idx m₁ m₂ m₃ → ℂ}
    (D : NormalData (tri (T.tauExp z.1)) y (uz T hn J p z)) (a : Idx m₁ m₂ m₃) :
    kv T hn J z (p z) (gam T hn J p a z) =
      kv T hn J z (p z) (Pi.single a 1) - D.nu (kv T hn J z (p z) (Pi.single a 1)) := by
  rw [gam, kv_sub, NormalData.nu, uComb_eq, Fin.sum_univ_three, kv_add, kv_add, kv_smul, kv_smul, kv_smul]
  rfl

/-- the structure of the rank-drop graph at one point `(t, v)`, `t ≠ 0` (B3.2–B3.3): rank `2k`, nonsingular
`J`-block, normal data `ũ = uz` whose normal map kills exactly the tangent space, and `ν(D_i)` a line spanned by
`ν(e_i)`, the three lines being independent -/
structure GraphNormal (J : Finset (Idx m₁ m₂ m₃)) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Prop where
  rank : (T.Lt z.1 (z.2 + z.1 • eOf (p z))).rank = J.card
  block : ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det ≠ 0
  indep : det3 (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 0))
    (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 1)) (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 2)) ≠ 0
  data : NormalData (tri (T.tauExp z.1)) (z.2 + z.1 • eOf (p z)) (uz T hn J p z)
  tan : ∀ d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), nrm (tri (T.tauExp z.1)) (uz T hn J p z)
    (d + z.1 • eOf (fderiv ℂ (fun w => p (z.1, w)) z.2 d)) = 0
  line : ∀ (i : Fin 3) (d : Idx m₁ m₂ m₃ → ℂ), d ∈ onList i → ∀ a₀,
    tri (T.tauExp z.1) (uComb (uz T hn J p z) a₀) (data.nu d) (data.nu (eVec i)) = 0

/-- **the derivative condition** from the normal structure (B3.4) -/
theorem GraphNormal.deriv {J : Finset (Idx m₁ m₂ m₃)} {p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ}
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (N : GraphNormal T hn J p z) (ht : z.1 ≠ 0) (j : Fin 3)
    {d : Idx m₁ m₂ m₃ → ℂ} (hd : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hdj : ∀ a, listOf a = j → d a = 0) : fderiv ℂ (fun w => p (z.1, w)) z.2 d j = 0 := by
  rw [sum_restr d, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hij : j = i
  · have : restr i d = 0 := funext fun a => by
      by_cases ha : listOf a = i
      · simp [restr, ha, hdj a (ha.trans hij.symm)]
      · simp [restr, ha]
    rw [this, map_zero]; rfl
  · exact deriv_zero_of_line N.data ht N.indep hij (N.tan _ (restr_mem hd i)) (N.line i _ (restr_onList i d))

/-- **normal data with list images on lines, near a generic base point** (B3.2, B3.3) -/
theorem local_normal (hbound : twoR T ≤ twoK T + 2) (hb4 : bDs T ≤ bEs T) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (hcard : J.card = twoK T) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hA₁ : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0) {M : ℕ} (l : Fin M → Fin 3)
    (P Q : Fin M → Idx m₁ m₂ m₃ → ℂ) (coef : Fin M → ℂ) (r c : Fin (bEs T) → NRi hn)
    (hP : ∀ a, P a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ P a ∈ onList (l a))
    (hQ : ∀ a, Q a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ Q a ∈ onList (l a))
    (hmin : ((Claim4.gMat (ctE hn (T.Sexp (F := ℂ)) v₁) (jNR hn hJ) (jNR hn hJ) coef
          (fun a => ctE hn (T.Sexp (F := ℂ)) (P a))
          (fun a => ctE hn (T.Sexp (F := ℂ)) (Q a))).submatrix r c).det ≠ 0)
    {p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ}
    (hp : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), DifferentiableAt ℂ p z)
    (hr : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z.1 (z.2 + z.1 • eOf (p z))).rank = twoK T) :
    ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      GraphNormal T hn J p z := by
  classical
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁)
  have hpc : ContinuousAt p z₀ := hp.self_of_nhds.continuousAt
  have hpair : ContinuousAt (fun z => (z, p z)) z₀ := continuousAt_id.prodMk hpc
  set Δ := ((Mt T hn z₀ (p z₀)).submatrix (jv J) (jv J)).det with hΔdef
  have hΔ : Δ ≠ 0 := by rw [hΔdef, Mt_zero_sub T hn hJ]; exact hA₁
  -- continuity
  have cMt : ∀ i j, ContinuousAt (fun z => Mt T hn z (p z) i j) z₀ := fun i j =>
    ContinuousAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i j)
      (f := fun z => (z, p z)) (contDiff_Mt T hn 0 i j).continuous.continuousAt hpair
  have cdet : ContinuousAt (fun z => ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det) z₀ := by
    have h : ContinuousAt (fun z => (Mt T hn z (p z)).submatrix (jv J) (jv J)) z₀ :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => cMt _ _
    exact (Continuous.matrix_det continuous_id).continuousAt.comp h
  have ckv : ∀ e, ContinuousAt (fun z => kv T hn J z (p z) e) z₀ := fun e =>
    ContinuousAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 e)
      (f := fun z => (z, p z)) (contDiffAt_kv T hn J 0 e _).continuousAt hpair
  have cu : ∀ l, ContinuousAt (fun z => uz T hn J p z l) z₀ := fun l => ckv _
  have cfst : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => z.1) z₀ := continuousAt_fst
  have cvol : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      tri (T.tauExp z.1) (uz T hn J p z 0) (uz T hn J p z 1) (uz T hn J p z 2)) z₀ :=
    continuousAt_tri T cfst (cu 0) (cu 1) (cu 2)
  have cnrm : ∀ {x : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}, ContinuousAt x z₀ → ∀ m,
      ContinuousAt (fun z => nrm (tri (T.tauExp z.1)) (uz T hn J p z) (x z) m) z₀ := by
    intro x hx m
    fin_cases m
    · exact continuousAt_tri T cfst hx (cu 1) (cu 2)
    · exact continuousAt_tri T cfst hx (cu 2) (cu 0)
    · exact continuousAt_tri T cfst hx (cu 0) (cu 1)
  -- values at the centre
  have hu0 : ∀ l, us (uz T hn J p z₀ l) = Δ • Pi.single l 1 := us_uz T hn hJ p z₀
  have hvol0 : tri (T.tauExp z₀.1) (uz T hn J p z₀ 0) (uz T hn J p z₀ 1) (uz T hn J p z₀ 2) ≠ 0 := by
    show tri (T.tauExp 0) _ _ _ ≠ 0
    rw [tauExp_zero, tri_Jform_eq hn, hu0, hu0, hu0]
    simpa [det3] using hΔ
  have hnrm0 : ∀ x, nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) x = (Δ * Δ) • us x := fun x =>
    nrm_J T hn hu0 x
  have c3 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      det3 (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 0)) (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 1))
        (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 2))) z₀ := by
    have h := fun m k => cnrm (x := fun _ => (eVec m : Idx m₁ m₂ m₃ → ℂ)) continuousAt_const k
    simp only [det3]
    exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).add
      ((h 0 1).mul (((h 1 2).mul (h 2 0)).sub ((h 1 0).mul (h 2 2))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))
  have h30 : det3 (nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) (eVec 0))
      (nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) (eVec 1))
      (nrm (tri (T.tauExp z₀.1)) (uz T hn J p z₀) (eVec 2)) ≠ 0 := by
    rw [hnrm0, hnrm0, hnrm0, us_eVec hn, us_eVec hn, us_eVec hn]
    simpa [det3] using hΔ
  -- the Gram matrix
  set GM : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun z =>
    Claim4.gMat (Mt T hn z (p z)) (jv J) (jv J) coef (fun a => Pt T hn z.1 (P a)) (fun a => Pt T hn z.1 (Q a))
  set Gr : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Matrix (Fin (bEs T)) (Fin (bEs T)) ℂ := fun z =>
    Matrix.of fun i j => gam T hn J p (r i).1 z ⬝ᵥ (GM z *ᵥ gam T hn J p (c j).1 z)
  have cGM : ∀ i j, ContinuousAt (fun z => GM z i j) z₀ := fun i j => by
    have h := contDiffAt_gMat (N := 0) (X := (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ))
      (f := fun x => Mt T hn x.1 x.2) (Φ := fun a x => Pt T hn x.1.1 (P a)) (Ψ := fun a x => Pt T hn x.1.1 (Q a))
      (x := (z₀, p z₀)) (fun i j => (contDiff_Mt T hn 0 i j).contDiffAt)
      (fun a i j => ((contDiff_Pt T hn 0 (P a) i j).comp (contDiff_fst.comp contDiff_fst)).contDiffAt)
      (fun a i j => ((contDiff_Pt T hn 0 (Q a) i j).comp (contDiff_fst.comp contDiff_fst)).contDiffAt)
      (jv J) (jv J) coef i j
    exact ContinuousAt.comp (f := fun z => (z, p z)) h.continuousAt hpair
  have cgam : ∀ a i, ContinuousAt (fun z => gam T hn J p a z i) z₀ := fun a i => by
    simp only [gam, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuousAt_const.sub (tendsto_finsetSum _ fun m _ =>
      ((cvol.inv₀ hvol0).mul (cnrm (ckv _) m)).mul continuousAt_const)
  have cGr : ContinuousAt (fun z => (Gr z).det) z₀ := by
    have h : ContinuousAt Gr z₀ := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      simp only [Gr, Matrix.of_apply, dotProduct, mulVec]
      exact tendsto_finsetSum _ fun a _ => (cgam _ a).mul
        (tendsto_finsetSum _ fun b _ => (cGM a b).mul (cgam _ b))
    exact (Continuous.matrix_det continuous_id).continuousAt.comp h
  have hGr0 : (Gr z₀).det ≠ 0 := by
    have hg : ∀ a : NRi hn, gam T hn J p a.1 z₀ = Pi.single a.1 1 := by
      intro a
      have h0 : us (kv T hn J z₀ (p z₀) (Pi.single a.1 1)) = 0 := by
        rw [us_kv T hn hJ]
        have : (fun l => (Pi.single a.1 1 : Idx m₁ m₂ m₃ → ℂ) (rep hn l)) = 0 := funext fun l =>
          Pi.single_eq_of_ne (fun h => a.2 (by rw [← h]; exact isRep_rep hn l)) _
        rw [this, smul_zero]
      rw [gam, hnrm0, h0]
      simp
    have e : Gr z₀ = (Claim4.gMat (ctE hn (T.Sexp (F := ℂ)) v₁) (jNR hn hJ) (jNR hn hJ) coef
          (fun a => ctE hn (T.Sexp (F := ℂ)) (P a))
          (fun a => ctE hn (T.Sexp (F := ℂ)) (Q a))).submatrix r c := by
      have hsub := gMat_submatrix (Subtype.val : NRi hn → Idx m₁ m₂ m₃) (Mt T hn z₀ (p z₀)) (jNR hn hJ)
        (jNR hn hJ) coef (fun a => Pt T hn z₀.1 (P a)) (fun a => Pt T hn z₀.1 (Q a))
      have e1 : (Mt T hn z₀ (p z₀)).submatrix Subtype.val Subtype.val = ctE hn (T.Sexp (F := ℂ)) v₁ := by
        ext i j
        have h1 : Mt T hn z₀ (p z₀) = Nm T hn 0 v₁ 0 + Xad hn (p z₀) := by
          rw [Mt, adapted_M]
          show Nm T hn 0 v₁ ((0 : ℂ) • p z₀) + _ = _
          rw [zero_smul]
        have h2 : Xad hn (p z₀) i.1 j.1 = 0 := by simp [Xad, i.2]
        rw [submatrix_apply, h1, Matrix.add_apply, h2, add_zero, Nm_zero, ctE, gE_eq_Bm]
        simp [Matrix.mul_apply, transpose_apply]
      have e2 : ∀ R : Idx m₁ m₂ m₃ → ℂ, (Pt T hn z₀.1 R).submatrix Subtype.val Subtype.val =
          ctE hn (T.Sexp (F := ℂ)) R := fun R => by
        ext i j
        show Pt T hn 0 R i.1 j.1 = _
        rw [Pt, tau1_zero, ctE, gE_eq_Bm]
        simp [Matrix.mul_apply, transpose_apply]
      simp only [e1, e2] at hsub
      rw [← hsub]
      ext i j
      show gam T hn J p (r i).1 z₀ ⬝ᵥ (GM z₀ *ᵥ gam T hn J p (c j).1 z₀) = GM z₀ (r i).1 (c j).1
      rw [hg, hg, mulVec_single_one, single_one_dotProduct]
      rfl
    rw [e]; exact hmin
  -- the good neighbourhood
  have hδev : ∀ᶠ z in 𝓝 z₀, ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det ≠ 0 := cdet.eventually_ne hΔ
  filter_upwards [hp, hδev, (hr.and hδev).eventually_nhds, cvol.eventually_ne hvol0, c3.eventually_ne h30,
    cGr.eventually_ne hGr0] with z hpz hδz hrz hvolz h3z hGrz ht hz
  have hrz' : ∀ᶠ z' in 𝓝 z, z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z'.1 (z'.2 + z'.1 • eOf (p z'))).rank = J.card ∧
        ((Mt T hn z' (p z')).submatrix (jv J) (jv J)).det ≠ 0 :=
    hrz.mono fun z' h h1 h2 => ⟨(h.1 h1 h2).trans hcard.symm, h.2⟩
  obtain ⟨D, htan⟩ := normalData_at T hn hz ht hpz hδz hrz' hvolz h3z
  have hrank : (T.Lt z.1 (z.2 + z.1 • eOf (p z))).rank = J.card := (hrz'.self_of_nhds ht hz).1
  have hrkM := rank_Mt T hn hz ht hrank
  set y := z.2 + z.1 • eOf (p z)
  have hA := alt3_tauExp T z.1
  -- the vectors of `H₀`
  have hgH : ∀ a, tri (T.tauExp z.1) y (kv T hn J z (p z) (gam T hn J p a z)) = 0 ∧
      nrm (tri (T.tauExp z.1)) (uz T hn J p z) (kv T hn J z (p z) (gam T hn J p a z)) = 0 := fun a =>
    ⟨kv_ker T hn hz ht hrank hδz _, by rw [kv_gam T hn D, D.nrm_sub_nu]⟩
  -- block responses
  have hφ : ∀ (R : Idx m₁ m₂ m₃ → ℂ), R ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ∀ a v,
      Mt T hn z (p z) *ᵥ v = 0 →
      (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p a z) ⬝ᵥ (Pt T hn z.1 R *ᵥ v) = 0 := by
    intro R hR a v hv
    have hvK : tri (T.tauExp z.1) y (Bm hn *ᵥ v) = 0 := by
      refine LinearMap.ext fun b => ?_
      obtain ⟨b, rfl⟩ := Bm_surj hn b
      rw [hA.h23, tri_y T hn hz, hv]; simp
    have h1 := D.kill (hgH a).1 (hgH a).2 hvK R
    rw [hA.cyc R, kv, tri_dir T hn z.1 hR] at h1
    exact (mul_eq_zero.1 h1).resolve_left ht
  have hresp : ∀ (R : Idx m₁ m₂ m₃ → ℂ), R ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ∀ a,
      tri (T.tauExp z.1) y (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 R)
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p a z)) =
      tri (T.tauExp z.1) R (kv T hn J z (p z) (gam T hn J p a z)) := by
    intro R hR a
    refine LinearMap.ext fun b => ?_
    obtain ⟨b, rfl⟩ := Bm_surj hn b
    rw [tri_y T hn hz, bResp_spec hδz hrkM (hφ R hR a), kv, tri_dir T hn z.1 hR]
  have hGram : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp z.1) y
      (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (P a))
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (r i).1 z))
      (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (Q a))
        (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (c j).1 z))).det ≠ 0 := by
    have e : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp z.1) y
        (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (P a))
          (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (r i).1 z))
        (Bm hn *ᵥ bResp (Mt T hn z (p z)) (jv J) (jv J) (Pt T hn z.1 (Q a))
          (Claim4.blkK (Mt T hn z (p z)) (jv J) (jv J) *ᵥ gam T hn J p (c j).1 z))) =
        (z.1 * ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det⁻¹) • Gr z := by
      ext i j
      have hMalt : (Mt T hn z (p z))ᵀ = -Mt T hn z (p z) := by
        ext a b
        have h1 := tri_y T hn hz (p z) (Pi.single b 1) (Pi.single a 1)
        have h2 := tri_y T hn hz (p z) (Pi.single a 1) (Pi.single b 1)
        rw [hA.h23, h2, mulVec_single_one, single_one_dotProduct, mulVec_single_one, single_one_dotProduct,
          ← mul_neg] at h1
        exact (mul_left_cancel₀ ht h1).symm
      have h := gMat_resp hδz hrkM hMalt coef (fun a => Pt T hn z.1 (P a)) (fun a => Pt T hn z.1 (Q a))
        (gam T hn J p (r i).1 z) (gam T hn J p (c j).1 z) (fun a v hv => hφ (Q a) (hQ a).1 _ v hv)
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
      show _ = z.1 * (((Mt T hn z (p z)).submatrix (jv J) (jv J)).det⁻¹ *
        (gam T hn J p (r i).1 z ⬝ᵥ (GM z *ᵥ gam T hn J p (c j).1 z)))
      rw [← h, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [tri_y T hn hz]; ring
    rw [e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ht (inv_ne_zero hδz))) hGrz
  -- B3.3
  have hres : ∀ (i : Fin 3) (d : Idx m₁ m₂ m₃ → ℂ), d ∈ onList i → ∀ a₀,
      tri (T.tauExp z.1) (uComb (uz T hn J p z) a₀) (D.nu d) (D.nu (eVec i)) = 0 := fun i d hd a₀ =>
    residue_eq_zero T hbound hb4 D (hrank.trans hcard) l P Q (fun a => (hP a).2) (fun a => (hQ a).2) coef
      (fun i => kv T hn J z (p z) (gam T hn J p (r i).1 z)) (fun i => kv T hn J z (p z) (gam T hn J p (c i).1 z))
      (fun i => hgH _) (fun i => hgH _) _ _ (fun a i => hresp (P a) (hP a).1 _)
      (fun a i => hresp (Q a) (hQ a).1 _) hGram hd (eVec_onList i) a₀
  exact ⟨hrank, hδz, h3z, D, htan, hres⟩

/-- **B3.3–B3.4**: the product structure of every focal chart -/
theorem focalProduct_proof (hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hb4 : bDs MM.T ≤ bEs MM.T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) : FocalProduct G := by
  have hn := nonempty3_of_MM MM
  obtain ⟨hv₀, hε, hρ, hhol, hp0, hrk, -⟩ := hG
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J MM.T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn MM.T hJ hcard hc₁ hc₁A
  -- a generic point of `E` in the chart
  obtain ⟨x, hx1, hx2, hxv⟩ : ∃ x, MvPolynomial.eval x c₁ ≠ 0 ∧ MvPolynomial.eval x f ≠ 0 ∧
      ‖projE' x - G.v₀‖ < G.ρ := by
    have hd := dense_eval_ne_zero (mul_ne_zero hc₁ hf)
    have hc : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt (hc.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by simpa [projE'_of_mem hv₀] using hρ⟩
    rw [Set.mem_ofPred_eq, map_mul] at hx'
    exact ⟨x, left_ne_zero_of_mul hx', right_ne_zero_of_mul hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x hx2
  have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : ((0 : ℂ), v₁) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    ⟨by simpa using hε, by simpa [dist_eq_norm] using hxv⟩
  have hbox : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ := hopen.mem_nhds hmem
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ,
      DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) z := fun z hz =>
    (hhol z hz).differentiableAt (hopen.mem_nhds hz)
  have hloc := local_normal MM.T hn MM.rank hb4 hJ hcard (hc₁A x hx1) l P Q coef r c hP hQ hmin
    (p := fun tv => G.p tv.1 tv.2) (hbox.mono hdiff) (hbox.mono fun z hz ht hE => by
      refine hrk z.1 z.2 (norm_pos_iff.2 ht) (by simpa using hz.1) hE (by simpa [dist_eq_norm] using hz.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hloc.and hbox)
  have hball' : ∀ t v, ‖t‖ < δ → ‖v - v₁‖ < δ → dist (t, v) ((0 : ℂ), v₁) < δ := fun t v ht hv => by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]; exact ⟨ht, hv⟩
  -- the product statement near `(0, v₁)`
  have hsmall : ∀ t v v' (j : Fin 3), t ≠ 0 → ‖t‖ < δ → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₁‖ < δ → ‖v' - v₁‖ < δ →
      (∀ a, listOf a = j → v a = v' a) → G.p t v j = G.p t v' j := by
    intro t v v' j ht htδ hv hv' hvδ hv'δ hvv
    set d := v' - v
    have hdE : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := Submodule.sub_mem _ hv' hv
    -- along the segment
    set w : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s => v + s • d
    set S : Set ℂ := {s | ‖w s - v₁‖ < δ}
    have hwc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    have hSo : IsOpen S := isOpen_lt (hwc.sub continuous_const).norm continuous_const
    have hSc : Convex ℝ S := by
      have hw' : ∀ s, w s = v + s • d := fun _ => rfl
      intro s hs s' hs' a b ha hb hab
      have e : w (a • s + b • s') - v₁ = a • (w s - v₁) + b • (w s' - v₁) := by
        have h1 : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
        funext i
        simp only [hw', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        linear_combination -(v i - v₁ i) * h1
      show ‖w (a • s + b • s') - v₁‖ < δ
      rw [e]
      have h2 := (convex_ball (0 : Idx m₁ m₂ m₃ → ℂ) δ) (x := w s - v₁)
        (by rw [mem_ball_zero_iff]; exact hs) (y := w s' - v₁) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    have hder : ∀ s ∈ S, HasDerivAt (fun s => G.p t (w s) j) 0 s := by
      intro s hs
      have hzz := hball (hball' t (w s) htδ hs)
      have hwE : w s ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
        Submodule.add_mem _ hv (Submodule.smul_mem _ _ hdE)
      have h0 := (hzz.1 ht hwE).deriv MM.T hn ht j hdE fun a ha => by simp [d, hvv a ha]
      have h1 : HasFDerivAt (fun u => G.p t u) (fderiv ℂ (fun u => G.p t u) (w s)) (w s) :=
        (DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) (f := fun u => (t, u))
          (w s) (hdiff _ hzz.2) ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
      have hw : HasDerivAt w d s := by
        have h := ((hasDerivAt_id s).smul_const d).const_add v
        rw [one_smul] at h; exact h
      have h2 := hasDerivAt_pi.1 (h1.comp_hasDerivAt s hw) j
      rw [show fderiv ℂ (fun u => G.p t u) (w s) d j = 0 from h0] at h2
      exact h2
    have h0S : (0 : ℂ) ∈ S := by simpa [S, w] using hvδ
    have h1S : (1 : ℂ) ∈ S := by simpa [S, w, d] using hv'δ
    have hconst := hSo.is_const_of_deriv_eq_zero hSc.isPreconnected
      (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hder s hs).deriv) h0S h1S
    simpa [w, d] using hconst
  -- the identity theorem along `s ↦ (s t, v₁ + s (v − v₁))`
  intro t v v' j ht hv hv' hvr hv'r hvv
  set w : (Idx m₁ m₂ m₃ → ℂ) → ℂ → Idx m₁ m₂ m₃ → ℂ := fun u s => v₁ + s • (u - v₁)
  have hwc : ∀ u, Continuous (w u) := fun u => continuous_const.add (continuous_id.smul continuous_const)
  set S : Set ℂ := {s | ‖s * t‖ < G.ε ∧ ‖w v s - G.v₀‖ < G.ρ ∧ ‖w v' s - G.v₀‖ < G.ρ}
  have hSo : IsOpen S := (isOpen_lt (continuous_id.mul continuous_const).norm continuous_const).inter
    ((isOpen_lt ((hwc v).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((hwc v').sub continuous_const).norm continuous_const))
  have hSc : Convex ℝ S := by
    have hw' : ∀ u s, w u s = v₁ + s • (u - v₁) := fun _ _ => rfl
    have key : ∀ u, Convex ℝ {s | ‖w u s - G.v₀‖ < G.ρ} := by
      intro u s hs s' hs' a b ha hb hab
      have e : w u (a • s + b • s') - G.v₀ = a • (w u s - G.v₀) + b • (w u s' - G.v₀) := by
        have h1 : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
        funext i
        simp only [hw', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        linear_combination -(v₁ i - G.v₀ i) * h1
      show ‖w u (a • s + b • s') - G.v₀‖ < G.ρ
      rw [e]
      have h2 := (convex_ball (0 : Idx m₁ m₂ m₃ → ℂ) G.ρ) (x := w u s - G.v₀)
        (by rw [mem_ball_zero_iff]; exact hs) (y := w u s' - G.v₀) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    have key0 : Convex ℝ {s : ℂ | ‖s * t‖ < G.ε} := by
      intro s hs s' hs' a b ha hb hab
      show ‖(a • s + b • s') * t‖ < G.ε
      have e : (a • s + b • s') * t = a • (s * t) + b • (s' * t) := by
        simp only [Complex.real_smul]; ring
      rw [e]
      have h2 := (convex_ball (0 : ℂ) G.ε) (x := s * t) (by rw [mem_ball_zero_iff]; exact hs)
        (y := s' * t) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    exact key0.inter ((key v).inter (key v'))
  set F : ℂ → ℂ := fun s => G.p (s * t) (w v s) j - G.p (s * t) (w v' s) j
  have hFd : DifferentiableOn ℂ F S := by
    have h1 : ∀ u s, ‖s * t‖ < G.ε → ‖w u s - G.v₀‖ < G.ρ →
        DifferentiableAt ℂ (fun s => G.p (s * t) (w u s) j) s := by
      intro u s hs hs'
      have h2 : DifferentiableAt ℂ (fun s : ℂ => (s * t, w u s)) s :=
        (differentiableAt_id.mul_const t).prodMk ((differentiableAt_id.smul_const _).const_add _)
      have h3 := DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
        (f := fun s : ℂ => (s * t, w u s)) s
        (hdiff (s * t, w u s) ⟨by simpa using hs, by simpa [dist_eq_norm] using hs'⟩) h2
      exact differentiableAt_pi.1 h3 j
    exact fun s hs => ((h1 v s hs.1 hs.2.1).sub (h1 v' s hs.1 hs.2.2)).differentiableWithinAt
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨by simpa using hε, ?_, ?_⟩ <;> simpa [w] using hxv
  have h1S : (1 : ℂ) ∈ S := by
    refine ⟨by simpa using ht, ?_, ?_⟩
    · simpa [w] using hvr
    · simpa [w] using hv'r
  by_cases ht0 : t = 0
  · subst ht0
    rw [hp0 v hvr, hp0 v' hv'r, F_congr Rsp j hvv]
  · have hFz : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = 0 := by
      have c1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s * t‖ < δ :=
        (continuous_id.mul continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
      have c2 : ∀ u, ∀ᶠ s in 𝓝 (0 : ℂ), ‖w u s - v₁‖ < δ := fun u =>
        ((hwc u).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
          (by
            show ‖v₁ + (0 : ℂ) • (u - v₁) - v₁‖ < δ
            rw [zero_smul, add_zero, sub_self, norm_zero]; exact hδ)
      filter_upwards [(c1.and ((c2 v).and (c2 v'))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with s ⟨h1, h2, h3⟩ hs
      have hwE : ∀ u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), w u s ∈ (zeroSum : Submodule ℂ _) :=
        fun u hu => Submodule.add_mem _ hv₁ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hv₁))
      exact sub_eq_zero.2 (hsmall (s * t) (w v s) (w v' s) j (mul_ne_zero hs ht0) h1 (hwE v hv) (hwE v' hv')
        h2 h3 fun a ha => by simp [w, hvv a ha])
    have hz := (hFd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected h0S
      hFz.frequently
    have h := hz h1S
    simp only [F, w, one_mul, one_smul, add_sub_cancel, Pi.zero_apply] at h
    exact sub_eq_zero.1 h

/-- **`Circle.focalGraph_product`, the original statement** -/
theorem focalGraph_product_statement (hU : True) (_hstrip : StripTheorem)
    (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (_hR : IsLineResponse MM.T Rsp)
    (hb4 : bDs MM.T ≤ bEs MM.T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) :
    ∀ t v v' (l : Fin 3), ‖t‖ < G.ε → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - G.v₀‖ < G.ρ → ‖v' - G.v₀‖ < G.ρ →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l :=
  focalProduct_proof hU MM Rsp hb4 G hG

end S3Q

