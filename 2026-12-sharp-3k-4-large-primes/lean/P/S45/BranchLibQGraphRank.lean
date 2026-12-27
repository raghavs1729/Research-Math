import P.S45.BranchLibQBase
import P.S3.Chart
import P.S3.Residual
import P.S45.BranchLibQRankBound

/-!
# The whole residual vanishes on the graph (B3.1 step C, focallocus.md l.44–51)

At a zero `((t, v), p)` of `gfun` with `t ≠ 0`, `v ∈ E`, inside the open set of `exists_implicit`,
the residual `R(q) = resM(t, v, q)` satisfies the hypotheses of `residual_eq_zero`: rank `≤ 2` for
all `q` near `p` (generic rank bound `2r ≤ 2k + 2` and `rank_Lt_le_twoR`), skew, representative
entries `X(gfun) = 0` at `p`, and the derivative of the representative entries is `X ∘ ∂_p gfun`,
onto since `∂_p gfun` is invertible. Hence `R(p) = 0` and `rank L_t(v + t e p) = 2k`.
-/

open Matrix MvPolynomial Circle Fuchs Filter Topology

noncomputable section

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)
variable {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)

/-- the entry `w ↦ X(w)_{ij}` as a continuous linear form -/
def XpL (i j : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => Xp w i j
      map_add' := fun w w' => by rw [Xp_add]; rfl
      map_smul' := fun c w => by
        simp only [Xp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring }

theorem XpL_apply (i j : Fin 3) (w : Fin 3 → ℂ) : XpL i j w = Xp w i j := rfl

theorem Xp_eq_zero_iff (w : Fin 3 → ℂ) : (∀ i j, Xp w i j = 0) ↔ w = 0 := by
  constructor
  · intro h
    have h0 := h 1 2; have h1 := h 0 2; have h2 := h 0 1
    simp only [Xp_apply] at h0 h1 h2
    funext l; fin_cases l
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · rintro rfl i j; simp [Xp]

theorem differentiableAt_Xad (p : Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃) :
    DifferentiableAt ℂ (fun q => Xad hn q a b) p := by
  simp only [Xad]
  split_ifs
  · fun_prop
  · exact differentiableAt_const _

theorem differentiableAt_resM (hJ : AvoidsRep hn J) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (p : Fin 3 → ℂ)
    (hA : (blkA J (Nm T hn t v (t • p))).det ≠ 0) (a b : {a // a ∉ J}) :
    DifferentiableAt ℂ (fun q => resM T hn J t v q a b) p := by
  have e : (fun q => resM T hn J t v q a b) =
      fun q => schurRes J (Nm T hn t v (t • q)) a b + Xad hn q a.1 b.1 := by
    funext q; rw [resM_eq T hn hJ]; rfl
  rw [e]
  refine DifferentiableAt.add ?_ (differentiableAt_Xad hn p a.1 b.1)
  have hf : ∀ i j, ContDiffAt ℂ 1 (fun q : Fin 3 → ℂ => Nm T hn t v (t • q) i j) p := fun i j =>
    (ContDiff.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) => Nm T hn x.1 x.2.1 x.2.2 i j)
      (f := fun q : Fin 3 → ℂ => (t, v, t • q)) (contDiff_Nm T hn 1 i j)
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.const_smul t)))).contDiffAt
  exact (contDiffAt_schurRes J (f := fun q : Fin 3 → ℂ => Nm T hn t v (t • q)) hf hA a b).differentiableAt
    one_ne_zero

theorem resM_diag (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (q : Fin 3 → ℂ) (a : {a // a ∉ J}) :
    resM T hn J t v q a a = 0 := by
  have := resM_skew T hn J t v q a a
  linear_combination this / 2

/-- **the residual vanishes on the graph** -/
theorem resM_eq_zero_on_graph (hbound : twoR T ≤ twoK T + 2) (hcard : J.card = twoK T)
    {U : Set ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ))} (hUo : IsOpen U)
    (hU1 : ∀ y ∈ U, (blkA J (Nm T hn y.1.1 (piE y.1.2) (y.1.1 • y.2))).det ≠ 0)
    (hU2 : ∀ y ∈ U, ((fderiv ℂ (gfun T hn hJ) y).comp
        (ContinuousLinearMap.inr ℂ (ℂ × (Idx m₁ m₂ m₃ → ℂ)) (Fin 3 → ℂ))).IsInvertible)
    {t : ℂ} (ht : t ≠ 0) {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    {p : Fin 3 → ℂ} (hy : ((t, v), p) ∈ U) (hg : gfun T hn hJ ((t, v), p) = 0) :
    resM T hn J t v p = 0 := by
  have hpv : piE v = v := piE_of_mem hv
  have hdet : ∀ q, ((t, v), q) ∈ U → (blkA J (Nm T hn t v (t • q))).det ≠ 0 := by
    intro q hq; have := hU1 _ hq; simpa [hpv] using this
  set R : (Fin 3 → ℂ) → Matrix {a // a ∉ J} {a // a ∉ J} ℂ := fun q => resM T hn J t v q
  -- the representative entries through `gfun`
  have hrepR : ∀ i j, (fun q => R q (rJ hn hJ i) (rJ hn hJ j)) =
      fun q => XpL i j (gfun T hn hJ ((t, v), q)) := by
    intro i j; funext q
    simp only [R, resM_rep T hn hJ, XpL_apply, gfun, hpv]
  -- derivative of `q ↦ gfun ((t,v), q)`
  set D := (fderiv ℂ (gfun T hn hJ) ((t, v), p)).comp
    (ContinuousLinearMap.inr ℂ (ℂ × (Idx m₁ m₂ m₃ → ℂ)) (Fin 3 → ℂ))
  have hgd : HasFDerivAt (fun q => gfun T hn hJ ((t, v), q)) D p :=
    ((contDiffAt_gfun T hn hJ 1 (hU1 _ hy)).differentiableAt one_ne_zero).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right (t, v) p)
  have hR : ∀ a b, HasFDerivAt (fun q => R q a b) (fderiv ℂ (fun q => R q a b) p) p :=
    fun a b => (differentiableAt_resM T hn hJ t v p (hdet p hy) a b).hasFDerivAt
  have hdR : ∀ i j, fderiv ℂ (fun q => R q (rJ hn hJ i) (rJ hn hJ j)) p = (XpL i j).comp D := by
    intro i j
    rw [hrepR]
    exact ((XpL i j).hasFDerivAt.comp p hgd).fderiv
  -- rank at most two near `p`
  have hrank : ∀ᶠ q in 𝓝 p, (R q).rank ≤ 2 := by
    have hcont : Continuous (fun q : Fin 3 → ℂ => ((t, v), q)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds hy)] with q hq
    have h1 := rank_Lt_eq_card_add T hn hJ ht hv q (hdet q hq)
    have h2 := rank_Lt_le_twoR T t (v + t • eOf q)
    simp only [R]
    omega
  have h0 : ∀ i j, R p (rJ hn hJ i) (rJ hn hJ j) = 0 := by
    intro i j
    have := congrFun (hrepR i j) p
    rw [this, hg, map_zero]
  have hsurj : ∀ c : Fin 3 → ℂ, ∃ q,
      fderiv ℂ (fun q => R q (rJ hn hJ 1) (rJ hn hJ 2)) p q = c 0 ∧
      fderiv ℂ (fun q => R q (rJ hn hJ 0) (rJ hn hJ 2)) p q = c 1 ∧
      fderiv ℂ (fun q => R q (rJ hn hJ 0) (rJ hn hJ 1)) p q = c 2 := by
    intro c
    obtain ⟨e, he⟩ := hU2 _ hy
    refine ⟨e.symm ![c 0, -c 1, c 2], ?_⟩
    have hD : D (e.symm ![c 0, -c 1, c 2]) = ![c 0, -c 1, c 2] := by
      rw [show D = (e : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) from he.symm]
      simp
    simp only [hdR, ContinuousLinearMap.comp_apply, hD, XpL_apply, Xp_apply]
    simp
  exact residual_eq_zero R p (fun a b => fderiv ℂ (fun q => R q a b) p) hR hrank
    (fun q a => resM_diag T hn t v q a)
    (fun q a b => resM_skew T hn J t v q a b) (rJ hn hJ) h0 hsurj

end S3Q
