import P.S3.GraphPtContC
import P.S3.GraphPtCramer
import P.S3.GraphPtJoinA
import P.S3.GraphPtJoinB
import P.S3.GraphPtRoot

/-!
# S3/GraphPtJoin — the join: (R) everywhere ⇒ `OrbitRoot` ⇒ `GraphPt`; `GraphPtInput` from the seed

* `orbitRoot_of_rootAllB` : all `d ≥ 1`, `RootAllB MM S3 ED sℓ` ⇒ `OrbitRoot MM S3 ED sℓ`.
  The polynomial `cZ` is `δ · ∏_{s ∈ S} D_s`: `δ` a block determinant of the polynomial model `omegaP` of `ω`
  (nonzero generically), `Y_c = kapR omegaP e f c` the Cramer kernel fields (`c ∈ ℂ^D` constant), `S` a finite set
  of points `c_s = (s^{idx j})_j` of the moment curve, `D_s` the denominator of a presentation `D_s Q_s = N_s` of
  the orbit polynomial of `Y_{c_s}` (`orbitPoly_exists`, `exists_presentation`). At a point `p` with `cZ(p) ≠ 0`,
  (R) and `rootR_prod` give for each `s ∈ S` an index `u` of the orbit with `Lam_u(Y_{c_s}(p)) = ratio`; the two
  sides are linear in `c`, so one `u` works for all `c` (`exists_form_eq_zero`); every vector of the kernel at `p`
  is `Y_c(p)` for some `c` (`kap_of_ker`, `δ(p) ≠ 0`), and for `g = Z_t(h₀ + β w)` the ratio is `β`.
* `graphPt_of_rootSeedB`, `graphPtInput_of_seed` : with `HolFDeriv` (block C) and the seed of block B as hypotheses.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `X ↦ Σ_a lam_a X_a − ν_0(Z_t⁻¹ X)/ν_0(w)` -/
def ratL (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v w lam : Idx m₁ m₂ m₃ → ℂ) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun X := ∑ a, lam a * X a - G.nu t v (Zt T (-t) X) 0 / G.nu t v w 0
  map_add' X Y := by
    have hZ : Zt T (-t) (X + Y) = Zt T (-t) X + Zt T (-t) Y := by
      funext a; simp only [Zt, Pi.add_apply]; ring
    have e1 := congrFun ((nuL G t v).map_add (Zt T (-t) X) (Zt T (-t) Y)) 0
    simp only [nuL_apply, Pi.add_apply] at e1
    rw [hZ, e1, add_div, sub_add_sub_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
  map_smul' r X := by
    have hZ : Zt T (-t) (r • X) = r • Zt T (-t) X := by
      funext a; simp only [Zt, Pi.smul_apply, smul_eq_mul]; ring
    have e1 := congrFun ((nuL G t v).map_smul r (Zt T (-t) X)) 0
    simp only [nuL_apply, Pi.smul_apply, smul_eq_mul] at e1
    rw [hZ, e1, RingHom.id_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_div_assoc]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem ratL_apply (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v w lam X : Idx m₁ m₂ m₃ → ℂ) :
    ratL G T t v w lam X = ∑ a, lam a * X a - G.nu t v (Zt T (-t) X) 0 / G.nu t v w 0 := rfl

/-- the ratio at `g = Z_t (h₀ + β w)` is `β` -/
theorem ratio_eq {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v w h₀ : Idx m₁ m₂ m₃ → ℂ}
    (hh₀ : h₀ ∈ G.H0 T t v) (hnu : G.nu t v w 0 ≠ 0) (β : ℂ) :
    G.nu t v (Zt T (-t) (Zt T t (h₀ + β • w))) 0 / G.nu t v w 0 = β := by
  have hZ : Zt T (-t) (Zt T t (h₀ + β • w)) = h₀ + β • w := by
    funext a
    simp only [Zt]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  have hν : G.nu t v (h₀ + β • w) 0 = β * G.nu t v w 0 := by
    have e1 := congrFun ((nuL G t v).map_add h₀ (β • w)) 0
    have e2 := congrFun ((nuL G t v).map_smul β w) 0
    have e3 : G.nu t v h₀ = 0 := hh₀.2
    simp only [nuL_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [e1, e2, e3]; simp
  rw [hZ, hν, mul_div_cancel_right₀ _ hnu]

/-- the kernel of `L_t(x')` in full coordinates is the kernel of the polynomial model at the point -/
theorem omegaP_eval_mulVec {T : Trio m₁ m₂ m₃} {t : ℂ} {x' h : Idx m₁ m₂ m₃ → ℂ} (hk : T.Lt t x' *ᵥ h = 0) :
    (omegaP T).map (MvPolynomial.eval (ptOf T t x')) *ᵥ Zt T t h = 0 := by
  have hp : ptOf T t x' = fun o => Option.elim o (Complex.exp t) (Zt T t x') := rfl
  rw [hp, map_eval_omegaP T (Complex.exp_ne_zero t), Matrix.smul_mulVec]
  have hC : contract (T.tauZ (Complex.exp t)) (Zt T t x') *ᵥ Zt T t h = 0 := by
    rw [Lt_eq_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hk
    have hd : diagonal (shift T t) *ᵥ h = Zt T t h := by
      funext a; rw [Matrix.mulVec_diagonal]; rfl
    rw [hd] at hk
    funext a
    have ha := congrFun hk a
    rw [Matrix.mulVec_diagonal] at ha
    exact (mul_eq_zero.mp ha).resolve_left (Complex.exp_ne_zero _)
  rw [hC, smul_zero]

/-- **the join, first half**: (R) everywhere gives the product form of B3.16 at points -/
theorem orbitRoot_of_rootAllB {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (h : RootAllB MM S3 ED sℓ) : OrbitRoot MM S3 ED sℓ := by
  classical
  intro G hG hsep
  -- the generic block
  set PK : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) K :=
    (omegaP MM.T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K) with hPK
  have hPKeq : PK = (genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp MM.T • omegaGen MM.T := map_omegaP MM.T
  have hs0 : ((genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp MM.T) ≠ 0 := zpow_ne_zero _ genPt_none_ne_zero
  have hkerK : ∀ x : Idx m₁ m₂ m₃ → K, PK *ᵥ x = 0 → omegaGen MM.T *ᵥ x = 0 := by
    intro x hx
    rw [hPKeq, Matrix.smul_mulVec] at hx
    exact (smul_eq_zero.mp hx).resolve_left hs0
  obtain ⟨e, f, hef⟩ := exists_block_det_ne_zero PK
  set δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ := ((omegaP MM.T).submatrix e f).det with hδ
  have hδK : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K δ = (PK.submatrix e f).det := by
    rw [hδ, RingHom.map_det]; rfl
  have hδ0 : δ ≠ 0 := fun h0 => hef (by rw [← hδK, h0, map_zero])
  -- the Cramer kernel fields
  set Yc : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun c => kapR (omegaP MM.T) e f (fun a => MvPolynomial.C (c a)) with hYc
  have hYK : ∀ c, PolyKernelField MM.T (Yc c) := by
    intro c
    have e1 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (Yc c a)) =
        kap PK e f (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (MvPolynomial.C (c b))) :=
      funext fun a => kapR_map _ _ e f _ a
    have e2 := mulVec_kap PK e f (by rw [Fintype.card_fin]) hef
      (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (MvPolynomial.C (c b)))
    show _ ∈ Hgen MM.T
    rw [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply, e1]
    exact hkerK _ e2
  have hYp : ∀ (p : ZX m₁ m₂ m₃ → ℂ) c, (fun a => MvPolynomial.eval p (Yc c a)) =
      kap ((omegaP MM.T).map (MvPolynomial.eval p)) e f c := by
    intro p c
    funext a
    have := kapR_map (MvPolynomial.eval p) (omegaP MM.T) e f (fun a => MvPolynomial.C (c a)) a
    simpa only [MvPolynomial.eval_C] using this
  -- presentations of the orbit polynomials
  have hskew : ∀ a b, omegaGen MM.T b a = -omegaGen MM.T a b := by
    intro a b
    have := congrFun (congrFun (contract_transpose
      (fun i j k => (genPt (none : ZX m₁ m₂ m₃) : K) ^ (-(MM.T.K i j k))) (fun v => genPt (some v))) a) b
    rw [Matrix.transpose_apply, Matrix.neg_apply] at this
    exact this
  obtain ⟨J, hJ, hdetJ⟩ := exists_principal_det_ne_zero (omegaGen MM.T) hskew
  have pres : ∀ c : Idx m₁ m₂ m₃ → ℂ, ∃ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, D ≠ 0 ∧
      ∃ (Q : Polynomial K) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)),
        Q.map (algebraMap K Kb) = ∏ u ∈ orbitFinset ED sℓ,
          (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Yc c a)))) ∧
        N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q := by
    intro c
    obtain ⟨Q, hQ⟩ := orbitPoly_exists ED hd J hJ hdetJ sℓ (hYK c)
    obtain ⟨D, hD, N, hN⟩ := exists_presentation (R := MvPolynomial (ZX m₁ m₂ m₃) ℂ) Q
    exact ⟨D, hD, Q, N, hQ, hN⟩
  choose Dp hD Qp Np hQ hN using pres
  -- the moment curve
  set idx : Idx m₁ m₂ m₃ → ℕ := fun j => (Fintype.equivFin (Idx m₁ m₂ m₃) j).val with hidx
  have hinj : Function.Injective idx := fun a b hab =>
    (Fintype.equivFin (Idx m₁ m₂ m₃)).injective (Fin.ext hab)
  have hb : ∀ j, idx j < Fintype.card (Idx m₁ m₂ m₃) := fun j => (Fintype.equivFin (Idx m₁ m₂ m₃) j).isLt
  set cs : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s j => s ^ idx j with hcs
  set S : Finset ℂ := (Finset.range ((orbitFinset ED sℓ).card * Fintype.card (Idx m₁ m₂ m₃) + 1)).image
    (fun k : ℕ => (k : ℂ)) with hS
  have hScard : (orbitFinset ED sℓ).card * Fintype.card (Idx m₁ m₂ m₃) < S.card := by
    rw [hS, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  refine ⟨δ * ∏ s ∈ S, Dp (cs s), mul_ne_zero hδ0 (Finset.prod_ne_zero_iff.2 fun s _ => hD _), ?_⟩
  intro t v w hP hw hnu hker hc Lam hLam h₀ hh₀ β
  set p := ptOf MM.T t (G.y t v + w) with hp
  rw [map_mul, map_prod] at hc
  have hδp : MvPolynomial.eval p δ ≠ 0 := left_ne_zero_of_mul hc
  have hDp : ∀ s ∈ S, MvPolynomial.eval p (Dp (cs s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc)
  set Pp : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := (omegaP MM.T).map (MvPolynomial.eval p) with hPp
  have hδp' : (Pp.submatrix e f).det = MvPolynomial.eval p δ := by
    rw [hδ, RingHom.map_det]; rfl
  -- the linear forms
  set m : Fin ED.n → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ := fun u =>
    ∑ j, (ratL G MM.T t v w (Lam u) (kap Pp e f (fun b => if j = b then 1 else 0))) • LinearMap.proj j with hm
  have hmc : ∀ u c, m u c = ratL G MM.T t v w (Lam u) (kap Pp e f c) := by
    intro u c
    rw [kap_sum Pp e f c, map_sum]
    simp only [hm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hforms : ∀ s ∈ S, ∃ u ∈ orbitFinset ED sℓ, m u (fun j => s ^ idx j) = 0 := by
    intro s hs
    have hRB := h G hG hsep t v w hP hw hnu 0
    have hR : RootR ED sℓ p (fun a => MvPolynomial.eval p (Yc (cs s) a))
        (G.nu t v (Zt MM.T (-t) fun a => MvPolynomial.eval p (Yc (cs s) a)) 0 / G.nu t v w 0) :=
      fun Y hY hg Q D N hQ' hN' => by
        have h5 := hRB Y hY Q D N hQ' hN'
        rw [funext hg] at h5
        exact h5
    have hprod := rootR_prod hR (Yc (cs s)) (hYK _) (fun a => rfl) (Qp _) (Dp _) (Np _) (hQ _) (hN _) Lam hLam
    have h0 := (mul_eq_zero.mp hprod).resolve_left (hDp s hs)
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨u, hu, hz⟩ := h0
    refine ⟨u, hu, ?_⟩
    rw [show (fun j => s ^ idx j) = cs s from rfl, hmc, ← hYp p (cs s), ratL_apply]
    rw [sub_eq_zero] at hz ⊢
    exact hz.symm
  obtain ⟨u, hu, hmu⟩ := exists_form_eq_zero (orbitFinset ED sℓ) m idx hinj hb S hScard hforms
  -- the target vector
  set g := Zt MM.T t (h₀ + β • w) with hg
  have hkg : Pp *ᵥ g = 0 := omegaP_eval_mulVec ((hker (h₀ + β • w)).2 ⟨h₀, hh₀, β, rfl⟩)
  have hkc : Pp *ᵥ ((MvPolynomial.eval p δ)⁻¹ • g) = 0 := by rw [Matrix.mulVec_smul, hkg, smul_zero]
  have h1 := hmc u ((MvPolynomial.eval p δ)⁻¹ • g)
  rw [hmu, LinearMap.zero_apply, kap_of_ker Pp e f hkc, hδp', smul_smul, mul_inv_cancel₀ hδp, one_smul,
    ratL_apply, hg, ratio_eq hh₀ (hnu 0) β] at h1
  exact Finset.prod_eq_zero hu h1.symm

/-- **B3.16 at points from the seed** (blocks C and A; the seed of block B and `HolFDeriv` are hypotheses) -/
theorem graphPt_of_rootSeedB (hHol : HolFDeriv) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (h : RootSeedB MM S3 ED sℓ) :
    GraphPt MM S3 ED sℓ :=
  graphPt_of_orbitRoot (orbitRoot_of_rootAllB hd (rootAllB_of_rootSeedB hHol MM S3 ED sℓ h))

/-- **`GraphPtInput` from the seed**: if block B gives the seed for every graph eigenform -/
theorem graphPtInput_of_seed (hHol : HolFDeriv)
    (hB : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ → RootSeedB MM S3 ED sℓ) :
    GraphPtInput := fun MM S3 ED hd sℓ hG => graphPt_of_rootSeedB hHol hd (hB MM S3 ED hd sℓ hG)

end S3.GPt
