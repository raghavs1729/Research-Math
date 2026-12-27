import P.S3.GraphPtCut
import P.S3.ChartNormalGen
import P.S3.GraphPtContA

/-!
# S3/GraphPtContB — block C: the corrected statements and the analytic function

**Finding.** `RootSeed` (GraphPtCut.lean) constrains a polynomial kernel field `Y` only at the bundle points where
`Y(p) ∈ Z_t(H₀ ⊕ ℂ w)`; this is a closed condition, and nothing in `RootSeed` says that it holds on an open set.
The continuation needs the vanishing of ONE holomorphic function on an open set. The corrected statements replace
"`∀ h₀ β` with `Y(p) = Z_t(h₀ + β w)`" by the function `β = ν_i(Z_t⁻¹ Y(p)) / ν_i(w)` (`betaF`), for every
polynomial kernel field `Y`:

* `RootRB ED sℓ p bf`: for every polynomial kernel field `Y` and presentation `D · Q = N`, `N(p)(bf (Y(p))) = 0`;
* `RootSeedB`, `RootAllB`: `RootSeed`, `RootAll` with `RootRB … (betaF …)` for every `i`;
* `rootAll_of_rootAllB` (proved): `RootAllB → RootAll`;
* `rootRB_of_rootR` (proved): at a point where every `Y(p)` lies in `Z_t(H₀ ⊕ ℂ w)`, (R) gives `RootRB`.

Here also: the domain `Om G`, the function `PhiF` (denominators cleared) and its differentiability
(`differentiableAt_PhiF`, with the library fact `S3.HolFDeriv`), the kernel frame `kapF`.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- **(R) with the root as a function of the kernel vector** -/
def RootRB {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (p : ZX m₁ m₂ m₃ → ℂ)
    (bf : (Idx m₁ m₂ m₃ → ℂ) → ℂ) : Prop :=
  ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y →
    ∀ (Q : Polynomial K) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)),
      Q.map (algebraMap K Kb) = ∏ u ∈ orbitFinset ED sℓ,
        (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))) →
      N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
      (N.map (MvPolynomial.eval p)).eval (bf fun a => MvPolynomial.eval p (Y a)) = 0

/-- `β = ν_i(Z_t⁻¹ g) / ν_i(w)` -/
def betaF (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3)
    (g : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  G.nu t v (Zt T (-t) g) i / G.nu t v w i

/-- **the seed, corrected** -/
def RootSeedB (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∃ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧ G.Pt t₀ v₀ ∧ w₀ ∈ G.Kker MM.T t₀ v₀ ∧
      (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) ∧
      ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), ‖t - t₀‖ < r → ‖v - v₀‖ < r → ‖w - w₀‖ < r → G.Pt t v →
        w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) → ∀ i,
          RootRB ED sℓ (ptOf MM.T t (G.y t v + w)) (betaF MM.T G t v w i)

/-- **(R) everywhere, corrected** -/
def RootAllB (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) → ∀ i,
      RootRB ED sℓ (ptOf MM.T t (G.y t v + w)) (betaF MM.T G t v w i)

theorem Zt_neg (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Zt T (-t) (Zt T t h) = h := by
  funext a
  simp only [Zt]
  rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

theorem betaF_eq (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) {t : ℂ} {v w h₀ : Idx m₁ m₂ m₃ → ℂ} {i : Fin 3}
    (hν : G.nu t v w i ≠ 0) (h₀H : h₀ ∈ G.H0 T t v) (β : ℂ) :
    betaF T G t v w i (Zt T t (h₀ + β • w)) = β := by
  have h1 : G.nu t v (h₀ + β • w) = β • G.nu t v w := by
    have := (nuL G t v).map_add h₀ (β • w)
    rw [(nuL G t v).map_smul] at this
    simp only [nuL_apply] at this
    rw [this, show G.nu t v h₀ = 0 from h₀H.2, zero_add]
  rw [betaF, Zt_neg, h1, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hν, mul_one]

/-- the corrected form implies the form of the cut -/
theorem rootAll_of_rootAllB {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} (h : RootAllB MM S3 ED sℓ) : RootAll MM S3 ED sℓ := by
  intro G hG hsep t v w hpt hw hν h₀ h₀H β Y hY hg Q D N hQ hN
  have e := h G hG hsep t v w hpt hw hν 0 Y hY Q D N hQ hN
  rwa [show (fun a => MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) (Y a)) = Zt MM.T t (h₀ + β • w) from
    funext hg, betaF_eq MM.T G (hν 0) h₀H β] at e

/-- at a point where the values of the polynomial kernel fields lie in `Z_t(H₀ ⊕ ℂ w)`, (R) gives `RootRB` -/
theorem rootRB_of_rootR {T : Trio m₁ m₂ m₃} {ED : EigenData T} {sℓ : Fin ED.n} (G : FocalChart m₁ m₂ m₃)
    {t : ℂ} {v w : Idx m₁ m₂ m₃ → ℂ} {p : ZX m₁ m₂ m₃ → ℂ} {i : Fin 3} (hν : G.nu t v w i ≠ 0)
    (hker : ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y →
      ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, ∀ a, MvPolynomial.eval p (Y a) = Zt T t (h₀ + c • w) a)
    (h : ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, RootR ED sℓ p (Zt T t (h₀ + β • w)) β) :
    RootRB ED sℓ p (betaF T G t v w i) := by
  intro Y hY Q D N hQ hN
  obtain ⟨h₀, h₀H, c, hc⟩ := hker Y hY
  rw [show (fun a => MvPolynomial.eval p (Y a)) = Zt T t (h₀ + c • w) from funext hc, betaF_eq T G hν h₀H c]
  exact h h₀ h₀H c Y hY hc Q D N hQ hN

/-! ### the domain -/

/-- `(t, u) ↦ (t, π_E u)` -/
def piE (b : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (b.1, projE' b.2)

theorem projE'_eq_clm : (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) =
    LinearMap.toContinuousLinearMap
      (Matrix.mulVecLin (Fuchs.projZ ℂ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)) := by
  funext x; rw [projE'_eq_projZ]; rfl

theorem differentiable_projE' : Differentiable ℂ (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) := by
  rw [projE'_eq_clm]; exact ContinuousLinearMap.differentiable _

theorem differentiable_piE : Differentiable ℂ (piE : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
  differentiable_fst.prodMk (differentiable_projE'.comp differentiable_snd)

/-- the parameter domain `{0 < |t| < ε} × π_E⁻¹(ball)` -/
def Om (G : FocalChart m₁ m₂ m₃) : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) :=
  {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ < G.ε} ×ˢ (projE' ⁻¹' Metric.ball G.v₀ G.ρ)

theorem isOpen_Om (G : FocalChart m₁ m₂ m₃) : IsOpen (Om G) := by
  show IsOpen (({t : ℂ | 0 < ‖t‖} ∩ {t : ℂ | ‖t‖ < G.ε}) ×ˢ (projE' ⁻¹' Metric.ball G.v₀ G.ρ))
  exact ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).prod
    (Metric.isOpen_ball.preimage differentiable_projE'.continuous)

theorem isPreconnected_Om (G : FocalChart m₁ m₂ m₃) : IsPreconnected (Om G) := by
  have hc : Convex ℝ ((projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) ⁻¹' Metric.ball G.v₀ G.ρ) := by
    rw [projE'_eq_clm]
    exact (convex_ball G.v₀ G.ρ).linear_preimage
      ((Matrix.mulVecLin (Fuchs.projZ ℂ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)).restrictScalars ℝ)
  exact (isPreconnected_punctured _).prod hc.isPreconnected

theorem pt_of_Om {G : FocalChart m₁ m₂ m₃} {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hb : b ∈ Om G) :
    G.Pt b.1 (projE' b.2) :=
  ⟨hb.1.1, hb.1.2, projE'_mem _, by simpa [dist_eq_norm] using hb.2⟩

theorem box_of_Om {G : FocalChart m₁ m₂ m₃} {b : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hb : b ∈ Om G) : piE b ∈ box G :=
  pt_mem_box G (pt_of_Om hb)

theorem Om_of_pt {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) :
    (t, v) ∈ Om G ∧ projE' v = v := by
  have e := projE'_of_mem hpt.2.2.1
  refine ⟨⟨⟨hpt.1, hpt.2.1⟩, ?_⟩, e⟩
  show projE' v ∈ Metric.ball G.v₀ G.ρ
  rw [e]; simpa [dist_eq_norm] using hpt.2.2.2

/-! ### the function -/

/-- the point of `ℂ^{ZX}` over `(t, v, w)` -/
def chartPt (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ))
    (w : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  ptOf T z.1 (G.y z.1 z.2 + w)

/-- `ν_i(w)^n · N(p)(ν_i(Z_t⁻¹ Y(p)) / ν_i(w))`, denominators cleared -/
def PhiF (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (i : Fin 3) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ))
    (w : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  homEval (N.map (MvPolynomial.eval (chartPt T G z w))) N.natDegree
    (G.nu z.1 z.2 (Zt T (-z.1) fun a => MvPolynomial.eval (chartPt T G z w) (Y a)) i) (G.nu z.1 z.2 w i)

theorem PhiF_eq (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) {i : Fin 3} {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)}
    {w : Idx m₁ m₂ m₃ → ℂ} (hν : G.nu z.1 z.2 w i ≠ 0) :
    PhiF T G Y N i z w = G.nu z.1 z.2 w i ^ N.natDegree *
      (N.map (MvPolynomial.eval (chartPt T G z w))).eval
        (betaF T G z.1 z.2 w i fun a => MvPolynomial.eval (chartPt T G z w) (Y a)) :=
  homEval_eq Polynomial.natDegree_map_le _ hν

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {zf : X → ℂ × (Idx m₁ m₂ m₃ → ℂ)}
  {wf : X → Idx m₁ m₂ m₃ → ℂ} {x : X}

/-- `ν` along a differentiable family of points and vectors -/
theorem differentiableAt_nu_fam (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hz : zf x ∈ box G)
    (hzf : DifferentiableAt ℂ zf x) (hwf : DifferentiableAt ℂ wf x) (i : Fin 3) :
    DifferentiableAt ℂ (fun x => G.nu (zf x).1 (zf x).2 (wf x) i) x := by
  have e : ∀ x, G.nu (zf x).1 (zf x).2 (wf x) i =
      ∑ a, wf x a * G.nu (zf x).1 (zf x).2 (fun j => if a = j then 1 else 0) i := by
    intro x
    have h2 := congrFun (LinearMap.pi_apply_eq_sum_univ (nuL G (zf x).1 (zf x).2) (wf x)) i
    simpa [nuL_apply, Finset.sum_apply, smul_eq_mul] using h2
  rw [show (fun x => G.nu (zf x).1 (zf x).2 (wf x) i) = fun x =>
    ∑ a, wf x a * G.nu (zf x).1 (zf x).2 (fun j => if a = j then 1 else 0) i from funext e]
  refine DifferentiableAt.fun_sum fun a _ => (differentiableAt_pi.1 hwf a).mul ?_
  exact DifferentiableAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
    G.nu z.1 z.2 (fun j => if a = j then 1 else 0) i) x
    (differentiableAt_nu hHol hG hz (differentiableAt_const _) i) hzf

theorem differentiableAt_y (hG : IsFocalChart T Rsp G) {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) :
    DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.y z.1 z.2) z := by
  show DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
    z.2 + z.1 • ∑ l, pu G z l • (eVec l : Idx m₁ m₂ m₃ → ℂ)) z
  exact differentiableAt_snd.add (differentiableAt_fst.smul (DifferentiableAt.fun_sum fun l _ =>
    (differentiableAt_pi.1 (differentiableAt_pu hG hz) l).smul_const _))

theorem differentiableAt_chartPt (hG : IsFocalChart T Rsp G) (hz : zf x ∈ box G)
    (hzf : DifferentiableAt ℂ zf x) (hwf : DifferentiableAt ℂ wf x) (o : ZX m₁ m₂ m₃) :
    DifferentiableAt ℂ (fun x => chartPt T G (zf x) (wf x) o) x := by
  rcases o with _ | a
  · show DifferentiableAt ℂ (fun x => Complex.exp (zf x).1) x
    exact hzf.fst.cexp
  · show DifferentiableAt ℂ (fun x => Complex.exp ((zf x).1 * (T.startOf a : ℂ)) *
      (G.y (zf x).1 (zf x).2 a + wf x a)) x
    have hy : DifferentiableAt ℂ (fun x => G.y (zf x).1 (zf x).2) x :=
      DifferentiableAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.y z.1 z.2) x (differentiableAt_y hG hz) hzf
    exact (hzf.fst.mul_const _).cexp.mul ((differentiableAt_pi.1 hy a).add (differentiableAt_pi.1 hwf a))

/-- `PhiF` along a differentiable family -/
theorem differentiableAt_PhiF (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (i : Fin 3)
    (hz : zf x ∈ box G) (hzf : DifferentiableAt ℂ zf x) (hwf : DifferentiableAt ℂ wf x) :
    DifferentiableAt ℂ (fun x => PhiF T G Y N i (zf x) (wf x)) x := by
  have hpt := differentiableAt_chartPt (T := T) hG hz hzf hwf
  have hZ : DifferentiableAt ℂ (fun x => Zt T (-(zf x).1) fun a =>
      MvPolynomial.eval (chartPt T G (zf x) (wf x)) (Y a)) x := by
    refine differentiableAt_pi.2 fun a => ?_
    show DifferentiableAt ℂ (fun x => Complex.exp (-(zf x).1 * (T.startOf a : ℂ)) *
      MvPolynomial.eval (chartPt T G (zf x) (wf x)) (Y a)) x
    exact (hzf.fst.neg.mul_const _).cexp.mul (differentiableAt_mvEval _ hpt)
  have hA := differentiableAt_nu_fam hHol hG hz hzf hZ i
  have hB := differentiableAt_nu_fam hHol hG hz hzf hwf i
  unfold PhiF homEval
  simp only [Polynomial.coeff_map]
  exact DifferentiableAt.fun_sum fun k _ => ((differentiableAt_mvEval _ hpt).mul (hA.pow k)).mul (hB.pow _)

/-! ### the kernel frame -/

/-- kernel vectors `κ_J(t, π_E u) e`, linear in `e` -/
def kapF (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  kv T hn J (piE x.1) (pu G (piE x.1)) x.2

theorem differentiableAt_kapF (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ)} (hx : piE x.1 ∈ box G) :
    DifferentiableAt ℂ (kapF T hn J G) x := by
  have e : ∀ x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ), kapF T hn J G x =
      ∑ a, x.2 a • kv T hn J (piE x.1) (pu G (piE x.1)) (fun j => if a = j then 1 else 0) := by
    intro x
    have hl : IsLinearMap ℂ (kv T hn J (piE x.1) (pu G (piE x.1))) :=
      ⟨fun e e' => kv_add T hn J _ _ e e', fun c e => kv_smul T hn J _ _ c e⟩
    exact LinearMap.pi_apply_eq_sum_univ (IsLinearMap.mk' _ hl) x.2
  rw [show kapF T hn J G = fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) =>
    ∑ a, x.2 a • kv T hn J (piE x.1) (pu G (piE x.1)) (fun j => if a = j then 1 else 0) from funext e]
  refine DifferentiableAt.fun_sum fun a _ => ?_
  have h0 : DifferentiableAt ℂ (fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => x.2 a) x :=
    differentiableAt_pi.1 differentiableAt_snd a
  refine h0.fun_smul ?_
  have h1 : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z, pu G z)) (piE x.1) :=
    differentiableAt_id.prodMk (differentiableAt_pu hG hx)
  have h2 := (contDiffAt_kv T hn J 1 (fun j => if a = j then (1 : ℂ) else 0)
    (piE x.1, pu G (piE x.1))).differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J z (pu G z) (fun j => if a = j then (1 : ℂ) else 0)) (piE x.1) :=
    DifferentiableAt.comp (g := fun y : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J y.1 y.2 (fun j => if a = j then (1 : ℂ) else 0))
      (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z, pu G z)) (piE x.1) h2 h1
  exact DifferentiableAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      kv T hn J z (pu G z) (fun j => if a = j then (1 : ℂ) else 0))
    (f := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Idx m₁ m₂ m₃ → ℂ) => piE x.1) x h3
    ((differentiable_piE _).comp x differentiableAt_fst)

end S3.GPt
