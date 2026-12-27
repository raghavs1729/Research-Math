import P.S45.Iso3Two
import P.S45.Iso3LoopA
import P.S45.Iso3LoopB
import P.S45.Iso3LoopC

/-!
# S45/Iso3LoopD — the `loop` clause of `CanonActive` for `Iso3.Act` (block (III), item 4)

Source: `w2-a7.tex` l.224–245 (`prop:w2-tri` (iii): the loop in `a₁`, "Every eigenform from `U` is active").

At a chart point with `F : ChartTriFacts G T t v ρ vs A`, `PtFacts`, `G.Pt t v`, and `a` such that the whole circle
`rot θ a = (e^{2πiθ} a₀, a₁, a₂)`, `θ ∈ [0, 1]`, lies in the good set (`GoodA F (cZ * cT)`): for a constituent
`P < Q ≤ U` the pairs occurring in `Q/P` at `rot θ a` are `(χ(rot θ a) + κ, ψ₀)`, `κ³ = δ a₀a₁a₂ e^{2πiθ}`
(`TriData.constituent_pairs`). Along the circle the pair `(χ + κ e^{2πiθ/3}, ψ₀)` occurs for every `θ`; the values
`Lam` of the eigenforms continue along `θ ↦ p(rot θ a)` (`Iso3.branch_continue`, from `PathBranch`); the sets of
`θ` where the eigenform of the pair is the value of the eigenform with index `s` are closed, pairwise disjoint
(`PtDistinct`) and cover `[0, 1]` (`PtComplete`), so the index is constant (`index_const`). Hence activity passes
from `κ` to `ζκ`, `ζ = e^{2πi/3}` (one turn), and to `ζ²κ` (two turns): `loop_of`.

* `LoopAt F a Act'`: the `loop` clause of `TriData.CanonActive` at `a` for a predicate `Act'`;
* `loop_of`: `PathBranch`, `PtDistinct`, `PtComplete` give `cZ ≠ 0` with `LoopAt F a (Act ED sℓ F a)` at every `a`
  whose circle lies in the good set of `cZ * cT` (any further factor `cT`);
* `exists_loopOmega`: the set `Ω` of such `a` is open, nonempty if the slice is not contained in `{cZ = 0}`, and
  contained in the good set.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace TriData

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

/-- `1 + μ ≠ 0` for a pair with a nonzero joint space, when `I + A_a` is invertible -/
theorem one_add_ne {a : Fin 3 → ℂ} {μ : ℂ} {ψ : End ℂ V → ℂ} (hdet : LinearMap.det (1 + D.Aa a) ≠ 0)
    (hJ : D.JointSp a μ ψ ≠ ⊥) : 1 + μ ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hx1 : x ∈ (D.Aa a).maxGenEigenspace μ := (Submodule.mem_inf.1 hx).1
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx1
  obtain ⟨j, -, hy, heig⟩ := Iso.descend (T := D.Aa a) (P := ⊥) (Q := ⊤) (fun _ _ => Submodule.mem_top)
    Submodule.mem_top (fun h => hx0 ((Submodule.mem_bot ℂ).1 h)) hk
  intro h0
  have hU : IsUnit (1 + D.Aa a) := (LinearMap.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hdet)
  have hker := (LinearMap.isUnit_iff_ker_eq_bot _).1 hU
  have h1 := sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 heig)
  have e : (1 + D.Aa a) (((D.Aa a - μ • (1 : End ℂ V)) ^ j) x) = 0 := by
    rw [LinearMap.add_apply, one_apply_eq_self, h1]
    have : ∀ y : V, y + μ • y = (1 + μ) • y := fun y => by module
    rw [this, h0, zero_smul]
  exact hy ((Submodule.mem_bot ℂ).2 (LinearMap.ker_eq_bot'.1 hker _ e))

end TriData

namespace Iso3

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃}

section Point

variable {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- `PairForm` depends on `ψ` only through its values on `Z` -/
theorem pairForm_congr (F : ChartTriFacts G T t v ρ vs A) {a : Fin 3 → ℂ} {μ : ℂ}
    {ψ ψ' : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ} {lam : Idx m₁ m₂ m₃ → ℂ}
    (h : ∀ z ∈ F.chartTri.Z, ψ z = ψ' z) (hp : PairForm F a μ ψ lam) : PairForm F a μ ψ' lam :=
  fun g₀ hg B hB β => by
    rw [← h _ (show F.opq hg.1 hB ∈ F.Zq from ⟨g₀, hg.1, hg.2, B, hB, rfl⟩)]
    exact hp g₀ hg B hB β

/-- two forms of the same pair agree on the values of the polynomial kernel fields -/
theorem pairForm_unique (F : ChartTriFacts G T t v ρ vs A) {a : Fin 3 → ℂ}
    (hGP : GoodPt G T t v (wOf vs a)) {μ : ℂ}
    {ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ} {lam lam' : Idx m₁ m₂ m₃ → ℂ}
    (hμ : 1 + μ ≠ 0) (h1 : PairForm F a μ ψ lam) (h2 : PairForm F a μ ψ lam')
    {W : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hW : PolyKernelField T W) :
    fieldAt lam (chartPt G T t v vs a) W = fieldAt lam' (chartPt G T t v vs a) W := by
  obtain ⟨g₀, hg₀, β, hf⟩ := fieldAt_eq hGP hW
  have hf' : ∀ l : Idx m₁ m₂ m₃ → ℂ,
      fieldAt l (chartPt G T t v vs a) W = formAt T t l (g₀ + β • wOf vs a) := hf
  obtain ⟨B, hB⟩ := F.hrep g₀ hg₀.1
  rw [hf', hf']
  exact mul_left_cancel₀ hμ ((h1 g₀ hg₀ B hB β).trans (h2 g₀ hg₀ B hB β).symm)

theorem formAt_wOf (lam g₀ : Idx m₁ m₂ m₃ → ℂ) (β : ℂ) (a : Fin 3 → ℂ) :
    formAt T t lam (g₀ + β • wOf vs a) =
      formAt T t lam g₀ + β * ∑ m, a m * formAt T t lam (vs m) := by
  simp only [formAt, S3.G16.Zt, wOf, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

/-- the `loop` clause of `TriData.CanonActive` at `a` for a predicate `Act'` -/
def LoopAt (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ)
    (Act' : ℂ → (Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) → Prop) : Prop :=
  ∀ P Q, F.chartTri.Constituent P Q → Q ≤ F.chartTri.U → ∀ μ μ' ψ ψ',
    F.chartTri.Occurs a P Q μ ψ → F.chartTri.Occurs a P Q μ' ψ' → Act' μ ψ → Act' μ' ψ'

end Point

/-- finitely many closed, pairwise disjoint sets covering `[0, 1]`: one of them is everything -/
theorem index_const {n : ℕ} (S : Fin n → Set (Set.Icc (0 : ℝ) 1)) (hcl : ∀ s, IsClosed (S s))
    (hdis : ∀ s s', s ≠ s' → ∀ τ, τ ∈ S s → τ ∉ S s') (hcov : ∀ τ, ∃ s, τ ∈ S s) {s : Fin n}
    {τ₀ : Set.Icc (0 : ℝ) 1} (h0 : τ₀ ∈ S s) : ∀ τ, τ ∈ S s := by
  classical
  have hcompl : (S s)ᶜ = ⋃ s' ∈ (Finset.univ.erase s : Finset (Fin n)), S s' := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
    constructor
    · intro h
      obtain ⟨s', hs'⟩ := hcov τ
      exact ⟨s', fun e => h (e ▸ hs'), hs'⟩
    · rintro ⟨s', hne, hs'⟩ h
      exact hdis s s' (Ne.symm hne) τ h hs'
  have hopen : IsOpen (S s) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_biUnion_finset fun s' _ => hcl s'
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have huniv := IsClopen.eq_univ ⟨hcl s, hopen⟩ ⟨τ₀, h0⟩
  intro τ
  rw [huniv]; trivial

/-- `ζ = e^{2πi/3}` -/
def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem zeta3_pow : zeta3 ^ 3 = 1 := by
  rw [zeta3, ← Complex.exp_natCast_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem zeta3_sum : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  have hne : zeta3 ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have h3 : (3 : ℂ) * n = 1 :=
      mul_right_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination (-3 : ℂ) * hn)
    have h3' : (3 : ℤ) * n = 1 := by exact_mod_cast h3
    omega
  have : (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = 0 := by linear_combination zeta3_pow
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- **the `loop` clause of `CanonActive` for `Act`** (`w2-a7.tex` l.224–245), at every `a` whose circle
`θ ↦ rot θ a` lies in the good set, from `PathBranch`, `PtDistinct` and `PtComplete` -/
theorem loop_of {ED : EigenData T} (sℓ : Fin ED.n) (hPB : PathBranch m₁ m₂ m₃) (hD : PtDistinct ED)
    (hC : PtComplete ED G) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
        PtFacts G T t v ρ → G.Pt t v → ∀ (cT : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (a : Fin 3 → ℂ),
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, GoodA F (cZ * cT) (rot θ a)) → LoopAt F a (Act ED sℓ F a) := by
  obtain ⟨cB, hcB0, hcont⟩ := branch_continue ED hPB
  obtain ⟨cD, hcD0, N, W, hW, hdist⟩ := hD
  obtain ⟨cC, hcC0, hcomp⟩ := hC
  refine ⟨cB * cD * cC, mul_ne_zero (mul_ne_zero hcB0 hcD0) hcC0, ?_⟩
  intro t v ρ vs A F PF hPt cT a hgood P Q hc hQU μ μ' ψ ψ' ho ho' hAct
  -- the good set along the circle
  have hprod : ∀ θ ∈ Set.Icc (0 : ℝ) 1, rot θ a 0 * rot θ a 1 * rot θ a 2 ≠ 0 := fun θ hθ => (hgood θ hθ).1
  have hdet : ∀ θ ∈ Set.Icc (0 : ℝ) 1, LinearMap.det (1 + F.chartTri.Aa (rot θ a)) ≠ 0 :=
    fun θ hθ => (hgood θ hθ).2.2
  have hGP : ∀ θ ∈ Set.Icc (0 : ℝ) 1, GoodPt G T t v (wOf vs (rot θ a)) :=
    fun θ hθ => goodPt_of_goodA F PF hPt (hgood θ hθ)
  have hoff : ∀ θ ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (chartPt G T t v vs (rot θ a)) cB ≠ 0 ∧
      MvPolynomial.eval (chartPt G T t v vs (rot θ a)) cD ≠ 0 ∧
      MvPolynomial.eval (chartPt G T t v vs (rot θ a)) cC ≠ 0 := by
    intro θ hθ
    have h := (hgood θ hθ).2.1
    simp only [map_mul, mul_ne_zero_iff] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  -- the pairs of the constituent
  obtain ⟨χ, ψ₀, δ, hδ, hocc, hconv⟩ := F.chartTri.constituent_pairs hc hQU
  -- the path
  set γ : ℝ → ZX m₁ m₂ m₃ → ℂ := fun τ => chartPt G T t v vs (rot τ a) with hγdef
  have hγ : Continuous γ := by
    refine continuous_pi fun o => ?_
    have : (fun τ : ℝ => γ τ o) = fun τ : ℝ => MvPolynomial.eval (rot τ a) (chartPoly G T t v vs o) := by
      funext τ; exact (eval_chartPoly (rot τ a) o).symm
    rw [this]
    exact (MvPolynomial.continuous_eval _).comp (continuous_rot continuous_id continuous_const)
  have hγ0 : γ 0 = chartPt G T t v vs a := by rw [hγdef]; simp only [rot_zero]
  have hγ1 : γ 1 = chartPt G T t v vs a := by rw [hγdef]; simp only [rot_one]
  -- one turn
  have turn : ∀ κ : ℂ, κ ^ 3 = δ * (a 0 * a 1 * a 2) → ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
      ∀ s, PairForm F a (∑ m, a m * χ m + κ) ψ₀ (Lam s) →
        ∃ Lam', S3.G16.BranchVal ED (chartPt G T t v vs a) Lam' ∧
          PairForm F a (∑ m, a m * χ m + κ * zeta3) ψ₀ (Lam' s) := by
    intro κ hκ Lam hLam s hPF
    obtain ⟨L, hL0, hLB, hLc⟩ := hcont γ hγ (fun τ hτ => (hoff τ hτ).1) Lam (by rw [hγ0]; exact hLam)
    set μf : ℝ → ℂ := fun τ => ∑ m, rot τ a m * χ m + κ * Complex.exp (2 * Real.pi * Complex.I * τ / 3)
      with hμf
    have hκτ : ∀ τ : ℝ, (κ * Complex.exp (2 * Real.pi * Complex.I * τ / 3)) ^ 3 =
        δ * (rot τ a 0 * rot τ a 1 * rot τ a 2) := by
      intro τ
      rw [rot_prod, mul_pow, ← Complex.exp_natCast_mul, hκ]
      have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * τ / 3) = 2 * Real.pi * Complex.I * τ := by
        push_cast; ring
      rw [this]; ring
    have hJ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, F.chartTri.JointSp (rot τ a) (μf τ) ψ₀ ≠ ⊥ := fun τ hτ =>
      F.chartTri.occurs_jointSp hc.stP hc.stQ (hocc (rot τ a) (hprod τ hτ) _ (hκτ τ))
    -- the sets of constant index
    let S : Fin ED.n → Set (Set.Icc (0 : ℝ) 1) := fun s' =>
      {τ | PairForm F (rot τ a) (μf τ) ψ₀ (L τ s')}
    have hLi : ∀ s' i, Continuous fun τ : Set.Icc (0 : ℝ) 1 => L τ s' i := fun s' i =>
      continuousOn_iff_continuous_domRestrict.1 (hLc s' i)
    have hform : ∀ s' (h : Idx m₁ m₂ m₃ → ℂ), Continuous fun τ : Set.Icc (0 : ℝ) 1 => formAt T t (L τ s') h :=
      fun s' h => continuous_finsetSum _ fun i _ => (hLi s' i).mul continuous_const
    have hrot : ∀ m, Continuous fun τ : Set.Icc (0 : ℝ) 1 => rot τ a m := fun m =>
      (continuous_apply m).comp (continuous_rot continuous_subtypeVal continuous_const)
    have hμc : Continuous fun τ : Set.Icc (0 : ℝ) 1 => μf τ :=
      (continuous_finsetSum _ fun m _ => (hrot m).mul continuous_const).add
        (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal)).div_const _)))
    have hcl : ∀ s', IsClosed (S s') := by
      intro s'
      have hS : S s' = ⋂ (g₀ : Idx m₁ m₂ m₃ → ℂ) (hg : g₀ ∈ G.H0 T t v)
          (B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (hB : G.Represents T t v ρ g₀ B) (β : ℂ),
          {τ : Set.Icc (0 : ℝ) 1 | (1 + μf τ) * formAt T t (L τ s') (g₀ + β • wOf vs (rot τ a)) =
            ψ₀ (F.opq hg.1 hB) + β * μf τ} := by
        ext τ
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        rfl
      rw [hS]
      refine isClosed_iInter fun g₀ => isClosed_iInter fun hg => isClosed_iInter fun B =>
        isClosed_iInter fun hB => isClosed_iInter fun β => isClosed_eq ?_ ?_
      · simp only [formAt_wOf]
        exact (continuous_const.add hμc).mul ((hform s' g₀).add (continuous_const.mul
          (continuous_finsetSum _ fun m _ => (hrot m).mul (hform s' (vs m)))))
      · exact continuous_const.add (continuous_const.mul hμc)
    have hdis : ∀ s' s'', s' ≠ s'' → ∀ τ, τ ∈ S s' → τ ∉ S s'' := by
      intro s' s'' hne τ h1 h2
      obtain ⟨j, hj⟩ := hdist (γ τ) (hoff τ τ.2).2.1 (L τ) (hLB τ τ.2) s' s'' hne
      exact hj (pairForm_unique F (hGP τ τ.2) (F.chartTri.one_add_ne (hdet τ τ.2) (hJ τ τ.2)) h1 h2 (hW j))
    have hcov : ∀ τ, ∃ s', τ ∈ S s' := fun τ =>
      hcomp t v ρ vs A F PF (rot τ a) (hGP τ τ.2) (hoff τ τ.2).2.2 (L τ) (hLB τ τ.2) (μf τ) ψ₀ (hJ τ τ.2)
    have hμ0 : μf 0 = ∑ m, a m * χ m + κ := by
      simp only [hμf, rot_zero, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    have hμ1 : μf 1 = ∑ m, a m * χ m + κ * zeta3 := by
      simp only [hμf, rot_one, Complex.ofReal_one, mul_one, zeta3]
    have h0 : (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ∈ S s := by
      show PairForm F (rot (0 : ℝ) a) (μf 0) ψ₀ (L 0 s)
      rw [hL0, rot_zero, hμ0]; exact hPF
    have h1 := index_const S hcl hdis hcov h0 ⟨1, by simp⟩
    have h1' : PairForm F (rot (1 : ℝ) a) (μf 1) ψ₀ (L 1 s) := h1
    rw [rot_one, hμ1] at h1'
    refine ⟨L 1, ?_, h1'⟩
    have := hLB 1 (by simp)
    rwa [hγ1] at this
  -- the given pairs
  obtain ⟨hμ3, hψ⟩ := hconv a μ ψ ho
  obtain ⟨hμ3', hψ'⟩ := hconv a μ' ψ' ho'
  have ha0 : a 0 * a 1 * a 2 ≠ 0 := by
    have := hprod 0 (by simp)
    rwa [rot_zero] at this
  rcases hAct with hbot | ⟨Lam, hLam, s, hs, hPF⟩
  · exact absurd hbot (F.chartTri.occurs_jointSp hc.stP hc.stQ ho)
  have hPF0 : PairForm F a (∑ m, a m * χ m + (μ - ∑ m, a m * χ m)) ψ₀ (Lam s) := by
    rw [add_sub_cancel]; exact pairForm_congr F hψ hPF
  obtain ⟨Lam1, hLam1, hPF1⟩ := turn _ hμ3 Lam hLam s hPF0
  have hκ1 : ((μ - ∑ m, a m * χ m) * zeta3) ^ 3 = δ * (a 0 * a 1 * a 2) := by
    rw [mul_pow, zeta3_pow, mul_one, hμ3]
  obtain ⟨Lam2, hLam2, hPF2⟩ := turn _ hκ1 Lam1 hLam1 s hPF1
  have hfac : (μ' - μ) * (μ' - (∑ m, a m * χ m + (μ - ∑ m, a m * χ m) * zeta3)) *
      (μ' - (∑ m, a m * χ m + (μ - ∑ m, a m * χ m) * zeta3 * zeta3)) = 0 := by
    have h := hμ3'.trans hμ3.symm
    linear_combination h +
      (-(μ - ∑ m, a m * χ m) * (μ' - ∑ m, a m * χ m) ^ 2 +
        (μ - ∑ m, a m * χ m) ^ 2 * (μ' - ∑ m, a m * χ m)) * zeta3_sum +
      ((μ - ∑ m, a m * χ m) ^ 2 * (μ' - ∑ m, a m * χ m) - (μ - ∑ m, a m * χ m) ^ 3) * zeta3_pow
  have hfin : ∀ Lam', S3.G16.BranchVal ED (chartPt G T t v vs a) Lam' → PairForm F a μ' ψ₀ (Lam' s) →
      Act ED sℓ F a μ' ψ' := fun Lam' hLam' hP =>
    Or.inr ⟨Lam', hLam', s, hs, pairForm_congr F (fun z hz => (hψ' z hz).symm) hP⟩
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · refine hfin Lam hLam ?_
      rw [sub_eq_zero.1 h]; exact pairForm_congr F hψ hPF
    · refine hfin Lam1 hLam1 ?_
      rw [sub_eq_zero.1 h]; exact hPF1
  · refine hfin Lam2 hLam2 ?_
    rw [sub_eq_zero.1 h]; exact hPF2

/-- **the set `Ω` of the loop** (`w2-a7.tex` l.227–236): the `a` whose circle `θ ↦ rot θ a` lies in the good set
form an open set, nonempty when the slice is not contained in `{cZ = 0}`, inside the good set -/
theorem exists_loopOmega {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ} {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (F : ChartTriFacts G T t v ρ vs A)
    (cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ∃ Ω : Set (Fin 3 → ℂ), IsOpen Ω ∧ (SliceOff G T t v vs cZ → Ω.Nonempty) ∧
      (∀ a ∈ Ω, GoodA F cZ a) ∧ ∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, GoodA F cZ (rot θ a) := by
  obtain ⟨P, hP, hne⟩ := exists_goodPoly F cZ
  refine ⟨loopSet P, loopSet_isOpen P, fun hS => loopSet_nonempty (hne hS), fun a ha => ?_,
    fun a ha θ hθ => (hP _).2 (ha θ hθ)⟩
  have := (hP _).2 (ha 0 (by simp))
  rwa [rot_zero] at this

end Iso3

end S45

end Circle
