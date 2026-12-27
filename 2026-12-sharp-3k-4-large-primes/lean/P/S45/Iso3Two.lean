import P.S45.Iso3Pre
import P.S45.PtChart
import P.S3.RankBound

/-!
# S45/Iso3Two — the `two` clause of `CanonActive` for `Iso3.Act` (block (III), item 3)

Source: `w2-a7.tex` l.239–251 (with `prop:w2-orbit` at points, `w2-a6.tex` l.912–958, and `eq:w2-lamform`,
`w2-a7.tex` l.212–216).

Two inactive pairs with the same `ψ` have the same `μ`. At a good `a`, `x = y + w_a`, `p = p(a)`:

* `kerField_at`: the value at `p` of a polynomial kernel field is `Z_t h` with `h ∈ ker L_t(x)`;
* `fieldAt_eq`: hence (`GoodPt`) it is `Z_t (g₀ + β w_a)` with `g₀ ∈ H₀`;
* an inactive pair with nonzero joint space has the form `Lam s` with `s` outside the orbit (`PtComplete`), so its
  form vanishes on the fields `Y_j(p)` of `OrbitFieldsPt`: `ψ(A_{g₀ⱼ}) + β_j μ = 0` (`PairForm`);
* the graph eigenform `s₀` of `GraphPt` is in the orbit and has `Lam s₀ (Z_t (g₀ + β w_a)) = β`, so some
  `β_j ≠ 0`; with equal `ψ` this gives `μ = μ'`.

* `two_at`: from the pointwise conclusions; `two_of`: from `GraphPt`, `BranchValExists`, `OrbitFieldsPt`,
  `PtComplete`, with one polynomial `cZ`.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the value at the point `(e^t, Z_t x)` of a polynomial kernel field, in exponential coordinates, lies in
`ker L_t(x)` -/
theorem kerField_at (T : Trio m₁ m₂ m₃) (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y) :
    T.Lt t x *ᵥ (fun i => Complex.exp (-(t * (T.startOf i : ℂ))) * eval (S3.GPt.ptOf T t x) (Y i)) = 0 := by
  have hY0 : S3.omegaP T *ᵥ Y = 0 := S3.omegaP_mulVec_eq_zero T (c := 1) hY (fun a => by rw [one_mul])
  have h1 : (S3.omegaP T).map (eval (S3.GPt.ptOf T t x)) *ᵥ
      (fun a => eval (S3.GPt.ptOf T t x) (Y a)) = 0 := by
    funext i
    have := congrArg (eval (S3.GPt.ptOf T t x)) (congrFun hY0 i)
    simpa [Matrix.mulVec, dotProduct] using this
  have hM : (S3.omegaP T).map (eval (S3.GPt.ptOf T t x)) =
      Complex.exp t ^ S3.Dexp T • contract (T.tauZ (Complex.exp t)) (S3.G16.Zt T t x) :=
    S3.map_eval_omegaP T (Complex.exp_ne_zero t) (S3.G16.Zt T t x)
  rw [hM, Matrix.smul_mulVec] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left (zpow_ne_zero _ (Complex.exp_ne_zero t))
  funext j
  have h2j := congrFun h2 j
  simp only [Matrix.mulVec, dotProduct, contract, S3.G16.Zt, Finset.sum_mul, Pi.zero_apply] at h2j
  show (contract (T.tauExp t) x *ᵥ _) j = 0
  simp only [Matrix.mulVec, dotProduct, contract, tauExp_entry, Finset.sum_mul]
  have e : ∀ k i : Idx m₁ m₂ m₃,
      x i * (Complex.exp (t * (T.startOf i : ℂ)) * Complex.exp (t * (T.startOf j : ℂ)) *
        Complex.exp (t * (T.startOf k : ℂ)) * T.tauZ (Complex.exp t) i j k) *
        (Complex.exp (-(t * (T.startOf k : ℂ))) * eval (S3.GPt.ptOf T t x) (Y k)) =
      Complex.exp (t * (T.startOf j : ℂ)) *
        (Complex.exp (t * (T.startOf i : ℂ)) * x i * T.tauZ (Complex.exp t) i j k *
          eval (S3.GPt.ptOf T t x) (Y k)) := by
    intro k i
    have hk : Complex.exp (t * (T.startOf k : ℂ)) * Complex.exp (-(t * (T.startOf k : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (x i * Complex.exp (t * (T.startOf i : ℂ)) * Complex.exp (t * (T.startOf j : ℂ)) *
      T.tauZ (Complex.exp t) i j k * eval (S3.GPt.ptOf T t x) (Y k)) * hk
  simp only [e, ← Finset.mul_sum]
  rw [h2j, mul_zero]

/-- at a point with `GoodPt`, the value of a polynomial kernel field is `Z_t (g₀ + β w)`, `g₀ ∈ H₀`
(`w2-a7.tex` l.198–203) -/
theorem fieldAt_eq {w : Idx m₁ m₂ m₃ → ℂ} (hGP : GoodPt G T t v w)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y) :
    ∃ g₀ ∈ G.H0 T t v, ∃ β : ℂ, ∀ lam : Idx m₁ m₂ m₃ → ℂ,
      fieldAt lam (S3.GPt.ptOf T t (G.y t v + w)) Y = formAt T t lam (g₀ + β • w) := by
  obtain ⟨g₀, hg, β, he⟩ := (hGP.2.2.2 _).1 (kerField_at T t (G.y t v + w) hY)
  refine ⟨g₀, hg, β, fun lam => ?_⟩
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = lam i * (Complex.exp (t * (T.startOf i : ℂ)) * (Complex.exp (-(t * (T.startOf i : ℂ))) * _))
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- the `two` clause of `TriData.CanonActive` for a predicate `Act'` at `a` -/
def TwoAt (F : ChartTriFacts G T t v ρ vs A)
    (Act' : ℂ → (Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) → Prop) : Prop :=
  ∀ μ μ' ψ ψ', ¬Act' μ ψ → ¬Act' μ' ψ' → (∀ z ∈ F.chartTri.Z, ψ z = ψ' z) → μ = μ'

/-- **the `two` clause at `a`** from the pointwise conclusions of `PtComplete`, `OrbitFieldsPt` and `GraphPt` at
`p(a)`, for one system of values `Lam` (`w2-a7.tex` l.239–251) -/
theorem two_at {ED : EigenData T} {sℓ : Fin ED.n} (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ)
    (hGP : GoodPt G T t v (wOf vs a)) {N : ℕ} {Y : Fin N → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hY : ∀ j, PolyKernelField T (Y j)) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ)
    (hLam : S3.G16.BranchVal ED (chartPt G T t v vs a) Lam)
    (hComp : ∀ μ ψ, F.chartTri.JointSp a μ ψ ≠ ⊥ → ∃ s, PairForm F a μ ψ (Lam s))
    (hOut : ∀ s, s ∉ S3.O15.orbitSet ED sℓ → ∀ j, fieldAt (Lam s) (chartPt G T t v vs a) (Y j) = 0)
    (hIn : ∀ s ∈ S3.O15.orbitSet ED sℓ, ∃ j, fieldAt (Lam s) (chartPt G T t v vs a) (Y j) ≠ 0)
    (hGr : ∃ s₀ ∈ S3.O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
      ∑ i, Lam s₀ i * S3.G16.Zt T t (h₀ + β • wOf vs a) i = β) :
    TwoAt F (Act ED sℓ F a) := by
  intro μ μ' ψ ψ' h1 h2 hψ
  have key : ∀ μ ψ, ¬Act ED sℓ F a μ ψ → ∃ s, s ∉ S3.O15.orbitSet ED sℓ ∧ PairForm F a μ ψ (Lam s) := by
    intro μ ψ h
    obtain ⟨s, hs⟩ := hComp μ ψ fun h0 => h (Or.inl h0)
    exact ⟨s, fun hmem => h (Or.inr ⟨Lam, hLam, s, hmem, hs⟩), hs⟩
  obtain ⟨s₀, hs₀, hg⟩ := hGr
  obtain ⟨j, hj⟩ := hIn s₀ hs₀
  obtain ⟨g₀, hg₀, β, hf⟩ := fieldAt_eq hGP (hY j)
  have hf' : ∀ lam : Idx m₁ m₂ m₃ → ℂ,
      fieldAt lam (chartPt G T t v vs a) (Y j) = formAt T t lam (g₀ + β • wOf vs a) := hf
  have hβ : β ≠ 0 := by
    intro h0
    apply hj
    rw [hf' (Lam s₀)]
    exact (hg g₀ hg₀ β).trans h0
  obtain ⟨B, hB⟩ := F.hrep g₀ hg₀.1
  obtain ⟨s, hs, hP⟩ := key μ ψ h1
  obtain ⟨s', hs', hP'⟩ := key μ' ψ' h2
  have e1 := hP g₀ hg₀ B hB β
  rw [← hf' (Lam s), hOut s hs j, mul_zero] at e1
  have e2 := hP' g₀ hg₀ B hB β
  rw [← hf' (Lam s'), hOut s' hs' j, mul_zero] at e2
  have hz := hψ (F.opq hg₀.1 hB) ⟨g₀, hg₀.1, hg₀.2, B, hB, rfl⟩
  refine mul_left_cancel₀ hβ (sub_eq_zero.1 ?_)
  linear_combination e2 - e1 - hz

/-- **the `two` clause of `CanonActive` for `Act`** at every good `a`, from `GraphPt`, `BranchValExists`,
`OrbitFieldsPt` and `PtComplete` (`w2-a7.tex` l.239–251) -/
theorem two_of (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (G : FocalChart m₁ m₂ m₃) (hG : S3.GPt.GraphPt MM D3 ED sℓ) (hE : BranchValExists ED)
    (hO : OrbitFieldsPt ED sℓ) (hC : PtComplete ED G) (hfc : IsFocalChart MM.T D3.Rsp G)
    (hsep : S3.G16.ChartSep G) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ a : Fin 3 → ℂ, GoodA F cZ a →
        TwoAt F (Act ED sℓ F a) := by
  obtain ⟨cE, hcE, hE⟩ := hE
  obtain ⟨cO, hcO, N, Y, hY, hO⟩ := hO
  obtain ⟨cC, hcC, hC⟩ := hC
  obtain ⟨cG, hcG, hG⟩ := hG G hfc hsep
  refine ⟨cE * cO * cC * cG, mul_ne_zero (mul_ne_zero (mul_ne_zero hcE hcO) hcC) hcG,
    fun t v ρ vs A F PF hPt a hA => ?_⟩
  have hGP := goodPt_of_goodA F PF hPt hA
  have hAG := hA.mul_right
  have hAC := hA.mul_left.mul_right
  have hAO := hA.mul_left.mul_left.mul_right
  have hAE := hA.mul_left.mul_left.mul_left
  obtain ⟨Lam, hLam⟩ := hE _ hAE.2.1
  exact two_at F a hGP hY Lam hLam (hC t v ρ vs A F PF a hGP hAC.2.1 Lam hLam)
    (hO _ hAO.2.1 Lam hLam).1 (hO _ hAO.2.1 Lam hLam).2
    (hG t v (wOf vs a) hGP.1 hGP.2.1 hGP.2.2.1 hGP.2.2.2 hAG.2.1 Lam hLam)

end Iso3

end S45

end Circle
