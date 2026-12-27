import P.S45.RootChartDefs
import P.S45.ChartOne

/-!
# S45/RootChartOne — a root pinned by the distinguished chart has the chart at `w = 1`

`chartAtOne_of_rootAtChart`: `RootAtChart G AF w → ChartAtOne AF w` (w2-a7.tex l.798–799), with constant `c = 1`.
-/

open MvPolynomial Filter Topology
noncomputable section
namespace Circle
namespace S45
namespace Sep

variable {m₁ m₂ m₃ : ℕ}
local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `P(w, x)` lies in `specAlg f` and its value under a homomorphism is the value of `P` -/
theorem evw_spec {k : ℕ} {f : Fin k → 𝕂} {w : 𝕂} (hw : w ∈ specAlg f) (P : Pwx m₁ m₂ m₃) :
    ∃ r : specAlg f, (r : 𝕂) = evw w P ∧ ∀ (φ : specAlg f →ₐ[ℂ] ℂ) (p : ZX m₁ m₂ m₃ → ℂ),
      (∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) →
      φ r = MvPolynomial.eval (fun o => Option.elim o (φ ⟨w, hw⟩) (fun a => p (some a))) P := by
  let g' : ZX m₁ m₂ m₃ → specAlg f := fun o =>
    Option.elim o ⟨w, hw⟩ (fun a => ⟨gco (some a), gco_mem f (some a)⟩)
  refine ⟨aeval g' P, ?_, ?_⟩
  · have e : (specAlg f).val.comp (aeval g') = (evw w : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂) := by
      apply MvPolynomial.algHom_ext
      intro o
      rcases o with _ | a
      · simp [evw, g']
      · simp only [AlgHom.comp_apply, aeval_X, evw]
        rfl
    have := congrArg (fun F : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂 => F P) e
    simpa using this
  · intro φ p hφ
    have e : φ.comp (aeval g') =
        (aeval (fun o => Option.elim o (φ ⟨w, hw⟩) (fun a => p (some a))) : Pwx m₁ m₂ m₃ →ₐ[ℂ] ℂ) := by
      apply MvPolynomial.algHom_ext
      intro o
      rcases o with _ | a
      · simp [g']
      · simp only [AlgHom.comp_apply, aeval_X]
        exact hφ (some a)
    have := congrArg (fun F : Pwx m₁ m₂ m₃ →ₐ[ℂ] ℂ => F P) e
    simp only [AlgHom.comp_apply] at this
    rw [this]
    rfl

theorem eval_atOne (x : Idx m₁ m₂ m₃ → ℂ) (P : Pwx m₁ m₂ m₃) :
    MvPolynomial.eval x (atOne P) = MvPolynomial.eval (fun o => Option.elim o 1 x) P := by
  have e : (aeval x : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] ℂ).comp
      (aeval (fun o => Option.elim o 1 X) : Pwx m₁ m₂ m₃ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ) =
      (aeval (fun o => Option.elim o 1 x) : Pwx m₁ m₂ m₃ →ₐ[ℂ] ℂ) := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a <;> simp
  have := congrArg (fun F : Pwx m₁ m₂ m₃ →ₐ[ℂ] ℂ => F P) e
  simp only [AlgHom.comp_apply] at this
  exact this

theorem atOne_eq_eval' (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    atOne f = Polynomial.eval 1 (optionEquivLeft ℂ (Idx m₁ m₂ m₃) f) := by
  have : (aeval (fun o => Option.elim o 1 X) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] _) =
      ((Polynomial.aeval (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ)).restrictScalars ℂ).comp
        (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · simp [optionEquivLeft_X_some]
  rw [atOne, this]
  simp [Polynomial.coe_aeval_eq_eval]

theorem irreducible_X_none_sub_one : Irreducible (X none - 1 : Pwx m₁ m₂ m₃) := by
  have h : Irreducible (Polynomial.X - Polynomial.C 1 : Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) :=
    (Polynomial.prime_X_sub_C 1).irreducible
  have e : optionEquivLeft ℂ (Idx m₁ m₂ m₃) (X none - 1) = Polynomial.X - Polynomial.C 1 := by
    simp [optionEquivLeft_X_none]
  rw [← e] at h
  exact (MulEquiv.irreducible_iff (optionEquivLeft ℂ (Idx m₁ m₂ m₃))).1 h

theorem X_none_sub_one_dvd {P : Pwx m₁ m₂ m₃} (h : atOne P = 0) : (X none - 1 : Pwx m₁ m₂ m₃) ∣ P := by
  rw [atOne_eq_eval'] at h
  have h1 : (Polynomial.X - Polynomial.C 1 : Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) ∣
      optionEquivLeft ℂ (Idx m₁ m₂ m₃) P := Polynomial.dvd_iff_isRoot.2 h
  have e : optionEquivLeft ℂ (Idx m₁ m₂ m₃) (X none - 1) = Polynomial.X - Polynomial.C 1 := by
    simp [optionEquivLeft_X_none]
  rw [← e] at h1
  exact (map_dvd_iff (optionEquivLeft ℂ (Idx m₁ m₂ m₃))).1 h1

theorem uPoly_ne_of_pos (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) : S45.uPoly m₁ m₂ m₃ ≠ 0 :=
  uPoly_ne ⟨hpos.1, hpos.2.1, hpos.2.2⟩

/-- the limit of the identity `S_*/U · U · Den = Num` along the curve -/
theorem limit_identity {k : ℕ} {f : Fin k → 𝕂} {w : 𝕂} {γ : ℝ → ZX m₁ m₂ m₃ → ℂ} {ε : ℝ}
    (H : CurveHom f γ ε) (hε : 0 < ε) {q : 𝕂} (hS : q ∈ specAlg f) (hw : w ∈ specAlg f)
    {Num Den : Pwx m₁ m₂ m₃} {rD rN : specAlg f}
    (hsub : (⟨q, hS⟩ : specAlg f) * ⟨uProd m₁ m₂ m₃, uProd_mem⟩ * rD = rN)
    (hvD : ∀ (φ : specAlg f →ₐ[ℂ] ℂ) (p : ZX m₁ m₂ m₃ → ℂ), (∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) →
      φ rD = MvPolynomial.eval (fun o => Option.elim o (φ ⟨w, hw⟩) (fun a => p (some a))) Den)
    (hvN : ∀ (φ : specAlg f →ₐ[ℂ] ℂ) (p : ZX m₁ m₂ m₃ → ℂ), (∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) →
      φ rN = MvPolynomial.eval (fun o => Option.elim o (φ ⟨w, hw⟩) (fun a => p (some a))) Num)
    {x₀ : Idx m₁ m₂ m₃ → ℂ}
    (hS1 : Tendsto (fun s => H.hom s ⟨q, hS⟩) (𝓝[>] 0) (𝓝 1))
    (hpt : Tendsto (fun (s : ℝ) (o : ZX m₁ m₂ m₃) =>
        Option.elim o (H.hom s ⟨w, hw⟩) (fun a => γ s (some a)))
        (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀))
    (hx : Tendsto (fun (s : ℝ) (a : Idx m₁ m₂ m₃) => γ s (some a)) (𝓝[>] 0) (𝓝 x₀)) :
    1 * MvPolynomial.eval x₀ (S45.uPoly m₁ m₂ m₃) * MvPolynomial.eval (fun o => Option.elim o 1 x₀) Den =
      MvPolynomial.eval (fun o => Option.elim o 1 x₀) Num := by
  have hE : ∀ s ∈ Set.Ioo 0 ε,
      H.hom s ⟨q, hS⟩ * MvPolynomial.eval (fun a => γ s (some a)) (S45.uPoly m₁ m₂ m₃) *
        MvPolynomial.eval (fun o => Option.elim o (H.hom s ⟨w, hw⟩) (fun a => γ s (some a))) Den =
        MvPolynomial.eval (fun o => Option.elim o (H.hom s ⟨w, hw⟩) (fun a => γ s (some a))) Num := by
    intro s hs
    have h1 := congrArg (H.hom s) hsub
    rw [map_mul, map_mul, hvD (H.hom s) (γ s) (H.coord s hs), hvN (H.hom s) (γ s) (H.coord s hs)] at h1
    have h2 : H.hom s ⟨uProd m₁ m₂ m₃, uProd_mem⟩ =
        MvPolynomial.eval (fun a => γ s (some a)) (S45.uPoly m₁ m₂ m₃) := by
      rw [eval_uPoly]
      exact pv_uProd (H.hom s) (H.coord s hs)
    rw [h2] at h1
    exact h1
  have hUt : Tendsto (fun s : ℝ => MvPolynomial.eval (fun a => γ s (some a)) (S45.uPoly m₁ m₂ m₃))
      (𝓝[>] 0) (𝓝 (MvPolynomial.eval x₀ (S45.uPoly m₁ m₂ m₃))) :=
    ((MvPolynomial.continuous_eval (S45.uPoly m₁ m₂ m₃)).tendsto x₀).comp hx
  have hDt : Tendsto (fun s : ℝ => MvPolynomial.eval
      (fun o => Option.elim o (H.hom s ⟨w, hw⟩) (fun a => γ s (some a))) Den)
      (𝓝[>] 0) (𝓝 (MvPolynomial.eval (fun o => Option.elim o 1 x₀) Den)) :=
    ((MvPolynomial.continuous_eval Den).tendsto _).comp hpt
  have hR : Tendsto (fun s : ℝ => MvPolynomial.eval
      (fun o => Option.elim o (H.hom s ⟨w, hw⟩) (fun a => γ s (some a))) Num)
      (𝓝[>] 0) (𝓝 (MvPolynomial.eval (fun o => Option.elim o 1 x₀) Num)) :=
    ((MvPolynomial.continuous_eval Num).tendsto _).comp hpt
  have hL := (hS1.mul hUt).mul hDt
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs using hE s hs

/-- **the chart at `w = 1` for a root pinned by the distinguished chart** (w2-a7.tex l.798–799), with `c = 1` -/
theorem chartAtOne_of_rootAtChart {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃)
    {G : FocalChart m₁ m₂ m₃} {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂} (h : RootAtChart G AF w) :
    ChartAtOne AF w := by
  obtain ⟨k, f, r, b, hb, hS, hw, -, hall⟩ := h
  intro Num Den hDen hEq hlow
  have hU : uProd m₁ m₂ m₃ ≠ 0 := uProd_ne hpos
  obtain ⟨rD, hrD, hvD⟩ := evw_spec (f := f) hw Den
  obtain ⟨rN, hrN, hvN⟩ := evw_spec (f := f) hw Num
  have hsub : (⟨_, hS⟩ : specAlg f) * ⟨uProd m₁ m₂ m₃, uProd_mem⟩ * rD = rN := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul]
    rw [hrD, hrN, div_mul_cancel₀ _ hU]
    exact hEq
  -- the key polynomial identity
  have hD : atOne Num - S45.uPoly m₁ m₂ m₃ * atOne Den = 0 := by
    by_contra hne
    obtain ⟨v, kc, ε, H, hε, -, -, hc, hγ, -, hS1, hw1⟩ := hall _ hne
    apply hc
    have hpt : Tendsto (fun (s : ℝ) (o : ZX m₁ m₂ m₃) =>
        Option.elim o (H.hom s ⟨w, hw⟩) (fun a => chartCurve T G v kc s (some a)))
        (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) := by
      rw [tendsto_pi_nhds]
      intro o
      rcases o with _ | a
      · exact hw1
      · exact tendsto_pi_nhds.1 hγ (some a)
    have hx : Tendsto (fun (s : ℝ) (a : Idx m₁ m₂ m₃) => chartCurve T G v kc s (some a))
        (𝓝[>] 0) (𝓝 (v + kc 0)) := by
      rw [tendsto_pi_nhds]
      intro a
      exact tendsto_pi_nhds.1 hγ (some a)
    have hlim := limit_identity H hε hS hw hsub hvD hvN hS1 hpt hx
    rw [map_sub, map_mul, eval_atOne, eval_atOne, ← hlim]
    ring
  have hNum : atOne Num = S45.uPoly m₁ m₂ m₃ * atOne Den := sub_eq_zero.1 hD
  have hDen1 : atOne Den ≠ 0 := by
    intro h0
    have hN0 : atOne Num = 0 := by rw [hNum, h0, mul_zero]
    exact hlow _ irreducible_X_none_sub_one (X_none_sub_one_dvd hN0) (X_none_sub_one_dvd h0)
  refine ⟨hDen1, ?_, 1, one_ne_zero, ?_⟩
  · rw [hNum]
    exact mul_ne_zero (uPoly_ne_of_pos hpos) hDen1
  · rw [hNum, map_one, one_mul]
    rfl

end Sep
end S45
end Circle
