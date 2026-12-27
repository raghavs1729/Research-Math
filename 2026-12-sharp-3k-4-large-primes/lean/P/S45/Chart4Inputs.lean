import P.S45.Chart4BridgeConst

/-!
# S45/Chart4Inputs — the four chart inputs of `distinguished_of` from one specialization

`chartInputs_of_spec`: from one specialization `Sp` (`Chart4Spec`) of a finite family whose subalgebra `R`
* contains spanning families `b t` of all joint spaces `K_t`, the inverse of `z` and the inverses of the
  elements `τ(b_j, b_j', e_i)` of the distinguished `s₀`, and is closed under every `Dx a` (`DxClosed`), and
* has derivative compatibility (`SpecDeriv`: the branch of every `r ∈ R` is holomorphic on `V` and its
  `x_a`-derivative is the branch of `Dx a r`),
and the pointwise inputs at the points of `V` — `PtNormal` for `K_{s₀}`, `PtSub`, `PtLog`, and `PtConst` for
every `t` — the four inputs `(N) DistNormal`, `(C) DistConst`, `(L) DistLog`, `(Sub) DistSub` hold over `K̄`,
in exactly the form `distinguished_of` consumes.

Status of the hypotheses : `SpecDeriv` and the existence of a family with
`DxClosed` are library statements (from `AlgBranchThm` with implicit differentiation, not formalized); the
pointwise inputs are the chart statements at points (from the section 3 sub-chart theorems, B3.16, B4.2 and the
chart geometry at `x = y + w`), not formalized.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the subalgebra is closed under the derivations -/
def DxClosed {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∀ a, ∀ r ∈ specAlg f, Dx a r ∈ specAlg f

/-- **derivative compatibility** of a specialization (library statement for the families used) -/
def SpecDeriv {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∀ r (hr : r ∈ specAlg f), DifferentiableOn ℂ (Sp.fn r hr) Sp.V ∧
    ∀ a (hdr : Dx a r ∈ specAlg f) p (hp : p ∈ Sp.V), pdx a (Sp.fn r hr) p = Sp.val hp (Dx a r) hdr

/-- **library statement (derivative compatibility)**: every finite family can be enlarged to a finite family whose
subalgebra contains the old one and is closed under every `Dx a`, and every nonempty open set contains the open
set of a specialization of the enlarged family with derivative compatibility. Route: for each generator `g`
add `P_g'(g)⁻¹` (`P_g` the minimal polynomial with cleared denominators, separable in characteristic zero); then
`Dx a g = −P_{g,a}(g)/P_g'(g)` lies in the subalgebra, which is therefore closed under `Dx a`; on the set `V` of
`AlgBranchThm` the value of `P_g'(g)` vanishes nowhere, and implicit differentiation of `P_g(p, F_g(p)) = 0`
gives `∂_a F_g = F_{Dx a g}`; the chain rule extends this to the subalgebra. Not formalized here. -/
def BranchDeriv (m₁ m₂ m₃ : ℕ) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∀ (k₀ : ℕ) (f₀ : Fin k₀ → Kbar m₁ m₂ m₃), ∃ (k : ℕ) (f : Fin k → Kbar m₁ m₂ m₃), specAlg f₀ ≤ specAlg f ∧
    DxClosed f Dx ∧ ∀ U : Set (ZX m₁ m₂ m₃ → ℂ), IsOpen U → U.Nonempty →
      ∃ Sp : Spec f, Sp.V ⊆ U ∧ SpecDeriv Sp Dx

set_option maxHeartbeats 1000000 in
/-- **the four chart inputs of `distinguished_of` from one specialization** -/
theorem chartInputs_of_spec {ED : EigenData T} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (hcl : DxClosed f Dx) (hSD : SpecDeriv Sp Dx)
    (e : Fin 3 → Idx m₁ m₂ m₃) (he : ∀ i, listOf (e i) = i)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) (s₀ : Fin ED.n)
    (hci : ∀ i j j', (tauF (Kbar m₁ m₂ m₃) T (b s₀ j) (b s₀ j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f)
    (HN : ∀ p (hp : p ∈ Sp.V), ∃ ρ ν, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt (b s₀) (hb s₀) hp) ρ ν)
    (HSub : PtSub T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (HLog : PtLog T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (HC : ∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t))) :
    ∃ N : DistNormal ED s₀, DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx := by
  obtain ⟨N, hNe, hν, hval⟩ := distNormal_of_spec Sp (b s₀) (hb s₀) ED s₀ e he hzi (hbK s₀) (hbsp s₀) hci HN
  have hdν : ∀ a i c, Dx a (N.ν i c) ∈ specAlg f := fun a i c => hcl a _ (hν i c)
  have hfn : ∀ i a, DifferentiableOn ℂ (Sp.fn (N.ν i a) (hν i a)) Sp.V := fun i a => (hSD _ (hν i a)).1
  have hD : ∀ p (hp : p ∈ Sp.V) a i c, pdx a (Sp.fn (N.ν i c) (hν i c)) p = Sp.val hp (Dx a (N.ν i c)) (hdν a i c) :=
    fun p hp a i c => (hSD _ (hν i c)).2 a _ p hp
  have hN : ∀ q (hq : q ∈ Sp.V), ∃ ρ, PtNormal T N.e (q none) (fun a => q (some a)) (Sp.Kpt (b s₀) (hb s₀) hq) ρ
      (fun i a => Sp.val hq (N.ν i a) (hν i a)) := by
    intro q hq
    obtain ⟨ρ, ν, hPN⟩ := HN q hq
    refine ⟨ρ, ?_⟩
    have : (fun i a => Sp.val hq (N.ν i a) (hν i a)) = ν := by funext i a; exact hval q hq ρ ν hPN i a
    rw [this, hNe]; exact hPN
  refine ⟨N, ?_, ?_, ?_⟩
  · exact distConst_of_spec Sp (b s₀) (hb s₀) (hbK s₀) (hbsp s₀) rt b hb hbK hbsp
      (fun t j c a => hcl c _ (hb t j a)) (fun t j a => (hSD _ (hb t j a)).1)
      (fun p hp t j c a => (hSD _ (hb t j a)).2 c _ p hp) HC
  · refine distLog_of_spec N Sp (b s₀) (hb s₀) (hbsp s₀) hν hdν hfn hD hN ?_
    rw [hNe]; exact HLog
  · refine distSub_of_spec N Sp (Sp.KptF (b s₀) (hb s₀)) hν (fun b' i a => hdν b' i a) hfn
      (fun p hp b' i a => hD p hp b' i a) (fun q hq => by rw [Sp.KptF_eq _ _ hq]; exact hN q hq) ?_
    rw [hNe]; exact HSub

end S45

end Circle
