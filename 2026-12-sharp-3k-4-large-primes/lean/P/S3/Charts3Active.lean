import P.S3.Charts3Van
import P.Circle.ValStatements

/-!
# Charts3Active — `ActiveGraphInput` (graph step of B4.7 (b)) from a named section 3 input

Source: w2-a7.tex l.547–552 (proof of `lem:w2-tangdiv` (b)): "If `Δ` occurred, then `Π(z, y) = 0` at generic graph
points, as `ℓ(y) = 0` (`y ∈ H₀ = ker ℓ`)". The statement `S45.ActiveGraphInput MM S3 ED Δ` is
(P/S45/TangentAssembly.lean:51); `activeGraphInput_proof` below proves its definition unfolded verbatim.

**Named input `ActiveGraphVanish MM S3 ED Δ`** (the source's `y ∈ H₀ = ker ℓ`, at graph points; section 3, B3.16):
near some graph parameter `(t₀, v₀)` of the section 3 chart (`v₀ ∈ E`), for every graph point `y = y(t, v)` and every
`s ∈ Δ`, there are a polynomial kernel field `Y`, a point `p` with `z = e^t` at which `Y(p) = Z_t y` (full coordinates
of the graph point), and values `L` of the eigenforms on `Y` at `p` (`BranchValY`: they satisfy every polynomial
relation between `z, x` and the `λ_{s'}(Y)` that holds in `K̄`; values of holomorphic branches, as given by
`AlgBranchThm`, are such) with `L s = 0`.

Why it is the source's statement: at `p = Z_t(y + w)` (`w ∈ K_y`, generic) the kernel is `H₀ ⊕ ℂ w ∋ y`; `Y` is a
constant combination of Cramer kernel fields with value `Z_t y` at `p`; the source's `ℓ(y) = 0` gives `L_{s₀} = 0`
for the index `s₀` of the graph eigenform `ℓ` at the branch chosen; for the other `s ∈ Δ = orbit(ℓ)`, compose the
branch values with a Galois automorphism carrying `λ_{s₀}` to `λ_s` (it permutes the `λ_{s'}(Y)`, so `BranchValY` is
preserved). The quantifier "for every `s ∈ Δ`" is what makes the input usable without proving that the exponents of
a product formula are constant on Galois orbits.

**Proof of `ActiveGraphInput`.** The product formula for `Y` is a polynomial relation in `z, x, λ_{s'}(Y)`; at `p`
with the values `L` it gives `D(e^t, Z_t y) = D(p) ∏ L_{s'}^{n_{s'}} = 0` (take `s ∈ Δ` with `n_s ≠ 0`). So `D` vanishes
at the graph points near `(t₀, v₀)`, hence on the whole graph (identity theorem on the connected parameter domain,
ProjGraph.lean / VanishFin.lean).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- the generic point and the values `λ_s(Y)` of the eigenforms on a polynomial kernel field `Y`, in `K̄` -/
def yVals {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ZX m₁ m₂ m₃ ⊕ Fin ED.n → Kbar m₁ m₂ m₃ :=
  Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o))
    (fun s => ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))

/-- **values of the eigenforms on `Y` at a point `p`**: they satisfy every polynomial relation between `(z, x)` and
the `λ_s(Y)` that holds in `K̄` -/
def BranchValY {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ) : Prop :=
  ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin ED.n) ℂ, aeval (yVals ED Y) P = 0 → eval (Sum.elim p L) P = 0

/-- **named input** (the source's `y ∈ H₀ = ker ℓ` at graph points; B3.16): see the module docstring -/
def ActiveGraphVanish (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
    v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
    ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ ∧
      ∀ s ∈ Δ, ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField MM.T Y ∧
        ∃ (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ), p none = Complex.exp t ∧
          (∀ a, eval p (Y a) = Complex.exp (t * (MM.T.startOf a : ℂ)) * S3.G.y t v a) ∧
          BranchValY ED Y p L ∧ L s = 0

theorem eval_aeval_c3 {σ τ : Type*} (p : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (q : MvPolynomial σ ℂ) :
    eval p (aeval g q) = eval (fun o => eval p (g o)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, aeval_X, eval_X]

/-- the product relation for `Y` as a polynomial in `(z, x)` and the eigenform values -/
def prodRel {n : ℕ} (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (e : Fin n → ℕ) : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin n) ℂ :=
  rename Sum.inl (aeval (fun o => Option.elim o (X none) Y) D) -
    rename Sum.inl D * ∏ s, X (Sum.inr s) ^ e s

theorem aeval_yVals_inl {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    aeval (yVals ED Y) (rename Sum.inl q) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap _ _ q) := by
  rw [aeval_rename]
  have : (yVals ED Y ∘ Sum.inl) = fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o) := rfl
  rw [this]
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃),
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl

theorem prodRel_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField T Y) (e : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
      polyBar D * ∏ s, ED.lam s (toBar h) ^ e s) :
    aeval (yVals ED Y) (prodRel D Y e) = 0 := by
  have h := hprod _ hY
  rw [prodRel, map_sub, map_mul, aeval_yVals_inl, aeval_yVals_inl, map_prod]
  simp only [map_pow, aeval_X]
  rw [sub_eq_zero]
  convert h using 2
  · -- the substituted polynomial
    rw [evalAtVec]
    clear h hprod
    induction D using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, aeval_X]
      congr 1
      rcases i with _ | a <;> rfl
  · rfl
  · rfl

/-- **`ActiveGraphInput` (graph step of B4.7 (b))**, `S45.ActiveGraphInput MM S3 ED Δ` (
P/S45/TangentAssembly.lean:51) unfolded verbatim, from the named input `ActiveGraphVanish` -/
theorem activeGraphInput_proof (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hV : ActiveGraphVanish MM S3 ED Δ) :
    ∀ (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : Fin ED.n → ℕ),
      (∀ h ∈ Hgen MM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
        polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) →
      (∃ s ∈ Δ, n s ≠ 0) → ∀ pt ∈ S3.G.graphPoints MM.T, evalZX pt D = 0 := by
  intro D n hprod ⟨s, hsΔ, hns⟩
  have hn := nonempty3_of_MM MM
  set G := S3.G
  obtain ⟨-, hε, hρ, hhol, -, -, -⟩ := S3.hG
  obtain ⟨t₀, v₀, r, hr, hv₀, hV⟩ := hV
  -- vanishing at the graph points near `(t₀, v₀)`
  have hloc : ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      evalZX (Complex.exp t, fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * G.y t v a) D = 0 := by
    intro t v ht hv hvr
    obtain ⟨-, -, -, hY⟩ := hV t v ht hv hvr
    obtain ⟨Y, hYk, p, L, hpz, hpY, hL, hLs⟩ := hY s hsΔ
    have h1 := hL _ (prodRel_zero ED D Y hYk n hprod)
    rw [prodRel, map_sub, map_mul, eval_rename, eval_rename, map_prod] at h1
    simp only [map_pow, eval_X, Sum.elim_inr] at h1
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hLs, zero_pow hns]), mul_zero, sub_zero] at h1
    rw [← h1, evalZX, eval_aeval_c3]
    refine congrArg (fun f => eval f D) ?_
    funext o; rcases o with _ | a
    · show Complex.exp t = eval (Sum.elim p L ∘ Sum.inl) (X none)
      rw [eval_X]; exact hpz.symm
    · show Complex.exp (t * (MM.T.startOf a : ℂ)) * G.y t v a = eval (Sum.elim p L ∘ Sum.inl) (Y a)
      rw [← hpY a]; rfl
  -- the identity theorem on the parameter domain
  set h : ℂ × (NRi hn → ℂ) → ℂ := fun q => eval (gMap MM.T hn G q) D with hh
  have hdiff : DifferentiableOn ℂ h (gU hn G) :=
    ((contDiff_eval 1 D).differentiable one_ne_zero).comp_differentiableOn
      (differentiableOn_gMap MM.T hn G hhol)
  set w₀ : NRi hn → ℂ := fun b => v₀ b.1
  have hw₀ : gE hn ℂ *ᵥ w₀ = v₀ := gE_mulVec_restrict hn hv₀
  obtain ⟨h0, h1, h2, -⟩ := hV t₀ v₀ (by simpa using hr) hv₀ (by simpa using hr)
  set q₀ : ℂ × (NRi hn → ℂ) := (t₀, w₀)
  have hq₀ : q₀ ∈ gU hn G := ⟨h0, h1, by show ‖gE hn ℂ *ᵥ w₀ - G.v₀‖ < G.ρ; rw [hw₀]; exact h2⟩
  have hL : Continuous fun q : ℂ × (NRi hn → ℂ) => gE hn ℂ *ᵥ q.2 :=
    continuous_const.matrix_mulVec continuous_snd
  have hO : IsOpen {q : ℂ × (NRi hn → ℂ) | ‖q.1 - t₀‖ < r ∧ ‖gE hn ℂ *ᵥ q.2 - v₀‖ < r} :=
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (hL.sub continuous_const).norm continuous_const)
  have hq₀O : q₀ ∈ {q : ℂ × (NRi hn → ℂ) | ‖q.1 - t₀‖ < r ∧ ‖gE hn ℂ *ᵥ q.2 - v₀‖ < r} :=
    ⟨by simpa [q₀] using hr, by show ‖gE hn ℂ *ᵥ w₀ - v₀‖ < r; rw [hw₀, sub_self, norm_zero]; exact hr⟩
  have hz : h =ᶠ[𝓝 q₀] 0 := by
    filter_upwards [hO.mem_nhds hq₀O] with q hq
    exact hloc q.1 (gE hn ℂ *ᵥ q.2) hq.1 (gE_mulVec_mem hn _) hq.2
  have hall := eqOn_zero' (isOpen_gU hn G) (isPreconnected_gU hn G) hdiff hq₀ hz
  rintro _ ⟨t, v, ht0, ht, hv, hvr, rfl⟩
  have hu : ((t, fun b => v b.1) : ℂ × (NRi hn → ℂ)) ∈ gU hn G := by
    refine ⟨ht0, ht, ?_⟩
    show ‖gE hn ℂ *ᵥ (fun b => v b.1) - G.v₀‖ < G.ρ
    rw [gE_mulVec_restrict hn hv]; exact hvr
  have h1 := hall _ hu
  have e : gMap MM.T hn G (t, fun b => v b.1) =
      fun o => Option.elim o (Complex.exp t)
        (fun a => Complex.exp (t * (MM.T.startOf a : ℂ)) * G.y t v a) := by
    funext o; rcases o with _ | a
    · rfl
    · show Complex.exp (t * (MM.T.startOf a : ℂ)) * G.y t (gE hn ℂ *ᵥ fun b => v b.1) a = _
      rw [gE_mulVec_restrict hn hv]; rfl
  rw [evalZX_eq]
  simp only [hh, e] at h1
  exact h1

end S3
