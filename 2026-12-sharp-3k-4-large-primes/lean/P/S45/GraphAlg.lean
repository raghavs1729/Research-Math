import P.S45.GraphGen
import P.S45.JacobianAlg

/-!
# S45/GraphAlg — the two algebraic blocks of A2 (`∃ y, GraphPointAt S3 AF w i y`)

Source: w2-a7.tex, `lem:w2-dual` (l.692–737), `prop:w2-sep` (a) (l.757–760).

* **A2a** `graphPoint_alg`: for `g ∈ G` with `γ_i = α_i(g) ≠ 0`, the candidate `y = x_i − g_i/γ_i` (`graphPt`) lies
  on list `i` and satisfies (Y2) `n_i(y) = 0` and (Y3a) `n_i(∂_b y) = 0`. Also `graphPt_mem_potKer`
  (`y ∈ L_i ∩ ker n_i`) and `ptY_graphPt` (`(w, y, x_{≠i})` is the point `subPt` of `sepA`).
* **A2c** `submersion_of_generic`: (Y3a) and the algebraic independence over `N` of the `m_i − 1` coordinates
  `y_a`, `a ≠ e_i`, of `y` give (Y3b); `N` is any subfield containing `ℂ` and `z` on which the `∂_b` vanish
  (`submersion_of_generic_const`: `N` = all constants of the `∂_b`). By the Jacobian criterion
  `GraphGenAlg.exists_dual_of_algebraicIndependent`.
* `graphPointAt_of_generic`: `GraphPointAt` for `y = x_i − g_i/γ_i` from the two chart inputs left to A2b:
  (Y1) and the genericity of `y`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- the candidate graph point `y = x_i − g_i/γ` on list `i` -/
def graphPt (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) (γ : 𝕂) : Idx m₁ m₂ m₃ → 𝕂 :=
  listPart i fun a => xBar a - γ⁻¹ * g a

theorem graphPt_listPart (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) (γ : 𝕂) :
    graphPt i g γ = listPart i (graphPt i g γ) := by
  funext a
  simp only [graphPt, listPart]
  split_ifs <;> rfl

/-- `(w, y, x_{≠ i})` at `y = x_i − g_i/γ` is the point of the identity `sepA` -/
theorem ptY_graphPt (w : 𝕂) (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) (γ : 𝕂) :
    ptY w i (graphPt i g γ) = subPt w i g γ := by
  funext o
  rcases o with _ | a
  · rfl
  · simp only [subPt, ptY, Option.elim, graphPt, listPart]
    split_ifs with h
    · rw [div_eq_inv_mul]; rfl
    · rfl

/-- `x_i − g_i/γ_i ∈ L_i ∩ ker n_i` (w2-a7.tex l.759–760; the computation inside `sepA_of`) -/
theorem graphPt_mem_potKer (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀)
    (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ)
    (hγ : ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a ≠ 0) :
    graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) ∈ potKer AF i ∧
      ∑ a, AF.nv i a * graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) a = 0 := by
  classical
  obtain ⟨hG, -, hL⟩ := dualPotential_of hDx AF hS hlog hsub
  obtain ⟨L, hLc, -⟩ := hL i
  set γ := ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a
  set N := ∑ a, AF.nv i a * xBar a
  have hN : N ≠ 0 := by
    intro h0
    apply hS
    simp only [Sval]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [sum_filter_nv]; exact h0
  have hal : ∀ p : Idx m₁ m₂ m₃ → 𝕂,
      ∑ a, alphaLog 𝕂 MM.T AF.nv i a * p a = (∑ a, AF.nv i a * p a) / N := by
    intro p
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [alphaLog, sum_filter_nv, div_mul_eq_mul_div]
  have hnvp : ∀ p : Idx m₁ m₂ m₃ → 𝕂, ∑ a, AF.nv i a * listPart i p a = ∑ a, AF.nv i a * p a := by
    intro p
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : listOf a = i
    · simp [listPart, h]
    · simp [listPart, h, nv_off AF i a h]
  set xi : Idx m₁ m₂ m₃ → 𝕂 := listPart i (fun a => xBar a)
  have h1 : ∑ a, alphaLog 𝕂 MM.T AF.nv i a * xi a = 1 := by
    rw [hal, hnvp, div_self hN]
  have hx : xi ∈ potKer AF i := by
    show xi = listPart i xi ∧ ∀ b, ∑ a, Dx b (AF.nv i a) *
      (xi - (∑ a, alphaLog 𝕂 MM.T AF.nv i a * xi a) • xi) a = 0
    refine ⟨?_, fun b => ?_⟩
    · funext a; simp only [xi, listPart]; split_ifs <;> rfl
    · rw [h1, one_smul, sub_self]; simp
  have hgL : listPart i g ∈ L := by rw [← SetLike.mem_coe, hLc]; exact hG g hg i
  have hxL : xi ∈ L := by rw [← SetLike.mem_coe, hLc]; exact hx
  have hy_eq : graphPt i g γ = xi - γ⁻¹ • listPart i g := by
    funext a
    simp only [graphPt, xi, listPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hy_eq]
  set y : Idx m₁ m₂ m₃ → 𝕂 := xi - γ⁻¹ • listPart i g
  have hyL : y ∈ potKer AF i := by rw [← hLc]; exact L.sub_mem hxL (L.smul_mem _ hgL)
  have hng : ∑ a, AF.nv i a * g a ≠ 0 := fun h => hγ (by rw [show γ = _ from hal g, h, zero_div])
  refine ⟨hyL, ?_⟩
  have e : ∑ a, AF.nv i a * y a = ∑ a, AF.nv i a * xi a - γ⁻¹ * ∑ a, AF.nv i a * listPart i g a := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  rw [e, hnvp, hnvp, show γ = (∑ a, AF.nv i a * g a) / N from hal g]
  field_simp
  ring

/-- **A2a**: for `g ∈ G` with `γ_i = α_i(g) ≠ 0`, `y = x_i − g_i/γ_i` lies on list `i` and satisfies (Y2) and
(Y3a) of `GraphPointAt` -/
theorem graphPoint_alg (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀)
    (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ)
    (hγ : ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a ≠ 0) :
    let y := graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a)
    y = listPart i y ∧ ∑ a, AF.nv i a * y a = 0 ∧ ∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0 := by
  intro y
  obtain ⟨hk, hn⟩ := graphPt_mem_potKer hDx AF hS hlog hsub i hg hγ
  refine ⟨graphPt_listPart _ _ _, hn, fun b => ?_⟩
  have hW := potKer_le_gaussSpace hk hn
  have h := congrArg (Dx b) hn
  rw [map_sum, map_zero] at h
  simp only [Derivation.leibniz, smul_eq_mul] at h
  rw [Finset.sum_add_distrib] at h
  have h3 : ∑ a, y a * Dx b (AF.nv i a) = 0 :=
    (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans (hW.2.2 b)
  rw [h3, add_zero] at h
  exact h

/-- polynomials of `ℂ[z,x]` lie in `N[x]` when `ℂ ⊆ N` and `z ∈ N` -/
theorem polyBar_mem_adjoin (N : Subfield 𝕂) (hNC : ∀ c : ℂ, algebraMap ℂ 𝕂 c ∈ N)
    (hNz : zBar m₁ m₂ m₃ ∈ N) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    polyBar f ∈ Algebra.adjoin N (Set.range (xBar : Idx m₁ m₂ m₃ → 𝕂)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have e : polyBar (C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = algebraMap ℂ 𝕂 c := by
      unfold polyBar
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact Subalgebra.algebraMap_mem _ (⟨_, hNC c⟩ : N)
  | add p q hp hq =>
    have e : polyBar (p + q) = polyBar p + polyBar q := by simp only [polyBar, map_add]
    rw [e]
    exact add_mem hp hq
  | mul_X p o hp =>
    have e : polyBar (p * X o) = polyBar p * polyBar (X o) := by simp only [polyBar, map_mul]
    rw [e]
    refine mul_mem hp ?_
    rcases o with _ | a
    · exact Subalgebra.algebraMap_mem _ (⟨_, hNz⟩ : N)
    · exact Algebra.subset_adjoin ⟨a, rfl⟩

/-- `K̄` is algebraic over `N[x]` when `ℂ ⊆ N` and `z ∈ N` -/
theorem isAlgebraic_adjoin_xBar (N : Subfield 𝕂) (hNC : ∀ c : ℂ, algebraMap ℂ 𝕂 c ∈ N)
    (hNz : zBar m₁ m₂ m₃ ∈ N) :
    Algebra.IsAlgebraic (Algebra.adjoin N (Set.range (xBar : Idx m₁ m₂ m₃ → 𝕂))) 𝕂 := by
  refine ⟨fun a => ?_⟩
  have ha : IsAlgebraic (Kzx m₁ m₂ m₃) a := Algebra.IsAlgebraic.isAlgebraic a
  let φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 :=
    (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp (algebraMap _ (Kzx m₁ m₂ m₃))
  have hφ : Function.Injective φ :=
    (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp (IsFractionRing.injective _ (Kzx m₁ m₂ m₃))
  have hφe : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) 𝕂 = φ :=
    IsScalarTower.algebraMap_eq _ (Kzx m₁ m₂ m₃) _
  obtain ⟨p, hp0, hpa⟩ :=
    (IsFractionRing.isAlgebraic_iff (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) 𝕂).2 ha
  have hP0 : p.map φ ≠ 0 := fun h => hp0 (Polynomial.map_injective φ hφ (by rw [h, Polynomial.map_zero]))
  have hPa : (p.map φ).eval a = 0 := by
    rw [← hφe, Polynomial.eval_map_algebraMap]
    exact hpa
  have hlift : p.map φ ∈ Polynomial.lifts
      (algebraMap (Algebra.adjoin N (Set.range (xBar : Idx m₁ m₂ m₃ → 𝕂))) 𝕂) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, polyBar_mem_adjoin N hNC hNz (p.coeff k)⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨q, fun h => hP0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.eval_map_algebraMap, hq]
  exact hPa

/-- **A2c**: (Y3b) from (Y3a) and the genericity of `y`: the `m_i − 1` coordinates `y_a` (`a` on list `i`,
`a ≠ e_i`) are algebraically independent over a subfield `N ⊇ ℂ(z)` of constants of the `∂_b` -/
theorem submersion_of_generic (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) (N : Subfield 𝕂)
    (hNC : ∀ c : ℂ, algebraMap ℂ 𝕂 c ∈ N) (hNz : zBar m₁ m₂ m₃ ∈ N) (hND : ∀ b, ∀ c ∈ N, Dx b c = 0)
    {y : Idx m₁ m₂ m₃ → 𝕂} (hyl : y = listPart i y) (hY3a : ∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0)
    (hgen : AlgebraicIndependent N fun a : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i} => y a) :
    ∀ u : Idx m₁ m₂ m₃ → 𝕂, u = listPart i u → ∑ a, AF.nv i a * u a = 0 →
      ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a := by
  classical
  intro u hul hun
  have halg := isAlgebraic_adjoin_xBar N hNC hNz
  obtain ⟨vv, hvv⟩ := GraphGenAlg.exists_dual_of_algebraicIndependent N Dx hND (fun a => xBar a)
    (fun b c => by rw [pd_x hDx]; exact if_congr eq_comm rfl rfl) halg _ hgen
  let v : Idx m₁ m₂ m₃ → 𝕂 := fun b => ∑ j : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i}, u j * vv j b
  refine ⟨v, ?_⟩
  have hJ : ∀ l : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i}, dDir Dx v (y l) = u l := by
    intro l
    unfold dDir
    calc ∑ b, v b * Dx b (y l) =
          ∑ j : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i}, u j * ∑ b, vv j b * Dx b (y l) := by
          simp only [v, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
      _ = u l := by
          simp [hvv]
  have hn0 : ∑ a, AF.nv i a * dDir Dx v (y a) = 0 := by
    unfold dDir
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    calc ∑ a, AF.nv i a * (v b * Dx b (y a)) = v b * ∑ a, AF.nv i a * Dx b (y a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [hY3a b, mul_zero]
  have hd : ∀ a, a ≠ AF.e i → dDir Dx v (y a) = u a := by
    intro a he
    by_cases hl : listOf a = i
    · exact hJ ⟨a, hl, he⟩
    · rw [eq_listPart_iff.1 hyl a hl, eq_listPart_iff.1 hul a hl]
      simp [dDir]
  intro a
  by_cases he : a = AF.e i
  · have hsum : ∑ a, AF.nv i a * (dDir Dx v (y a) - u a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hn0, hun, sub_zero]
    rw [Finset.sum_eq_single (AF.e i) (fun a _ ha => by rw [hd a ha, sub_self, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), AF.normed, one_mul] at hsum
    rw [he]
    exact sub_eq_zero.1 hsum
  · exact hd a he

/-- **A2c** with `N` the field of all constants of the `∂_b` -/
theorem submersion_of_generic_const (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3)
    {y : Idx m₁ m₂ m₃ → 𝕂} (hyl : y = listPart i y) (hY3a : ∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0)
    (hgen : AlgebraicIndependent (constField Dx Set.univ)
      fun a : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i} => y a) :
    ∀ u : Idx m₁ m₂ m₃ → 𝕂, u = listPart i u → ∑ a, AF.nv i a * u a = 0 →
      ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a := by
  classical
  refine submersion_of_generic hDx AF i (constField Dx Set.univ) (fun c v _ => ?_) (fun v _ => ?_)
    (fun b c hc => ?_) hyl hY3a hgen
  · exact Derivation.map_algebraMap _ c
  · rw [dirDer_apply]
    have hz : ∀ b, Dx b (zBar m₁ m₂ m₃) = 0 := fun b => by
      show Dx b (polyBar (X none)) = 0
      unfold polyBar
      rw [hDx b, pderiv_X_of_ne (Option.some_ne_none b).symm, map_zero, map_zero]
    simp [dDir, hz]
  · have h := hc (Pi.single b 1) (Set.mem_univ _)
    rw [dirDer_apply] at h
    simpa [dDir, Pi.single_apply] using h

/-- **`GraphPointAt` for `y = x_i − g_i/γ_i`** from the two chart inputs of A2b: (Y1) and the genericity of `y` -/
theorem graphPointAt_of_generic (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀)
    (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hsub : Submersive AF) (w : 𝕂) (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ)
    (hγ : ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a ≠ 0) (N : Subfield 𝕂)
    (hNC : ∀ c : ℂ, algebraMap ℂ 𝕂 c ∈ N) (hNz : zBar m₁ m₂ m₃ ∈ N) (hND : ∀ b, ∀ c ∈ N, Dx b c = 0)
    (hY1 : aeval (ptY w i (graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a)))
      (coverSubst Δ.card (S3.f i)) = 0)
    (hgen : AlgebraicIndependent N fun a : {a : Idx m₁ m₂ m₃ // listOf a = i ∧ a ≠ AF.e i} =>
      graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) a) :
    GraphPointAt S3 AF w i (graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a)) := by
  obtain ⟨h1, h2, h3⟩ := graphPoint_alg hDx AF hS hlog hsub i hg hγ
  exact ⟨h1, hY1, h2, h3, submersion_of_generic hDx AF i N hNC hNz hND h1 h3 hgen⟩

end Sep

end S45

end Circle
