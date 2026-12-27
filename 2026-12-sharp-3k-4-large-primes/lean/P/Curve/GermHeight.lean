import P.Curve.HeightBound
import P.Curve.Identity
import P.Poly.GenericRank

/-!
# L3 `GermHeight` proved

If the derivative of `φ` has rank `r` at `x₀ ∈ U`, a nonzero `r × r` minor of `dφ(x₀)` selects `r`
coordinates `s` with `π_s ∘ dφ(x₀)` surjective. No nonzero polynomial `a` in these coordinates vanishes on
`φ(U)`: if `a ∘ π_s ∘ φ ≡ 0` near `x₀`, expanding `a` at `π_s φ(x₀)` along `t ↦ x₀ + t v` shows that its
lowest homogeneous part vanishes at `dφ(x₀) v` for every `v` (only differentiability at `x₀` is used:
`lowest_eval_eq_zero`), hence everywhere. Then `HeightBound.height_le_of_indep` with L2 (the vanishing
ideal is prime). The hypothesis that the rank is at most `r` everywhere is not needed.
-/

open MvPolynomial Filter Topology

namespace CirclePlan.Curve

section Taylor

variable {ι : Type*}

/-- if `P(t u(t)) = 0` for small `t ≠ 0` and `u(t) → w`, the lowest homogeneous part of `P` vanishes at `w` -/
theorem lowest_eval_eq_zero (P : MvPolynomial ι ℂ) (m : ℕ) (hlow : ∀ j < m, homogeneousComponent j P = 0)
    (u : ℂ → ι → ℂ) (w : ι → ℂ) (hu : Tendsto u (𝓝[≠] 0) (𝓝 w))
    (hz : ∀ᶠ t in 𝓝[≠] (0 : ℂ), eval (t • u t) P = 0) : eval w (homogeneousComponent m P) = 0 := by
  set N := P.totalDegree
  let F : ℂ → ℂ := fun t => ∑ j ∈ Finset.range (N + 1),
    if m ≤ j then t ^ (j - m) * eval (u t) (homogeneousComponent j P) else 0
  have hF : ∀ t, eval (t • u t) P = t ^ m * F t := fun t => by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(homogeneousComponent_isHomogeneous j P).eval_smul]
    split_ifs with h
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    · rw [hlow j (by omega), map_zero, mul_zero, mul_zero]
  have hF0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = 0 := by
    filter_upwards [hz, self_mem_nhdsWithin] with t ht ht0
    rw [hF] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ ht0)
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (∑ j ∈ Finset.range (N + 1),
      if m ≤ j then (0 : ℂ) ^ (j - m) * eval w (homogeneousComponent j P) else 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    split_ifs
    · refine Tendsto.mul ?_ (((continuous_eval _).tendsto w).comp hu)
      exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow _).tendsto 0)
    · exact tendsto_const_nhds
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hF0))
  rw [Finset.sum_eq_single m] at h0
  · simpa using h0
  · intro j _ hj
    split_ifs with h
    · rw [zero_pow (by omega), zero_mul]
    · rfl
  · intro hm
    rw [homogeneousComponent_eq_zero _ _ (by simp at hm; omega), map_zero]
    simp

/-- translation `q(· + y)` -/
noncomputable def transl (y : ι → ℂ) (q : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  aeval (fun i => X i + C (y i)) q

theorem eval_transl (y h : ι → ℂ) (q : MvPolynomial ι ℂ) : eval h (transl y q) = eval (h + y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [transl, aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [transl, map_add, map_add, map_add, ← transl, ← transl, hp, hq]
  | mul_X p i hp =>
    rw [transl, map_mul, map_mul, map_mul, ← transl, hp, aeval_X, eval_X, map_add, eval_X, eval_C]
    rfl

/-- **first-order identity principle**: a polynomial vanishing on `g` near `x₀`, with `dg(x₀)` surjective,
is zero -/
theorem eq_zero_of_eventually_eval_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] (q : MvPolynomial ι ℂ) {g : E → ι → ℂ} {x₀ : E} {L : E →L[ℂ] ι → ℂ}
    (hg : HasFDerivAt g L x₀) (hL : Function.Surjective L) (hz : ∀ᶠ x in 𝓝 x₀, eval (g x) q = 0) :
    q = 0 := by
  by_contra hq
  set P := transl (g x₀) q
  have hP : P ≠ 0 := by
    intro h0; apply hq
    apply MvPolynomial.funext; intro z
    have := congrArg (eval (z - g x₀)) h0
    rw [eval_transl, sub_add_cancel, map_zero] at this
    rw [this, map_zero]
  have hex : ∃ j, homogeneousComponent j P ≠ 0 := by
    by_contra h; push Not at h; apply hP
    rw [← sum_homogeneousComponent P]; exact Finset.sum_eq_zero fun j _ => h j
  classical
  set m := Nat.find hex
  apply Nat.find_spec hex
  apply MvPolynomial.funext; intro w
  rw [map_zero]
  obtain ⟨v, rfl⟩ := hL w
  let c : ℂ → ι → ℂ := fun t => g (x₀ + t • v)
  have hline : HasDerivAt (fun t : ℂ => x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x₀
  have hc : HasDerivAt c (L v) 0 := by
    have hg' : HasFDerivAt g L ((fun t : ℂ => x₀ + t • v) 0) := by simpa using hg
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℂ => x₀ + t • v) (0 : ℂ) hg' hline
  refine lowest_eval_eq_zero P m (fun j hj => not_not.mp (Nat.find_min hex hj)) (slope c 0) (L v)
    hc.tendsto_slope ?_
  have hcont : Tendsto (fun t : ℂ => x₀ + t • v) (𝓝[≠] 0) (𝓝 x₀) := by
    have := hline.continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  filter_upwards [hcont.eventually hz, self_mem_nhdsWithin] with t ht ht0
  have hct : c 0 = g x₀ := by simp [c]
  rw [slope_def_module, sub_zero, smul_smul, mul_inv_cancel₀ ht0, one_smul, eval_transl,
    hct, sub_add_cancel]
  exact ht

end Taylor

section Coords

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {k : ℕ}

/-- `r = rank L` coordinates on which `L` is surjective -/
theorem exists_coords (L : (Fin k → ℂ) →ₗ[ℂ] σ → ℂ) :
    ∃ s : Finset σ, s.card = Module.finrank ℂ (LinearMap.range L) ∧
      Function.Surjective fun v (i : s) => L v i := by
  set A := LinearMap.toMatrix' L
  have hAL : A.mulVecLin = L := LinearMap.mulVecLin_toMatrix' L
  have hrank : A.rank = Module.finrank ℂ (LinearMap.range L) := by
    rw [← Matrix.finrank_range_mulVecLin, hAL]
  obtain ⟨r, c, hdet⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero A
  have hr : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext l; simp [hij]))
  refine ⟨Finset.univ.image r, by rw [Finset.card_image_of_injective _ hr, Finset.card_univ,
    Fintype.card_fin, hrank], ?_⟩
  set s := Finset.univ.image r
  let Ls : (Fin k → ℂ) →ₗ[ℂ] s → ℂ := (LinearMap.pi fun i : s => LinearMap.proj (i : σ)) ∘ₗ L
  change Function.Surjective Ls
  set B := LinearMap.toMatrix' Ls
  have hBL : B.mulVecLin = Ls := LinearMap.mulVecLin_toMatrix' Ls
  let r' : Fin A.rank → s := fun i => ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
  have hsub : B.submatrix r' c = A.submatrix r c := by
    ext i j; simp [B, A, Ls, r', LinearMap.toMatrix'_apply]
  have hle := CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero B r' c (by rw [hsub]; exact hdet)
  have hcard : Fintype.card s = A.rank := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hrankB : B.rank = Module.finrank ℂ (s → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact le_antisymm (hcard ▸ Matrix.rank_le_card_height B) (hcard ▸ hle)
  rw [← Matrix.finrank_range_mulVecLin, hBL] at hrankB
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq hrankB

end Coords

/-- the vanishing ideal of a holomorphic image has height at most `card σ − rank dφ(x₀)` (any `x₀ ∈ U`) -/
theorem height_vanishingIdeal_le {k : ℕ} {σ : Type} [Fintype σ] {U : Set (Fin k → ℂ)}
    {φ : (Fin k → ℂ) → σ → ℂ} {r : ℕ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : DifferentiableOn ℂ φ U) {x₀ : Fin k → ℂ} (hx₀ : x₀ ∈ U)
    (hr : Module.finrank ℂ (LinearMap.range (fderiv ℂ φ x₀ : (Fin k → ℂ) →ₗ[ℂ] σ → ℂ)) = r) :
    (vanishingIdeal ℂ (φ '' U) : Ideal (MvPolynomial σ ℂ)).height ≤ (Fintype.card σ - r : ℕ) := by
  classical
  have hprime : (vanishingIdeal ℂ (φ '' U) : Ideal (MvPolynomial σ ℂ)).IsPrime :=
    vanishingIdealPrime k σ U φ hU hUc ⟨x₀, hx₀⟩ hφ
  set L := fderiv ℂ φ x₀
  have hL : HasFDerivAt φ L x₀ := (hφ.differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
  obtain ⟨s, hs, hsurj⟩ := exists_coords (L : (Fin k → ℂ) →ₗ[ℂ] σ → ℂ)
  rw [hr] at hs
  have hcard : Fintype.card {i // i ∈ (s : Set σ)} = r := by
    rw [← hs]; convert Fintype.card_coe s
  refine le_of_le_of_eq (height_le_of_indep (s : Set σ) (vanishingIdeal ℂ (φ '' U)) fun a ha => ?_)
    (by rw [← hcard]; congr 2; convert rfl)
  let πs : (σ → ℂ) →L[ℂ] ({i // i ∈ (s : Set σ)} → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i : σ)
  refine eq_zero_of_eventually_eval_eq_zero a ((πs.hasFDerivAt).comp x₀ hL) ?_ ?_
  · intro w
    obtain ⟨v, hv⟩ := hsurj (fun i => w ⟨i.1, i.2⟩)
    exact ⟨v, funext fun i => congrFun hv ⟨i.1, i.2⟩⟩
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    have := (mem_vanishingIdeal_iff.mp ha) (φ x) ⟨x, hx, rfl⟩
    rw [aeval_rename] at this
    simpa [πs, Function.comp_def] using this

/-- **L3 (`GermHeight`) PROVED** (the bound on the rank elsewhere is not used) -/
theorem germHeight : GermHeight := fun _ _ _ _ _ _ hU hUc hφ ⟨_, hx₀, hr⟩ _ =>
  height_vanishingIdeal_le hU hUc hφ hx₀ hr

/-- **one irreducible equation** (the use in B3.8): if `dφ` has rank `card σ − 1` at a point of the connected
open `U` and some nonzero polynomial vanishes on `φ(U)`, the vanishing ideal is generated by one irreducible
polynomial (L2, L3 and mathlib's `UniqueFactorizationMonoid.isPrincipal_of_height_eq_one`, M9) -/
theorem exists_irreducible_vanishingIdeal {k : ℕ} {σ : Type} [Fintype σ] {U : Set (Fin k → ℂ)}
    {φ : (Fin k → ℂ) → σ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : DifferentiableOn ℂ φ U) {x₀ : Fin k → ℂ} (hx₀ : x₀ ∈ U)
    (hr : Module.finrank ℂ (LinearMap.range (fderiv ℂ φ x₀ : (Fin k → ℂ) →ₗ[ℂ] σ → ℂ)) + 1 =
      Fintype.card σ)
    {p : MvPolynomial σ ℂ} (hp0 : p ≠ 0) (hp : ∀ x ∈ U, eval (φ x) p = 0) :
    ∃ f : MvPolynomial σ ℂ, Irreducible f ∧ vanishingIdeal ℂ (φ '' U) = Ideal.span {f} := by
  set I : Ideal (MvPolynomial σ ℂ) := vanishingIdeal ℂ (φ '' U)
  have hprime : I.IsPrime := vanishingIdealPrime k σ U φ hU hUc ⟨x₀, hx₀⟩ hφ
  have hle := height_vanishingIdeal_le hU hUc hφ hx₀ rfl
  rw [← hr, Nat.add_sub_cancel_left] at hle
  have hpI : p ∈ I := by
    rw [mem_vanishingIdeal_iff]; rintro _ ⟨x, hx, rfl⟩; exact hp x hx
  have hne : I ≠ ⊥ := fun h => hp0 (by rw [h] at hpI; exact (Submodule.mem_bot _).mp hpI)
  have h0 : I.height ≠ 0 := fun h => hne (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h1 : I.height = 1 := by
    have : I.height ≤ 1 := by exact_mod_cast hle
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  obtain ⟨f, hf⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1).principal
  refine ⟨f, ?_, hf⟩
  have hf0 : f ≠ 0 := fun h => hne (by rw [hf, h]; exact Submodule.span_singleton_eq_bot.mpr rfl)
  have hsp : (Ideal.span {f} : Ideal (MvPolynomial σ ℂ)).IsPrime := by
    have : I = Ideal.span {f} := hf
    rw [← this]; exact hprime
  exact ((Ideal.span_singleton_prime hf0).mp hsp).irreducible

end CirclePlan.Curve
