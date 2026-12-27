import P.S45.BranchLibQBase
import P.S45.BranchLibQFocalLocal

/-!
# The tangent space of the graph and the derivative condition (B3.2(i), B3.4)

w2-a6.tex Lemma `w2-normal`(a) and Lemma `w2-product` ("Separation"). `p(t, v)` is a holomorphic function with
`rank L_t(v + t e(p(t,v))) = 2k` on `E` near `(0, v₁)`.

* `normalData_at`: at such points with `t ≠ 0` (and nonvanishing determinants, which hold near `t = 0`) the
  lifted representatives are normal data: the kernel of the normal map is the tangent space of the graph,
  spanned by `δ + t e(∂_δ p)`, `δ ∈ E`, on which `τ(·, K, K) = 0` (differentiate `L_t(y) k = 0`);
* `deriv_zero_of_line`: if `τ(w, νd, νe_i) = 0` for `d ∈ E_i` and all `w ∈ U`, then `∂_d p_j = 0` for `j ≠ i`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

theorem hasDerivAt_bilin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) {a b : ℂ → V} {a' b' : V} {s : ℂ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun h => B (a h) (b h)) (B a' (b s) + B (a s) b') s := by
  let L : V →L[ℂ] V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (V →L[ℂ] ℂ)).toLinearMap ∘ₗ B)
  have h1 : HasDerivAt (fun h => L (a h)) (L a') s := L.hasFDerivAt.comp_hasDerivAt s ha
  exact h1.clm_apply hb

/-- the lifted representatives -/
def uz (J : Finset (Idx m₁ m₂ m₃)) (p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Fin 3 → Idx m₁ m₂ m₃ → ℂ :=
  fun l => kv T hn J z (p z) (Pi.single (rep hn l) 1)

variable {J : Finset (Idx m₁ m₂ m₃)} {p : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ}
  {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)}

theorem nrm_eOf {τ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ}
    (u : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (c : Fin 3 → ℂ) : nrm τ u (eOf c) =
    c 0 • nrm τ u (eVec 0) + c 1 • nrm τ u (eVec 1) + c 2 • nrm τ u (eVec 2) := by
  rw [eOf, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul]

/-- independence from a nonzero `det3` -/
theorem eq_zero_of_det3 {a b c : Fin 3 → ℂ} (h : det3 a b c ≠ 0) {x : Fin 3 → ℂ}
    (hx : x 0 • a + x 1 • b + x 2 • c = 0) : x = 0 := by
  have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h2 := congrFun hx 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2
  have e0 : x 0 * det3 a b c = 0 := by
    rw [det3]; linear_combination (b 1 * c 2 - b 2 * c 1) * h0 + (b 2 * c 0 - b 0 * c 2) * h1 +
      (b 0 * c 1 - b 1 * c 0) * h2
  have e1 : x 1 * det3 a b c = 0 := by
    rw [det3]; linear_combination (c 1 * a 2 - c 2 * a 1) * h0 + (c 2 * a 0 - c 0 * a 2) * h1 +
      (c 0 * a 1 - c 1 * a 0) * h2
  have e2 : x 2 * det3 a b c = 0 := by
    rw [det3]; linear_combination (a 1 * b 2 - a 2 * b 1) * h0 + (a 2 * b 0 - a 0 * b 2) * h1 +
      (a 0 * b 1 - a 1 * b 0) * h2
  funext l
  fin_cases l
  · exact (mul_eq_zero.1 e0).resolve_right h
  · exact (mul_eq_zero.1 e1).resolve_right h
  · exact (mul_eq_zero.1 e2).resolve_right h

/-- **tangent vectors of the graph kill `K × K`** -/
theorem tangent_kills (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (ht : z.1 ≠ 0)
    (hp : DifferentiableAt ℂ p z) (hδ : ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det ≠ 0)
    (hr : ∀ᶠ z' in 𝓝 z, z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z'.1 (z'.2 + z'.1 • eOf (p z'))).rank = J.card ∧
        ((Mt T hn z' (p z')).submatrix (jv J) (jv J)).det ≠ 0)
    {d : Idx m₁ m₂ m₃ → ℂ} (hd : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    {k k' : Idx m₁ m₂ m₃ → ℂ} (hk : tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) k = 0)
    (hk' : tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) k' = 0) :
    tri (T.tauExp z.1) (d + z.1 • eOf (fderiv ℂ (fun w => p (z.1, w)) z.2 d)) k k' = 0 := by
  have hA := alt3_tauExp T z.1
  obtain ⟨e, rfl⟩ := exists_kv T hn hz ht hδ hk
  obtain ⟨t, v⟩ := z
  dsimp only at hz ht hk hk' ⊢
  set Dp := fderiv ℂ (fun w => p (t, w)) v
  -- the line `v + h d`
  have hline : HasDerivAt (fun h : ℂ => v + h • d) d 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add v
    rw [one_smul] at h; exact h
  have hline2 : HasDerivAt (fun h : ℂ => (t, v + h • d)) ((0 : ℂ), d) 0 := (hasDerivAt_const _ _).prodMk hline
  have h0 : (t, v + (0 : ℂ) • d) = (t, v) := by rw [zero_smul, add_zero]
  have hpv : DifferentiableAt ℂ (fun w => p (t, w)) v :=
    DifferentiableAt.comp (g := p) (f := fun w => (t, w)) v hp
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hpl : HasDerivAt (fun h : ℂ => p (t, v + h • d)) (Dp d) 0 := by
    have h1 : HasFDerivAt (fun w => p (t, w)) Dp (v + (0 : ℂ) • d) := by
      rw [zero_smul, add_zero]; exact hpv.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) hline
  -- `y` along the line
  have hy : HasDerivAt (fun h : ℂ => v + h • d + t • eOf (p (t, v + h • d))) (d + t • eOf (Dp d)) 0 := by
    have h1 : HasDerivAt (fun h : ℂ => (eOf (p (t, v + h • d)) : Idx m₁ m₂ m₃ → ℂ)) (eOf (Dp d)) 0 := by
      let L : (Fin 3 → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) := LinearMap.toContinuousLinearMap eOfL
      exact L.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hpl
    exact hline.add (h1.const_smul t)
  -- `k` along the line
  obtain ⟨kd, hkd⟩ : ∃ kd, HasDerivAt (fun h : ℂ => kv T hn J (t, v + h • d) (p (t, v + h • d)) e) kd 0 := by
    have h1 : DifferentiableAt ℂ (fun h : ℂ => ((t, v + h • d), p (t, v + h • d))) 0 :=
      hline2.differentiableAt.prodMk hpl.differentiableAt
    have h2 := (contDiffAt_kv T hn J 1 e ((t, v + (0 : ℂ) • d), p (t, v + (0 : ℂ) • d))).differentiableAt one_ne_zero
    have h3 := (DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) =>
      kv T hn J x.1 x.2 e) (0 : ℂ) h2 h1).hasDerivAt
    exact ⟨_, h3⟩
  -- the product vanishes identically near `0`
  have hφ := hasDerivAt_bilin (((tri (T.tauExp t)).flip.compr₂ LinearMap.id |>.flip).compr₂
    (LinearMap.applyₗ k')) hy hkd
  have hzero : (fun h : ℂ => tri (T.tauExp t) (v + h • d + t • eOf (p (t, v + h • d)))
      (kv T hn J (t, v + h • d) (p (t, v + h • d)) e) k') =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : ContinuousAt (fun h : ℂ => (t, v + h • d)) 0 := hline2.continuousAt
    have hr' : ∀ᶠ z' in 𝓝 (t, v + (0 : ℂ) • d), z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z'.1 (z'.2 + z'.1 • eOf (p z'))).rank = J.card ∧
        ((Mt T hn z' (p z')).submatrix (jv J) (jv J)).det ≠ 0 := by rw [h0]; exact hr
    filter_upwards [hc.eventually hr'] with h hh
    have hE : v + h • d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Submodule.add_mem _ hz (Submodule.smul_mem _ _ hd)
    obtain ⟨h1, h2⟩ := hh ht hE
    have := kv_ker T hn (z := (t, v + h • d)) hE ht h1 h2 e
    dsimp only at this
    rw [this]; rfl
  have hder := hφ.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  simp only [zero_smul, add_zero] at hder
  have h3 : tri (T.tauExp t) (v + t • eOf (p (t, v))) kd k' = 0 := by
    rw [hA.h23, hk']; simp
  have h4 : tri (T.tauExp t) (d + t • eOf (Dp d)) (kv T hn J (t, v) (p (t, v)) e) k' +
      tri (T.tauExp t) (v + t • eOf (p (t, v))) kd k' = 0 := hder
  rwa [h3, add_zero] at h4

/-- **normal data on the graph** (Lemma `w2-normal`(a),(b)) -/
theorem normalData_at (hz : z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (ht : z.1 ≠ 0)
    (hp : DifferentiableAt ℂ p z) (hδ : ((Mt T hn z (p z)).submatrix (jv J) (jv J)).det ≠ 0)
    (hr : ∀ᶠ z' in 𝓝 z, z'.1 ≠ 0 → z'.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z'.1 (z'.2 + z'.1 • eOf (p z'))).rank = J.card ∧
        ((Mt T hn z' (p z')).submatrix (jv J) (jv J)).det ≠ 0)
    (hvol : tri (T.tauExp z.1) (uz T hn J p z 0) (uz T hn J p z 1) (uz T hn J p z 2) ≠ 0)
    (h3 : det3 (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 0))
      (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 1)) (nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eVec 2)) ≠ 0) :
    NormalData (tri (T.tauExp z.1)) (z.2 + z.1 • eOf (p z)) (uz T hn J p z) ∧
      ∀ d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), nrm (tri (T.tauExp z.1)) (uz T hn J p z)
        (d + z.1 • eOf (fderiv ℂ (fun w => p (z.1, w)) z.2 d)) = 0 := by
  have hrz := (hr.self_of_nhds ht hz).1
  have hker : ∀ l, tri (T.tauExp z.1) (z.2 + z.1 • eOf (p z)) (uz T hn J p z l) = 0 := fun l =>
    kv_ker T hn hz ht hrz hδ _
  have htan : ∀ d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), nrm (tri (T.tauExp z.1)) (uz T hn J p z)
        (d + z.1 • eOf (fderiv ℂ (fun w => p (z.1, w)) z.2 d)) = 0 := by
    intro d hd
    funext l
    fin_cases l
    · exact tangent_kills T hn hz ht hp hδ hr hd (hker 1) (hker 2)
    · exact tangent_kills T hn hz ht hp hδ hr hd (hker 2) (hker 0)
    · exact tangent_kills T hn hz ht hp hδ hr hd (hker 0) (hker 1)
  refine ⟨⟨alt3_tauExp T z.1, hker, hvol, fun d hNd k k' hk hk' => ?_⟩, htan⟩
  set Dp := fderiv ℂ (fun w => p (z.1, w)) z.2
  set s : Fin 3 → ℂ := z.1⁻¹ • fun l => listSum l d
  have hdE := piE_mem hn d
  have hd : d = piE d + z.1 • eOf s := eq_piE_add ht d
  have h1 := htan (piE d) hdE
  have h2 : nrm (tri (T.tauExp z.1)) (uz T hn J p z) (eOf (s - Dp (piE d))) = 0 := by
    have e : d - (piE d + z.1 • eOf (Dp (piE d))) = z.1 • eOf (s - Dp (piE d)) := by
      have : (eOf (s - Dp (piE d)) : Idx m₁ m₂ m₃ → ℂ) = eOf s - eOf (Dp (piE d)) :=
        map_sub (eOfL : (Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) _ _
      rw [this, smul_sub]
      conv_lhs => rw [hd]
      have hpi : piE (piE d + z.1 • eOf s) = piE d := by rw [← hd]
      rw [hpi]; abel
    have h4 := congrArg (nrm (tri (T.tauExp z.1)) (uz T hn J p z)) e
    rw [map_sub, hNd, h1, sub_zero, map_smul] at h4
    exact (smul_eq_zero.1 h4.symm).resolve_left ht
  rw [nrm_eOf] at h2
  have h5 := eq_zero_of_det3 h3 h2
  have hs : s = Dp (piE d) := sub_eq_zero.1 h5
  rw [hd, hs]
  exact tangent_kills T hn hz ht hp hδ hr hdE hk hk'

/-- **separation at one point**: `ν(D_i)` a line forces `∂_d p_j = 0` -/
theorem deriv_zero_of_line {τ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ}
    {y : Idx m₁ m₂ m₃ → ℂ} {u : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (D : NormalData τ y u) {t : ℂ} (ht : t ≠ 0)
    (h3 : det3 (nrm τ u (eVec 0)) (nrm τ u (eVec 1)) (nrm τ u (eVec 2)) ≠ 0) {i j : Fin 3} (hij : j ≠ i)
    {d : Idx m₁ m₂ m₃ → ℂ} {s : Fin 3 → ℂ} (htan : nrm τ u (d + t • eOf s) = 0)
    (hline : ∀ a₀, τ (uComb u a₀) (D.nu d) (D.nu (eVec i)) = 0) : s j = 0 := by
  have h1 : ∀ a₀, det3 a₀ (nrm τ u d) (nrm τ u (eVec i)) = 0 := fun a₀ => by
    have h := hline a₀
    rw [NormalData.nu, NormalData.nu, D.tau_uComb] at h
    have h2 := (mul_eq_zero.1 h).resolve_left D.vol
    have h4 : det3 a₀ ((τ (u 0) (u 1) (u 2))⁻¹ • nrm τ u d) ((τ (u 0) (u 1) (u 2))⁻¹ • nrm τ u (eVec i)) =
        ((τ (u 0) (u 1) (u 2))⁻¹ * (τ (u 0) (u 1) (u 2))⁻¹) * det3 a₀ (nrm τ u d) (nrm τ u (eVec i)) := by
      simp only [det3, Pi.smul_apply, smul_eq_mul]; ring
    rw [h4] at h2
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (inv_ne_zero D.vol) (inv_ne_zero D.vol))
  have hNd : nrm τ u d = -(t • (s 0 • nrm τ u (eVec 0) + s 1 • nrm τ u (eVec 1) + s 2 • nrm τ u (eVec 2))) := by
    rw [map_add, map_smul, nrm_eOf] at htan
    exact eq_neg_of_add_eq_zero_left htan
  set a := nrm τ u (eVec 0 : Idx m₁ m₂ m₃ → ℂ)
  set b := nrm τ u (eVec 1 : Idx m₁ m₂ m₃ → ℂ)
  set c := nrm τ u (eVec 2 : Idx m₁ m₂ m₃ → ℂ)
  have key : t * s j * det3 a b c = 0 := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · have h := h1 c
      rw [hNd] at h
      simp only [det3, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
      show t * s 1 * _ = 0
      change c 0 * (_ * a 2 - _ * a 1) + c 1 * (_ * a 0 - _ * a 2) + c 2 * (_ * a 1 - _ * a 0) = 0 at h
      linear_combination h
    · have h := h1 b
      rw [hNd] at h
      simp only [det3, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
      show t * s 2 * _ = 0
      change b 0 * (_ * a 2 - _ * a 1) + b 1 * (_ * a 0 - _ * a 2) + b 2 * (_ * a 1 - _ * a 0) = 0 at h
      linear_combination -h
    · have h := h1 c
      rw [hNd] at h
      simp only [det3, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
      show t * s 0 * _ = 0
      change c 0 * (_ * b 2 - _ * b 1) + c 1 * (_ * b 0 - _ * b 2) + c 2 * (_ * b 1 - _ * b 0) = 0 at h
      linear_combination -h
    · have h := h1 a
      rw [hNd] at h
      simp only [det3, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
      show t * s 2 * _ = 0
      change a 0 * (_ * b 2 - _ * b 1) + a 1 * (_ * b 0 - _ * b 2) + a 2 * (_ * b 1 - _ * b 0) = 0 at h
      linear_combination h
    · have h := h1 b
      rw [hNd] at h
      simp only [det3, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
      show t * s 0 * _ = 0
      change b 0 * (_ * c 2 - _ * c 1) + b 1 * (_ * c 0 - _ * c 2) + b 2 * (_ * c 1 - _ * c 0) = 0 at h
      linear_combination h
    · have h := h1 a
      rw [hNd] at h
      simp only [det3, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
      show t * s 1 * _ = 0
      change a 0 * (_ * c 2 - _ * c 1) + a 1 * (_ * c 0 - _ * c 2) + a 2 * (_ * c 1 - _ * c 0) = 0 at h
      linear_combination -h
  exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right h3)).resolve_left ht

end S3Q
