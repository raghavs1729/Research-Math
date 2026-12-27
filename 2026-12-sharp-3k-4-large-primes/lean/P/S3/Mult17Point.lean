import P.S3.Mult17Orbit
import P.S3.Mult17Spec

/-!
# S3/Mult17Point — B3.17(b) from pointwise statements at generic complex points near the graph

Route (no orbits, no Galois action, no germ field): fix a separating `h₀ ∈ H` and put
`P(ε) = f_l(z, h₀ + εx) ∈ 𝕂[ε]` (`linePoly`), `μ = −λ_{sℓ}(h₀) ∈ K̄`, `Q = minpoly_𝕂 μ` (irreducible, separable).
* Over `K̄`, `P = f_l(z,x) ∏_u (ε + λ_u(h₀))^{m_u}` (`linePoly_map_eq`) with distinct roots, so `mult_μ P = m_{l,sℓ}`;
  over `𝕂`, `P = Q^e W` with `Q ∤ W` (so `IsCoprime Q W`), whence `mult_μ P = e`: `m_{l,sℓ} = e` (`mult_eq_e`).
* `specTransfer1`: off a nonzero polynomial `D`, every root of the specialized `Q_p` has multiplicity `e` in `P_p`.
* The named input `GraphPointwise` gives a nonempty open set `U` of points and a value `ℓv(p)` with (i) `−ℓv(p)` a root of
  `Q_p` (B3.16 at points: the analytic graph eigenform value `ℓ_p(h₀(p))` is a specialization of `λ_{sℓ}(h₀)`) and
  (ii) `−ℓv(p)` a simple root of `P_p` (the source's (V), (D) at the point `p = (z, y + w)`, l.1017–1022). A point of
  `U` off `D` gives `e = 1`.
-/

open Circle S3.O15 Polynomial

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- a nonzero polynomial does not vanish on a nonempty open set -/
theorem exists_eval_ne_zero_of_open {ι : Type*} [Fintype ι] (D : MvPolynomial ι ℂ) (hD : D ≠ 0)
    (U : Set (ι → ℂ)) (hU : IsOpen U) (hne : U.Nonempty) : ∃ p ∈ U, MvPolynomial.eval p D ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  by_contra h
  push Not at h
  apply hD
  have := MvPolynomial.funext_set (p := D) (q := 0) (fun i => Metric.ball (p₀ i) ε)
    (fun i => infinite_of_mem_nhds (p₀ i) (Metric.ball_mem_nhds _ hε)) (fun x hx => by
      rw [map_zero]
      refine h x (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      exact fun i => hx i (Set.mem_univ i))
  exact this

/-- the line polynomial over `K̄` -/
theorem linePoly_map_eq (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3)
    {h₀ : Idx m₁ m₂ m₃ → K} (hh₀ : h₀ ∈ Hgen MM.T) :
    (linePoly (S3.f l) h₀).map (algebraMap K Kb) =
      C (polyBar (S3.f l)) * ∏ u, (X - C (-(ED.lam u (toBar h₀)))) ^ mult l u := by
  have hx : (xK : Idx m₁ m₂ m₃ → K) ∈ Hgen MM.T := S45.x_mem_Hgen' MM.T
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono (s := Set.range (algebraMap K Kb)) ?_
    (Set.infinite_range_of_injective (algebraMap K Kb).injective)
  rintro _ ⟨ε, rfl⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_map, Polynomial.eval₂_at_apply, linePoly_eval,
    hprod l _ ((Hgen MM.T).add_mem hh₀ ((Hgen MM.T).smul_mem ε hx)), eval_mul, eval_C, eval_prod, eval_pow,
    eval_sub, eval_X, sub_neg_eq_add]
  refine congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
  rw [lam_add_smul, show ED.lam u (toBar xK) = 1 from lamK_x ED u, mul_one, add_comm]

/-- **`m_{l,sℓ}` is the multiplicity of the minimal polynomial of `−λ_{sℓ}(h₀)` in `P`** -/
theorem mult_eq_e (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Orb.ProjEqProduct MM S3 ED mult) (l : Fin 3) (sℓ : Fin ED.n)
    {h₀ : Idx m₁ m₂ m₃ → K} (hh₀ : h₀ ∈ Hgen MM.T)
    (hsep : ∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) :
    ∃ (e : ℕ) (W : K[X]), linePoly (S3.f l) h₀ = C 1 * minpoly K (-(ED.lam sℓ (toBar h₀))) ^ e * W ∧
      W ≠ 0 ∧ IsCoprime (minpoly K (-(ED.lam sℓ (toBar h₀)))) W ∧ mult l sℓ = e := by
  classical
  have hmap := linePoly_map_eq MM S3 ED mult hprod l hh₀
  set μ : Kb := -(ED.lam sℓ (toBar h₀))
  set P := linePoly (S3.f l) h₀
  have hint : IsIntegral K μ := Algebra.IsIntegral.isIntegral μ
  have hirr := minpoly.irreducible hint
  have hc : polyBar (S3.f l) ≠ 0 := polyBar_ne_zero (S3.hf l).2.1.ne_zero
  have hprod0 : ∏ u, (X - C (-(ED.lam u (toBar h₀)))) ^ mult l u ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at hmap
    exact mul_ne_zero (C_ne_zero.2 hc) hprod0 hmap.symm
  have hF := finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hirr) (minpoly.monic hint) hP0
  obtain ⟨W, hW, hndvd⟩ := hF.exists_eq_pow_mul_and_not_dvd
  have hcop : IsCoprime (minpoly K μ) W := (hirr.isCoprime_or_dvd W).resolve_right hndvd
  have hW0 : W ≠ 0 := by rintro rfl; rw [mul_zero] at hW; exact hP0 hW
  refine ⟨multiplicity (minpoly K μ) P, W, by rw [C_1, one_mul]; exact hW, hW0, hcop, ?_⟩
  -- multiplicity of `μ` in `P` over `K̄`, computed twice
  have hinj : Function.Injective fun u => -(ED.lam u (toBar h₀)) := fun u v huv => by
    by_contra hne; exact hsep u v hne (neg_inj.1 huv)
  have e1 : (P.map (algebraMap K Kb)).rootMultiplicity μ = mult l sℓ := by
    rw [hmap, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hc) hprod0), rootMultiplicity_C, zero_add]
    exact rootMult_prod (fun u => -(ED.lam u (toBar h₀))) hinj (mult l) sℓ
  have hQm : (minpoly K μ).map (algebraMap K Kb) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hWm : W.map (algebraMap K Kb) ≠ 0 := Polynomial.map_ne_zero hW0
  have hsepQ : ((minpoly K μ).map (algebraMap K Kb)).Separable := (hirr.separable).map
  have hrootQ : ((minpoly K μ).map (algebraMap K Kb)).IsRoot μ := by
    rw [IsRoot, eval_map_algebraMap, minpoly.aeval]
  have hQ1 : ((minpoly K μ).map (algebraMap K Kb)).rootMultiplicity μ = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hsepQ μ) ((rootMultiplicity_pos hQm).2 hrootQ)
  have hW1 : (W.map (algebraMap K Kb)).rootMultiplicity μ = 0 := by
    apply rootMultiplicity_eq_zero
    intro hWr
    obtain ⟨a, b, hab⟩ := hcop.map (Polynomial.mapRingHom (algebraMap K Kb))
    have := congrArg (Polynomial.eval μ) hab
    simp only [Polynomial.coe_mapRingHom, eval_add, eval_mul, eval_one] at this
    rw [hrootQ.eq_zero, hWr.eq_zero] at this
    simp at this
  have e2 : (P.map (algebraMap K Kb)).rootMultiplicity μ = multiplicity (minpoly K μ) P := by
    conv_lhs => rw [hW]
    rw [Polynomial.map_mul, Polynomial.map_pow,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hQm) hWm), hW1, add_zero,
      ← count_roots, roots_pow, Multiset.count_nsmul, count_roots, hQ1, mul_one]
  rw [← e1, e2]

/-- **named input (pointwise form of B3.16 and of the source's (V), (D); w2-a6.tex l.983–1007, 1017–1022)**: for the
graph eigenform `sℓ` and each list there are a separating `h₀ ∈ H`, a nonempty open set `U` of points `p = (z, x)` (the
points `x = y + w` near the graph) and values `ℓv(p)` (the analytic graph eigenform at `h₀(p)`) with (i) `−ℓv(p)` a root
of the specialization of `minpoly_𝕂(−λ_{sℓ}(h₀))`, (ii) `−ℓv(p)` a simple root of `ε ↦ f_l(z, h₀(p) + εx)` -/
def GraphPointwise : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → ∀ l : Fin 3,
      ∃ h₀ ∈ Hgen MM.T, (∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) ∧
        ∃ (U : Set (ZX m₁ m₂ m₃ → ℂ)) (ℓv : (ZX m₁ m₂ m₃ → ℂ) → ℂ), IsOpen U ∧ U.Nonempty ∧
          (∀ p ∈ U, ∀ Qp, PolyAt p (minpoly (Kzx m₁ m₂ m₃) (-(ED.lam sℓ (toBar h₀)))) Qp → Qp.IsRoot (-ℓv p)) ∧
          (∀ p ∈ U, ∀ Pp, PolyAt p (linePoly (S3.f l) h₀) Pp → Pp.rootMultiplicity (-ℓv p) = 1)

theorem graphMultOne_of_pointwise (h : GraphPointwise) : GraphMultOne := by
  intro m₁ m₂ m₃ MM S3 ED hd sℓ hsℓ mult hprod l
  obtain ⟨h₀, hh₀, hsep, U, ℓv, hU, hUne, hi, hii⟩ := h MM S3 ED hd sℓ hsℓ l
  obtain ⟨e, W, hP, hW0, hcop, he⟩ := mult_eq_e MM S3 ED mult hprod l sℓ hh₀ hsep
  have hint : IsIntegral (Kzx m₁ m₂ m₃) (-(ED.lam sℓ (toBar h₀))) := Algebra.IsIntegral.isIntegral _
  obtain ⟨D, hD, hDp⟩ := specTransfer1 (σ := ZX m₁ m₂ m₃) _ _ W 1 e hP one_ne_zero (minpoly.ne_zero hint) hW0
    ((minpoly.irreducible hint).separable) hcop
  obtain ⟨p, hpU, hpD⟩ := exists_eval_ne_zero_of_open D hD U hU hUne
  obtain ⟨Pp, Qp, hPp, hQp, -, hmult⟩ := hDp p hpD
  rw [he, ← hmult (-ℓv p) (hi p hpU Qp hQp), hii p hpU Pp hPp]

/-- **B3.17(b)** in the consumer form of `S3.O15.activeOrbitInputD_of` (`hM`), from `GraphPointwise` -/
theorem multOneDelta_of_pointwise (h : GraphPointwise) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  multOneDelta_of (graphMultOne_of_pointwise h)

end S3.M17
