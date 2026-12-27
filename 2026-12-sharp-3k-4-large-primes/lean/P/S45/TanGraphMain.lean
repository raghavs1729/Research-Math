import P.S45.TanGraphBridge
import P.S45.TanGraphZero
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# S45/TanGraphMain — **`TangentGraphInput` (B4.7 (a)) from the named inputs**

Source: w2-a7.tex l.533–546 (`lem:w2-tangdiv` (a) and its proof). Main result:
`tangentGraphInput_of hU hstrip hChart hZ MM S3 ED Δ hb4 hΔ : TangentGraphInput MM S3 ED Δ`, for every positive
active orbit `Δ` (the statement is false without `IsPositiveActive`: for `Δ = ∅` the hypothesis `Tangent` is
empty and `S3.f 0` vanishes on the graph; every consumer supplies `IsPositiveActive`).

Proof (the source's chart, with Hartogs replaced by `ZeroSetDense`). Suppose `D` vanishes at every graph point.
Let `Ψ(b, c) = X b + Σ c_j W_j b` be the chart of `ChartGInput`, `U = B × ball(0, r)`, and `S, E` the bridge
(`tangent_bridge`): `S` closed, containing the values of rational sections of `G`, `E` prime to `D`, and the
bound `|d_xD(w)| ≤ M ‖w‖ |D(x)|` for `S x w` near points with `E ≠ 0`.
1. `S (Ψ u) (W_j u)` on all of `U` (`S` closed; it holds off `{F ∘ Ψ = 0}`, which has empty interior as `Ψ` is
   open).
2. At `u ∈ U` with `D(Ψ u) = 0 ≠ E(Ψ u)`: `q(s) = D(Ψ u + s W_j)` is a polynomial with `q(0) = 0` and
   `|q'| ≤ M' |q|` near `0`, so `q = 0` (`eq_zero_of_deriv_bound`): the whole `c_j`-line lies in `{D = 0}`.
3. At every `u ∈ U` with `D(Ψ u) = 0`: the same, by `ZeroSetDense` (points with `E ≠ 0` are dense in
   `{D = 0}`), openness of `Ψ` and continuity.
4. Starting from the graph (`c = 0`) and moving along `c₁`, `c₂`, `c₃`: `D ∘ Ψ = 0` on `U`; `Ψ(U)` contains an
   open set, so `D = 0`, against irreducibility.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## polynomials -/

/-- a polynomial over `ℂ` vanishing on a nonempty open set is zero -/
theorem eq_zero_of_open {σ : Type*} [Fintype σ] {V : Set (σ → ℂ)} (hV : IsOpen V) (hne : V.Nonempty)
    {f : MvPolynomial σ ℂ} (h : ∀ y ∈ V, eval y f = 0) : f = 0 := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV y₀ hy₀
  refine funext_set (fun i => Metric.ball (y₀ i) ε) (fun i => ?_) fun y hy => ?_
  · exact infinite_of_mem_nhds (y₀ i) (Metric.ball_mem_nhds _ hε)
  · rw [map_zero]
    refine h y (hb ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => hy i (Set.mem_univ i)

/-- `D` along the line `s ↦ x + s w` -/
def linePoly {σ : Type*} (x w : σ → ℂ) (f : MvPolynomial σ ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun o => Polynomial.C (x o) + Polynomial.X * Polynomial.C (w o)) f

theorem eval_linePoly {σ : Type*} (x w : σ → ℂ) (f : MvPolynomial σ ℂ) (s : ℂ) :
    (linePoly x w f).eval s = eval (x + s • w) f := by
  unfold linePoly
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- chain rule for a ring map `ℂ[X_σ] → ℂ[s]` fixing constants, from the variables -/
theorem derivative_comp' {σ : Type*} [Fintype σ] (φ : MvPolynomial σ ℂ →+* Polynomial ℂ) (w : σ → ℂ)
    (hC : ∀ c : ℂ, Polynomial.derivative (φ (C c)) = 0)
    (hX : ∀ o, Polynomial.derivative (φ (X o)) = ∑ a, φ (pderiv a (X o)) * Polynomial.C (w a))
    (f : MvPolynomial σ ℂ) :
    Polynomial.derivative (φ f) = ∑ a, φ (pderiv a f) * Polynomial.C (w a) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [hC]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq, add_mul,
      Finset.sum_add_distrib]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, hX]
    have e1 : ∀ a, pderiv a (p * X o) = pderiv a p * X o + p * pderiv a (X o) :=
      fun a => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    simp only [e1, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem derivative_linePoly {σ : Type*} [Fintype σ] [DecidableEq σ] (x w : σ → ℂ) (f : MvPolynomial σ ℂ) :
    Polynomial.derivative (linePoly x w f) =
      ∑ o, linePoly x w (pderiv o f) * Polynomial.C (w o) := by
  unfold linePoly
  refine derivative_comp' (MvPolynomial.aeval _).toRingHom w (fun c => by simp) (fun o => ?_) f
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Polynomial.derivative_add,
    Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X, zero_add, one_mul,
    mul_zero, add_zero, pderiv_X]
  rw [Finset.sum_eq_single o]
  · simp
  · intro a _ hao
    rw [Pi.single_eq_of_ne (Ne.symm hao)]; simp
  · simp

/-- **a first-order inequality at a root forces `q = 0`** -/
theorem eq_zero_of_deriv_bound {q : Polynomial ℂ} (h0 : q.eval 0 = 0) {δ M : ℝ} (hδ : 0 < δ)
    (hb : ∀ s : ℂ, ‖s‖ < δ → ‖(Polynomial.derivative q).eval s‖ ≤ M * ‖q.eval s‖) : q = 0 := by
  by_contra hne
  obtain ⟨g, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hne 0
  set k := q.rootMultiplicity 0
  have hk : 0 < k := (Polynomial.rootMultiplicity_pos hne).2 (by simpa [Polynomial.IsRoot] using h0)
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [map_zero, sub_zero] at hq hnd
  have hg0 : g.eval 0 ≠ 0 := by
    intro h; apply hnd; rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h
  rw [hj] at hq
  have hd : Polynomial.derivative q =
      Polynomial.X ^ j * (Polynomial.C ((j : ℂ) + 1) * g + Polynomial.X * Polynomial.derivative g) := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, Polynomial.C_1, pow_succ]
    ring
  -- the continuous function `φ(s) = ‖(j+1) g(s) + s g'(s)‖ - M ‖s‖ ‖g(s)‖`, positive at `0`
  set φ : ℂ → ℝ := fun s => ‖((j : ℂ) + 1) * g.eval s + s * (Polynomial.derivative g).eval s‖ -
    M * ‖s‖ * ‖g.eval s‖ with hφ
  have hφc : Continuous φ := by
    simp only [hφ]; fun_prop
  have hφ0 : 0 < φ 0 := by
    simp only [hφ, zero_mul, add_zero, norm_zero, mul_zero, zero_mul, sub_zero, norm_mul]
    have : ‖((j : ℂ) + 1)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact_mod_cast Nat.succ_ne_zero j
    exact mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm this)) (norm_pos_iff.2 hg0)
  obtain ⟨η, hη, hηφ⟩ := Metric.eventually_nhds_iff.1 (hφc.continuousAt.eventually (lt_mem_nhds hφ0))
  set t : ℝ := min δ η / 2 with ht
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by rw [ht]; linarith [min_le_left δ η]
  have htη : t < η := by rw [ht]; linarith [min_le_right δ η]
  set s : ℂ := (t : ℂ)
  have hs : ‖s‖ = t := by simp [s, abs_of_pos ht0]
  have hs0 : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; linarith
  have hpos : 0 < φ s := hηφ (by rw [dist_zero_right, hs]; exact htη)
  have hbs := hb s (by rw [hs]; exact htδ)
  rw [hd, hq] at hbs
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_C, norm_mul, norm_pow] at hbs
  have hsj : 0 < ‖s‖ ^ j := pow_pos (norm_pos_iff.2 hs0) j
  have : ‖((j : ℂ) + 1) * g.eval s + s * (Polynomial.derivative g).eval s‖ ≤ M * ‖s‖ * ‖g.eval s‖ := by
    have e : M * (‖s‖ ^ (j + 1) * ‖g.eval s‖) = ‖s‖ ^ j * (M * ‖s‖ * ‖g.eval s‖) := by ring
    rw [e] at hbs
    exact le_of_mul_le_mul_left hbs hsj
  simp only [hφ] at hpos
  linarith

/-! ## the chart -/

theorem continuous_vecZX : Continuous (vecZX : (Idx m₁ m₂ m₃ → ℂ) → ZX m₁ m₂ m₃ → ℂ) := by
  refine continuous_pi fun o => ?_
  rcases o with _ | a
  · exact continuous_const
  · exact continuous_apply a

theorem chartMap_line {β : Type*} (X : β → ZX m₁ m₂ m₃ → ℂ) (W : Fin 3 → β → Idx m₁ m₂ m₃ → ℂ)
    (b : β) (c : Fin 3 → ℂ) (j : Fin 3) (s : ℂ) :
    chartMap X W (b, c + s • Pi.single j 1) = chartMap X W (b, c) + s • vecZX (W j b) := by
  classical
  have h : ∑ k, (s * (Pi.single j (1 : ℂ) : Fin 3 → ℂ) k) • vecZX (W k b) = s • vecZX (W j b) := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
  simp only [chartMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, h]
  abel

theorem chartMap_zero {β : Type*} (X : β → ZX m₁ m₂ m₃ → ℂ) (W : Fin 3 → β → Idx m₁ m₂ m₃ → ℂ)
    (b : β) : chartMap X W (b, 0) = X b := by
  simp [chartMap]

/-- the partial vectors `(c₀, …, c_{i-1}, 0, …)` -/
def pc (c : Fin 3 → ℂ) (i : ℕ) : Fin 3 → ℂ := fun j => if (j : ℕ) < i then c j else 0

theorem pc_succ (c : Fin 3 → ℂ) (i : ℕ) (hi : i < 3) :
    pc c (i + 1) = pc c i + c ⟨i, hi⟩ • Pi.single ⟨i, hi⟩ 1 := by
  classical
  funext j
  simp only [pc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h1 : (j : ℕ) < i
  · have : j ≠ ⟨i, hi⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    simp [h1, Nat.lt_succ_of_lt h1, this]
  · by_cases h2 : (j : ℕ) = i
    · have : j = ⟨i, hi⟩ := Fin.ext h2
      subst this; simp
    · have h3 : ¬ (j : ℕ) < i + 1 := by omega
      have : j ≠ ⟨i, hi⟩ := fun h => h2 (by rw [h])
      simp [h1, h3, this]

theorem pc_zero (c : Fin 3 → ℂ) : pc c 0 = 0 := by funext j; simp [pc]

theorem pc_three (c : Fin 3 → ℂ) : pc c 3 = c := by funext j; simp [pc, j.isLt]

theorem norm_pc_lt {c : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ < r) (i : ℕ) : ‖pc c i‖ < r := by
  rw [pi_norm_lt_iff hr]
  intro j
  simp only [pc]
  split_ifs
  · exact lt_of_le_of_lt (norm_le_pi_norm c j) hc
  · rw [norm_zero]; exact hr

/-! ## the main theorem -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

/-- **the core argument**, for an abstract chart (hypotheses as delivered by `ChartGData` and the bridge) -/
theorem chart_core (hZ : ZeroSetDense) {D : Rx} (hD : Irreducible D)
    {S : (ZX m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) → Prop} {E : Rx} (hDE : ¬ D ∣ E)
    (hSc : IsClosed {p : (ZX m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) | S p.1 p.2})
    (hGS : ∀ x, ∀ w ∈ Gpt ED Δ x, S x w)
    (hbound : ∀ x₀, eval x₀ E ≠ 0 → ∃ M δ : ℝ, 0 < δ ∧ ∀ x, dist x x₀ < δ → ∀ w, S x w →
        ‖∑ a, w a * eval x (pderiv (some a) D)‖ ≤ M * ‖w‖ * ‖eval x D‖)
    {p : ℕ} {B : Set (Fin p → ℂ)} {r : ℝ} {X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ}
    {W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ} {F : Rx}
    (hBo : IsOpen B) (hBne : B.Nonempty) (hr : 0 < r) (hXc : ContinuousOn X B)
    (hWc : ∀ j, ContinuousOn (W j) B)
    (hopen : ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O ∈ 𝓝 u,
      chartMap X W '' O ∈ 𝓝 (chartMap X W u))
    (hF0 : F ≠ 0)
    (hFG : ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, eval (chartMap X W u) F ≠ 0 →
      ∀ j, W j u.1 ∈ Gpt ED Δ (chartMap X W u))
    (hgraph : ∀ b ∈ B, eval (X b) D = 0) : False := by
  classical
  set U := B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r with hU
  set Ψ := chartMap X W with hΨ
  have hUo : IsOpen U := hBo.prod Metric.isOpen_ball
  -- continuity
  have hΨc : ContinuousOn Ψ U := by
    have h1 : ContinuousOn (fun u : (Fin p → ℂ) × (Fin 3 → ℂ) => X u.1) U :=
      hXc.comp continuousOn_fst fun u hu => hu.1
    have h2 : ∀ j, ContinuousOn (fun u : (Fin p → ℂ) × (Fin 3 → ℂ) => W j u.1) U :=
      fun j => (hWc j).comp continuousOn_fst fun u hu => hu.1
    refine h1.add (continuousOn_finsetSum _ fun j _ => ?_)
    exact ((continuous_apply j).comp continuous_snd).continuousOn.smul
      (continuous_vecZX.comp_continuousOn (h2 j))
  have hWcU : ∀ j, ContinuousOn (fun u : (Fin p → ℂ) × (Fin 3 → ℂ) => W j u.1) U :=
    fun j => (hWc j).comp continuousOn_fst fun u hu => hu.1
  -- a ball inside the image of a neighbourhood
  have himg : ∀ u ∈ U, ∀ O ∈ 𝓝 u, ∃ ε > 0, Metric.ball (Ψ u) ε ⊆ Ψ '' (O ∩ U) := by
    intro u hu O hO
    exact Metric.mem_nhds_iff.1 (hopen u hu _ (Filter.inter_mem hO (hUo.mem_nhds hu)))
  -- step 1: `S` on `U`
  have hdenseF : ∀ u ∈ U, ∃ᶠ u' in 𝓝 u, u' ∈ U ∧ eval (Ψ u') F ≠ 0 := by
    intro u hu
    rw [Filter.frequently_iff]
    intro O hO
    obtain ⟨ε, hε, hball⟩ := himg u hu O hO
    by_contra hcon
    push_neg at hcon
    apply hF0
    refine eq_zero_of_open Metric.isOpen_ball ⟨Ψ u, Metric.mem_ball_self hε⟩ fun y hy => ?_
    obtain ⟨u', ⟨hu'O, hu'U⟩, rfl⟩ := hball hy
    exact hcon u' hu'O hu'U
  have hSU : ∀ u ∈ U, ∀ j, S (Ψ u) (W j u.1) := by
    intro u hu j
    have ht : Tendsto (fun u' => (Ψ u', W j u'.1)) (𝓝 u) (𝓝 (Ψ u, W j u.1)) :=
      ((hΨc.continuousAt (hUo.mem_nhds hu)).prodMk ((hWcU j).continuousAt (hUo.mem_nhds hu)))
    have hfr : ∃ᶠ u' in 𝓝 u, (fun u' => (Ψ u', W j u'.1)) u' ∈
        {p : (ZX m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) | S p.1 p.2} :=
      (hdenseF u hu).mono fun u' h => show S (Ψ u') (W j u'.1) from hGS _ _ (hFG u' h.1 h.2 j)
    exact hSc.mem_of_frequently_of_tendsto hfr ht
  -- step 2: lines through good points
  have hline_good : ∀ u ∈ U, eval (Ψ u) D = 0 → eval (Ψ u) E ≠ 0 → ∀ j (s : ℂ),
      eval (Ψ u + s • vecZX (W j u.1)) D = 0 := by
    intro u hu hD0 hE0 j
    obtain ⟨M, δ, hδ, hb⟩ := hbound (Ψ u) hE0
    set w := W j u.1 with hw
    have hlin : Continuous fun s : ℂ => ((u.1, u.2 + s • Pi.single j 1) : (Fin p → ℂ) × (Fin 3 → ℂ)) :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    have hev1 : ∀ᶠ s : ℂ in 𝓝 0, ((u.1, u.2 + s • Pi.single j 1) : (Fin p → ℂ) × (Fin 3 → ℂ)) ∈ U := by
      have : ((u.1, u.2 + (0 : ℂ) • Pi.single j 1) : (Fin p → ℂ) × (Fin 3 → ℂ)) = u := by simp
      exact hlin.continuousAt.eventually_mem (by rw [this]; exact hUo.mem_nhds hu)
    have hev2 : ∀ᶠ s : ℂ in 𝓝 0, dist (Ψ u + s • vecZX w) (Ψ u) < δ := by
      have hc : Continuous fun s : ℂ => Ψ u + s • vecZX w :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.continuousAt (x := 0) |>.eventually (Metric.ball_mem_nhds (Ψ u + (0 : ℂ) • vecZX w) hδ)
      simpa using this
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
    set q := linePoly (Ψ u) (vecZX w) D with hq
    have hqe : ∀ s, q.eval s = eval (Ψ u + s • vecZX w) D := eval_linePoly _ _ _
    have hq' : ∀ s, (Polynomial.derivative q).eval s =
        ∑ a, w a * eval (Ψ u + s • vecZX w) (pderiv (some a) D) := by
      intro s
      rw [hq, derivative_linePoly, Polynomial.eval_finsetSum, Fintype.sum_option]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_linePoly, vecZX, Option.elim,
        mul_zero, zero_add]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hq0 : q = 0 := by
      refine eq_zero_of_deriv_bound (by rw [hqe, zero_smul, add_zero]; exact hD0) hη
        (M := M * ‖w‖) fun s hs => ?_
      obtain ⟨hsU, hsd⟩ := hηb (by rwa [dist_zero_right])
      have hS := hSU _ hsU j
      have hΨs : Ψ (u.1, u.2 + s • Pi.single j 1) = Ψ u + s • vecZX w := by
        rw [hΨ, chartMap_line]
      rw [hΨs] at hS
      rw [hq', hqe]
      exact hb _ hsd w hS
    intro s
    rw [← hqe, hq0, Polynomial.eval_zero]
  -- step 3: lines through all points of `{D ∘ Ψ = 0}`
  have hrel : IsRelPrime D E := hD.isRelPrime_iff_not_dvd.2 hDE
  have hline : ∀ u ∈ U, eval (Ψ u) D = 0 → ∀ j (s : ℂ), eval (Ψ u + s • vecZX (W j u.1)) D = 0 := by
    intro u hu hD0 j s
    have hfreq : ∃ᶠ u' in 𝓝 u, u' ∈ U ∧ eval (Ψ u') D = 0 ∧ eval (Ψ u') E ≠ 0 := by
      rw [Filter.frequently_iff]
      intro O hO
      obtain ⟨ε, hε, hball⟩ := himg u hu O hO
      obtain ⟨y, hy, hyD, hyE⟩ := hZ (ZX m₁ m₂ m₃) D E hrel (Ψ u) hD0 ε hε
      obtain ⟨u', ⟨hu'O, hu'U⟩, rfl⟩ := hball (by rwa [Metric.mem_ball])
      exact ⟨u', hu'O, hu'U, hyD, hyE⟩
    have hc : ContinuousAt (fun u' : (Fin p → ℂ) × (Fin 3 → ℂ) =>
        eval (Ψ u' + s • vecZX (W j u'.1)) D) u := by
      have h1 : ContinuousAt Ψ u := hΨc.continuousAt (hUo.mem_nhds hu)
      have h2 : ContinuousAt (fun u' : (Fin p → ℂ) × (Fin 3 → ℂ) => W j u'.1) u :=
        (hWcU j).continuousAt (hUo.mem_nhds hu)
      have h3 : ContinuousAt (fun u' : (Fin p → ℂ) × (Fin 3 → ℂ) => vecZX (W j u'.1)) u :=
        continuous_vecZX.continuousAt.comp h2
      have hin : ContinuousAt (fun u' : (Fin p → ℂ) × (Fin 3 → ℂ) => Ψ u' + s • vecZX (W j u'.1)) u :=
        h1.add (h3.const_smul s)
      exact ContinuousAt.comp (g := fun y : ZX m₁ m₂ m₃ → ℂ => eval y D)
        (MvPolynomial.continuous_eval D).continuousAt hin
    set f : (Fin p → ℂ) × (Fin 3 → ℂ) → ℂ := fun u' => eval (Ψ u' + s • vecZX (W j u'.1)) D with hf
    have hfreq' : ∃ᶠ u' in 𝓝 u, f u' ∈ ({0} : Set ℂ) :=
      hfreq.mono fun u' h => Set.mem_singleton_iff.2 (hline_good u' h.1 h.2.1 h.2.2 j s)
    exact Set.mem_singleton_iff.1 (isClosed_singleton.mem_of_frequently_of_tendsto hfreq' hc)
  -- step 4: from the graph through the chart
  have hall : ∀ b ∈ B, ∀ c ∈ Metric.ball (0 : Fin 3 → ℂ) r, eval (Ψ (b, c)) D = 0 := by
    intro b hb c hc
    rw [Metric.mem_ball, dist_zero_right] at hc
    have key : ∀ i ≤ 3, eval (Ψ (b, pc c i)) D = 0 := by
      intro i hi
      induction i with
      | zero => rw [pc_zero, hΨ, chartMap_zero]; exact hgraph b hb
      | succ i ih =>
        have hi3 : i < 3 := by omega
        have hmem : (b, pc c i) ∈ U :=
          ⟨hb, by rw [Metric.mem_ball, dist_zero_right]; exact norm_pc_lt hr hc i⟩
        rw [pc_succ c i hi3, hΨ, chartMap_line]
        exact hline _ hmem (ih (by omega)) ⟨i, hi3⟩ _
    simpa [pc_three] using key 3 le_rfl
  obtain ⟨b₀, hb₀⟩ := hBne
  have hu₀ : ((b₀, 0) : (Fin p → ℂ) × (Fin 3 → ℂ)) ∈ U := ⟨hb₀, Metric.mem_ball_self hr⟩
  obtain ⟨ε, hε, hball⟩ := himg _ hu₀ U (hUo.mem_nhds hu₀)
  apply hD.ne_zero
  refine eq_zero_of_open (V := Metric.ball (Ψ (b₀, 0)) ε) Metric.isOpen_ball
    ⟨_, Metric.mem_ball_self hε⟩ fun y hy => ?_
  obtain ⟨u', ⟨-, hu'U⟩, rfl⟩ := hball hy
  exact hall u'.1 hu'U.1 u'.2 hu'U.2

/-- **B4.7 (a), `TangentGraphInput`**, from the named inputs `ChartGInput` (section 3, B3.16,
specialization) and `ZeroSetDense` (library), for every positive active orbit -/
theorem tangentGraphInput_of (hU : UnitaryRankBound) (hstrip : StripTheorem) (hChart : ChartGInput)
    (hZ : ZeroSetDense) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hb4 : bDs MM.T = bEs MM.T) (hΔ : IsPositiveActive MM S3 ED Δ) :
    TangentGraphInput MM S3 ED Δ := by
  intro D hD _hDp hDx htan
  by_contra hcon
  push_neg at hcon
  obtain ⟨S, E, hDE, hSc, hGS, hbound⟩ := tangent_bridge (galClosed_of_positive hΔ) hD hDx htan
  obtain ⟨p, B, r, X, W, F, hBo, hBne, hr, hXc, hWc, hXg, hopen, hF0, hFG⟩ :=
    hChart hU hstrip MM S3 ED Δ hb4 hΔ
  refine chart_core hZ hD hDE hSc hGS hbound hBo hBne hr hXc hWc hopen hF0 hFG fun b hb => ?_
  obtain ⟨pt, hpt, hX⟩ := hXg b hb
  rw [hX, ← evalZX_eq]
  exact hcon pt hpt

/-- the form used by the cover theorems (`cover_field_grid`, `Sep.cover_field_cover`, …) -/
theorem tangentGraphInput_all (hU : UnitaryRankBound) (hstrip : StripTheorem) (hChart : ChartGInput)
    (hZ : ZeroSetDense) (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ :=
  fun MM S3 ED Δ hΔ => tangentGraphInput_of hU hstrip hChart hZ MM S3 ED Δ (hb4 MM) hΔ

/-- **B4.7 (a), `TangentGraphInput`, from `ChartGInput` alone** (`ZeroSetDense` is proved:
`zeroSetDense`, TanGraphZero.lean) -/
theorem tangentGraphInput_final (hU : UnitaryRankBound) (hstrip : StripTheorem) (hChart : ChartGInput)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hb4 : bDs MM.T = bEs MM.T) (hΔ : IsPositiveActive MM S3 ED Δ) :
    TangentGraphInput MM S3 ED Δ :=
  tangentGraphInput_of hU hstrip hChart zeroSetDense MM S3 ED Δ hb4 hΔ

/-- the consumers' form, from `ChartGInput` alone -/
theorem tangentGraphInput_all_final (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (hChart : ChartGInput)
    (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ :=
  tangentGraphInput_all hU hstrip hChart zeroSetDense hb4

end TG

end S45

end Circle
