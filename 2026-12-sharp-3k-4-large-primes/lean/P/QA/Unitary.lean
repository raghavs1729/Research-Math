import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import P.Circle.QUnitaryStatements
import P.Fuchs.Assembly
import P.Fuchs.Expansion
import P.Fuchs.Unitarize
import P.Linalg.TensorFacts

/-! # QA/Unitary — Q2 (endpoint pair), Q4(b) (expansion), Q8 (J-contraction), DC1 (tied lists). -/

-- ===== from Trilinear.lean =====
/-!
# QA/Trilinear — trilinear evaluation `tri3`, change of basis, and `J` (used by Q4, Q8, Q9, Q13–Q16)

`tri3 τ a b c = Σ a_i b_j c_k τ_{ijk}` is `Circle.tri3`; `Fuchs.transform`, `Fuchs.ctr`
are the change of basis and the contraction of the spectral argument block (`ctr = contract`).
-/

open Matrix Circle

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ}

theorem ctr_eq_contract (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) : Fuchs.ctr τ x = contract τ x := rfl

theorem tri3_eq_dot (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (a b c : Idx m₁ m₂ m₃ → ℂ) : Circle.tri3 τ a b c = b ⬝ᵥ (contract τ a *ᵥ c) := by
  simp only [Circle.tri3, dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem tri3_transform (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    Circle.tri3 (Fuchs.transform τ G) a b c = Circle.tri3 τ (G *ᵥ a) (G *ᵥ b) (G *ᵥ c) := by
  rw [tri3_eq_dot, tri3_eq_dot, ← ctr_eq_contract, Fuchs.ctr_transform, ← ctr_eq_contract,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `J(a, b, c) = u(a) · (u(b) × u(c))` -/
theorem tri3_Jform (a b c : Idx m₁ m₂ m₃ → ℂ) :
    Circle.tri3 Jform a b c = uvec a ⬝ᵥ (uvec b ⨯₃ uvec c) := by
  rw [tri3_eq_dot, dot_contract_Jform]

theorem tri3_Jform_eq_zero {a b c : Idx m₁ m₂ m₃ → ℂ}
    (h : a ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∨
      b ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∨
      c ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : Circle.tri3 Jform a b c = 0 := by
  rw [tri3_Jform]
  rcases h with h | h | h <;> rw [uvec_of_mem h] <;> simp

theorem tri3_add_tensor (τ σ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (a b c : Idx m₁ m₂ m₃ → ℂ) :
    Circle.tri3 (τ + σ) a b c = Circle.tri3 τ a b c + Circle.tri3 σ a b c := by
  simp only [Circle.tri3, ← Finset.sum_add_distrib, Pi.add_apply, mul_add]

theorem tri3_smul_tensor (r : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (a b c : Idx m₁ m₂ m₃ → ℂ) :
    Circle.tri3 (r • τ) a b c = r * Circle.tri3 τ a b c := by
  simp only [Circle.tri3, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem norm_tri3_le {τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} {β : ℝ} (_hβ : 0 ≤ β)
    (hτ : ∀ i j k, ‖τ i j k‖ ≤ β) (a b c : Idx m₁ m₂ m₃ → ℂ) :
    ‖Circle.tri3 τ a b c‖ ≤ (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * β * (‖a‖ * ‖b‖ * ‖c‖) := by
  simp only [Circle.tri3]
  calc ‖∑ i, ∑ j, ∑ k, a i * b j * c k * τ i j k‖
      ≤ ∑ i, ∑ j, ∑ k, ‖a i * b j * c k * τ i j k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun v _ => norm_sum_le _ _))
    _ ≤ ∑ _i : Idx m₁ m₂ m₃, ∑ _j : Idx m₁ m₂ m₃, ∑ _k : Idx m₁ m₂ m₃,
          ‖a‖ * ‖b‖ * ‖c‖ * β := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, norm_mul]
        gcongr
        · exact norm_le_pi_norm a i
        · exact norm_le_pi_norm b j
        · exact norm_le_pi_norm c k
        · exact hτ i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Q8** as stated in `Circle/QUnitaryStatements.lean` (`jContraction`). -/
theorem jContraction_proof {m₁ m₂ m₃ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (x : Idx m₁ m₂ m₃ → ℂ) :
    (contract (Jform (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x).rank ≤ 2 ∧
    (contract (Jform (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x = 0 ↔ ∀ i, listSum i x = 0) := by
  refine ⟨Fuchs.rank_ctr_Jform_le_two x, fun h i => ?_, fun h => ?_⟩
  · have hz : ∀ c : Fin 3 → ℂ, ∀ d : Fin 3 → ℂ, uvec x ⬝ᵥ (c ⨯₃ d) = 0 := by
      intro c d
      obtain ⟨w, rfl⟩ := uvec_surjective (F := ℂ) h₁ h₂ h₃ c
      obtain ⟨y, rfl⟩ := uvec_surjective (F := ℂ) h₁ h₂ h₃ d
      rw [← dot_contract_Jform, h, zero_mulVec, dotProduct_zero]
    change uvec x i = 0
    fin_cases i
    · simpa [cross_apply, dotProduct, Fin.sum_univ_three] using hz ![0, 1, 0] ![0, 0, 1]
    · simpa [cross_apply, dotProduct, Fin.sum_univ_three] using hz ![0, 0, 1] ![1, 0, 0]
    · simpa [cross_apply, dotProduct, Fin.sum_univ_three] using hz ![1, 0, 0] ![0, 1, 0]
  · refine contract_Jform_of_mem ?_
    rw [zeroSum_eq_ker, LinearMap.mem_ker]
    funext i; exact h i

end QA

-- ===== from Expansion.lean =====
/-!
# QA/Expansion — Q4(b), the expansion at the quarter (w3-rank.tex, `lem:w3-expansion`)

`Λ(t) = t⁻¹ τ_{1+t}(W·, W·, W·)`. The entries `A(t)_{ijk}` of `τ_{1+t}(W·, W·, W·)` are holomorphic near
`0` with `A(0) = J`; so `A(t) = J + t S' + O(t²)` with `S' = A'(0)`, and by the product rule
`S'(a,b,c) = S(a,b,c) + J(W'a,b,c) + J(a,W'b,c) + J(a,b,W'c)`: the `J`-terms vanish when two arguments
lie in `E`.
-/

open Matrix Circle Metric

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ}

/-- second order Taylor bound for a function holomorphic near `0` -/
theorem exists_taylor_two {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ → ‖f t - f 0 - t * deriv f 0‖ ≤ C * ‖t‖ ^ 2 := by
  have hb : ball (0 : ℂ) r ∈ nhds (0 : ℂ) := ball_mem_nhds _ hr
  have hg : DifferentiableAt ℂ (dslope f 0) 0 :=
    ((Complex.differentiableOn_dslope hb).mpr hf).differentiableAt hb
  obtain ⟨C, hC⟩ := (hg.hasDerivAt.differentiableAt.isBigO_sub).bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hC⟩ := hC
  refine ⟨max C 0, δ, le_max_right _ _, hδ, fun t ht => ?_⟩
  have h1 := hC (y := t) (by simpa [dist_zero_right] using ht)
  rw [dslope_same, sub_zero] at h1
  have h2 : f t - f 0 = t * dslope f 0 t := by
    have := sub_smul_dslope f 0 t
    rw [sub_zero, smul_eq_mul] at this; exact this.symm
  rw [h2, ← mul_sub, norm_mul]
  calc ‖t‖ * ‖dslope f 0 t - deriv f 0‖ ≤ ‖t‖ * (max C 0 * ‖t‖) := by
        gcongr; exact h1.trans (by gcongr; exact le_max_left _ _)
    _ = max C 0 * ‖t‖ ^ 2 := by ring

theorem tauZ_one (T : Trio m₁ m₂ m₃) : T.tauZ (1 : ℂ) = Jform := by
  simp [Trio.tauZ, Jform]

theorem hasDerivAt_tauZ (T : Trio m₁ m₂ m₃) (u v w : Idx m₁ m₂ m₃) :
    HasDerivAt (fun t : ℂ => T.tauZ (1 + t) u v w) (T.Sneg (F := ℂ) u v w) 0 := by
  have h : ∀ k : ℤ, HasDerivAt (fun t : ℂ => (1 + t) ^ (-k)) ((-(k : ℝ) : ℝ) : ℂ) 0 := fun k => by
    have := Fuchs.hasDerivAt_one_add_zpow (-k) (s := 0) (by simp)
    convert this using 1
    simp
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp only [Trio.tauZ, Trio.Sneg, altExtend] <;>
    first
    | exact hasDerivAt_const _ _
    | exact h _
    | exact (h _).neg

/-- the first-order term at `0` of `t ↦ τ_{1+t}(W·, W·, W·)` -/
theorem hasDerivAt_tri3 (T : Trio m₁ m₂ m₃) {W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ}
    {W' : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ}
    (hW : ∀ a b, HasDerivAt (fun t => W t a b) (W' a b) 0) (hW0 : W 0 = 1)
    (a b c : Idx m₁ m₂ m₃ → ℂ) :
    HasDerivAt (fun t => Circle.tri3 (T.tauZ (1 + t)) (W t *ᵥ a) (W t *ᵥ b) (W t *ᵥ c))
      (Circle.tri3 (T.Sneg (F := ℂ)) a b c + Circle.tri3 Jform (W' *ᵥ a) b c +
        Circle.tri3 Jform a (W' *ᵥ b) c + Circle.tri3 Jform a b (W' *ᵥ c)) 0 := by
  have hv : ∀ (a : Idx m₁ m₂ m₃ → ℂ) i, HasDerivAt (fun t => (W t *ᵥ a) i) ((W' *ᵥ a) i) 0 := by
    intro a i
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hW i j).mul_const _
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (((hv a i).mul (hv b j)).mul (hv c k)).mul (hasDerivAt_tauZ T i j k)
  refine h.congr_deriv ?_
  have h1 : T.tauZ (1 + 0 : ℂ) = Jform := by rw [add_zero, tauZ_one]
  simp only [Circle.tri3, ← Finset.sum_add_distrib, Pi.mul_apply, hW0, one_mulVec, h1]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **Q4 (b)** as stated in `Circle/QUnitaryStatements.lean` (`quarter_expansion`), with the
first-order term explicit and without the hypothesis that `W` is listwise. -/
theorem quarter_expansion_explicit (T : Trio m₁ m₂ m₃)
    (W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (r : ℝ) (hr : 0 < r)
    (hW : ∀ a b, DifferentiableOn ℂ (fun t => W t a b) (Metric.ball 0 r)) (hW0 : W 0 = 1) :
    ∃ S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ,
      (∀ a b c : Idx m₁ m₂ m₃ → ℂ,
        ((a ∈ (zeroSum : Submodule ℂ _) ∧ b ∈ (zeroSum : Submodule ℂ _)) ∨
         (a ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _)) ∨
         (b ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _))) →
        Circle.tri3 S' a b c = Circle.tri3 (T.Sneg (F := ℂ)) a b c) ∧
      ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < δ → ∀ i j k,
        ‖t⁻¹ * Fuchs.transform (T.tauZ (1 + t)) (W t) i j k - t⁻¹ * Jform i j k - S' i j k‖ ≤
          C * ‖t‖ := by
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  have h1t : ∀ t ∈ ball (0 : ℂ) r', 1 + t ≠ 0 := by
    intro t ht h
    have h2 : t = -1 := by linear_combination h
    rw [mem_ball_zero_iff, h2, norm_neg, norm_one] at ht
    exact absurd (ht.trans_le (min_le_right _ _)) (lt_irrefl _)
  set A : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ → ℂ := fun i j k t =>
    Fuchs.transform (T.tauZ (1 + t)) (W t) i j k
  have hA : ∀ i j k, DifferentiableOn ℂ (A i j k) (ball 0 r') := by
    intro i j k t ht
    refine DifferentiableAt.differentiableWithinAt ?_
    refine Fuchs.differentiableAt_transform (τ := fun t => T.tauZ (1 + t)) (G := W)
      (fun a b d => ?_) (fun a b => ?_) i j k
    · exact (Fuchs.differentiableAt_tauZ_entry T (h1t t ht) a b d).comp t
        ((differentiableAt_id).const_add 1)
    · exact (hW a b).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) ht))
  have hA0 : ∀ i j k, A i j k 0 = Jform i j k := by
    intro i j k
    simp only [A, hW0, add_zero, tauZ_one, Fuchs.transform, Matrix.one_apply]
    simp
  set S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun i j k => deriv (A i j k) 0
  refine ⟨S', ?_, ?_⟩
  · intro a b c h
    set W' : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun a b => deriv (fun t => W t a b) 0
    have hW' : ∀ a b, HasDerivAt (fun t => W t a b) (W' a b) 0 := fun a b =>
      ((hW a b).differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
    have d1 := hasDerivAt_tri3 T hW' hW0 a b c
    have d2 : HasDerivAt (fun t => Circle.tri3 (T.tauZ (1 + t)) (W t *ᵥ a) (W t *ᵥ b) (W t *ᵥ c))
        (Circle.tri3 S' a b c) 0 := by
      simp_rw [← tri3_transform]
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum
        fun k _ => HasDerivAt.const_mul _ ?_
      exact ((hA i j k).differentiableAt (ball_mem_nhds _ hr')).hasDerivAt
    rw [d2.unique d1, tri3_Jform_eq_zero (b := b) (c := c), tri3_Jform_eq_zero (a := a) (c := c),
      tri3_Jform_eq_zero (a := a) (b := b)]
    · ring
    all_goals tauto
  · choose C δ hC hδ h using fun i j k => exists_taylor_two hr' (hA i j k)
    have hev : ∀ᶠ t in nhds (0 : ℂ), ∀ i j k,
        ‖A i j k t - A i j k 0 - t * deriv (A i j k) 0‖ ≤ C i j k * ‖t‖ ^ 2 := by
      simp only [Filter.eventually_all]
      intro i j k
      rw [Metric.eventually_nhds_iff]
      exact ⟨δ i j k, hδ i j k, fun t ht => h i j k t (by simpa [dist_zero_right] using ht)⟩
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ', hδ', hev⟩ := hev
    refine ⟨∑ i, ∑ j, ∑ k, C i j k, δ', ?_, hδ', fun t ht0 ht i j k => ?_⟩
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => hC i j k
    have h1 := hev (y := t) (by simpa [dist_zero_right] using ht) i j k
    have hCle : C i j k ≤ ∑ i, ∑ j, ∑ k, C i j k :=
      (Finset.single_le_sum (f := fun k => C i j k) (fun k _ => hC i j k)
        (Finset.mem_univ k)).trans <|
      (Finset.single_le_sum (f := fun j => ∑ k, C i j k)
        (fun j _ => Finset.sum_nonneg fun k _ => hC i j k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, C i j k)
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC i j k)
        (Finset.mem_univ i))
    rw [hA0] at h1
    have e : t⁻¹ * Fuchs.transform (T.tauZ (1 + t)) (W t) i j k - t⁻¹ * Jform i j k - S' i j k =
        t⁻¹ * (A i j k t - Jform i j k - t * deriv (A i j k) 0) := by
      simp only [A, S']; field_simp
    rw [e, norm_mul, norm_inv]
    have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    calc ‖t‖⁻¹ * ‖A i j k t - Jform i j k - t * deriv (A i j k) 0‖
        ≤ ‖t‖⁻¹ * ((∑ i, ∑ j, ∑ k, C i j k) * ‖t‖ ^ 2) := by
          gcongr; exact h1.trans (by gcongr)
      _ = (∑ i, ∑ j, ∑ k, C i j k) * ‖t‖ := by field_simp

/-- **Q4 (b)** as stated in `Circle/QUnitaryStatements.lean` (`quarter_expansion`). -/
theorem quarter_expansion_proof {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)
    (W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (r : ℝ) (hr : 0 < r)
    (hW : ∀ a b, DifferentiableOn ℂ (fun t => W t a b) (Metric.ball 0 r))
    (hW0 : W 0 = 1) (_hlist : ∀ t a b, listOf a ≠ listOf b → W t a b = 0) :
    ∃ S' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ,
      (∀ a b c : Idx m₁ m₂ m₃ → ℂ,
        ((a ∈ (zeroSum : Submodule ℂ _) ∧ b ∈ (zeroSum : Submodule ℂ _)) ∨
         (a ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _)) ∨
         (b ∈ (zeroSum : Submodule ℂ _) ∧ c ∈ (zeroSum : Submodule ℂ _))) →
        Circle.tri3 S' a b c = Circle.tri3 (T.Sneg (F := ℂ)) a b c) ∧
      ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < δ → ∀ a b c : Idx m₁ m₂ m₃ → ℂ,
        ‖t⁻¹ * Circle.tri3 (T.tauZ (1 + t)) (W t *ᵥ a) (W t *ᵥ b) (W t *ᵥ c) -
            t⁻¹ * Circle.tri3 Jform a b c - Circle.tri3 S' a b c‖ ≤
          C * ‖t‖ * (‖a‖ * ‖b‖ * ‖c‖) := by
  obtain ⟨S', hS, C, δ, hC, hδ, h⟩ := quarter_expansion_explicit T W r hr hW hW0
  refine ⟨S', hS, (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * C, δ, hδ, fun t ht0 ht a b c => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ,
      D = t⁻¹ • Fuchs.transform (T.tauZ (1 + t)) (W t) + (-t⁻¹) • Jform + (-1 : ℂ) • S' := ⟨_, rfl⟩
  have e : t⁻¹ * Circle.tri3 (T.tauZ (1 + t)) (W t *ᵥ a) (W t *ᵥ b) (W t *ᵥ c) -
      t⁻¹ * Circle.tri3 Jform a b c - Circle.tri3 S' a b c = Circle.tri3 D a b c := by
    rw [hD, tri3_add_tensor, tri3_add_tensor, tri3_smul_tensor, tri3_smul_tensor, tri3_smul_tensor,
      tri3_transform]
    ring
  have hb : ∀ i j k, ‖D i j k‖ ≤ C * ‖t‖ := by
    intro i j k
    refine le_trans (le_of_eq ?_) (h t ht0 ht i j k)
    congr 1
    simp only [hD, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hC' : 0 ≤ C * ‖t‖ := by positivity
  have key := norm_tri3_le hC' hb a b c
  rw [← e, ← mul_assoc ((Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3)] at key
  exact key

end QA

-- ===== from Endpoint.lean =====
/-!
# QA/Endpoint — Q2, the endpoint pair (unitarytest.md l.79–115)

`lamQ`, `Uq`, `Vq` are `Fuchs.weight`, `diag e(b)` and `Fuchs.model` of the same list.
Uniqueness (claim 3): `U'` has the distinct eigenvalues `α_v`, so it is `Q diag(α) Q⁻¹`; in that basis
`U'⁻¹V' = 1 + p qᵀ`, and `Fuchs.exists_diagonal_conj_model` gives the diagonal conjugation to the model.
-/

open Matrix Polynomial Circle

noncomputable section

namespace QA

variable {m : ℕ}

theorem interlacing (X : ArcList m) : Fuchs.Interlacing X.b X.e :=
  ⟨X.pos, X.ordered, fun i j => X.wrap j i⟩

theorem lamQ_eq (X : ArcList m) (v : Fin m) : lamQ X v = Fuchs.weight X.b X.e v := rfl

theorem alphaQ_eq (X : ArcList m) (v : Fin m) : alphaQ X v = Fuchs.ee (X.b v) := rfl

theorem betaQ_eq (X : ArcList m) (v : Fin m) : betaQ X v = Fuchs.ee (X.e v) := rfl

theorem ee_e_injective (X : ArcList m) : Function.Injective (betaQ X) := by
  intro i j h
  rw [betaQ_eq, betaQ_eq] at h
  obtain ⟨n, hn⟩ := (Fuchs.ee_eq_ee_iff _ _).mp h
  have hI := interlacing X
  have key : ∀ i j : Fin m, X.e i - X.e j < 1 := fun i j => by
    linarith [hI.wrap i j, hI.lt j]
  have h0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by linarith [key i j]
    have h2 : (-1 : ℝ) < n := by linarith [key j i]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [h0] at hn
  rcases lt_trichotomy i j with h | h | h
  · have := X.ordered i j h; have := X.pos j; push_cast at hn; linarith
  · exact h
  · have := X.ordered j i h; have := X.pos i; push_cast at hn; linarith

theorem Uq_eq (X : ArcList m) : Uq X = diagonal fun i => Fuchs.ee (X.b i) := rfl

theorem Vq_eq (X : ArcList m) : Vq X = Fuchs.model X.b X.e := by
  have h : star (fun v => (Real.sqrt (lamQ X v) : ℂ)) = fun v => (Real.sqrt (lamQ X v) : ℂ) := by
    funext v; simp [Complex.conj_ofReal]
  simp only [Vq]
  rw [h]
  rfl

/-- a matrix whose characteristic polynomial has the distinct roots `α` is conjugate to `diag α` -/
theorem exists_diagonalize {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (α : n → ℂ)
    (hα : Function.Injective α) (hA : A.charpoly = ∏ v, (X - C (α v))) :
    ∃ Q : Matrix n n ℂ, IsUnit Q.det ∧ A * Q = Q * diagonal α := by
  have hev : ∀ v, ∃ w : n → ℂ, w ≠ 0 ∧ A *ᵥ w = α v • w := by
    intro v
    have h0 : (scalar n (α v) - A).det = 0 := by
      rw [← eval_charpoly, hA, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp)
    obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine ⟨w, hw, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at h
    rw [← h, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
  choose w hw0 hw using hev
  have hli : LinearIndependent ℂ w := by
    refine Module.End.eigenvectors_linearIndependent' (toLin' A) α hα w fun v => ?_
    exact ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hw v), hw0 v⟩
  refine ⟨(Matrix.of w)ᵀ, ?_, ?_⟩
  · rw [det_transpose]
    have := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of w)).mp hli
    exact (Matrix.isUnit_iff_isUnit_det _).mp this
  · ext i v
    have := congrFun (hw v) i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [mulVec, dotProduct, mul_comm] using this

/-- a matrix of rank one is `p qᵀ` -/
theorem exists_vecMulVec_of_rank_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.rank = 1) : ∃ p q : n → ℂ, A = vecMulVec p q := by
  rw [← finrank_range_mulVecLin] at hA
  obtain ⟨p, hp⟩ := finrank_eq_one_iff'.mp hA
  have h : ∀ j, ∃ c : ℂ, c • (p : n → ℂ) = A *ᵥ Pi.single j 1 := fun j => by
    obtain ⟨c, hc⟩ := hp.2 ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, by simp⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose q hq using h
  refine ⟨p, q, ?_⟩
  ext i j
  have := congrFun (hq j) i
  simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [vecMulVec_apply, ← this, mul_comm]

/-- **Q2** as stated in `Circle/QUnitaryStatements.lean` (`endpointPair`). -/
theorem endpointPair_proof {m : ℕ} (X : ArcList m) (hm : 0 < m) (_ha : X.mass < 1) :
    (∀ v, 0 < lamQ X v) ∧ ∑ v, lamQ X v = 1 ∧
    (Vq X).charpoly = ∏ v, (Polynomial.X - Polynomial.C (betaQ X v)) ∧
    ∀ U' V' : Matrix (Fin m) (Fin m) ℂ,
      U'.charpoly = ∏ v, (Polynomial.X - Polynomial.C (alphaQ X v)) →
      (U'⁻¹ * V' - 1).rank = 1 →
      V'.charpoly = ∏ v, (Polynomial.X - Polynomial.C (betaQ X v)) →
      ∃ P : Matrix (Fin m) (Fin m) ℂ, IsUnit P.det ∧ P * U' = Uq X * P ∧ P * V' = Vq X * P := by
  have hI := interlacing X
  refine ⟨fun v => hI.weight_pos v, hI.sum_weight hm, ?_, fun U' V' hU hR hV => ?_⟩
  · rw [Vq_eq]; exact Fuchs.charpoly_model hI
  obtain ⟨Q, hQ, hUQ⟩ := exists_diagonalize U' (alphaQ X) hI.ee_injective hU
  set D := diagonal (alphaQ X)
  have hDu : IsUnit D.det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _)
  have hU'u : IsUnit U'.det := by
    have h := congrArg det hUQ
    rw [det_mul, det_mul, mul_comm Q.det] at h
    rw [mul_right_cancel₀ hQ.ne_zero h]; exact hDu
  obtain ⟨p, q, hpq⟩ := exists_vecMulVec_of_rank_one _ hR
  have hV1 : V' = U' * (1 + vecMulVec p q) := by
    rw [← hpq, add_sub_cancel, mul_nonsing_inv_cancel_left _ _ hU'u]
  have hQU : Q⁻¹ * U' = D * Q⁻¹ := by
    calc Q⁻¹ * U' = Q⁻¹ * (U' * Q) * Q⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]
      _ = D * Q⁻¹ := by rw [hUQ, nonsing_inv_mul_cancel_left _ _ hQ]
  have hconj : Q⁻¹ * V' * Q = D * (1 + vecMulVec (Q⁻¹ *ᵥ p) (q ᵥ* Q)) := by
    rw [hV1, ← Matrix.mul_assoc, hQU, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, nonsing_inv_mul _ hQ, vecMulVec_mul, mul_vecMulVec]
  have hch : (D * (1 + vecMulVec (Q⁻¹ *ᵥ p) (q ᵥ* Q))).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C (Fuchs.ee (X.e j))) := by
    rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.one_mul]
    exact hV
  obtain ⟨d, hd, hdm⟩ := Fuchs.exists_diagonal_conj_model hI hch
  set di : Fin m → ℂ := fun i => (d i)⁻¹
  have hdd : diagonal d * diagonal di = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hd i)
  refine ⟨diagonal di * Q⁻¹, ?_, ?_, ?_⟩
  · rw [det_mul]
    refine IsUnit.mul ?_ (isUnit_nonsing_inv_det _ hQ)
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hd i))
  · rw [Matrix.mul_assoc, hQU, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    simp only [D, Uq, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  · rw [Vq_eq, ← hdm]
    change _ = diagonal di * (D * _) * diagonal d * _
    rw [← hconj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal d), hdd, Matrix.one_mul, mul_nonsing_inv _ hQ, Matrix.mul_one]

end QA

-- ===== from Tied.lean =====
/-!
# QA/Tied — DC1, tied lists are translates (LARGEPRIMES §9 item 1; w3-mono.tex `thm:w3-blocks` (c))

If `P U_X = c₁ U_Y P` and `P V_X = c₂ V_Y P` with `P` invertible: `R = U⁻¹V = 1 + (i−1)pp*` fixes the
hyperplane `p^⊥`, of dimension `b − 1 ≥ 2`; so for a vector fixed by both `R_X` and `P⁻¹R_Y P` the
relation `P R_X = (c₂/c₁) R_Y P` gives `c₁ = c₂`. Then the starts and the ends of `Y` are those of `X`
translated by one `t`; the arc structure is recovered from "the end of an arc is the first end after its
start".
-/

open Matrix Circle Set Pointwise

noncomputable section

namespace QA

variable {b : ℕ}

/-- spectra of `diag α`, `diag β` conjugate up to the scalar `c` -/
theorem exists_index_of_conj {α β : Fin b → ℂ} {P : Matrix (Fin b) (Fin b) ℂ} (hP : IsUnit P.det)
    {c : ℂ} (h : P * diagonal α = c • (diagonal β * P)) :
    (∀ i, ∃ j, α i = c * β j) ∧ ∀ j, ∃ i, α i = c * β j := by
  have key : ∀ i j, P j i * (α i - c * β j) = 0 := by
    intro i j
    have := congrFun (congrFun h j) i
    rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul] at this
    linear_combination this
  constructor
  · intro i
    by_contra hcon
    push Not at hcon
    exact hP.ne_zero (det_eq_zero_of_column_eq_zero i fun j =>
      (mul_eq_zero.mp (key i j)).resolve_right (sub_ne_zero.mpr (hcon j)))
  · intro j
    by_contra hcon
    push Not at hcon
    exact hP.ne_zero (det_eq_zero_of_row_eq_zero j fun i =>
      (mul_eq_zero.mp (key i j)).resolve_right (sub_ne_zero.mpr (hcon i)))

/-- the end of an arc is the first end after its start -/
theorem first_end {m : ℕ} (X : ArcList m) (i k : Fin m) (n : ℤ) (h : X.b i < X.e k + n) :
    X.e i ≤ X.e k + n := by
  rcases lt_trichotomy k i with hk | rfl | hk
  · have h1 := X.ordered k i hk
    have hn : 1 ≤ n := by
      by_contra hc
      have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
      linarith
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [X.wrap k i, X.pos k]
  · have hn : 0 ≤ n := by
      by_contra hc
      have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith [X.wrap k k]
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have h1 := X.ordered i k hk
    have hn : 0 ≤ n := by
      by_contra hc
      have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith [X.wrap i k]
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [X.pos k]

/-- starts and ends of `X` go into those of `Y` under translation by `t`: so do the arcs -/
theorem vadd_subset {m n : ℕ} (X : ArcList m) (Y : ArcList n) (t : ℝ)
    (hb : ∀ i, ∃ j, ∃ k : ℤ, X.b i + t = Y.b j + k) (he : ∀ i, ∃ j, ∃ k : ℤ, X.e i + t = Y.e j + k)
    (he' : ∀ j, ∃ i, ∃ k : ℤ, X.e i + t = Y.e j + k) : (t : 𝕋) +ᵥ X.toSet ⊆ Y.toSet := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [ArcList.toSet, mem_iUnion] at hx ⊢
  obtain ⟨i, y, hy, rfl⟩ := hx
  obtain ⟨j, k, hj⟩ := hb i
  obtain ⟨j', k', hj'⟩ := he i
  obtain ⟨i', k'', hi'⟩ := he' j
  have h1 : Y.e j ≤ Y.e j' + ((k' - k : ℤ) : ℝ) := first_end Y j j' _ (by
    push_cast; linarith [X.pos i])
  have h2 : X.e i ≤ X.e i' + ((k - k'' : ℤ) : ℝ) := first_end X i i' _ (by
    push_cast; linarith [Y.pos j])
  push_cast at h1 h2
  refine ⟨j, y + t - k, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  have : ((y + t - k : ℝ) : 𝕋) = (t : 𝕋) + (y : 𝕋) := by
    have hk : ((k : ℝ) : 𝕋) = 0 := by
      have := AddCircle.coe_period (1 : ℝ)
      rw [show (k : ℝ) = k • (1 : ℝ) by simp, AddCircle.coe_zsmul, this, smul_zero]
    rw [AddCircle.coe_sub, hk, sub_zero, AddCircle.coe_add, add_comm]
  exact this

/-- equality of the translated sets from the matching of the endpoints -/
theorem toSet_eq_vadd {m n : ℕ} (X : ArcList m) (Y : ArcList n) (t : ℝ)
    (hb : ∀ i, ∃ j, ∃ k : ℤ, X.b i + t = Y.b j + k) (hb' : ∀ j, ∃ i, ∃ k : ℤ, X.b i + t = Y.b j + k)
    (he : ∀ i, ∃ j, ∃ k : ℤ, X.e i + t = Y.e j + k)
    (he' : ∀ j, ∃ i, ∃ k : ℤ, X.e i + t = Y.e j + k) : Y.toSet = (t : 𝕋) +ᵥ X.toSet := by
  refine Subset.antisymm ?_ (vadd_subset X Y t hb he he')
  have hflip : ∀ {x y : ℝ}, (∃ k : ℤ, x + t = y + k) → ∃ k : ℤ, y + -t = x + k := by
    rintro x y ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  have h := vadd_subset Y X (-t) (fun j => (hb' j).imp fun i => hflip) (fun j => (he' j).imp fun i => hflip)
    (fun i => (he i).imp fun j => hflip)
  have h2 := Set.vadd_set_mono (a := (t : 𝕋)) h
  rwa [vadd_vadd, AddCircle.coe_neg, add_neg_cancel, zero_vadd] at h2

/-- the pair of a list as `U`, `U R` with `R` of rank one -/
theorem Vq_eq_mul (X : ArcList b) : ∃ p q : Fin b → ℂ, Vq X = Uq X * (1 + vecMulVec p q) := by
  simp only [Vq]
  exact ⟨_, _, by rw [← smul_vecMulVec]⟩

theorem isUnit_det_Uq (X : ArcList b) : IsUnit (Uq X).det := by
  rw [Uq, det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _)

/-- two linear conditions on `ℂ^b`, `b ≥ 3`, have a nonzero solution -/
theorem exists_ne_zero_of_two (hb : 3 ≤ b) (p q : Fin b → ℂ) :
    ∃ v : Fin b → ℂ, v ≠ 0 ∧ p ⬝ᵥ v = 0 ∧ q ⬝ᵥ v = 0 := by
  set M : Matrix (Fin 2) (Fin b) ℂ := Matrix.of ![p, q]
  have h : ¬ Function.Injective M.mulVecLin := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective h
    simp at this; omega
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at h
  obtain ⟨v, hv, hv0⟩ := h
  refine ⟨v, hv0, ?_, ?_⟩
  · simpa [M, mulVec] using congrFun hv 0
  · simpa [M, mulVec] using congrFun hv 1

theorem scalar_eq (hb : 3 ≤ b) (X Y : ArcList b) (P : Matrix (Fin b) (Fin b) ℂ) (hP : IsUnit P.det)
    (c₁ c₂ : ℂ) (hU : P * Uq X = c₁ • (Uq Y * P)) (hV : P * Vq X = c₂ • (Vq Y * P)) : c₁ = c₂ := by
  obtain ⟨p, q, hX⟩ := Vq_eq_mul X
  obtain ⟨p', q', hY⟩ := Vq_eq_mul Y
  obtain ⟨v, hv0, hv1, hv2⟩ := exists_ne_zero_of_two hb q (q' ᵥ* P)
  have h1 : (Uq Y)⁻¹ *ᵥ ((P * Vq X) *ᵥ v) = c₁ • (P *ᵥ v) := by
    rw [hX, ← Matrix.mul_assoc, hU, Matrix.smul_mul, smul_mulVec, mulVec_smul, Matrix.mul_assoc,
      mulVec_mulVec, nonsing_inv_mul_cancel_left _ _ (isUnit_det_Uq Y), ← mulVec_mulVec, add_mulVec,
      one_mulVec, vecMulVec_mulVec, hv1]
    simp
  have h2 : (Uq Y)⁻¹ *ᵥ ((P * Vq X) *ᵥ v) = c₂ • (P *ᵥ v) := by
    rw [hV, hY, smul_mulVec, mulVec_smul, Matrix.mul_assoc, mulVec_mulVec,
      nonsing_inv_mul_cancel_left _ _ (isUnit_det_Uq Y), ← mulVec_mulVec, add_mulVec,
      one_mulVec, vecMulVec_mulVec, dotProduct_mulVec, hv2]
    simp
  have hPv : P *ᵥ v ≠ 0 := fun h => hv0 (by
    have := congrArg (P⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hP] using this)
  exact smul_left_injective ℂ hPv (h1.symm.trans h2)

theorem norm_ee (t : ℝ) : ‖Fuchs.ee t‖ = 1 := by
  rw [Fuchs.ee, show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem exists_ee_of_norm {c : ℂ} (hc : ‖c‖ = 1) : ∃ t : ℝ, c = Fuchs.ee t := by
  refine ⟨c.arg / (2 * Real.pi), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  conv_lhs => rw [← h]
  rw [Fuchs.ee]
  congr 1
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem matching {X Y : Fin b → ℝ} {t : ℝ} {i j : Fin b}
    (h : Fuchs.ee (X i) = Fuchs.ee t * Fuchs.ee (Y j)) : ∃ k : ℤ, X i + -t = Y j + k := by
  rw [← Fuchs.ee_add] at h
  obtain ⟨n, hn⟩ := (Fuchs.ee_eq_ee_iff _ _).mp h
  exact ⟨n, by linarith⟩

/-- **DC1** as stated in `Circle/QSmallStatements.lean` (`tied_translate`); the masses are not used. -/
theorem tied_translate_proof {b : ℕ} (hb : 3 ≤ b) (X Y : ArcList b) (_hX : X.mass = 1 / 4)
    (_hY : Y.mass = 1 / 4) (P : Matrix (Fin b) (Fin b) ℂ) (hP : IsUnit P.det) (c₁ c₂ : ℂ)
    (hU : P * Uq X = c₁ • (Uq Y * P)) (hV : P * Vq X = c₂ • (Vq Y * P)) :
    c₁ = c₂ ∧ ∃ t : 𝕋, Y.toSet = t +ᵥ X.toSet := by
  have hc := scalar_eq hb X Y P hP c₁ c₂ hU hV
  refine ⟨hc, ?_⟩
  obtain ⟨s1, s2⟩ := exists_index_of_conj hP hU
  -- spectra of `V`: conjugate `V_X`, `V_Y` to the diagonal matrices of the ends
  obtain ⟨QX, hQX, hVX⟩ := exists_diagonalize (Vq X) (betaQ X) (ee_e_injective X)
    (endpointPair_proof X (by omega) (interlacing X).mass_lt_one).2.2.1
  obtain ⟨QY, hQY, hVY⟩ := exists_diagonalize (Vq Y) (betaQ Y) (ee_e_injective Y)
    (endpointPair_proof Y (by omega) (interlacing Y).mass_lt_one).2.2.1
  have hE : (QY⁻¹ * P * QX) * diagonal (betaQ X) = c₂ • (diagonal (betaQ Y) * (QY⁻¹ * P * QX)) := by
    have h1 : QY⁻¹ * Vq Y = diagonal (betaQ Y) * QY⁻¹ := by
      calc QY⁻¹ * Vq Y = QY⁻¹ * (Vq Y * QY) * QY⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hQY, Matrix.mul_one]
        _ = _ := by rw [hVY, nonsing_inv_mul_cancel_left _ _ hQY]
    calc (QY⁻¹ * P * QX) * diagonal (betaQ X) = QY⁻¹ * (P * Vq X) * QX := by
          simp only [Matrix.mul_assoc]; rw [← hVX]
      _ = c₂ • (QY⁻¹ * Vq Y * P * QX) := by
          rw [hV]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
  have hPu : IsUnit (QY⁻¹ * P * QX).det := by
    rw [det_mul, det_mul]; exact ((isUnit_nonsing_inv_det _ hQY).mul hP).mul hQX
  obtain ⟨e1, e2⟩ := exists_index_of_conj hPu hE
  have hcn : ‖c₁‖ = 1 := by
    obtain ⟨j, hj⟩ := s1 ⟨0, by omega⟩
    have := congrArg norm hj
    rw [norm_mul, alphaQ_eq, alphaQ_eq, norm_ee, norm_ee, mul_one] at this
    exact this.symm
  obtain ⟨t, rfl⟩ := exists_ee_of_norm hcn
  subst hc
  refine ⟨((-t : ℝ) : 𝕋), toSet_eq_vadd X Y (-t) ?_ ?_ ?_ ?_⟩
  · exact fun i => (s1 i).imp fun j h => matching h
  · exact fun j => (s2 j).imp fun i h => matching h
  · exact fun i => (e1 i).imp fun j h => matching h
  · exact fun j => (e2 j).imp fun i h => matching h

end QA
