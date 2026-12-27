import P.S3.OrbitSubst
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# S3/OrbitDims — B3.11: dimensions of the spaces of multihomogeneous polynomials

Source: w2-a6.tex, Proposition `lem:w2-posfields`, "Global sections": "`n_{d+c}/n_d → 1` as `d → ∞`".

`Hs δ` is the space of polynomials in `p` multihomogeneous of multidegree `δ` (one degree per list). Here:
* `Hs δ` is finite-dimensional, of dimension `≤ (D+1)^{|Idx|}` if `δ ≤ D` in each list;
* `finrank (Hs δ) ≤ finrank (Hs δ')` for `δ ≤ δ'` (multiplication by a monomial; every list has an arc);
* `exists_good_degree`: for every `θ > 0` and `c`, some `d` has `dim Hs((d+c)·1) ≤ (1+θ) dim Hs(d·1)`. No binomial
  formula is needed: otherwise `dim Hs(d·1)` would grow exponentially along `d = jc`, against the polynomial bound.
-/

open Finset Circle MvPolynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- multihomogeneous polynomials of multidegree `δ` -/
abbrev Hs (δ : Fin 3 → ℕ) : Submodule ℂ Rp := weightedHomogeneousSubmodule ℂ (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) δ

/-- monomials with exponents `≤ D` -/
def monos (D : ℕ) : Finset (Idx m₁ m₂ m₃ →₀ ℕ) :=
  (univ : Finset (Idx m₁ m₂ m₃ → Fin (D + 1))).image fun e => Finsupp.equivFunOnFinite.symm fun a => (e a : ℕ)

theorem card_monos (D : ℕ) : (monos (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) D).card ≤ (D + 1) ^ Fintype.card (Idx m₁ m₂ m₃) := by
  refine (card_image_le).trans ?_
  simp

theorem mem_monos {D : ℕ} {m : Idx m₁ m₂ m₃ →₀ ℕ} (h : ∀ a, m a ≤ D) : m ∈ monos D := by
  rw [monos, mem_image]
  refine ⟨fun a => ⟨m a, Nat.lt_succ_of_le (h a)⟩, mem_univ _, ?_⟩
  ext a; simp

theorem le_of_weight {δ : Fin 3 → ℕ} {m : Idx m₁ m₂ m₃ →₀ ℕ} (hm : Finsupp.weight wt m = δ) (a : Idx m₁ m₂ m₃) :
    m a ≤ δ (listOf a) := by
  have := congrFun hm (listOf a)
  rw [weight_wt] at this
  rw [← this]
  exact single_le_sum (f := fun b => m b) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)

theorem Hs_le_span {δ : Fin 3 → ℕ} {D : ℕ} (hD : ∀ l, δ l ≤ D) :
    Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ ≤
      Submodule.span ℂ ((monos D).image fun m => (monomial m (1 : ℂ) : Rp) : Set Rp) := by
  intro f hf
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight wt m = δ := hf (mem_support_iff.1 hm)
  rw [show monomial m (f.coeff m) = f.coeff m • (monomial m (1 : ℂ) : Rp) by rw [smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  classical
  rw [coe_image]
  exact ⟨m, mem_monos fun a => (le_of_weight hw a).trans (hD _), rfl⟩

instance (δ : Fin 3 → ℕ) : FiniteDimensional ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) := by
  have h := Hs_le_span (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (D := ∑ l, δ l) (δ := δ)
    (fun l => single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_univ l))
  exact Submodule.finiteDimensional_of_le h

theorem finrank_Hs_le {δ : Fin 3 → ℕ} {D : ℕ} (hD : ∀ l, δ l ≤ D) :
    finrank ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) ≤ (D + 1) ^ Fintype.card (Idx m₁ m₂ m₃) := by
  classical
  refine (Submodule.finrank_mono (Hs_le_span hD)).trans ?_
  refine (finrank_span_le_card _).trans ?_
  rw [Finset.toFinset_coe]
  exact (card_image_le (s := monos D) (f := fun m => (monomial m (1 : ℂ) : Rp))).trans (card_monos D)

/-- an arc of each list -/
def arcOf (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) : Fin 3 → Idx m₁ m₂ m₃ :=
  ![Sum.inl ⟨0, h.1⟩, Sum.inr (Sum.inl ⟨0, h.2.1⟩), Sum.inr (Sum.inr ⟨0, h.2.2⟩)]

theorem listOf_arcOf (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (l : Fin 3) : listOf (arcOf h l) = l := by
  fin_cases l <;> rfl

/-- a monomial of multidegree `e` -/
def monoOf (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (e : Fin 3 → ℕ) : Rp := ∏ l, X (arcOf h l) ^ e l

theorem monoOf_homog (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (e : Fin 3 → ℕ) :
    IsWeightedHomogeneous wt (monoOf h e) e := by
  have : e = ∑ l, e l • wt (arcOf h l) := by
    funext l'
    simp only [Finset.sum_apply, Pi.smul_apply, wt, listOf_arcOf, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [monoOf]
  conv_rhs => rw [this]
  exact IsWeightedHomogeneous.prod _ _ _ fun l _ => (isWeightedHomogeneous_X ℂ wt _).pow _

theorem monoOf_ne_zero (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (e : Fin 3 → ℕ) : monoOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) h e ≠ 0 :=
  prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (X_ne_zero _)

/-- **monotonicity** of `dim Hs` -/
theorem finrank_Hs_mono (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (δ e : Fin 3 → ℕ) :
    finrank ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) ≤ finrank ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (δ + e)) := by
  let φ : Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ →ₗ[ℂ] Hs (δ + e) :=
    { toFun := fun f => ⟨monoOf h e * (f : Rp), by
        have := (monoOf_homog h e).mul f.2
        rwa [add_comm] at this⟩
      map_add' := fun f g => by ext1; simp [mul_add]
      map_smul' := fun c f => by ext1; simp [mul_left_comm] }
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun f g hfg => ?_
  have := congrArg Subtype.val hfg
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact Subtype.ext (mul_left_cancel₀ (monoOf_ne_zero h e) this)

theorem one_le_finrank_Hs (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (δ : Fin 3 → ℕ) :
    1 ≤ finrank ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) := by
  refine Submodule.one_le_finrank_iff.2 fun hb => ?_
  have hm : monoOf h δ ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ := monoOf_homog h δ
  rw [hb, Submodule.mem_bot] at hm
  exact monoOf_ne_zero h δ hm

/-- `f(d) = dim Hs(d·1)` -/
def fdim (d : ℕ) : ℕ := finrank ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) fun _ => d)

/-- **a good degree**: `f(d + c) ≤ (1 + θ) f(d)` for some `d` -/
theorem exists_good_degree (h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (θ : ℝ) (hθ : 0 < θ) (c : ℕ) :
    ∃ d, (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (d + c) : ℝ) ≤ (1 + θ) * fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) d := by
  by_contra hcon
  push_neg at hcon
  set n := Fintype.card (Idx m₁ m₂ m₃)
  have hgrow : ∀ j : ℕ, (1 + θ) ^ j ≤ (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (j * c) : ℝ) := by
    intro j
    induction j with
    | zero => simpa using (show (1 : ℝ) ≤ fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0 by
        exact_mod_cast one_le_finrank_Hs h _)
    | succ j ih =>
      have := hcon (j * c)
      rw [show (j + 1) * c = j * c + c by ring, pow_succ]
      nlinarith
  have hbound : ∀ j : ℕ, (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (j * c) : ℝ) ≤ ((j * c + 1 : ℕ) : ℝ) ^ n := by
    intro j
    exact_mod_cast finrank_Hs_le (fun _ => le_rfl)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt n (show (1 : ℝ) < 1 + θ by linarith)
  have hev := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((c : ℝ) + 1) ^ n by positivity)))
  obtain ⟨j, hj⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨hj1, hj2⟩ := hj
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj2
  have h1 : (1 + θ) ^ j ≤ ((j * c + 1 : ℕ) : ℝ) ^ n := (hgrow j).trans (hbound j)
  have h2 : ((j * c + 1 : ℕ) : ℝ) ≤ ((c : ℝ) + 1) * j := by
    push_cast
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj2
    nlinarith
  have h3 : ((j * c + 1 : ℕ) : ℝ) ^ n ≤ ((c : ℝ) + 1) ^ n * (j : ℝ) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 n
  have hpos : (0 : ℝ) < (1 + θ) ^ j := by positivity
  have h4 : 1 / ((c : ℝ) + 1) ^ n ≤ (j : ℝ) ^ n / (1 + θ) ^ j := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    linarith
  linarith

end S3.Orb
