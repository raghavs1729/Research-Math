import P.S3.Chart0IFT
import P.S3.Graph16Stmt

/-!
# S3/Chart0Defs — the equation of the chart near `s = 0` (for `ChartNearZero`)

Polar coordinates `q = (s, v, t)`, `x = πv + s·e(t)`, `z = 1 + s`, `t' = log(1 + s)`. Unknowns `x = (ṽ, b̃)`:
graph parameter `v' = πv + s ṽ`, kernel vector `w = s Σ_l b̃_l U_l(t', v')` (`U_l = uz`, the kernel frame of
FocalLocal/FocalDeriv, smooth through `t' = 0`). The equation `x = Z_{t'}(y(t', v') + w)` divided by `s`
is `Psi (q, x) = 0` (first component; the second asks `ṽ ∈ E`), with the holomorphic quotients
`gS b = dslope (s ↦ e^{−b log(1+s)}) 0` and `hS = dslope (s ↦ log(1+s)) 0`.
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ}

abbrev QS (m₁ m₂ m₃ : ℕ) := SV m₁ m₂ m₃ → ℂ
abbrev XS (m₁ m₂ m₃ : ℕ) := (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ)

def sOf (q : QS m₁ m₂ m₃) : ℂ := q none
def vOf (q : QS m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ := fun a => q (some (Sum.inl a))
def tOf (q : QS m₁ m₂ m₃) : Fin 3 → ℂ := fun l => q (some (Sum.inr l))
/-- `πv` -/
def piQ (q : QS m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => vOf q a - listSum (listOf a) (vOf q) * eVec (listOf a) a

def lg (s : ℂ) : ℂ := Complex.log (1 + s)
def ex (b : ℂ) (s : ℂ) : ℂ := Complex.exp (-(lg s) * b)
def gS (b : ℂ) : ℂ → ℂ := dslope (ex b) 0
def hS : ℂ → ℂ := dslope lg 0
def bOf (T : Trio m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) : ℂ := ((T.startOf a : ℝ) : ℂ)

/-- `(Z_{t'}⁻¹ x − πv)/s` -/
def Aq (T : Trio m₁ m₂ m₃) (q : QS m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => piQ q a * gS (bOf T a) (sOf q) + eOf (tOf q) a * ex (bOf T a) (sOf q)

/-- the chart point `(t', v')` -/
def zOf (q : QS m₁ m₂ m₃) (x : XS m₁ m₂ m₃) : ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
  (lg (sOf q), piQ q + sOf q • x.1)

/-- the kernel combination `Σ_l b̃_l U_l` -/
def Wc (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (q : QS m₁ m₂ m₃) (x : XS m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ :=
  ∑ l, x.2 l • uz T hn J (pu G) (zOf q x) l

/-- the equation -/
def Psi (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (qx : QS m₁ m₂ m₃ × XS m₁ m₂ m₃) : XS m₁ m₂ m₃ :=
  (Aq T qx.1 - qx.2.1 - hS (sOf qx.1) • eOf (pu G (zOf qx.1 qx.2)) - Wc T hn J G qx.1 qx.2,
    fun l => listSum l qx.2.1)

/-! ## elementary facts -/

theorem eVec_ne {l : Fin 3} {a : Idx m₁ m₂ m₃} (h : l ≠ listOf a) : (eVec l : Idx m₁ m₂ m₃ → ℂ) a = 0 := by
  rcases a with i | j | k <;> fin_cases l <;> simp_all [eVec, listOf]

theorem eOf_apply (p : Fin 3 → ℂ) (a : Idx m₁ m₂ m₃) : eOf p a = p (listOf a) * eVec (listOf a) a := by
  rw [eOf, Finset.sum_apply, Finset.sum_eq_single (listOf a)]
  · rfl
  · intro l _ hl; simp [eVec_ne hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lg_zero : lg 0 = 0 := by simp [lg]

theorem ex_zero (b : ℂ) : ex b 0 = 1 := by simp [ex, lg_zero]

theorem mem_slit {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
  simp only [Complex.add_re, Complex.one_re]
  linarith [abs_le.1 h1]

theorem hasDerivAt_lg {s : ℂ} (hs : ‖s‖ < 1) : HasDerivAt lg (1 + s)⁻¹ s := by
  have h := ((hasDerivAt_id s).const_add 1).clog (mem_slit hs)
  rw [show lg = fun x => Complex.log (1 + id x) from rfl]
  convert h using 1
  simp [one_div]

theorem differentiableAt_lg {s : ℂ} (hs : ‖s‖ < 1) : DifferentiableAt ℂ lg s := (hasDerivAt_lg hs).differentiableAt

theorem differentiableAt_ex (b : ℂ) {s : ℂ} (hs : ‖s‖ < 1) : DifferentiableAt ℂ (ex b) s :=
  ((differentiableAt_lg hs).neg.mul_const b).cexp

theorem hS_zero : hS 0 = 1 := by
  rw [hS, dslope_same, (hasDerivAt_lg (by simp)).deriv]; simp

theorem gS_zero (b : ℂ) : gS b 0 = -b := by
  rw [gS, dslope_same]
  have h : HasDerivAt (ex b) (Complex.exp (-(lg 0) * b) * (-(1 + 0)⁻¹ * b)) 0 :=
    ((hasDerivAt_lg (by simp)).neg.mul_const b).cexp
  rw [h.deriv]; simp [lg_zero]

theorem s_hS {s : ℂ} (hs : s ≠ 0) : s * hS s = lg s := by
  rw [hS, dslope_of_ne _ hs, slope_def_field, lg_zero, sub_zero, sub_zero]; field_simp

theorem s_gS (b : ℂ) {s : ℂ} (hs : s ≠ 0) : s * gS b s = ex b s - 1 := by
  rw [gS, dslope_of_ne _ hs, slope_def_field, ex_zero, sub_zero]; field_simp

theorem lg_ne_zero {s : ℂ} (hs : ‖s‖ < 1) (h0 : s ≠ 0) : lg s ≠ 0 := by
  intro h
  have h1 : Complex.exp (lg s) = 1 + s := Complex.exp_log (by
    intro h2; have := mem_slit hs; rw [h2] at this; exact Complex.slitPlane_ne_zero this rfl)
  rw [h, Complex.exp_zero] at h1
  exact h0 (by linear_combination -h1)

theorem exp_lg {s : ℂ} (hs : ‖s‖ < 1) : Complex.exp (lg s) = 1 + s :=
  Complex.exp_log (fun h2 => by have := mem_slit hs; rw [h2] at this; exact Complex.slitPlane_ne_zero this rfl)

/-! ## the polar point and `πv` -/

theorem eval_piV (q : QS m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) :
    MvPolynomial.eval (q ∘ some) (PI.piV a) = piQ q a := by
  rw [PI.piV, PV.red0_polarSubE]
  simp only [map_sub, map_mul, eval_X, eval_C, map_sum]
  rfl

theorem wOf_baseQ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : G16.wOf vt = piQ (G16.baseQ vt) := by
  funext a; exact eval_piV (G16.baseQ vt) a

theorem polarPt_some (q : QS m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) :
    G16.polarPt q (some a) = piQ q a + sOf q * eOf (tOf q) a := by
  rw [G16.polarPt, PI.xsE_split, map_add, map_mul, eval_X, eval_rename, eval_rename, eval_piV, eOf_apply, PI.teP]
  simp only [map_mul, eval_X, eval_C]
  rfl

theorem piQ_mem (q : QS m₁ m₂ m₃) : piQ q ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  have : piQ q = G16.wOf (q ∘ some) := by funext a; exact (eval_piV q a).symm
  rw [this]; exact G16.wOf_mem _

theorem sOf_baseQ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : sOf (G16.baseQ vt) = 0 := rfl

theorem zOf_base (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : XS m₁ m₂ m₃) :
    zOf (G16.baseQ vt) x = (0, piQ (G16.baseQ vt)) := by
  simp [zOf, sOf_baseQ, lg_zero]

/-- the list sums of `Aq` at `s = 0` are `p_l = t_l − Σ b_a (πv)_a` -/
theorem listSum_Aq_base (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ)
    (l : Fin 3) : listSum l (Aq T (G16.baseQ vt)) = G16.pOf T vt l := by
  have e : Aq T (G16.baseQ vt) = (fun a => -(bOf T a * piQ (G16.baseQ vt) a)) + eOf (tOf (G16.baseQ vt)) := by
    funext a
    simp only [Aq, sOf_baseQ, gS_zero, ex_zero, Pi.add_apply]
    ring
  rw [e, map_add, S3.listSum_eOf hn]
  simp only [G16.pOf, G16.pP, map_sub, map_sum, map_mul, eval_X, eval_C]
  rw [← wOf_baseQ]
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_neg_distrib, tOf, G16.baseQ, bOf]
  simp only [G16.wOf]
  show _ + vt (Sum.inr l) = _
  ring

end S3.CZ
