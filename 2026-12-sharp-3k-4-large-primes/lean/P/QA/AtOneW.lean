import P.QA.WeightC

/-!
# QA/AtOneW — the bound on the weights from the pole order at `z = 1` (`lem:w3-weights`, "the bound")

Near `z = 1` (`t = z − 1`, `w = log t`) the branch above the axis is `W(t) e^{wB} C₁` (`MonoFrame.at1p`), and at
mass `1/4`, `e^{wB} = D^{loc}_{e^{w/4}}` with `D^{loc}_λ = 1 + ((λ − 1)/a) B` (identity on sum-zero vectors, `λ` on the
widths). `C₁` intertwines `D_λ = 1 + (λ − 1) s s*` with `D^{loc}_λ` (`C1_Dq`). So with `λ = t^{−1/4}`:
`C(D_λ k) = Ev p (Λ(t)) (C₁ k)`, `Λ(t) = (t⁻¹ τ_{1+t})(W(t)·, W(t)·, W(t)·)` (`C_Dall_eq`).

**Statement** (`weight_le`). If `Ev p (Λ(t)) k'` has a pole of order at most `e₀` at `t = 0` (`PoleOrd`) and `C k ≠ 0`,
then `q (1/m₁ + 1/m₂ + 1/m₃) ≤ 4 e₀`.
-/

open Matrix Metric Circle Filter Topology Set Complex
open CirclePlan.Poly (closureUV)

noncomputable section

namespace Fuchs

variable {m : ℕ} {x y : Fin m → ℝ}

/-- `1 + ((λ − 1)/a) B` -/
def Dloc (x y : Fin m → ℝ) (lam : ℂ) : Matrix (Fin m) (Fin m) ℂ := 1 + ((lam - 1) / mass x y) • Bmat x y

theorem expB_eq_Dloc (w : ℂ) : expB x y w = Dloc x y (exp (mass x y * w)) := rfl

theorem Bmat_mul_Bmat : Bmat x y * Bmat x y = (mass x y : ℂ) • Bmat x y := by
  rw [Bmat, vecMulVec_mul_vecMulVec]
  congr 1
  rw [← sum_widths]
  simp [dotProduct]

theorem Dloc_mul (h : mass x y ≠ 0) (μ lam : ℂ) : Dloc x y μ * Dloc x y lam = Dloc x y (μ * lam) := by
  have h' : (mass x y : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [Dloc, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Bmat_mul_Bmat, smul_smul]
  rw [show ((μ * lam - 1) / (mass x y : ℂ)) = (μ - 1) / mass x y + (lam - 1) / mass x y +
    (lam - 1) / mass x y * ((μ - 1) / mass x y * mass x y) by field_simp; ring]
  module

theorem Dloc_one : Dloc x y 1 = 1 := by simp [Dloc]

theorem sv_dot_sv (h : Interlacing x y) (hm : 0 < m) : star (sv x y) ⬝ᵥ sv x y = 1 := by
  rw [show star (sv x y) = sv x y by ext i; simp [sv]]
  simp only [sv, dotProduct, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.weight_pos _).le]
  exact_mod_cast h.sum_weight hm

/-- `C₁` intertwines `D_λ` and `D^{loc}_λ` -/
theorem C1_Dq (h : Interlacing x y) (hm : 0 < m) (F : MonoFrame x y) (lam : ℂ) :
    F.C1 * Dq (sv x y) lam = Dloc x y lam * F.C1 := by
  obtain ⟨c, hc⟩ := F.C1_line
  have ha : (mass x y : ℂ) ≠ 0 := by exact_mod_cast (h.mass_pos hm).ne'
  have hss := sv_dot_sv h hm
  have hst : star (sv x y) = sv x y := by ext i; simp [sv]
  refine Matrix.toLin'.injective (LinearMap.ext fun ξ => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec, Dq, Dloc, add_mulVec, one_mulVec, smul_mulVec,
    QA.outer_mulVec, mulVec_add, mulVec_smul, Bmat_mulVec]
  set d := star (sv x y) ⬝ᵥ ξ
  have hξ : sv x y ⬝ᵥ (ξ - d • sv x y) = 0 := by
    have hss' : sv x y ⬝ᵥ sv x y = 1 := by rwa [hst] at hss
    simp only [d, hst, dotProduct_sub, dotProduct_smul, hss', smul_eq_mul, mul_one, sub_self]
  have hsum := F.C1_cov _ hξ
  rw [mulVec_sub, mulVec_smul, hc] at hsum
  have hsum' : ∑ i, (F.C1 *ᵥ ξ) i = d * c * mass x y := by
    have e : ∑ i, (F.C1 *ᵥ ξ - d • c • widths x y) i = 0 := hsum
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_widths] at e
    linear_combination e
  rw [hsum', hc]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {κ : Type} [Fintype κ]
  {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ}

/-- `Λ(t) = (t⁻¹ τ_{1+t})(W(t)·, W(t)·, W(t)·)` -/
def Lam (T : Trio m₁ m₂ m₃) (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) (t : ℂ) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  transform (sig T (1 + t)) (blk3 (WA t) (WB t) (WC t))

/-- the covariant of `Λ(t)` has a pole of order at most `e₀` at `t = 0` (above the axis) -/
def PoleOrd (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (T : Trio m₁ m₂ m₃)
    (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) (e₀ : ℕ) : Prop :=
  ∀ k : κ → Idx m₁ m₂ m₃ → ℂ, ∃ K c : ℝ, 0 < c ∧ ∀ t : ℂ, 0 < t.im → ‖t‖ < c →
    ‖t‖ ^ e₀ * ‖Ev p (Lam T WA WB WC t) k‖ ≤ K

theorem list_at_one {m : ℕ} {x y : Fin m → ℝ} (h : Interlacing x y) (hm : 0 < m) (hmass : mass x y = 1 / 4)
    (F : MonoFrame x y) (w : ℂ) :
    expB x y w * F.C1 * Dq (sv x y) (exp (-w / 4)) = F.C1 := by
  rw [Matrix.mul_assoc, C1_Dq h hm, ← Matrix.mul_assoc, expB_eq_Dloc,
    Dloc_mul (by rw [hmass]; norm_num), hmass, ← Complex.exp_add,
    show ((1 / 4 : ℝ) : ℂ) * w + -w / 4 = 0 by push_cast; ring, Complex.exp_zero, Dloc_one, Matrix.one_mul]

/-- **the constant along `D_λ`, `λ = t^{−1/4}`** -/
theorem C_Dall_eq (hp : IsCovB p) (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e)
    (FC : MonoFrame T.C.b T.C.e) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hmA : T.A.mass = 1 / 4) (hmB : T.B.mass = 1 / 4) (hmC : T.C.mass = 1 / 4)
    (hup : ∀ z : ℂ, 0 < z.im → ∀ k, Ev p (Fp FA FB FC z) k = Cv p FA FB FC k)
    {t : ℂ} (ht : 0 < t.im) (hA : ‖t‖ < Real.exp FA.c1) (hB : ‖t‖ < Real.exp FB.c1)
    (hC : ‖t‖ < Real.exp FC.c1) (k : κ → Idx m₁ m₂ m₃ → ℂ) :
    Cv p FA FB FC (actK (Dall T (exp (-(bL t) / 4))) k) =
      Ev p (Lam T FA.W1 FB.W1 FC.W1 t) (actK (blk3 FA.C1 FB.C1 FC.C1) k) := by
  have hz : 0 < (1 + t).im := by simpa using ht
  have e1 : (1 + t) - 1 = t := by ring
  have hA' := FA.at1p (1 + t) hz (by rwa [e1])
  have hB' := FB.at1p (1 + t) hz (by rwa [e1])
  have hC' := FC.at1p (1 + t) hz (by rwa [e1])
  rw [e1] at hA' hB' hC'
  rw [← hup (1 + t) hz, Fp, hA', hB', hC', Matrix.mul_assoc (FA.W1 t), Matrix.mul_assoc (FB.W1 t),
    Matrix.mul_assoc (FC.W1 t), ← blk3_mul, ← transform_transform, hp, ← actK_mul, Dall, blk3_mul,
    list_at_one (interlacing_of T.A) h₁ hmA, list_at_one (interlacing_of T.B) h₂ hmB,
    list_at_one (interlacing_of T.C) h₃ hmC]
  rfl

/-- **the bound on the weights** -/
theorem weight_le (hp : IsCovB p) {q : ℕ} (hq : IsHom p q) {FA : MonoFrame T.A.b T.A.e}
    {FB : MonoFrame T.B.b T.B.e} {FC : MonoFrame T.C.b T.C.e} (tor : Torus T)
    (hG : ∀ g ∈ closureUV (gU T) (gV T), ∀ k, Cv p FA FB FC (actK g k) = Cv p FA FB FC k)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hmA : T.A.mass = 1 / 4) (hmB : T.B.mass = 1 / 4) (hmC : T.C.mass = 1 / 4)
    (hup : ∀ z : ℂ, 0 < z.im → ∀ k, Ev p (Fp FA FB FC z) k = Cv p FA FB FC k)
    {e₀ : ℕ} (hpole : PoleOrd p T FA.W1 FB.W1 FC.W1 e₀) {k : κ → Idx m₁ m₂ m₃ → ℂ}
    (hk : Cv p FA FB FC k ≠ 0) : (q : ℝ) * (1 / m₁ + 1 / m₂ + 1 / m₃) ≤ 4 * e₀ := by
  set W : ℝ := (q : ℝ) * (1 / m₁ + 1 / m₂ + 1 / m₃)
  by_contra hlt
  push Not at hlt
  obtain ⟨K, c, hc, hK⟩ := hpole (actK (blk3 FA.C1 FB.C1 FC.C1) k)
  set c' := min c (min (Real.exp FA.c1) (min (Real.exp FB.c1) (Real.exp FC.c1)))
  have hc' : 0 < c' := lt_min hc (lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) (Real.exp_pos _)))
  have key : ∀ ε : ℝ, 0 < ε → ε < c' → ‖Cv p FA FB FC k‖ ≤ K * Real.exp (Real.log ε * (W / 4 - e₀)) := by
    intro ε hε hεc
    set t : ℂ := (ε : ℂ) * I
    have htn : ‖t‖ = ε := by simp [t, abs_of_pos hε]
    have hti : 0 < t.im := by simp [t, hε]
    have hlt' : ‖t‖ < c' := by rw [htn]; exact hεc
    have e := C_Dall_eq hp FA FB FC h₁ h₂ h₃ hmA hmB hmC hup hti
      (hlt'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hlt'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hlt'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) k
    have hK' := hK t hti (hlt'.trans_le (min_le_left _ _))
    rw [← e, norm_C_Dall hp hq tor hG h₁ h₂ h₃ k _ (Complex.exp_ne_zero _), Complex.norm_exp] at hK'
    have hre : (-(bL t) / 4).re = -(Real.log ε) / 4 := by
      rw [show -(bL t) / 4 = -(bL t) * (1 / 4 : ℝ) by push_cast; ring, Complex.re_mul_ofReal, Complex.neg_re,
        bL_re, htn]
      ring
    rw [hre, htn, ← Real.exp_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hε] at hK'
    have h3 : Real.exp (Real.log ε * e₀) * Real.exp (-Real.log ε / 4 * W) =
        Real.exp (Real.log ε * (e₀ - W / 4)) := by rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (Real.log ε * (e₀ - W / 4)) * ‖Cv p FA FB FC k‖ ≤ K := by
      rw [← h3]; linarith [hK']
    have h5 : Real.exp (Real.log ε * (W / 4 - e₀)) * Real.exp (Real.log ε * (e₀ - W / 4)) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc ‖Cv p FA FB FC k‖ = Real.exp (Real.log ε * (W / 4 - e₀)) *
          (Real.exp (Real.log ε * (e₀ - W / 4)) * ‖Cv p FA FB FC k‖) := by
          rw [← mul_assoc, h5, one_mul]
      _ ≤ Real.exp (Real.log ε * (W / 4 - e₀)) * K :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = K * Real.exp (Real.log ε * (W / 4 - e₀)) := mul_comm _ _
  have hpos : 0 < W / 4 - e₀ := by linarith
  have hlim : Tendsto (fun ε : ℝ => K * Real.exp (Real.log ε * (W / 4 - e₀))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => Real.log ε * (W / 4 - e₀)) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.atBot_mul_const hpos
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K
  have hle : ‖Cv p FA FB FC k‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hc'] with ε hε using key ε hε.1 hε.2
  exact hk (norm_le_zero_iff.mp hle)

end Fuchs
