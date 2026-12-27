import P.S3.Chart1Base

/-!
# S3/Chart1Main — `ChartBase` for every trio (part 2: the chart and its openness)

Lifts `h_j = Σ_l (M⁻¹)_{jl} U_l` (`hfB`: in `K`, `ν(h_j) = e_j`), the chart
`Ψ(b, c) = (e^t, e^{tb}(y(t, v) + Σ_j c_j h_j))` (`PsiC`), holomorphic where `Fn ≠ 0`. Its derivative at a point
`(b₁, 0)` with `Fn b₁ ≠ 0` is injective (`injective_dPsiC`: the `z`-component gives `dt = 0`; then
`tg(dv) + Σ dc_j h_j = 0`, a tangent vector killing `K × K` (`chart_tangent_kills`), so `dc = 0` since
`τ(U₀,U₁,U₂) ≠ 0`; then `dv = 0`). Equal dimensions make it invertible; invertibility persists on a neighbourhood
`B × ball(0, r)`, where the inverse function theorem makes `Ψ` open. **`chartBaseT_of`**: `ChartBaseT T S3` for
every trio with nonempty lists.
-/

open MvPolynomial Matrix Circle Filter Topology Set

noncomputable section

namespace S3.CZ

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {hn : Nonempty3 m₁ m₂ m₃} {J : Finset (Idx m₁ m₂ m₃)}

local notation "PP" => Fin (dE m₁ m₂ m₃ + 1) → ℂ

/-- the lifts `h_j` -/
def hfB (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (j : Fin 3) (b : Fin (dE m₁ m₂ m₃ + 1) → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  ∑ l, (Mf T hn J G b)⁻¹ j l • Uf T hn J G b l

/-- the chart -/
def PsiC (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃) :
    (Fin (dE m₁ m₂ m₃ + 1) → ℂ) × (Fin 3 → ℂ) → ZX m₁ m₂ m₃ → ℂ :=
  S45.TG.chartMap (S45.TG.Xc G T tf vf) (S45.TG.Wc T tf (hfB T hn J G))

/-- the good parameters -/
def Cset (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) : Set (Fin (dE m₁ m₂ m₃ + 1) → ℂ) :=
  {b | b ∈ Upar G ∧ ptf b ∈ O ∧ tf b ≠ 0 ∧ Fn T hn J G b ≠ 0}

theorem isOpen_Cset (hG : IsFocalChart T Rsp G) {O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} (hO : IsOpen O) :
    IsOpen (Cset T hn J G O) := by
  have h1 : IsOpen {b : PP | b ∈ Upar G ∧ Fn T hn J G b ≠ 0} :=
    (differentiableOn_Fn hG).continuousOn.isOpen_inter_preimage (isOpen_Upar G) isOpen_ne
  have h2 : IsOpen {b : PP | ptf b ∈ O} := hO.preimage differentiable_ptf.continuous
  have h3 : IsOpen {b : PP | tf b ≠ 0} := isOpen_ne_fun (continuous_apply 0) continuous_const
  have : Cset T hn J G O = {b : PP | b ∈ Upar G ∧ Fn T hn J G b ≠ 0} ∩ ({b | ptf b ∈ O} ∩ {b | tf b ≠ 0}) := by
    ext b; simp only [Cset, mem_setOf_eq, mem_inter_iff]; tauto
  rw [this]; exact h1.inter (h2.inter h3)

variable {O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))}

theorem Fn_parts {b : PP} (h : Fn T hn J G b ≠ 0) :
    delta T hn J G (ptf b) ≠ 0 ∧ tau3 T (tf b) (Uf T hn J G b 0) (Uf T hn J G b 1) (Uf T hn J G b 2) ≠ 0 ∧
      (Mf T hn J G b).det ≠ 0 := by
  simp only [Fn, mul_ne_zero_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pt_of_C {b : PP} (hb : b ∈ Cset T hn J G O) : G.Pt (tf b) (vf b) :=
  pt_of_box G hb.1 hb.2.2.1 (vf_mem b)

theorem Uf_ker (hG : IsFocalChart T Rsp G) (hcard : J.card = twoK T) {b : PP} (hb : b ∈ Cset T hn J G O)
    (l : Fin 3) : tri (T.tauExp (tf b)) (G.y (tf b) (vf b)) (Uf T hn J G b l) = 0 := by
  have hpt := pt_of_C hb
  have hrank : (T.Lt (ptf b).1 ((ptf b).2 + (ptf b).1 • eOf (pu G (ptf b)))).rank = J.card :=
    (pt_rank hG hpt).trans hcard.symm
  exact kv_ker T hn (z := ptf b) (q := pu G (ptf b)) (vf_mem b) hb.2.2.1 hrank (Fn_parts hb.2.2.2).1 _

theorem hfB_ker (hG : IsFocalChart T Rsp G) (hcard : J.card = twoK T) {b : PP} (hb : b ∈ Cset T hn J G O)
    (j : Fin 3) : hfB T hn J G j b ∈ G.Kker T (tf b) (vf b) := by
  have hk : ∀ l, T.Lt (tf b) (G.y (tf b) (vf b)) *ᵥ Uf T hn J G b l = 0 := fun l =>
    (mem_Kker_iff G T _ _ _).2 (Uf_ker hG hcard hb l)
  show T.Lt (tf b) (G.y (tf b) (vf b)) *ᵥ hfB T hn J G j b = 0
  simp only [hfB, Matrix.mulVec_sum, Matrix.mulVec_smul, hk, smul_zero, Finset.sum_const_zero]

theorem hfB_nu {b : PP} (hb : b ∈ Cset T hn J G O) (j : Fin 3) :
    G.nu (tf b) (vf b) (hfB T hn J G j b) = Pi.single j 1 := by
  rw [hfB, nu_sum]
  funext i
  have hM : (Mf T hn J G b)⁻¹ * Mf T hn J G b = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Fn_parts hb.2.2.2).2.2)
  have := congrFun (congrFun hM j) i
  simp only [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [show (∑ l, (Mf T hn J G b)⁻¹ j l * G.nu (tf b) (vf b) (Uf T hn J G b l) i) =
    ∑ l, (Mf T hn J G b)⁻¹ j l * Mf T hn J G b l i from rfl, this]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-! ## holomorphy -/

theorem differentiableAt_inv_entry (hG : IsFocalChart T Rsp G) {b : PP} (hb : b ∈ Upar G)
    (hdet : (Mf T hn J G b).det ≠ 0) (j l : Fin 3) :
    DifferentiableAt ℂ (fun b => (Mf T hn J G b)⁻¹ j l) b := by
  have hM := fun l j => differentiableAt_Mf (hn := hn) (J := J) hG hb l j
  have hd : DifferentiableAt ℂ (fun b => (Mf T hn J G b).det) b := differentiableAt_det hM
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine (hd.inv hdet).mul (differentiableAt_det fun r c => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : r = l
  · simp only [h, if_true]; exact differentiableAt_const _
  · simp only [h, if_false]; exact hM r c

theorem differentiableAt_hfB (hG : IsFocalChart T Rsp G) {b : PP} (hb : b ∈ Cset T hn J G O) (j : Fin 3) :
    DifferentiableAt ℂ (hfB T hn J G j) b := by
  unfold hfB
  exact DifferentiableAt.fun_sum fun l _ =>
    (differentiableAt_inv_entry hG hb.1 (Fn_parts hb.2.2.2).2.2 j l).smul (differentiableAt_Uf hG hb.1 l)

theorem y_apply (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    G.y t v a = v a + t * ∑ l, G.p t v l * (eVec l : Idx m₁ m₂ m₃ → ℂ) a := by
  simp only [FocalChart.y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

theorem differentiableAt_Xc (hG : IsFocalChart T Rsp G) {b : PP} (hb : b ∈ Upar G) :
    DifferentiableAt ℂ (S45.TG.Xc G T tf vf) b := by
  have hp : DifferentiableAt ℂ (fun b => pu G (ptf b)) b :=
    DifferentiableAt.comp (g := pu G) (f := ptf) b (differentiableAt_pu hG hb) (differentiable_ptf b)
  have ht : DifferentiableAt ℂ (tf : PP → ℂ) b := differentiable_apply 0 b
  have hv : DifferentiableAt ℂ (vf : PP → Idx m₁ m₂ m₃ → ℂ) b := (vfL m₁ m₂ m₃).differentiableAt
  rw [differentiableAt_pi]
  intro o
  rcases o with _ | a
  · exact ht.cexp
  · show DifferentiableAt ℂ (fun b => Complex.exp (tf b * (T.startOf a : ℂ)) * G.y (tf b) (vf b) a) b
    simp only [y_apply]
    refine (ht.mul_const _).cexp.mul ((differentiableAt_pi.1 hv a).add (ht.mul
      (DifferentiableAt.fun_sum fun l _ => (differentiableAt_pi.1 hp l).mul_const _)))

theorem differentiableAt_Wc1 (hG : IsFocalChart T Rsp G) {b : PP} (hb : b ∈ Cset T hn J G O) (j : Fin 3) :
    DifferentiableAt ℂ (S45.TG.Wc T tf (hfB T hn J G) j) b := by
  rw [differentiableAt_pi]
  intro a
  show DifferentiableAt ℂ (fun b => Complex.exp (tf b * (T.startOf a : ℂ)) * hfB T hn J G j b a) b
  exact (((differentiable_apply 0 b).mul_const _).cexp).mul (differentiableAt_pi.1 (differentiableAt_hfB hG hb j) a)

theorem differentiableAt_PsiC (hG : IsFocalChart T Rsp G) {u : PP × (Fin 3 → ℂ)} (hu : u.1 ∈ Cset T hn J G O) :
    DifferentiableAt ℂ (PsiC T hn J G) u := by
  have hX := DifferentiableAt.comp (g := S45.TG.Xc G T tf vf) (f := Prod.fst) u (differentiableAt_Xc hG hu.1)
    differentiableAt_fst
  refine hX.add (DifferentiableAt.fun_sum fun j _ => ?_)
  have hc : DifferentiableAt ℂ (fun u : PP × (Fin 3 → ℂ) => u.2 j) u :=
    differentiableAt_pi.1 differentiableAt_snd j
  have hW : DifferentiableAt ℂ (fun u : PP × (Fin 3 → ℂ) => S45.TG.vecZX (S45.TG.Wc T tf (hfB T hn J G) j u.1)) u := by
    rw [differentiableAt_pi]
    intro o
    rcases o with _ | a
    · exact differentiableAt_const _
    · show DifferentiableAt ℂ (fun u : PP × (Fin 3 → ℂ) => S45.TG.Wc T tf (hfB T hn J G) j u.1 a) u
      exact differentiableAt_pi.1 (DifferentiableAt.comp (g := S45.TG.Wc T tf (hfB T hn J G) j) (f := Prod.fst) u
        (differentiableAt_Wc1 hG hu j) differentiableAt_fst) a
  exact hc.smul hW

end S3.CZ
