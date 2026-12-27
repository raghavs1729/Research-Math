import P.S45.G3Datum
import P.S3.Orbit15Polar

/-!
# S45/G3Chart — the polar shape in the chart for integral `Ω`-combinations of regular sections

* `chart_index`: `O15.polar_index` without the hypothesis `∀ s, 1 ≤ d_s` (the roots argument runs over
  the indices with `d_s ≠ 0`).
* `chart_common`: given one regular section `Y₁` with `g₁ ≠ 0` and polar index `i₀`, EVERY regular section `Y'`
  (any `g'`) has `s λ_{i₀}(Y') ≡ g'` and `λ_t(Y')` integral for `t ≠ i₀`, `d_t ≠ 0` (combination `Y' + Y₁`,
  `Y' + 2Y₁`; w2-a6 l.931–937, `lem:w2-polar`(b) for every regular field).
* `chart_comb`: the same for `v = Σ_j Φ_j b_j`, `Φ_j` integral in `Ω`, with residue `Σ_j Φ_j g_j`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- **the polar index of one section** -/
theorem chart_index {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen T)
    (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (hspan : Y' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰))
    {g : Kvt m₁ m₂ m₃} (hg0 : g ≠ 0) (h3 : PolarIII T Y' g) :
    ∃ i₀, ED.d i₀ = 1 ∧ val (sΩ * lamΩ ED i₀ (fun a => φ (Y' a)) - ψ g) < 1 ∧
      ∀ s, s ≠ i₀ → ED.d s ≠ 0 → val (lamΩ ED s (fun a => φ (Y' a))) ≤ 1 := by
  classical
  obtain ⟨J, hJ, hdet, hJ2, hcoef, hint⟩ := h3
  have hJr : J.card = (omegaGen T).rank := by rw [hJ, rank_chart]
  set N := J.card with hNdef
  have hN : N = ∑ s, 2 * ED.d s := by rw [hJr, ED.sum_d]
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a) with hyh
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a) with hxh
  obtain ⟨hyW, -⟩ := span_facts ED 𝒰 hU Y' hspan
  have hxW : xh ∈ Wsp T := x_mem_Wsp T
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun s => lamΩ ED s yh with ha
  set δ : Ω m₁ m₂ m₃ := φ (omJ T J).det with hδ
  have hδ0 : δ ≠ 0 := (map_ne_zero _).2 hdet
  have hδ' : δ = (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)).det := by
    rw [hδ, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omJ, κz_apply, iota_omega]
  set P : Polynomial (Ω m₁ m₂ m₃) := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hP
  have hchi : (chiE T Y' J).map φ = Polynomial.C δ * P := by
    apply Polynomial.funext
    intro μ
    have hw : (fun c => μ * xh c + (-1) * yh c) ∈ Wsp T := by
      have : (fun c => μ * xh c + (-1) * yh c) = μ • xh + (-1 : Ω m₁ m₂ m₃) • yh := rfl
      rw [this]; exact (Wsp T).add_mem ((Wsp T).smul_mem _ hxW) ((Wsp T).smul_mem _ hyW)
    have hf := factorΩ T ED J hJr _ hw
    rw [← hδ'] at hf
    have hlam : ∀ s, lamΩ ED s (fun c => μ * xh c + (-1) * yh c) = μ - a s := by
      intro s; rw [lamΩ_lin, lamΩ_x]; simp [a]; ring
    simp only [hlam] at hf
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hf, chiE, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [contract, map_sum, map_mul, tauZ_map, ← zΩ_eq]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [xh, yh]; ring
  have hcoefP : ∀ k, φ ((chiE T Y' J).coeff k) = δ * P.coeff k := fun k => by
    rw [← Polynomial.coeff_map, hchi, Polynomial.coeff_C_mul]
  have hrefmap : ∀ k, ψ ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
      Polynomial (Kvt m₁ m₂ m₃)).coeff k) = (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C (ψ g)) ^ 2 :
      Polynomial (Ω m₁ m₂ m₃)).coeff k := fun k => by
    rw [← Polynomial.coeff_map]; simp [Polynomial.map_mul, Polynomial.map_pow]
  have hsv : φ (svE : Kst m₁ m₂ m₃) = sΩ := rfl
  have hφexpr : ∀ e k, φ (svE ^ e * (chiE T Y' J).coeff k / (omJ T J).det) = sΩ ^ e * P.coeff k := by
    intro e k
    rw [map_div₀, map_mul, map_pow, hcoefP, hsv, ← hδ]
    field_simp
  have h1 : ∀ k ≤ N, val (sΩ ^ (N - k) * P.coeff k - (Polynomial.X ^ (N - 2) *
      (Polynomial.X - Polynomial.C (ψ g)) ^ 2 : Polynomial (Ω m₁ m₂ m₃)).coeff k) < 1 := by
    intro k hk
    have := (regRed_val (hcoef k hk)).2
    rwa [hφexpr, hrefmap] at this
  have h2 : ∀ k ≤ N, val (sΩ ^ 2 * P.coeff k) ≤ 1 := by
    intro k hk
    obtain ⟨g', hg'⟩ := hint k hk
    have := (regRed_val hg').1
    rwa [hφexpr] at this
  rw [hN] at h1 h2 hJ2
  rw [hP, ← Circle.S45.Sep.prod_subtype_d ED.d a, ← Circle.S45.Sep.sum_subtype_d ED.d] at h1 h2
  rw [← Circle.S45.Sep.sum_subtype_d ED.d] at hJ2
  obtain ⟨i₀, hdi, hsi, hoth⟩ := roots_polar V (fun i : {s : Fin ED.n // ED.d s ≠ 0} => a i.1) (fun i => ED.d i.1)
    (fun i => Nat.one_le_iff_ne_zero.2 i.2) val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  exact ⟨i₀.1, hdi, hsi, fun s hs hds => hoth ⟨s, hds⟩ fun h => hs (congrArg Subtype.val h)⟩

/-- the hypotheses on one regular section -/
def RegG (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (g : Kvt m₁ m₂ m₃) : Prop :=
  RegSecE (Hgen T) Y' ∧ ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)

theorem RegG.add {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃}
    {g g' : Kvt m₁ m₂ m₃} (h : RegG T Rsp Y g) (h' : RegG T Rsp Y' g') : RegG T Rsp (Y + Y') (g + g') :=
  ⟨regSecE_add h.1 h'.1, fun l => by
    have := regRed_add (h.2 l) (h'.2 l)
    rwa [← usumE_add, ← mul_add] at this⟩

theorem val_add_gt {x y : Ω m₁ m₂ m₃} (hx : 1 < val x) (hy : val y ≤ 1) : 1 < val (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hy hx)]; exact hx

theorem val_two : val (2 : Ω m₁ m₂ m₃) = 1 := by
  have := val_C (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 2 two_ne_zero
  rwa [map_ofNat] at this

/-- **one polar index for all regular sections** -/
theorem chart_common {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    (hB : PolarIIbH T Rsp) {Y₁ : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {g₁ : Kvt m₁ m₂ m₃} (hY₁ : RegG T Rsp Y₁ g₁)
    (hg₁ : g₁ ≠ 0) : ∃ i₀, ED.d i₀ = 1 ∧ ∀ (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g' : Kvt m₁ m₂ m₃),
      RegG T Rsp Y' g' → val (sΩ * lamΩ ED i₀ (fun a => φ (Y' a)) - ψ g') < 1 ∧
        ∀ s, s ≠ i₀ → ED.d s ≠ 0 → val (lamΩ ED s (fun a => φ (Y' a))) ≤ 1 := by
  obtain ⟨i₀, hd₀, hs₀, ho₀⟩ := chart_index ED (Hgen T) le_rfl Y₁ hY₁.1.1 hg₁ (hB Y₁ g₁ hY₁.1 hg₁ hY₁.2)
  have hpol₁ := not_integral_of_polar hg₁ hs₀
  have key : ∀ {Y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃}, RegG T Rsp Y g → g ≠ 0 →
      val (sΩ * lamΩ ED i₀ (fun a => φ (Y a)) - ψ g) < 1 ∧
        ∀ s, s ≠ i₀ → ED.d s ≠ 0 → val (lamΩ ED s (fun a => φ (Y a))) ≤ 1 := by
    intro Y g hY hg
    obtain ⟨i, hdi, hsi, hoi⟩ := chart_index ED (Hgen T) le_rfl Y hY.1.1 hg (hB Y g hY.1 hg hY.2)
    suffices hii : i = i₀ by subst hii; exact ⟨hsi, hoi⟩
    by_contra hne
    have hpol := not_integral_of_polar hg hsi
    obtain ⟨Y₂, g₂, hY₂, hg₂, c, hc, hl⟩ : ∃ (Y₂ : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g₂ : Kvt m₁ m₂ m₃),
        RegG T Rsp Y₂ g₂ ∧ g₂ ≠ 0 ∧ ∃ c : Ω m₁ m₂ m₃, val c = 1 ∧ ∀ s, lamΩ ED s (fun a => φ (Y₂ a)) =
          lamΩ ED s (fun a => φ (Y a)) + c * lamΩ ED s (fun a => φ (Y₁ a)) := by
      by_cases h0 : g + g₁ = 0
      · refine ⟨Y + (Y₁ + Y₁), g + (g₁ + g₁), hY.add (hY₁.add hY₁), ?_, 2, val_two, fun s => ?_⟩
        · rw [← add_assoc, h0, zero_add]; exact hg₁
        · rw [lamΩ_add, lamΩ_add]; ring
      · exact ⟨Y + Y₁, g + g₁, hY.add hY₁, h0, 1, by simp, fun s => by rw [lamΩ_add, one_mul]⟩
    obtain ⟨j, -, -, hoj⟩ := chart_index ED (Hgen T) le_rfl Y₂ hY₂.1.1 hg₂ (hB Y₂ g₂ hY₂.1 hg₂ hY₂.2)
    have hci : val (c * lamΩ ED i (fun a => φ (Y₁ a))) ≤ 1 := by
      rw [map_mul, hc, one_mul]; exact ho₀ i hne (by rw [hdi]; exact one_ne_zero)
    have hji : j = i := by
      by_contra h
      exact absurd (hoj i (Ne.symm h) (by rw [hdi]; exact one_ne_zero)) (not_le.2 (by rw [hl]; exact val_add_gt hpol hci))
    have hc0 : 1 < val (c * lamΩ ED i₀ (fun a => φ (Y₁ a))) := by rw [map_mul, hc, one_mul]; exact hpol₁
    have hj0 : j = i₀ := by
      by_contra h
      have h1 : val (lamΩ ED i₀ (fun a => φ (Y a))) ≤ 1 := hoi i₀ (Ne.symm hne) (by rw [hd₀]; exact one_ne_zero)
      exact absurd (hoj i₀ (Ne.symm h) (by rw [hd₀]; exact one_ne_zero))
        (not_le.2 (by rw [hl, add_comm]; exact val_add_gt hc0 h1))
    exact hne (hji.symm.trans hj0)
  refine ⟨i₀, hd₀, fun Y' g' hY' => ?_⟩
  by_cases hg' : g' = 0
  · subst hg'
    have hsum := hY'.add hY₁
    rw [zero_add] at hsum
    obtain ⟨h1, h2⟩ := key hsum hg₁
    refine ⟨?_, fun s hs hds => ?_⟩
    · have e : sΩ * lamΩ ED i₀ (fun a => φ (Y' a)) - ψ 0 =
          (sΩ * lamΩ ED i₀ (fun a => φ ((Y' + Y₁) a)) - ψ g₁) - (sΩ * lamΩ ED i₀ (fun a => φ (Y₁ a)) - ψ g₁) := by
        rw [lamΩ_add, map_zero]; ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hs₀)
    · have e : lamΩ ED s (fun a => φ (Y' a)) =
          lamΩ ED s (fun a => φ ((Y' + Y₁) a)) - lamΩ ED s (fun a => φ (Y₁ a)) := by rw [lamΩ_add]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (h2 s hs hds) (ho₀ s hs hds))
  · exact key hY' hg'

/-- **integral combinations of regular sections** -/
theorem chart_comb {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T) {i₀ : Fin ED.n}
    (hall : ∀ (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g' : Kvt m₁ m₂ m₃),
      RegG T Rsp Y' g' → val (sΩ * lamΩ ED i₀ (fun a => φ (Y' a)) - ψ g') < 1 ∧
        ∀ s, s ≠ i₀ → ED.d s ≠ 0 → val (lamΩ ED s (fun a => φ (Y' a))) ≤ 1)
    {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g : Fin r → Kvt m₁ m₂ m₃)
    (hb : ∀ j, RegG T Rsp (b j) (g j)) (Φ : Fin r → Ω m₁ m₂ m₃) (hΦ : ∀ j, val (Φ j) ≤ 1) :
    val (sΩ * lamΩ ED i₀ (fun a => ∑ j, Φ j * φ (b j a)) - ∑ j, Φ j * ψ (g j)) < 1 ∧
      ∀ s, s ≠ i₀ → ED.d s ≠ 0 → val (lamΩ ED s (fun a => ∑ j, Φ j * φ (b j a))) ≤ 1 := by
  have hlin : ∀ s, lamΩ ED s (fun a => ∑ j, Φ j * φ (b j a)) = ∑ j, Φ j * lamΩ ED s (fun a => φ (b j a)) := by
    intro s
    simp only [lamΩ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  refine ⟨?_, fun s hs hds => ?_⟩
  · rw [hlin, Finset.mul_sum, ← Finset.sum_sub_distrib]
    by_cases hr : r = 0
    · subst hr; simp
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    have e : sΩ * (Φ j * lamΩ ED i₀ (fun a => φ (b j a))) - Φ j * ψ (g j) =
        Φ j * (sΩ * lamΩ ED i₀ (fun a => φ (b j a)) - ψ (g j)) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hΦ j)) (hall _ _ (hb j)).1
  · rw [hlin]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]; exact mul_le_one' (hΦ j) ((hall _ _ (hb j)).2 s hs hds)

end S3.O15
