import P.S3.Orbit15Galois
import P.S3.PolarStrong

/-!
# S3/Orbit15Polar — the polar eigenform at one plane `𝒰` (B3.15, l.924–930 and l.939–955 of w2-a6.tex)

Statements (named inputs, NOT proved here):
* `PolarIII T Y' g`: conclusion (iii) of `PolarAt` (the corrected B3.14) for one regular section `Y'` with
  output sums `≡ r g`: the coefficient conditions of `χ(μ) = det(μω_J − τ(Y')_J)` (two roots `≡ g/s`, the others
  integral). `PolarAt` asks it for ONE witness `Y'`.
* `PolarAllAt T Rsp 𝒰`: (iii) for EVERY regular section with `g ≠ 0` — the source's Lemma `w2-polar`(b) ("For such
  `Y`", w2-a6 l.857), which Proposition `w2-orbit` uses for the generic local section (l.948–950) and for
  `Y₁ + cY₂` (l.931–937). Statement finding against `PolarAt`/`PolarGap` (∃ witness only).
* `GraphPolar T Rsp ED sℓ`: the eigenform `ℓ` of the graph chart (w2-a6 l.983–1003, proof of `prop:w2-planes`):
  `s·ℓ(Y) ≡ g` for every regular `Y` in the `Ω`-span of `H` with output sums `≡ r g` (`ℓ(Y) = ν_iY/b_i`,
  `b = sr + O(s²)`).

Proved here (compiles, standard axioms): `polar_index` (unique polar index, `d = 1`, others integral: from
`roots_polar` as in `ordOne_core`), `regRed_add`, `polar_of_graph`, `integral_off_polar` (every form other
than `ℓ` is integral on every regular section of `𝒰`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- conclusion (iii) of the polar pair for one regular section `Y'` with sums `≡ r g` -/
def PolarIII (T : Trio m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g : Kvt m₁ m₂ m₃) : Prop :=
  ∃ J : Finset (Idx m₁ m₂ m₃),
    J.card = (contract (T.tauZ zsE) xsE).rank ∧ (omJ T J).det ≠ 0 ∧ 2 ≤ J.card ∧
    (∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE T Y' J).coeff i / (omJ T J).det)
      ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
        Polynomial (Kvt m₁ m₂ m₃)).coeff i)) ∧
    (∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃, RegRed (svE ^ 2 * (chiE T Y' J).coeff i / (omJ T J).det) g')

/-- `PolarAt` unpacked -/
theorem polarAt_unpack {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h : PolarAt T Rsp 𝒰) :
    (∀ Y', RegSecE 𝒰 Y' → ∃ g : Kvt m₁ m₂ m₃, ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) ∧
    ∃ Y', RegSecE 𝒰 Y' ∧ ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ (∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) ∧
      PolarIII T Y' g := by
  obtain ⟨h1, Y', hY', g, hg, hs, J, hJ, hdet, h2, hc, hi⟩ := h
  exact ⟨h1, Y', hY', g, hg, hs, J, hJ, hdet, h2, hc, hi⟩

/-- **B3.14 (iii) for every regular section with `g ≠ 0`** (the source's "for such `Y`") -/
def PolarAllAt (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∀ Y', RegSecE 𝒰 Y' → ∀ g : Kvt m₁ m₂ m₃, g ≠ 0 → (∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) →
    PolarIII T Y' g

/-- **the eigenform of the graph chart** (B3.16): `s ℓ(Y) ≡ g` on regular vectors of `H ⊗ Ω` with sums `≡ r g` -/
def GraphPolar (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (ED : EigenData T) (sℓ : Fin ED.n) :
    Prop :=
  ∀ Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃, (fun a => φ (Y' a)) ∈ Wsp T → (∀ a, ∃ g, RegRed (Y' a) g) →
    ∀ g : Kvt m₁ m₂ m₃, (∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) →
      val (sΩ * lamΩ ED sℓ (fun a => φ (Y' a)) - ψ g) < 1

/-- **the polar index of one section** -/
theorem polar_index {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen T)
    (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (hspan : Y' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰))
    {g : Kvt m₁ m₂ m₃} (hg0 : g ≠ 0) (h3 : PolarIII T Y' g) :
    ∃ i₀, ED.d i₀ = 1 ∧ val (sΩ * lamΩ ED i₀ (fun a => φ (Y' a)) - ψ g) < 1 ∧
      ∀ s, s ≠ i₀ → val (lamΩ ED s (fun a => φ (Y' a))) ≤ 1 := by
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
  obtain ⟨i₀, hdi, hsi, hoth⟩ := roots_polar V a ED.d hd val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  exact ⟨i₀, hdi, hsi, hoth⟩

/-- a value `≡ g/s` with `g ≠ 0` is not integral -/
theorem not_integral_of_polar {y : Ω m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃} (hg0 : g ≠ 0)
    (h : val (sΩ * y - ψ g) < 1) : 1 < val y := by
  have hgu : val (ψ g) = 1 := val_ψ_unit hg0
  have hsa : val (sΩ * y) = 1 := by
    rw [← hgu]; exact Valuation.map_eq_of_sub_lt _ (by rw [hgu]; exact h)
  by_contra hle; push_neg at hle
  have : val (sΩ * y) < 1 := by
    rw [map_mul]
    calc val (sΩ : Ω m₁ m₂ m₃) * val y ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl hle
      _ < 1 := by rw [mul_one]; exact val_s_lt
  rw [hsa] at this; exact lt_irrefl _ this

/-- sums of regular elements -/
theorem regRed_add {f f' : Kst m₁ m₂ m₃} {g g' : Kvt m₁ m₂ m₃} (h : RegRed f g) (h' : RegRed f' g') :
    RegRed (f + f') (g + g') := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  refine ⟨N * D' + N' * D, D * D', by rw [map_mul]; exact mul_ne_zero hD hD', ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← h1, ← h1']; ring
  · simp only [map_mul, map_add] at h2 h2' ⊢
    linear_combination (algebraMap _ (Kvt m₁ m₂ m₃) (red0 D')) * h2 +
      (algebraMap _ (Kvt m₁ m₂ m₃) (red0 D)) * h2'

theorem usumE_add (Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (l : Fin 3) :
    usumE (Y + Y') l = usumE Y l + usumE Y' l := by
  simp [usumE, Finset.sum_add_distrib]

theorem regSecE_add {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)}
    {Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (h : RegSecE 𝒰 Y) (h' : RegSecE 𝒰 Y') : RegSecE 𝒰 (Y + Y') := by
  refine ⟨Submodule.add_mem _ h.1 h'.1, fun a => ?_⟩
  obtain ⟨g, hg⟩ := h.2 a
  obtain ⟨g', hg'⟩ := h'.2 a
  exact ⟨g + g', regRed_add hg hg'⟩

theorem lamΩ_add {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (Y Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) :
    lamΩ ED s (fun a => φ ((Y + Y') a)) = lamΩ ED s (fun a => φ (Y a)) + lamΩ ED s (fun a => φ (Y' a)) := by
  have := lamΩ_lin ED s 1 1 (fun a => φ (Y a)) (fun a => φ (Y' a))
  simp only [one_mul] at this
  rw [← this]; congr 1; funext a; simp

/-- the graph eigenform is polar on every regular section with `g ≠ 0` -/
theorem polar_of_graph {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    {sℓ : Fin ED.n} (hG : GraphPolar T Rsp ED sℓ)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T)
    {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hY : RegSecE 𝒰 Y') {g : Kvt m₁ m₂ m₃} (hg0 : g ≠ 0)
    (hs : ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) :
    1 < val (lamΩ ED sℓ (fun a => φ (Y' a))) :=
  not_integral_of_polar hg0 (hG Y' (span_facts ED 𝒰 hU Y' hY.1).1 hY.2 g hs)

/-- **the forms other than `ℓ` are integral on every regular section with `g ≠ 0`** -/
theorem integral_off_polar' {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hG : GraphPolar T Rsp ED sℓ)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T)
    (hall : PolarAllAt T Rsp 𝒰) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hY : RegSecE 𝒰 Y')
    {g : Kvt m₁ m₂ m₃} (hg0 : g ≠ 0) (hs : ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) :
    ∀ t, t ≠ sℓ → val (lamΩ ED t (fun a => φ (Y' a))) ≤ 1 := by
  obtain ⟨i₀, -, -, hoth⟩ := polar_index ED hd 𝒰 hU Y' hY.1 hg0 (hall Y' hY g hg0 hs)
  have hpol := polar_of_graph ED hG hU hY hg0 hs
  have hi : sℓ = i₀ := by
    by_contra hne
    exact absurd (hoth sℓ hne) (not_le.2 hpol)
  intro t ht
  exact hoth t (hi ▸ ht)

/-- **the forms other than `ℓ` are integral on every regular section** (w2-a6 l.948–950) -/
theorem integral_off_polar {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hG : GraphPolar T Rsp ED sℓ)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T)
    (hpol : PolarAt T Rsp 𝒰) (hall : PolarAllAt T Rsp 𝒰) {Y'' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃}
    (hY : RegSecE 𝒰 Y'') : ∀ t, t ≠ sℓ → val (lamΩ ED t (fun a => φ (Y'' a))) ≤ 1 := by
  obtain ⟨hi, Y', hY', g, hg0, hs, -⟩ := polarAt_unpack hpol
  obtain ⟨g'', hs''⟩ := hi Y'' hY
  by_cases hg'' : g'' = 0
  · -- use `Y'' + Y'`
    have hsum : ∀ l, RegRed (usumE (Y'' + Y') l) (rRespE T Rsp l * g) := by
      intro l
      have := regRed_add (hs'' l) (hs l)
      rw [hg'', mul_zero, zero_add, ← usumE_add] at this
      exact this
    have h1 := integral_off_polar' ED hd hG hU hall (regSecE_add hY hY') hg0 hsum
    have h2 := integral_off_polar' ED hd hG hU hall hY' hg0 hs
    intro t ht
    have e : lamΩ ED t (fun a => φ (Y'' a)) =
        lamΩ ED t (fun a => φ ((Y'' + Y') a)) - lamΩ ED t (fun a => φ (Y' a)) := by
      rw [lamΩ_add]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (h1 t ht) (h2 t ht))
  · exact integral_off_polar' ED hd hG hU hall hY hg'' hs''

end S3.O15
