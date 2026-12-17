/-
The generic cell theorem (layer 1 of `largeprime/EFFECTIVE.md` §9).

A *cell certificate* `K : CellCert` is a rectangle `[l1, l2] × [m1, m2]` of scaled sizes
`(λ, μ) = (a/R, b/R)` together with coefficients in scaled units (EFFECTIVE.md §2):
* the constant quartic part (`s4 = -1`, `s2x2 s2z2 x4 z4 x2z2`),
* `Ps Px Pz w`, affine in `μ`,
* the physical multipliers `ya yb yc z0 zA zB zD`, affine in `(λ, μ)`.

`K.toAdaptive a b R` is the unscaled certificate `θ_L` fed to `Extremal.adaptive_bound`; Lemma S
(the scaling identities) is `toAdaptive_fourier`, `toAdaptive_phys`, `toAdaptive_physBound` and
`toAdaptive_objective`.

The assembly `Extremal.cell_false` derives a contradiction for an extremal failure with
`(a/R, b/R)` in the cell, `1/R ≤ d0` and `(63/4) R ≤ p ≤ 230 R`, from four per-cell conditions:
`FourierCond` (hF), `PhysCond` (hP), `ZCond` and `ObjCond` (hO), together with `WNonpos`.

The reduction lemmas of EFFECTIVE.md §§3–5 conclude exactly these conditions:
* Lemma F: `fourierCond_of_checks`,
* Lemma P: `physCond_of_checks`,
* Lemma O: `objCond_of_ends`,
plus `zCond_of_corners` and `wNonpos_of_ends` (affine functions are checked at the corners).

Notation: in Lean `λ` is a keyword, so the scaled sizes `(λ, μ)` are called `(l, m)` throughout.
-/
import LowDensity.LargePrime.Adaptive

open Finset
open scoped Pointwise

namespace LowDensity

noncomputable section

/-- A cell certificate in scaled units (EFFECTIVE.md §2). The cell is `[l1, l2] × [m1, m2]`;
`Ps(μ) = Ps0 + Ps1 μ` (likewise `Px`, `Pz`, `w`), `ya(λ, μ) = ya0 + yaL λ + yaM μ` (likewise
`yb yc z0 zA zB zD`), and the quartic part is constant with `s4 = -1`. -/
structure CellCert where
  l1 : ℝ
  l2 : ℝ
  m1 : ℝ
  m2 : ℝ
  s2x2 : ℝ
  s2z2 : ℝ
  x4 : ℝ
  z4 : ℝ
  x2z2 : ℝ
  Ps0 : ℝ
  Ps1 : ℝ
  Px0 : ℝ
  Px1 : ℝ
  Pz0 : ℝ
  Pz1 : ℝ
  w0 : ℝ
  w1 : ℝ
  ya0 : ℝ
  yaL : ℝ
  yaM : ℝ
  yb0 : ℝ
  ybL : ℝ
  ybM : ℝ
  yc0 : ℝ
  ycL : ℝ
  ycM : ℝ
  z00 : ℝ
  z0L : ℝ
  z0M : ℝ
  zA0 : ℝ
  zAL : ℝ
  zAM : ℝ
  zB0 : ℝ
  zBL : ℝ
  zBM : ℝ
  zD0 : ℝ
  zDL : ℝ
  zDM : ℝ

namespace CellCert

variable (K : CellCert)

/-! ### The coefficient functions -/

/-- `Ps(μ)`. -/
def Ps (m : ℝ) : ℝ := K.Ps0 + K.Ps1 * m
/-- `Px(μ)`. -/
def Px (m : ℝ) : ℝ := K.Px0 + K.Px1 * m
/-- `Pz(μ)`. -/
def Pz (m : ℝ) : ℝ := K.Pz0 + K.Pz1 * m
/-- `w(μ)`. -/
def w (m : ℝ) : ℝ := K.w0 + K.w1 * m
/-- `ya(λ, μ)`. -/
def ya (l m : ℝ) : ℝ := K.ya0 + K.yaL * l + K.yaM * m
/-- `yb(λ, μ)`. -/
def yb (l m : ℝ) : ℝ := K.yb0 + K.ybL * l + K.ybM * m
/-- `yc(λ, μ)`. -/
def yc (l m : ℝ) : ℝ := K.yc0 + K.ycL * l + K.ycM * m
/-- `z0(λ, μ)`. -/
def z0 (l m : ℝ) : ℝ := K.z00 + K.z0L * l + K.z0M * m
/-- `zA(λ, μ)`. -/
def zA (l m : ℝ) : ℝ := K.zA0 + K.zAL * l + K.zAM * m
/-- `zB(λ, μ)`. -/
def zB (l m : ℝ) : ℝ := K.zB0 + K.zBL * l + K.zBM * m
/-- `zD(λ, μ)`. -/
def zD (l m : ℝ) : ℝ := K.zD0 + K.zDL * l + K.zDM * m

/-- The quartic part `Q4(s, x, z)` (with `s4 = -1`). -/
def Q4 (s x z : ℝ) : ℝ :=
  -s ^ 4 + K.s2x2 * s ^ 2 * x ^ 2 + K.s2z2 * s ^ 2 * z ^ 2 + K.x4 * x ^ 4 + K.z4 * z ^ 4
    + K.x2z2 * x ^ 2 * z ^ 2

/-- The physical quadratic form `Φ(σ, α, β)` (with `s4 = -1`). -/
def Phi (σ α β : ℝ) : ℝ :=
  -σ ^ 2 + K.s2x2 * σ * α + K.s2z2 * σ * β + K.x4 * α ^ 2 + K.z4 * β ^ 2 + K.x2z2 * α * β

/-- The scaled Fourier form at `w = s x z`:
`G_μ(s,x,z) = Ps(μ)s² + Px(μ)x² + Pz(μ)z² + Q4(s,x,z) + w(μ) s x z`. -/
def G (m s x z : ℝ) : ℝ :=
  K.Ps m * s ^ 2 + K.Px m * x ^ 2 + K.Pz m * z ^ 2 - s ^ 4 + K.s2x2 * s ^ 2 * x ^ 2
    + K.s2z2 * s ^ 2 * z ^ 2 + K.x4 * x ^ 4 + K.z4 * z ^ 4 + K.x2z2 * x ^ 2 * z ^ 2
    + K.w m * s * x * z

/-- The scaled physical bound `Bd(λ, μ; σ, α, β, iS, iA, iB)`. -/
def Bd (l m σ α β iS iA iB : ℝ) : ℝ :=
  K.ya l m * α + K.yb l m * β + K.yc l m * σ + K.z0 l m + K.zA l m * (iS - 4 * iA)
    + K.zB l m * (iS - 4 * iB) + K.zD l m * (iS - 4 * max iA iB)

/-- The scaled objective `obj(λ, μ, δ, N)` of EFFECTIVE.md §2, Lemma S(3), with `ρ = 1 - 3δ` and
`S = λ + μ + ρ`:
`N[ya(λ²−δλ) + yb(μ²−δμ) + yc(S²−δS) + z0(N−δ) + (zA+zB+zD)(3(μ−λ+ρ)+3δ)]
  + Ps(NS−S²) + Px(Nλ−λ²) + Pz(Nμ−μ²) + δN·Φ(S,λ,μ) − Q4(S,λ,μ) + w(Nλμ − λμS)`. -/
def obj (l m δ N : ℝ) : ℝ :=
  N * (K.ya l m * (l ^ 2 - δ * l) + K.yb l m * (m ^ 2 - δ * m)
      + K.yc l m * ((l + m + (1 - 3 * δ)) ^ 2 - δ * (l + m + (1 - 3 * δ)))
      + K.z0 l m * (N - δ)
      + (K.zA l m + K.zB l m + K.zD l m) * (3 * (m - l + (1 - 3 * δ)) + 3 * δ))
    + K.Ps m * (N * (l + m + (1 - 3 * δ)) - (l + m + (1 - 3 * δ)) ^ 2)
    + K.Px m * (N * l - l ^ 2) + K.Pz m * (N * m - m ^ 2)
    + δ * N * K.Phi (l + m + (1 - 3 * δ)) l m - K.Q4 (l + m + (1 - 3 * δ)) l m
    + K.w m * (N * l * m - l * m * (l + m + (1 - 3 * δ)))

/-- The unscaled certificate `θ_L` for sizes `a, b` and `R = r + 3` (so `λ = a/R`, `μ = b/R`). -/
def toAdaptive (a b R : ℝ) : AdaptiveCert where
  ya := R * K.ya (a / R) (b / R)
  yb := R * K.yb (a / R) (b / R)
  yc := R * K.yc (a / R) (b / R)
  z0 := R ^ 2 * K.z0 (a / R) (b / R)
  zA := R ^ 2 * K.zA (a / R) (b / R)
  zB := R ^ 2 * K.zB (a / R) (b / R)
  zD := R ^ 2 * K.zD (a / R) (b / R)
  Ps := R ^ 2 * K.Ps (b / R)
  Px := R ^ 2 * K.Px (b / R)
  Pz := R ^ 2 * K.Pz (b / R)
  s4 := -1
  s2x2 := K.s2x2
  s2z2 := K.s2z2
  x4 := K.x4
  z4 := K.z4
  x2z2 := K.x2z2
  w := R * K.w (b / R)

/-! ### The per-cell conditions -/

/-- `w(μ) ≤ 0` on `[m1, m2]`. -/
def WNonpos : Prop := ∀ m, K.m1 ≤ m → m ≤ K.m2 → K.w m ≤ 0

/-- The scaled Fourier condition (hF). -/
def FourierCond : Prop :=
  ∀ m, K.m1 ≤ m → m ≤ K.m2 → ∀ s x z, 0 ≤ s → 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ m →
    (s + x ≤ m + 1 ∨ s + z ≤ K.l2 + 1) → 0 ≤ K.G m s x z

/-- The scaled physical condition (hP). -/
def PhysCond (d0 : ℝ) : Prop :=
  ∀ l m, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → ∀ δ, 0 < δ → δ ≤ d0 →
    ∀ σ α β : ℝ, 0 ≤ σ → 0 ≤ α → 0 ≤ β → α ≤ 1 → β ≤ 1 → σ ≤ l + m + 1 - 3 * δ →
      (0 < α → m - 3 * δ + 2 * α ≤ σ) → (0 < β → l - 3 * δ + 2 * β ≤ σ) →
      (σ = 0 → α = 0 ∧ β = 0) →
      K.Phi σ α β ≤ K.Bd l m σ α β (if 0 < σ then 1 else 0) (if 0 < α then 1 else 0)
        (if 0 < β then 1 else 0)

/-- Nonnegativity of the counting multipliers on the cell (hz). -/
def ZCond : Prop :=
  ∀ l m, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 →
    0 ≤ K.z0 l m ∧ 0 ≤ K.zA l m ∧ 0 ≤ K.zB l m ∧ 0 ≤ K.zD l m

/-- The objective condition (hO). -/
def ObjCond (d0 : ℝ) : Prop :=
  ∀ l m δ N, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → 1 ≤ l → l ≤ m → m ≤ 2 * l → m ≤ 3 →
    0 ≤ δ → δ ≤ d0 → 63 / 4 ≤ N → N ≤ 230 → K.obj l m δ N < 0

/-! ### Lemma S: scaling identities -/

/-- Lemma S(1). -/
theorem toAdaptive_fourier (a b R s x z w : ℝ) :
    (K.toAdaptive a b R).fourier (R * s) (R * x) (R * z) (R ^ 3 * w) =
      R ^ 4 * (K.Ps (b / R) * s ^ 2 + K.Px (b / R) * x ^ 2 + K.Pz (b / R) * z ^ 2
        + K.Q4 s x z + K.w (b / R) * w) := by
  simp only [toAdaptive, AdaptiveCert.fourier, Q4]
  ring

/-- Lemma S(2), the form. -/
theorem toAdaptive_phys (a b R σ α β : ℝ) :
    (K.toAdaptive a b R).phys (R * σ) (R * α) (R * β) = R ^ 2 * K.Phi σ α β := by
  simp only [toAdaptive, AdaptiveCert.phys, Phi]
  ring

/-- Lemma S(2), the bound. -/
theorem toAdaptive_physBound (a b R σ α β iS iA iB : ℝ) :
    (K.toAdaptive a b R).physBound (R * σ) (R * α) (R * β) iS iA iB =
      R ^ 2 * K.Bd (a / R) (b / R) σ α β iS iA iB := by
  simp only [toAdaptive, AdaptiveCert.physBound, Bd]
  ring

/-- Lemma S(3): `objective(θ_L; a, b, r, p) = R⁴ obj(a/R, b/R, 1/R, p/R)` for `r = R - 3`. -/
theorem toAdaptive_objective (a b r p R : ℝ) (hR : R ≠ 0) (hr : r = R - 3) :
    (K.toAdaptive a b R).objective a b r p = R ^ 4 * K.obj (a / R) (b / R) (1 / R) (p / R) := by
  subst hr
  simp only [toAdaptive, AdaptiveCert.objective, AdaptiveCert.phys, obj, Phi, Q4]
  generalize K.ya (a / R) (b / R) = Ya
  generalize K.yb (a / R) (b / R) = Yb
  generalize K.yc (a / R) (b / R) = Yc
  generalize K.z0 (a / R) (b / R) = Z0
  generalize K.zA (a / R) (b / R) = ZA
  generalize K.zB (a / R) (b / R) = ZB
  generalize K.zD (a / R) (b / R) = ZD
  generalize K.Ps (b / R) = P1
  generalize K.Px (b / R) = P2
  generalize K.Pz (b / R) = P3
  generalize K.w (b / R) = W
  field_simp
  ring

/-! ### Affine interpolation -/

/-- An affine function of one variable that is `≥ 0` at both ends of a segment is `≥ 0` on it. -/
theorem seg_nonneg (F : ℝ → ℝ) (hF : ∀ m, F m = F 0 + m * (F 1 - F 0))
    {m1 m2 m : ℝ} (hm1 : m1 ≤ m) (hm2 : m ≤ m2) (h1 : 0 ≤ F m1) (h2 : 0 ≤ F m2) : 0 ≤ F m := by
  have e1 := hF m1
  have e2 := hF m2
  have e := hF m
  rcases le_total 0 (F 1 - F 0) with hc | hc
  · have := mul_le_mul_of_nonneg_left hm1 hc
    linarith
  · have := mul_le_mul_of_nonpos_left hm2 hc
    linarith

/-- An affine function of two variables that is `≥ 0` at the four corners of a rectangle is
`≥ 0` on it. -/
theorem rect_nonneg (F : ℝ → ℝ → ℝ)
    (hF : ∀ l m, F l m = F 0 0 + l * (F 1 0 - F 0 0) + m * (F 0 1 - F 0 0))
    {l1 l2 m1 m2 l m : ℝ} (hl1 : l1 ≤ l) (hl2 : l ≤ l2) (hm1 : m1 ≤ m) (hm2 : m ≤ m2)
    (h11 : 0 ≤ F l1 m1) (h21 : 0 ≤ F l2 m1) (h12 : 0 ≤ F l1 m2) (h22 : 0 ≤ F l2 m2) :
    0 ≤ F l m := by
  have e11 := hF l1 m1
  have e21 := hF l2 m1
  have e12 := hF l1 m2
  have e22 := hF l2 m2
  have e := hF l m
  rcases le_total 0 (F 1 0 - F 0 0) with hL | hL <;>
    rcases le_total 0 (F 0 1 - F 0 0) with hM | hM
  · have := mul_le_mul_of_nonneg_left hl1 hL
    have := mul_le_mul_of_nonneg_left hm1 hM
    linarith
  · have := mul_le_mul_of_nonneg_left hl1 hL
    have := mul_le_mul_of_nonpos_left hm2 hM
    linarith
  · have := mul_le_mul_of_nonpos_left hl2 hL
    have := mul_le_mul_of_nonneg_left hm1 hM
    linarith
  · have := mul_le_mul_of_nonpos_left hl2 hL
    have := mul_le_mul_of_nonpos_left hm2 hM
    linarith

theorem G_affine (m s x z : ℝ) :
    K.G m s x z = K.G 0 s x z + m * (K.G 1 s x z - K.G 0 s x z) := by
  simp only [G, Ps, Px, Pz, w]
  ring

/-- `Bd - Φ` is affine in `(λ, μ)`, so it is `≥ 0` on a rectangle once it is `≥ 0` at its
corners. -/
theorem Bd_rect {σ α β iS iA iB l1 l2 m1 m2 l m : ℝ} (hl1 : l1 ≤ l) (hl2 : l ≤ l2)
    (hm1 : m1 ≤ m) (hm2 : m ≤ m2)
    (h11 : K.Phi σ α β ≤ K.Bd l1 m1 σ α β iS iA iB)
    (h21 : K.Phi σ α β ≤ K.Bd l2 m1 σ α β iS iA iB)
    (h12 : K.Phi σ α β ≤ K.Bd l1 m2 σ α β iS iA iB)
    (h22 : K.Phi σ α β ≤ K.Bd l2 m2 σ α β iS iA iB) :
    K.Phi σ α β ≤ K.Bd l m σ α β iS iA iB := by
  have h : 0 ≤ K.Bd l m σ α β iS iA iB - K.Phi σ α β :=
    rect_nonneg (fun l m => K.Bd l m σ α β iS iA iB - K.Phi σ α β)
      (fun l m => by simp only [Bd, ya, yb, yc, z0, zA, zB, zD]; ring) hl1 hl2 hm1 hm2
      (sub_nonneg.2 h11) (sub_nonneg.2 h21) (sub_nonneg.2 h12) (sub_nonneg.2 h22)
  linarith

theorem Ps_le_max {m : ℝ} (hm1 : K.m1 ≤ m) (hm2 : m ≤ K.m2) :
    K.Ps m ≤ max (K.Ps K.m1) (K.Ps K.m2) := by
  simp only [Ps]
  rcases le_total 0 K.Ps1 with h | h
  · have := mul_le_mul_of_nonneg_left hm2 h
    exact le_max_of_le_right (by linarith)
  · have := mul_le_mul_of_nonpos_left hm1 h
    exact le_max_of_le_left (by linarith)

/-- `ZCond` from the values at the four corners. -/
theorem zCond_of_corners
    (h : ∀ l m, (l = K.l1 ∨ l = K.l2) → (m = K.m1 ∨ m = K.m2) →
      0 ≤ K.z0 l m ∧ 0 ≤ K.zA l m ∧ 0 ≤ K.zB l m ∧ 0 ≤ K.zD l m) : K.ZCond := by
  intro l m hl1 hl2 hm1 hm2
  have c11 := h _ _ (Or.inl rfl) (Or.inl rfl)
  have c21 := h _ _ (Or.inr rfl) (Or.inl rfl)
  have c12 := h _ _ (Or.inl rfl) (Or.inr rfl)
  have c22 := h _ _ (Or.inr rfl) (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rect_nonneg K.z0 (fun l m => by simp only [z0]; ring) hl1 hl2 hm1 hm2
      c11.1 c21.1 c12.1 c22.1
  · exact rect_nonneg K.zA (fun l m => by simp only [zA]; ring) hl1 hl2 hm1 hm2
      c11.2.1 c21.2.1 c12.2.1 c22.2.1
  · exact rect_nonneg K.zB (fun l m => by simp only [zB]; ring) hl1 hl2 hm1 hm2
      c11.2.2.1 c21.2.2.1 c12.2.2.1 c22.2.2.1
  · exact rect_nonneg K.zD (fun l m => by simp only [zD]; ring) hl1 hl2 hm1 hm2
      c11.2.2.2 c21.2.2.2 c12.2.2.2 c22.2.2.2

/-- `WNonpos` from the values at the two ends. -/
theorem wNonpos_of_ends (h1 : K.w K.m1 ≤ 0) (h2 : K.w K.m2 ≤ 0) : K.WNonpos := by
  intro m hm1 hm2
  have h : 0 ≤ -K.w m :=
    seg_nonneg (fun m => -K.w m) (fun m => by simp only [w]; ring) hm1 hm2
      (neg_nonneg.2 h1) (neg_nonneg.2 h2)
  linarith

/-! ### Lemma O -/

/-- `obj` is quadratic in `N` with leading coefficient `z0(λ, μ)`. -/
theorem obj_interp (l m δ N N1 N2 : ℝ) :
    (N2 - N1) * K.obj l m δ N = (N2 - N) * K.obj l m δ N1 + (N - N1) * K.obj l m δ N2
      - K.z0 l m * (N - N1) * (N2 - N) * (N2 - N1) := by
  simp only [obj]
  ring

/-- **Lemma O.** The objective condition from the two values `N = 63/4` and `N = 230`, by
convexity in `N`. -/
theorem objCond_of_ends (d0 : ℝ)
    (hz0 : ∀ l m, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → 0 ≤ K.z0 l m)
    (hO2 : ∀ l m δ, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → 1 ≤ l → l ≤ m → m ≤ 2 * l →
      m ≤ 3 → 0 ≤ δ → δ ≤ d0 → K.obj l m δ (63 / 4) < 0 ∧ K.obj l m δ 230 < 0) :
    K.ObjCond d0 := by
  intro l m δ N hl1 hl2 hm1 hm2 h1l hlm hm2l hm3 hδ0 hδd hN1 hN2
  obtain ⟨o1, o2⟩ := hO2 l m δ hl1 hl2 hm1 hm2 h1l hlm hm2l hm3 hδ0 hδd
  have hz := hz0 l m hl1 hl2 hm1 hm2
  have key := K.obj_interp l m δ N (63 / 4) 230
  have t3 : 0 ≤ K.z0 l m * (N - 63 / 4) * (230 - N) * (230 - 63 / 4) :=
    mul_nonneg (mul_nonneg (mul_nonneg hz (by linarith)) (by linarith)) (by norm_num)
  have t2 : (N - 63 / 4) * K.obj l m δ 230 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) o2.le
  rcases lt_or_eq_of_le hN2 with hN | hN
  · have t1 : (230 - N) * K.obj l m δ (63 / 4) < 0 := mul_neg_of_pos_of_neg (by linarith) o1
    linarith
  · rw [hN]
    exact o2

/-! ### Lemma F -/

/-- `B̂(x, z) = max(Ps(m1), Ps(m2)) + s2x2 x² + s2z2 z²`. -/
def Bhat (x z : ℝ) : ℝ := max (K.Ps K.m1) (K.Ps K.m2) + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2

/-- The interpolation identity for `f(t) = G_μ(t, x, z) = -t⁴ + B t² + C t + D`. -/
theorem G_interp (m si s e x z : ℝ) :
    (e - si) * K.G m s x z = (e - s) * K.G m si x z + (s - si) * K.G m e x z
      + (s - si) * (e - s) * (e - si) * ((si ^ 2 + s ^ 2 + e ^ 2 + si * s + si * e + s * e)
        - (K.Ps m + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2)) := by
  simp only [G]
  ring

/-- The AM–GM minorant `H_{μ,κ}(S, X, Z)` of EFFECTIVE.md §3, (F1) (`S = s²`, `X = x²`, `Z = z²`). -/
def H (m κ S X Z : ℝ) : ℝ :=
  (1 - κ) * K.Ps m * S + K.Px m * X + K.Pz m * Z - S ^ 2 + K.s2x2 * S * X + K.s2z2 * S * Z
    + K.x4 * X ^ 2 + K.z4 * Z ^ 2 + (K.x2z2 - K.w m ^ 2 / (4 * κ * K.Ps m)) * X * Z

/-- AM–GM: `G_μ(s, x, z) ≥ H_{μ,κ}(s², x², z²)` whenever `Ps(μ) > 0` and `κ > 0` (any sign of
`w`). This turns the piecewise checks (F1) into the hypotheses `Fin1`, `Fin2` of Lemma F. -/
theorem H_le_G {m κ : ℝ} (hPs : 0 < K.Ps m) (hκ : 0 < κ) (s x z : ℝ) :
    K.H m κ (s ^ 2) (x ^ 2) (z ^ 2) ≤ K.G m s x z := by
  have hk : 0 < κ * K.Ps m := mul_pos hκ hPs
  have h1 := hPs.ne'
  have h2 := hκ.ne'
  have e : K.G m s x z - K.H m κ (s ^ 2) (x ^ 2) (z ^ 2) =
      (κ * K.Ps m * s + K.w m * x * z / 2) ^ 2 / (κ * K.Ps m) := by
    simp only [G, H]
    field_simp
    ring
  have : 0 ≤ (κ * K.Ps m * s + K.w m * x * z / 2) ^ 2 / (κ * K.Ps m) :=
    div_nonneg (sq_nonneg _) hk.le
  linarith

/-- A function affine in `(x², z²)` that is `≥ 0` at the four corners of a box with `0 ≤ x1`,
`0 ≤ z1` is `≥ 0` on the box. -/
theorem sq_rect_nonneg (F : ℝ → ℝ → ℝ)
    (hF : ∀ X Z, F X Z = F 0 0 + X * (F 1 0 - F 0 0) + Z * (F 0 1 - F 0 0))
    {x1 x2 z1 z2 x z : ℝ} (hx1 : 0 ≤ x1) (hx : x1 ≤ x) (hx2 : x ≤ x2)
    (hz1 : 0 ≤ z1) (hz : z1 ≤ z) (hz2 : z ≤ z2)
    (h : ∀ u v, (u = x1 ∨ u = x2) → (v = z1 ∨ v = z2) → 0 ≤ F (u ^ 2) (v ^ 2)) :
    0 ≤ F (x ^ 2) (z ^ 2) :=
  rect_nonneg F hF (pow_le_pow_left₀ hx1 hx 2) (pow_le_pow_left₀ (hx1.trans hx) hx2 2)
    (pow_le_pow_left₀ hz1 hz 2) (pow_le_pow_left₀ (hz1.trans hz) hz2 2)
    (h _ _ (Or.inl rfl) (Or.inl rfl)) (h _ _ (Or.inr rfl) (Or.inl rfl))
    (h _ _ (Or.inl rfl) (Or.inr rfl)) (h _ _ (Or.inr rfl) (Or.inr rfl))

/-- The hypothesis `hs1z` of Lemma F from the four corners `x ∈ {0, l2}`, `z ∈ {m1, m2}`. -/
theorem hs1z_of_corners (σ0 s1z : ℝ) (hm1 : 0 ≤ K.m1)
    (h : ∀ x z, (x = 0 ∨ x = K.l2) → (z = K.m1 ∨ z = K.m2) → K.Bhat x z / 6 + σ0 ^ 2 ≤ s1z ^ 2) :
    ∀ x z, 0 ≤ x → x ≤ K.l2 → K.m1 ≤ z → z ≤ K.m2 → K.Bhat x z / 6 + σ0 ^ 2 ≤ s1z ^ 2 := by
  intro x z hx hxl hz1 hz2
  have key : 0 ≤ s1z ^ 2 - ((max (K.Ps K.m1) (K.Ps K.m2) + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2) / 6
      + σ0 ^ 2) :=
    sq_rect_nonneg
      (fun X Z => s1z ^ 2 - ((max (K.Ps K.m1) (K.Ps K.m2) + K.s2x2 * X + K.s2z2 * Z) / 6
        + σ0 ^ 2))
      (fun X Z => by ring) le_rfl hx hxl hm1 hz1 hz2
      (fun u v hu hv => sub_nonneg.2 (h u v hu hv))
  simp only [Bhat]
  linarith

/-- In the case (F1′) "covered" (`B̂/6 + σ0² ≥ 0` at the four corners `x ∈ {0, l2}`,
`z ∈ {0, μ}`), the hypothesis `Fin01`/`Fin02` of Lemma F is vacuous. -/
theorem Bhat_nonneg_of_corners (σ0 mu : ℝ)
    (h : ∀ x z, (x = 0 ∨ x = K.l2) → (z = 0 ∨ z = mu) → 0 ≤ K.Bhat x z / 6 + σ0 ^ 2) :
    ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ mu → 0 ≤ K.Bhat x z / 6 + σ0 ^ 2 := by
  intro x z hx hxl hz hzm
  have key : 0 ≤ (max (K.Ps K.m1) (K.Ps K.m2) + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2) / 6 + σ0 ^ 2 :=
    sq_rect_nonneg
      (fun X Z => (max (K.Ps K.m1) (K.Ps K.m2) + K.s2x2 * X + K.s2z2 * Z) / 6 + σ0 ^ 2)
      (fun X Z => by ring) le_rfl hx hxl le_rfl hz hzm h
  simp only [Bhat]
  linarith

/-- **Lemma F.** The scaled Fourier condition from finitely checkable facts: inner points at the
two ends `m1, m2` (`Fin1`, `Fin2`; `Fin01`, `Fin02` cover `s = 0` where `B̂/6 + σ0² < 0`) and on
the diagonal `μ = z` (`Fz`, on the box `s ≤ s1z`), and the two boundary families (`FB`, `FA1`,
`FA2`, `FA3`). Here `σ0` is any real parameter (EFFECTIVE.md uses `σ0 = 1/20`). The boundary checks
are only needed with `≥ 0` (the paper checks `> 0`).

Feeding the checks of EFFECTIVE.md §3: `Fin1`/`Fin2` follow from the piecewise (F1) checks of
`H_{μ,κ}` through `H_le_G`; `Fin01`/`Fin02` are (F1′), and are vacuous by `Bhat_nonneg_of_corners`
in the "covered" case; `hs1z` follows from `hs1z_of_corners`; `Fz` is (F2), `FB` is (F3) and
`FA1`–`FA3` are (F4). -/
theorem fourierCond_of_checks (σ0 s1z : ℝ)
    (Fin1 : ∀ s x z, 0 ≤ s → 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m1 →
      s ^ 2 ≤ K.Bhat x z / 6 + σ0 ^ 2 → 0 ≤ K.G K.m1 s x z)
    (Fin2 : ∀ s x z, 0 ≤ s → 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m2 →
      s ^ 2 ≤ K.Bhat x z / 6 + σ0 ^ 2 → 0 ≤ K.G K.m2 s x z)
    (Fin01 : ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m1 → K.Bhat x z / 6 + σ0 ^ 2 < 0 →
      0 ≤ K.G K.m1 0 x z)
    (Fin02 : ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m2 → K.Bhat x z / 6 + σ0 ^ 2 < 0 →
      0 ≤ K.G K.m2 0 x z)
    (hs1z0 : 0 ≤ s1z)
    (hs1z : ∀ x z, 0 ≤ x → x ≤ K.l2 → K.m1 ≤ z → z ≤ K.m2 →
      K.Bhat x z / 6 + σ0 ^ 2 ≤ s1z ^ 2)
    (Fz : ∀ s x z, 0 ≤ s → s ≤ s1z → 0 ≤ x → x ≤ K.l2 → K.m1 ≤ z → z ≤ K.m2 →
      0 ≤ K.G z s x z)
    (FB : ∀ x zh m, 0 ≤ x → x ≤ K.l2 → 0 ≤ zh → zh ≤ 1 → K.m1 ≤ m → m ≤ K.m2 →
      0 ≤ K.G m (m + 1 - x) x (m * zh))
    (FA1 : ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m1 → 0 ≤ K.G K.m1 (K.l2 + 1 - z) x z)
    (FA2 : ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m2 → 0 ≤ K.G K.m2 (K.l2 + 1 - z) x z)
    (FA3 : ∀ x z, 0 ≤ x → x ≤ K.l2 → K.m1 ≤ z → z ≤ K.m2 → 0 ≤ K.G z (K.l2 + 1 - z) x z) :
    K.FourierCond := by
  intro m hm1 hm2 s x z hs hx hxl hz hzm hdom
  have hzm2 : z ≤ K.m2 := hzm.trans hm2
  have hGa : ∀ t u v μ, K.G μ t u v = K.G 0 t u v + μ * (K.G 1 t u v - K.G 0 t u v) :=
    fun t u v μ => K.G_affine μ t u v
  -- inner points: `t = 0` or `t² ≤ B̂/6 + σ0²`
  have inner : ∀ t, 0 ≤ t → (t = 0 ∨ t ^ 2 ≤ K.Bhat x z / 6 + σ0 ^ 2) → 0 ≤ K.G m t x z := by
    intro t ht hin0
    have hin : (t = 0 ∧ K.Bhat x z / 6 + σ0 ^ 2 < 0) ∨ t ^ 2 ≤ K.Bhat x z / 6 + σ0 ^ 2 := by
      rcases hin0 with rfl | hin0
      · rcases le_or_gt 0 (K.Bhat x z / 6 + σ0 ^ 2) with hT | hT
        · right
          rw [zero_pow two_ne_zero]
          exact hT
        · exact Or.inl ⟨rfl, hT⟩
      · exact Or.inr hin0
    have h2 : 0 ≤ K.G K.m2 t x z := by
      rcases hin with ⟨rfl, hT⟩ | hin
      · exact Fin02 x z hx hxl hz hzm2 hT
      · exact Fin2 t x z ht hx hxl hz hzm2 hin
    rcases le_total z K.m1 with hzm1 | hzm1
    · have h1 : 0 ≤ K.G K.m1 t x z := by
        rcases hin with ⟨rfl, hT⟩ | hin
        · exact Fin01 x z hx hxl hz hzm1 hT
        · exact Fin1 t x z ht hx hxl hz hzm1 hin
      exact seg_nonneg (fun μ => K.G μ t x z) (hGa t x z) hm1 hm2 h1 h2
    · have hts : t ≤ s1z := by
        rcases hin with ⟨rfl, _⟩ | hin
        · exact hs1z0
        · exact (pow_le_pow_iff_left₀ ht hs1z0 two_ne_zero).1
            (hin.trans (hs1z x z hx hxl hzm1 hzm2))
      have h1 : 0 ≤ K.G z t x z := Fz t x z ht hts hx hxl hzm1 hzm2
      exact seg_nonneg (fun μ => K.G μ t x z) (hGa t x z) hzm hm2 h1 h2
  by_cases hin : s = 0 ∨ s ^ 2 ≤ K.Bhat x z / 6 + σ0 ^ 2
  · exact inner s hs hin
  push Not at hin
  obtain ⟨hs0, hsT⟩ := hin
  -- outer points: concavity between `si = √(max T 0)` and the boundary point `e`
  obtain ⟨e, hse, fe⟩ : ∃ e, s ≤ e ∧ 0 ≤ K.G m e x z := by
    rcases hdom with hB | hA
    · refine ⟨m + 1 - x, by linarith, ?_⟩
      have hm0 : 0 ≤ m := hz.trans hzm
      rcases eq_or_lt_of_le hm0 with hm0 | hm0
      · have hz0 : z = 0 := le_antisymm (hzm.trans hm0.symm.le) hz
        have h := FB x 0 m hx hxl le_rfl zero_le_one hm1 hm2
        rw [mul_zero] at h
        rw [hz0]
        exact h
      · have h := FB x (z / m) m hx hxl (div_nonneg hz hm0.le) ((div_le_one hm0).2 hzm) hm1 hm2
        rwa [mul_div_cancel₀ z hm0.ne'] at h
    · refine ⟨K.l2 + 1 - z, by linarith, ?_⟩
      have h2 := FA2 x z hx hxl hz hzm2
      rcases le_total z K.m1 with hzm1 | hzm1
      · exact seg_nonneg (fun μ => K.G μ (K.l2 + 1 - z) x z) (hGa _ x z) hm1 hm2
          (FA1 x z hx hxl hz hzm1) h2
      · exact seg_nonneg (fun μ => K.G μ (K.l2 + 1 - z) x z) (hGa _ x z) hzm hm2
          (FA3 x z hx hxl hzm1 hzm2) h2
  set T := K.Bhat x z / 6 + σ0 ^ 2 with hT
  set si := Real.sqrt (max T 0) with hsi
  have hsi0 : 0 ≤ si := Real.sqrt_nonneg _
  have hsi2 : si ^ 2 = max T 0 := Real.sq_sqrt (le_max_right _ _)
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hsis : si < s := by
    have h1 : si ^ 2 < s ^ 2 := by
      rw [hsi2]
      exact max_lt hsT (by positivity)
    nlinarith
  have hin_si : si = 0 ∨ si ^ 2 ≤ T := by
    rcases le_total 0 T with hT0 | hT0
    · right
      rw [hsi2, max_eq_left hT0]
    · left
      rw [hsi, max_eq_right hT0, Real.sqrt_zero]
  have fsi : 0 ≤ K.G m si x z := inner si hsi0 hin_si
  have hBm : K.Ps m + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2 ≤ 6 * si ^ 2 := by
    have h1 := K.Ps_le_max hm1 hm2
    have h2 : T ≤ si ^ 2 := by
      rw [hsi2]
      exact le_max_left _ _
    have h3 : K.Bhat x z = max (K.Ps K.m1) (K.Ps K.m2) + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2 := rfl
    nlinarith [sq_nonneg σ0]
  have hse' : si ≤ e := by linarith
  have hh : K.Ps m + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2 ≤
      si ^ 2 + s ^ 2 + e ^ 2 + si * s + si * e + s * e := by
    have q1 : si * si ≤ s * s := mul_le_mul hsis.le hsis.le hsi0 hs
    have q2 : si * si ≤ e * e := mul_le_mul hse' hse' hsi0 (by linarith)
    have q3 : si * si ≤ si * s := mul_le_mul_of_nonneg_left hsis.le hsi0
    have q4 : si * si ≤ si * e := mul_le_mul_of_nonneg_left hse' hsi0
    have q5 : si * si ≤ s * e := mul_le_mul hsis.le hse' hsi0 hs
    nlinarith
  have hid := K.G_interp m si s e x z
  have hpos : 0 < e - si := by linarith
  have key : 0 ≤ (e - si) * K.G m s x z := by
    rw [hid]
    have t1 : 0 ≤ (e - s) * K.G m si x z := mul_nonneg (by linarith) fsi
    have t2 : 0 ≤ (s - si) * K.G m e x z := mul_nonneg (by linarith) fe
    have t3 : 0 ≤ (s - si) * (e - s) * (e - si) *
        ((si ^ 2 + s ^ 2 + e ^ 2 + si * s + si * e + s * e)
          - (K.Ps m + K.s2x2 * x ^ 2 + K.s2z2 * z ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le) (by linarith)
    linarith
  exact nonneg_of_mul_nonneg_right key hpos

/-! ### Lemma P -/

theorem Bd_sub_Phi_zero (l m : ℝ) : K.Bd l m 0 0 0 0 0 0 - K.Phi 0 0 0 = K.z0 l m := by
  simp only [Bd, Phi, max_self]
  ring

theorem Bd_sub_Phi_S (l m σ : ℝ) :
    K.Bd l m σ 0 0 1 0 0 - K.Phi σ 0 0 =
      σ ^ 2 + K.yc l m * σ + (K.z0 l m + K.zA l m + K.zB l m + K.zD l m) := by
  simp only [Bd, Phi, max_self]
  ring

/-- **Lemma P.** The scaled physical condition from finitely checkable facts, with
`e = 3 d0` and `Smax = l2 + m2 + 1` (EFFECTIVE.md §4):
* `P0`: `z0 ≥ 0` at the four corners;
* `PS`: at the four corners, `σ² + yc σ + (z0 + zA + zB + zD) ≥ 0` on `[0, Smax]`;
* `PA`, `PB`, `PAB`: for the patterns `α > 0 = β`, `α = 0 < β` and `α, β > 0`, the quadratic
  `Bd(λ', μ') - Φ ≥ 0` for each choice `λ' ∈ {l1, l2, σ + e - 2β}` (the last only when `β > 0`)
  and `μ' ∈ {m1, m2, σ + e - 2α}` (the last only when `α > 0`), on the polytope
  `0 < α ≤ 1`, `0 < β ≤ 1`, `0 < σ ≤ Smax`, `σ ≥ μ' - e + 2α`, `σ ≥ λ' - e + 2β`
  (and `l1 ≤ λ' ≤ l2`, `m1 ≤ μ' ≤ m2` for the variable choices). -/
theorem physCond_of_checks (d0 : ℝ)
    (P0 : ∀ l m, (l = K.l1 ∨ l = K.l2) → (m = K.m1 ∨ m = K.m2) → 0 ≤ K.z0 l m)
    (PS : ∀ l m, (l = K.l1 ∨ l = K.l2) → (m = K.m1 ∨ m = K.m2) →
      ∀ σ, 0 ≤ σ → σ ≤ K.l2 + K.m2 + 1 →
        0 ≤ σ ^ 2 + K.yc l m * σ + (K.z0 l m + K.zA l m + K.zB l m + K.zD l m))
    (PA : ∀ σ α, 0 < σ → σ ≤ K.l2 + K.m2 + 1 → 0 < α → α ≤ 1 → ∀ l m,
      (l = K.l1 ∨ l = K.l2) →
      (m = K.m1 ∨ m = K.m2 ∨ (m = σ + 3 * d0 - 2 * α ∧ K.m1 ≤ m ∧ m ≤ K.m2)) →
      m - 3 * d0 + 2 * α ≤ σ → K.Phi σ α 0 ≤ K.Bd l m σ α 0 1 1 0)
    (PB : ∀ σ β, 0 < σ → σ ≤ K.l2 + K.m2 + 1 → 0 < β → β ≤ 1 → ∀ l m,
      (l = K.l1 ∨ l = K.l2 ∨ (l = σ + 3 * d0 - 2 * β ∧ K.l1 ≤ l ∧ l ≤ K.l2)) →
      (m = K.m1 ∨ m = K.m2) →
      l - 3 * d0 + 2 * β ≤ σ → K.Phi σ 0 β ≤ K.Bd l m σ 0 β 1 0 1)
    (PAB : ∀ σ α β, 0 < σ → σ ≤ K.l2 + K.m2 + 1 → 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → ∀ l m,
      (l = K.l1 ∨ l = K.l2 ∨ (l = σ + 3 * d0 - 2 * β ∧ K.l1 ≤ l ∧ l ≤ K.l2)) →
      (m = K.m1 ∨ m = K.m2 ∨ (m = σ + 3 * d0 - 2 * α ∧ K.m1 ≤ m ∧ m ≤ K.m2)) →
      m - 3 * d0 + 2 * α ≤ σ → l - 3 * d0 + 2 * β ≤ σ → K.Phi σ α β ≤ K.Bd l m σ α β 1 1 1) :
    K.PhysCond d0 := by
  intro l m hl1 hl2 hm1 hm2 δ hδ hδd σ α β hσ hα hβ hα1 hβ1 hσS hA hB h0
  have hσmax : σ ≤ K.l2 + K.m2 + 1 := by linarith
  -- the upper corners of the rectangle of admissible `(λ', μ')`
  have hmu : 0 < α → ∃ mu, m ≤ mu ∧
      (mu = K.m1 ∨ mu = K.m2 ∨ (mu = σ + 3 * d0 - 2 * α ∧ K.m1 ≤ mu ∧ mu ≤ K.m2)) ∧
      mu - 3 * d0 + 2 * α ≤ σ := by
    intro hαpos
    have h1 : m ≤ σ + 3 * d0 - 2 * α := by
      have := hA hαpos
      linarith
    rcases le_total K.m2 (σ + 3 * d0 - 2 * α) with hc | hc
    · exact ⟨K.m2, hm2, Or.inr (Or.inl rfl), by linarith⟩
    · exact ⟨σ + 3 * d0 - 2 * α, h1, Or.inr (Or.inr ⟨rfl, by linarith, hc⟩), by linarith⟩
  have hlam : 0 < β → ∃ lam, l ≤ lam ∧
      (lam = K.l1 ∨ lam = K.l2 ∨ (lam = σ + 3 * d0 - 2 * β ∧ K.l1 ≤ lam ∧ lam ≤ K.l2)) ∧
      lam - 3 * d0 + 2 * β ≤ σ := by
    intro hβpos
    have h1 : l ≤ σ + 3 * d0 - 2 * β := by
      have := hB hβpos
      linarith
    rcases le_total K.l2 (σ + 3 * d0 - 2 * β) with hc | hc
    · exact ⟨K.l2, hl2, Or.inr (Or.inl rfl), by linarith⟩
    · exact ⟨σ + 3 * d0 - 2 * β, h1, Or.inr (Or.inr ⟨rfl, by linarith, hc⟩), by linarith⟩
  rcases eq_or_lt_of_le hσ with hσ0 | hσpos
  · -- `σ = 0`: then `α = β = 0` and `Bd - Φ = z0`
    subst hσ0
    obtain ⟨rfl, rfl⟩ := h0 rfl
    rw [ite_eq_right (lt_irrefl (0 : ℝ))]
    have hz : 0 ≤ K.z0 l m :=
      rect_nonneg K.z0 (fun l m => by simp only [z0]; ring) hl1 hl2 hm1 hm2
        (P0 _ _ (Or.inl rfl) (Or.inl rfl)) (P0 _ _ (Or.inr rfl) (Or.inl rfl))
        (P0 _ _ (Or.inl rfl) (Or.inr rfl)) (P0 _ _ (Or.inr rfl) (Or.inr rfl))
    have e := K.Bd_sub_Phi_zero l m
    linarith
  rw [ite_eq_left hσpos]
  rcases eq_or_lt_of_le hα with hα0 | hαpos <;> rcases eq_or_lt_of_le hβ with hβ0 | hβpos
  · -- `α = β = 0 < σ`
    subst hα0
    subst hβ0
    rw [ite_eq_right (lt_irrefl (0 : ℝ))]
    have hS : ∀ l' m', (l' = K.l1 ∨ l' = K.l2) → (m' = K.m1 ∨ m' = K.m2) →
        K.Phi σ 0 0 ≤ K.Bd l' m' σ 0 0 1 0 0 := by
      intro l' m' hl' hm'
      have h1 := PS l' m' hl' hm' σ hσ hσmax
      have e := K.Bd_sub_Phi_S l' m' σ
      linarith
    exact K.Bd_rect hl1 hl2 hm1 hm2 (hS _ _ (Or.inl rfl) (Or.inl rfl))
      (hS _ _ (Or.inr rfl) (Or.inl rfl)) (hS _ _ (Or.inl rfl) (Or.inr rfl))
      (hS _ _ (Or.inr rfl) (Or.inr rfl))
  · -- pattern B: `α = 0 < β`
    subst hα0
    rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left hβpos]
    obtain ⟨lam, hllam, hlamc, hlamσ⟩ := hlam hβpos
    have hc1 : K.l1 - 3 * d0 + 2 * β ≤ σ := by
      have := hB hβpos
      linarith
    have hPB := PB σ β hσpos hσmax hβpos hβ1
    exact K.Bd_rect hl1 hllam hm1 hm2
      (hPB _ _ (Or.inl rfl) (Or.inl rfl) hc1) (hPB _ _ hlamc (Or.inl rfl) hlamσ)
      (hPB _ _ (Or.inl rfl) (Or.inr rfl) hc1) (hPB _ _ hlamc (Or.inr rfl) hlamσ)
  · -- pattern A: `β = 0 < α`
    subst hβ0
    rw [ite_eq_left hαpos, ite_eq_right (lt_irrefl (0 : ℝ))]
    obtain ⟨mu, hmmu, hmuc, hmuσ⟩ := hmu hαpos
    have hc1 : K.m1 - 3 * d0 + 2 * α ≤ σ := by
      have := hA hαpos
      linarith
    have hPA := PA σ α hσpos hσmax hαpos hα1
    exact K.Bd_rect hl1 hl2 hm1 hmmu
      (hPA _ _ (Or.inl rfl) (Or.inl rfl) hc1) (hPA _ _ (Or.inr rfl) (Or.inl rfl) hc1)
      (hPA _ _ (Or.inl rfl) hmuc hmuσ) (hPA _ _ (Or.inr rfl) hmuc hmuσ)
  · -- pattern AB: `α, β > 0`
    rw [ite_eq_left hαpos, ite_eq_left hβpos]
    obtain ⟨mu, hmmu, hmuc, hmuσ⟩ := hmu hαpos
    obtain ⟨lam, hllam, hlamc, hlamσ⟩ := hlam hβpos
    have hcm : K.m1 - 3 * d0 + 2 * α ≤ σ := by
      have := hA hαpos
      linarith
    have hcl : K.l1 - 3 * d0 + 2 * β ≤ σ := by
      have := hB hβpos
      linarith
    have hPAB := PAB σ α β hσpos hσmax hαpos hα1 hβpos hβ1
    exact K.Bd_rect hl1 hllam hm1 hmmu
      (hPAB _ _ (Or.inl rfl) (Or.inl rfl) hcm hcl) (hPAB _ _ hlamc (Or.inl rfl) hcm hlamσ)
      (hPAB _ _ (Or.inl rfl) hmuc hmuσ hcl) (hPAB _ _ hlamc hmuc hmuσ hlamσ)

/-! ### The unscaled certificate satisfies the hypotheses of `adaptive_bound` -/

theorem toAdaptive_z_nonneg {a b R : ℝ} (hR : 0 < R) (ha1 : K.l1 * R ≤ a) (ha2 : a ≤ K.l2 * R)
    (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R) (hz : K.ZCond) :
    0 ≤ (K.toAdaptive a b R).z0 ∧ 0 ≤ (K.toAdaptive a b R).zA ∧
      0 ≤ (K.toAdaptive a b R).zB ∧ 0 ≤ (K.toAdaptive a b R).zD := by
  obtain ⟨l, rfl⟩ : ∃ l, a = R * l := ⟨a / R, (mul_div_cancel₀ a hR.ne').symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, b = R * m := ⟨b / R, (mul_div_cancel₀ b hR.ne').symm⟩
  have h := hz l m (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
  simp only [toAdaptive, mul_div_cancel_left₀ l hR.ne', mul_div_cancel_left₀ m hR.ne']
  exact ⟨mul_nonneg (sq_nonneg R) h.1, mul_nonneg (sq_nonneg R) h.2.1,
    mul_nonneg (sq_nonneg R) h.2.2.1, mul_nonneg (sq_nonneg R) h.2.2.2⟩

/-- The hypothesis `hF` of `Extremal.adaptive_bound` for `θ_L`, from `FourierCond`. -/
theorem toAdaptive_fourier_nonneg {a b r R : ℝ} (hR : 0 < R) (hr : r = R - 3)
    (ha : a ≤ K.l2 * R) (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R)
    (hw : K.WNonpos) (hF : K.FourierCond) (s x z w : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxa : x ≤ a) (hzb : z ≤ b) (hsxz : |w| ≤ s * x * z)
    (hdom : s + x ≤ b + r ∨ s + z ≤ a + r) :
    0 ≤ (K.toAdaptive a b R).fourier s x z w := by
  obtain ⟨m, rfl⟩ : ∃ m, b = R * m := ⟨b / R, (mul_div_cancel₀ b hR.ne').symm⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = R * s' := ⟨s / R, (mul_div_cancel₀ s hR.ne').symm⟩
  obtain ⟨x', rfl⟩ : ∃ x', x = R * x' := ⟨x / R, (mul_div_cancel₀ x hR.ne').symm⟩
  obtain ⟨z', rfl⟩ : ∃ z', z = R * z' := ⟨z / R, (mul_div_cancel₀ z hR.ne').symm⟩
  obtain ⟨w', rfl⟩ : ∃ w', w = R ^ 3 * w' :=
    ⟨w / R ^ 3, (mul_div_cancel₀ w (pow_pos hR 3).ne').symm⟩
  subst hr
  rw [K.toAdaptive_fourier, mul_div_cancel_left₀ m hR.ne']
  have hs' : 0 ≤ s' := nonneg_of_mul_nonneg_right hs hR
  have hx' : 0 ≤ x' := nonneg_of_mul_nonneg_right hx hR
  have hz' : 0 ≤ z' := nonneg_of_mul_nonneg_right hz hR
  have hm1 : K.m1 ≤ m := le_of_mul_le_mul_left (by linarith) hR
  have hm2 : m ≤ K.m2 := le_of_mul_le_mul_left (by linarith) hR
  have hxl : x' ≤ K.l2 := le_of_mul_le_mul_left (by linarith : R * x' ≤ R * K.l2) hR
  have hzm : z' ≤ m := le_of_mul_le_mul_left hzb hR
  have hdom' : s' + x' ≤ m + 1 ∨ s' + z' ≤ K.l2 + 1 := by
    rcases hdom with h1 | h1
    · left
      exact le_of_mul_le_mul_left (by linarith : R * (s' + x') ≤ R * (m + 1)) hR
    · right
      exact le_of_mul_le_mul_left (by linarith : R * (s' + z') ≤ R * (K.l2 + 1)) hR
  have hww : w' ≤ s' * x' * z' := by
    have h1 : R ^ 3 * w' ≤ R ^ 3 * (s' * x' * z') :=
      calc R ^ 3 * w' ≤ |R ^ 3 * w'| := le_abs_self _
        _ ≤ R * s' * (R * x') * (R * z') := hsxz
        _ = R ^ 3 * (s' * x' * z') := by ring
    exact le_of_mul_le_mul_left h1 (pow_pos hR 3)
  have hG := hF m hm1 hm2 s' x' z' hs' hx' hxl hz' hzm hdom'
  have hwm := hw m hm1 hm2
  have e : K.Ps m * s' ^ 2 + K.Px m * x' ^ 2 + K.Pz m * z' ^ 2 + K.Q4 s' x' z' + K.w m * w'
      = K.G m s' x' z' + K.w m * (w' - s' * x' * z') := by
    simp only [G, Q4]
    ring
  rw [e]
  have h3 : 0 ≤ K.w m * (w' - s' * x' * z') := mul_nonneg_of_nonpos_of_nonpos hwm (by linarith)
  positivity

/-- The hypothesis `hP` of `Extremal.adaptive_bound` for `θ_L` (at real points), from
`PhysCond`. -/
theorem toAdaptive_phys_le {a b r R d0 : ℝ} (hR : 0 < R) (hr : r = R - 3)
    (ha1 : K.l1 * R ≤ a) (ha2 : a ≤ K.l2 * R) (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R)
    (hRd : 1 ≤ d0 * R) (hP : K.PhysCond d0) (σ α β : ℝ) (hσ : 0 ≤ σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαR : α ≤ R) (hβR : β ≤ R) (hσS : σ ≤ a + b + r) (hA : 0 < α → b - 3 + 2 * α ≤ σ)
    (hB : 0 < β → a - 3 + 2 * β ≤ σ) (h0 : σ = 0 → α = 0 ∧ β = 0) :
    (K.toAdaptive a b R).phys σ α β ≤ (K.toAdaptive a b R).physBound σ α β
      (if 0 < σ then 1 else 0) (if 0 < α then 1 else 0) (if 0 < β then 1 else 0) := by
  obtain ⟨l, rfl⟩ : ∃ l, a = R * l := ⟨a / R, (mul_div_cancel₀ a hR.ne').symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, b = R * m := ⟨b / R, (mul_div_cancel₀ b hR.ne').symm⟩
  obtain ⟨σ', rfl⟩ : ∃ σ', σ = R * σ' := ⟨σ / R, (mul_div_cancel₀ σ hR.ne').symm⟩
  obtain ⟨α', rfl⟩ : ∃ α', α = R * α' := ⟨α / R, (mul_div_cancel₀ α hR.ne').symm⟩
  obtain ⟨β', rfl⟩ : ∃ β', β = R * β' := ⟨β / R, (mul_div_cancel₀ β hR.ne').symm⟩
  subst hr
  have ind : ∀ u : ℝ, (if 0 < R * u then (1 : ℝ) else 0) = if 0 < u then 1 else 0 := by
    intro u
    simp only [mul_pos_iff_of_pos_left hR]
  rw [K.toAdaptive_phys, K.toAdaptive_physBound, mul_div_cancel_left₀ l hR.ne',
    mul_div_cancel_left₀ m hR.ne', ind, ind, ind]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  have hRδ : R * (1 / R) = 1 := by field_simp
  have hδ : 0 < 1 / R := by positivity
  refine hP l m (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR) (1 / R) hδ
    (le_of_mul_le_mul_left (by linarith) hR) σ' α' β' (nonneg_of_mul_nonneg_right hσ hR)
    (nonneg_of_mul_nonneg_right hα hR) (nonneg_of_mul_nonneg_right hβ hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR) ?_ ?_ ?_ ?_
  · have e : R * (l + m + 1 - 3 * (1 / R)) = R * l + R * m + (R - 3) := by
      linear_combination (-3) * hRδ
    exact le_of_mul_le_mul_left (by rw [e]; linarith) hR
  · intro hpos
    have h1 := hA (mul_pos hR hpos)
    have e : R * (m - 3 * (1 / R) + 2 * α') = R * m - 3 + 2 * (R * α') := by
      linear_combination (-3) * hRδ
    exact le_of_mul_le_mul_left (by rw [e]; linarith) hR
  · intro hpos
    have h1 := hB (mul_pos hR hpos)
    have e : R * (l - 3 * (1 / R) + 2 * β') = R * l - 3 + 2 * (R * β') := by
      linear_combination (-3) * hRδ
    exact le_of_mul_le_mul_left (by rw [e]; linarith) hR
  · intro h
    obtain ⟨h1, h2⟩ := h0 (by rw [h, mul_zero])
    exact ⟨(mul_eq_zero.1 h1).resolve_left hR.ne', (mul_eq_zero.1 h2).resolve_left hR.ne'⟩

/-- The objective of `θ_L` is negative, from `ObjCond`. -/
theorem toAdaptive_objective_neg {a b r p R d0 : ℝ} (hR : 0 < R) (hr : r = R - 3)
    (ha1 : K.l1 * R ≤ a) (ha2 : a ≤ K.l2 * R) (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R)
    (hRa : R ≤ a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) (hb3 : b ≤ 3 * R)
    (hRd : 1 ≤ d0 * R) (hp1 : 63 * R ≤ 4 * p) (hp2 : p ≤ 230 * R) (hO : K.ObjCond d0) :
    (K.toAdaptive a b R).objective a b r p < 0 := by
  rw [K.toAdaptive_objective a b r p R hR.ne' hr]
  obtain ⟨l, rfl⟩ : ∃ l, a = R * l := ⟨a / R, (mul_div_cancel₀ a hR.ne').symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, b = R * m := ⟨b / R, (mul_div_cancel₀ b hR.ne').symm⟩
  obtain ⟨N, rfl⟩ : ∃ N, p = R * N := ⟨p / R, (mul_div_cancel₀ p hR.ne').symm⟩
  rw [mul_div_cancel_left₀ l hR.ne', mul_div_cancel_left₀ m hR.ne', mul_div_cancel_left₀ N hR.ne']
  have hRδ : R * (1 / R) = 1 := by field_simp
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  exact hO l m (1 / R) N (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left hab hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (by positivity)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR)

end CellCert

/-! ### The assembly -/

variable {p : ℕ} [Fact p.Prime]

/-- **The cell theorem.** Let `(A, B, C)` be an extremal failure with `|A| ≤ |B| ≤ |C|`,
`R = r + 3`, and suppose `(|A|/R, |B|/R)` lies in the cell of `K`, `1/R ≤ d0` and
`(63/4) R ≤ p ≤ 230 R`. If `K` satisfies the per-cell conditions, this is impossible. -/
theorem Extremal.cell_false {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (K : CellCert) (d0 R : ℝ)
    (hRdef : R = (trioR A B C : ℝ) + 3)
    (hcell : K.l1 * R ≤ A.card ∧ (A.card : ℝ) ≤ K.l2 * R ∧ K.m1 * R ≤ B.card ∧
      (B.card : ℝ) ≤ K.m2 * R)
    (hR : 1 ≤ d0 * R) (hp1 : 63 * R ≤ 4 * p) (hp2 : (p : ℝ) ≤ 230 * R)
    (hw : K.WNonpos) (hF : K.FourierCond) (hP : K.PhysCond d0) (hz : K.ZCond)
    (hO : K.ObjCond d0) : False := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcell
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨_, _, _, _, cA, _, _⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  have hr0' : (0 : ℝ) ≤ (trioR A B C : ℝ) := by exact_mod_cast hr0
  have hRpos : 0 < R := by
    rw [hRdef]
    linarith
  have hr : (trioR A B C : ℝ) = R - 3 := by
    rw [hRdef]
    ring
  have hRa : R ≤ (A.card : ℝ) := by
    have h1 : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    have h2 : ((trioR A B C + 3 : ℤ) : ℝ) ≤ ((A.card : ℤ) : ℝ) := Int.cast_le.2 h1
    push_cast at h2
    rw [hRdef]
    exact h2
  have hab' : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hb2a : (B.card : ℝ) ≤ 2 * A.card := by exact_mod_cast h.card_le_two_mul P hr0 hab hbc
  have hb3 : (B.card : ℝ) ≤ 3 * R := by
    have h1 := h.card_lt_three_mul P hr0 hab hbc
    have h2 : ((B.card : ℤ) : ℝ) < ((3 * (trioR A B C + 3) : ℤ) : ℝ) := Int.cast_lt.2 h1
    push_cast at h2
    rw [hRdef]
    linarith
  have hs : ((A + B).card : ℝ) = A.card + B.card + trioR A B C := by
    exact_mod_cast h.card_add
  obtain ⟨hz0, hzA, hzB, hzD⟩ := K.toAdaptive_z_nonneg hRpos hc1 hc2 hc3 hc4 hz
  have hobj := h.adaptive_bound hab hbc (K.toAdaptive A.card B.card R) hz0 hzA hzB hzD
    (K.toAdaptive_fourier_nonneg hRpos hr hc2 hc3 hc4 hw hF) (by
      intro σ α β hα hβ hσ hA hB h0
      have hα' : (α : ℝ) ≤ R := by
        have h1 : ((α : ℤ) : ℝ) ≤ ((trioR A B C + 3 : ℤ) : ℝ) := Int.cast_le.2 hα
        push_cast at h1
        rw [hRdef]
        exact h1
      have hβ' : (β : ℝ) ≤ R := by
        have h1 : ((β : ℤ) : ℝ) ≤ ((trioR A B C + 3 : ℤ) : ℝ) := Int.cast_le.2 hβ
        push_cast at h1
        rw [hRdef]
        exact h1
      have hσ' : (σ : ℝ) ≤ (A.card : ℝ) + B.card + trioR A B C := by
        rw [← hs]
        exact_mod_cast hσ
      have hA' : 0 < (α : ℝ) → (B.card : ℝ) - 3 + 2 * α ≤ σ := by
        intro hpos
        have h1 := hA (Nat.cast_pos.1 hpos)
        have h2 : (((B.card : ℤ) - 3 + 2 * (α : ℤ) : ℤ) : ℝ) ≤ ((σ : ℤ) : ℝ) := Int.cast_le.2 h1
        push_cast at h2
        exact h2
      have hB' : 0 < (β : ℝ) → (A.card : ℝ) - 3 + 2 * β ≤ σ := by
        intro hpos
        have h1 := hB (Nat.cast_pos.1 hpos)
        have h2 : (((A.card : ℤ) - 3 + 2 * (β : ℤ) : ℤ) : ℝ) ≤ ((σ : ℤ) : ℝ) := Int.cast_le.2 h1
        push_cast at h2
        exact h2
      have h0' : (σ : ℝ) = 0 → (α : ℝ) = 0 ∧ (β : ℝ) = 0 := by
        intro h1
        obtain ⟨h2, h3⟩ := h0 (Nat.cast_eq_zero.1 h1)
        exact ⟨by rw [h2, Nat.cast_zero], by rw [h3, Nat.cast_zero]⟩
      have key := K.toAdaptive_phys_le hRpos hr hc1 hc2 hc3 hc4 hR hP (σ : ℝ) (α : ℝ) (β : ℝ)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hα' hβ' hσ' hA' hB' h0'
      simp only [Nat.cast_pos] at key
      exact key)
  have hneg := K.toAdaptive_objective_neg hRpos hr hc1 hc2 hc3 hc4 hRa hab' hb2a hb3 hR hp1 hp2 hO
  linarith

end

end LowDensity

#print axioms LowDensity.CellCert.toAdaptive_fourier
#print axioms LowDensity.CellCert.toAdaptive_phys
#print axioms LowDensity.CellCert.toAdaptive_physBound
#print axioms LowDensity.CellCert.toAdaptive_objective
#print axioms LowDensity.CellCert.objCond_of_ends
#print axioms LowDensity.CellCert.fourierCond_of_checks
#print axioms LowDensity.CellCert.physCond_of_checks
#print axioms LowDensity.CellCert.zCond_of_corners
#print axioms LowDensity.CellCert.wNonpos_of_ends
#print axioms LowDensity.CellCert.H_le_G
#print axioms LowDensity.CellCert.hs1z_of_corners
#print axioms LowDensity.CellCert.Bhat_nonneg_of_corners
#print axioms LowDensity.Extremal.cell_false
