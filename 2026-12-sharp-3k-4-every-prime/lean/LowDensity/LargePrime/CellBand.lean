/-
Banded cells: the generic cell theorem of `Cell.lean` for a band of sizes `R ∈ [1/d0, 1/da]`
(`δ = 1/R ∈ [da, d0]`) instead of `R ≥ 1/d0` (`δ ∈ (0, d0]`).

Differences from `Cell.lean` (whose statements are unchanged and reused):
* the Fourier condition is on the domain with `ρ = 1 - 3 da` (the largest Fourier domain of the band)
  instead of `ρ = 1`;
* the physical condition knows `δ ≥ da > 0` and, for `α > 0` (resp. `β > 0`), `α ≥ δ` (resp. `β ≥ δ`),
  since `α` is a positive integer divided by `R`.  This gives the floor `α ≥ da` and the cut
  `σ ≥ μ - α` (from `σ ≥ μ - 3δ + 2α` and `δ ≤ α`), which `physCondB_of_checks` uses together with
  the extra corners `μ' = σ + α`, `λ' = σ + β` of the admissible rectangle;
* the objective condition is for `δ ∈ [da, d0]`.

See `largeprime/SMALL.md` §3 (Theorem S2) and `largeprime/scripts/small/band.py`.
-/
import LowDensity.LargePrime.Cell

open Finset
open scoped Pointwise

namespace LowDensity

noncomputable section

namespace CellCert

variable (K : CellCert)

/-! ### The banded per-cell conditions -/

/-- The scaled Fourier condition (hF) on the domain with `ρ`. -/
def FourierCondB (ρ : ℝ) : Prop :=
  ∀ m, K.m1 ≤ m → m ≤ K.m2 → ∀ s x z, 0 ≤ s → 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ m →
    (s + x ≤ m + ρ ∨ s + z ≤ K.l2 + ρ) → 0 ≤ K.G m s x z

/-- The scaled physical condition (hP) for `δ ∈ [da, d0]`, with the integrality facts
`0 < α → δ ≤ α` and `0 < β → δ ≤ β`. -/
def PhysCondB (d0 da : ℝ) : Prop :=
  ∀ l m, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → ∀ δ, da ≤ δ → δ ≤ d0 →
    ∀ σ α β : ℝ, 0 ≤ σ → 0 ≤ α → 0 ≤ β → α ≤ 1 → β ≤ 1 → σ ≤ l + m + 1 - 3 * δ →
      (0 < α → δ ≤ α) → (0 < β → δ ≤ β) →
      (0 < α → m - 3 * δ + 2 * α ≤ σ) → (0 < β → l - 3 * δ + 2 * β ≤ σ) →
      (σ = 0 → α = 0 ∧ β = 0) →
      K.Phi σ α β ≤ K.Bd l m σ α β (if 0 < σ then 1 else 0) (if 0 < α then 1 else 0)
        (if 0 < β then 1 else 0)

/-- The objective condition (hO) for `δ ∈ [da, d0]`. -/
def ObjCondB (d0 da : ℝ) : Prop :=
  ∀ l m δ N, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → 1 ≤ l → l ≤ m → m ≤ 2 * l → m ≤ 3 →
    da ≤ δ → δ ≤ d0 → 63 / 4 ≤ N → N ≤ 230 → K.obj l m δ N < 0

/-! ### Reduction lemmas (EFFECTIVE.md §§3–5 with the band changes of SMALL.md §3) -/

/-- Lemma O for a band: convexity in `N`. -/
theorem objCondB_of_ends (d0 da : ℝ)
    (hz0 : ∀ l m, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → 0 ≤ K.z0 l m)
    (hO2 : ∀ l m δ, K.l1 ≤ l → l ≤ K.l2 → K.m1 ≤ m → m ≤ K.m2 → 1 ≤ l → l ≤ m → m ≤ 2 * l →
      m ≤ 3 → da ≤ δ → δ ≤ d0 → K.obj l m δ (63 / 4) < 0 ∧ K.obj l m δ 230 < 0) :
    K.ObjCondB d0 da := by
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

/-- Lemma F for the domain with `ρ` (`ρ = 1 - 3 da` for a band): the same checks as
`fourierCond_of_checks`, with `ρ` in place of `1` in the boundary checks (F3), (F4). -/
theorem fourierCondB_of_checks (ρ σ0 s1z : ℝ)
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
      0 ≤ K.G m (m + ρ - x) x (m * zh))
    (FA1 : ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m1 → 0 ≤ K.G K.m1 (K.l2 + ρ - z) x z)
    (FA2 : ∀ x z, 0 ≤ x → x ≤ K.l2 → 0 ≤ z → z ≤ K.m2 → 0 ≤ K.G K.m2 (K.l2 + ρ - z) x z)
    (FA3 : ∀ x z, 0 ≤ x → x ≤ K.l2 → K.m1 ≤ z → z ≤ K.m2 → 0 ≤ K.G z (K.l2 + ρ - z) x z) :
    K.FourierCondB ρ := by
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
    · refine ⟨m + ρ - x, by linarith, ?_⟩
      have hm0 : 0 ≤ m := hz.trans hzm
      rcases eq_or_lt_of_le hm0 with hm0 | hm0
      · have hz0 : z = 0 := le_antisymm (hzm.trans hm0.symm.le) hz
        have h := FB x 0 m hx hxl le_rfl zero_le_one hm1 hm2
        rw [mul_zero] at h
        rw [hz0]
        exact h
      · have h := FB x (z / m) m hx hxl (div_nonneg hz hm0.le) ((div_le_one hm0).2 hzm) hm1 hm2
        rwa [mul_div_cancel₀ z hm0.ne'] at h
    · refine ⟨K.l2 + ρ - z, by linarith, ?_⟩
      have h2 := FA2 x z hx hxl hz hzm2
      rcases le_total z K.m1 with hzm1 | hzm1
      · exact seg_nonneg (fun μ => K.G μ (K.l2 + ρ - z) x z) (hGa _ x z) hm1 hm2
          (FA1 x z hx hxl hz hzm1) h2
      · exact seg_nonneg (fun μ => K.G μ (K.l2 + ρ - z) x z) (hGa _ x z) hzm hm2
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

/-- Lemma P for a band.  Physical checks at the corners `λ' ∈ {l1, l2, σ + e - 2β, σ + β}` and
`μ' ∈ {m1, m2, σ + e - 2α, σ + α}` (`e = 3 d0`; the variable corners only when the corresponding
variable is positive, and only inside the cell), on the polytope `da ≤ α ≤ 1`, `da ≤ β ≤ 1`,
`0 < σ ≤ l2 + m2 + 1 - 3 da`, `σ ≥ μ' - e + 2α`, `σ ≥ μ' - α`, `σ ≥ λ' - e + 2β`, `σ ≥ λ' - β`. -/
theorem physCondB_of_checks (d0 da : ℝ)
    (P0 : ∀ l m, (l = K.l1 ∨ l = K.l2) → (m = K.m1 ∨ m = K.m2) → 0 ≤ K.z0 l m)
    (PS : ∀ l m, (l = K.l1 ∨ l = K.l2) → (m = K.m1 ∨ m = K.m2) →
      ∀ σ, 0 ≤ σ → σ ≤ K.l2 + K.m2 + 1 - 3 * da →
        0 ≤ σ ^ 2 + K.yc l m * σ + (K.z0 l m + K.zA l m + K.zB l m + K.zD l m))
    (PA : ∀ σ α, 0 < σ → σ ≤ K.l2 + K.m2 + 1 - 3 * da → da ≤ α → α ≤ 1 → ∀ l m,
      (l = K.l1 ∨ l = K.l2) →
      (m = K.m1 ∨ m = K.m2 ∨ (m = σ + 3 * d0 - 2 * α ∧ K.m1 ≤ m ∧ m ≤ K.m2) ∨
        (m = σ + α ∧ K.m1 ≤ m ∧ m ≤ K.m2)) →
      m - 3 * d0 + 2 * α ≤ σ → m - α ≤ σ → K.Phi σ α 0 ≤ K.Bd l m σ α 0 1 1 0)
    (PB : ∀ σ β, 0 < σ → σ ≤ K.l2 + K.m2 + 1 - 3 * da → da ≤ β → β ≤ 1 → ∀ l m,
      (l = K.l1 ∨ l = K.l2 ∨ (l = σ + 3 * d0 - 2 * β ∧ K.l1 ≤ l ∧ l ≤ K.l2) ∨
        (l = σ + β ∧ K.l1 ≤ l ∧ l ≤ K.l2)) →
      (m = K.m1 ∨ m = K.m2) →
      l - 3 * d0 + 2 * β ≤ σ → l - β ≤ σ → K.Phi σ 0 β ≤ K.Bd l m σ 0 β 1 0 1)
    (PAB : ∀ σ α β, 0 < σ → σ ≤ K.l2 + K.m2 + 1 - 3 * da → da ≤ α → α ≤ 1 → da ≤ β → β ≤ 1 →
      ∀ l m,
      (l = K.l1 ∨ l = K.l2 ∨ (l = σ + 3 * d0 - 2 * β ∧ K.l1 ≤ l ∧ l ≤ K.l2) ∨
        (l = σ + β ∧ K.l1 ≤ l ∧ l ≤ K.l2)) →
      (m = K.m1 ∨ m = K.m2 ∨ (m = σ + 3 * d0 - 2 * α ∧ K.m1 ≤ m ∧ m ≤ K.m2) ∨
        (m = σ + α ∧ K.m1 ≤ m ∧ m ≤ K.m2)) →
      m - 3 * d0 + 2 * α ≤ σ → m - α ≤ σ → l - 3 * d0 + 2 * β ≤ σ → l - β ≤ σ →
      K.Phi σ α β ≤ K.Bd l m σ α β 1 1 1) :
    K.PhysCondB d0 da := by
  intro l m hl1 hl2 hm1 hm2 δ hδa hδd σ α β hσ hα hβ hα1 hβ1 hσS hαδ hβδ hA hB h0
  have hσmax : σ ≤ K.l2 + K.m2 + 1 - 3 * da := by linarith
  -- the upper corners of the rectangle of admissible `(λ', μ')`
  have hmu : 0 < α → ∃ mu, m ≤ mu ∧
      (mu = K.m1 ∨ mu = K.m2 ∨ (mu = σ + 3 * d0 - 2 * α ∧ K.m1 ≤ mu ∧ mu ≤ K.m2) ∨
        (mu = σ + α ∧ K.m1 ≤ mu ∧ mu ≤ K.m2)) ∧
      mu - 3 * d0 + 2 * α ≤ σ ∧ mu - α ≤ σ := by
    intro hαpos
    have hA' := hA hαpos
    have hαδ' := hαδ hαpos
    have h1 : m ≤ σ + 3 * d0 - 2 * α := by linarith
    have h2 : m ≤ σ + α := by linarith
    rcases le_total K.m2 (σ + 3 * d0 - 2 * α) with hc | hc
    · rcases le_total K.m2 (σ + α) with hc' | hc'
      · exact ⟨K.m2, hm2, Or.inr (Or.inl rfl), by linarith, by linarith⟩
      · exact ⟨σ + α, h2, Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, hc'⟩)), by linarith,
          by linarith⟩
    · rcases le_total (σ + 3 * d0 - 2 * α) (σ + α) with hc' | hc'
      · exact ⟨σ + 3 * d0 - 2 * α, h1, Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, hc⟩)),
          by linarith, by linarith⟩
      · exact ⟨σ + α, h2, Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)), by linarith,
          by linarith⟩
  have hlam : 0 < β → ∃ lam, l ≤ lam ∧
      (lam = K.l1 ∨ lam = K.l2 ∨ (lam = σ + 3 * d0 - 2 * β ∧ K.l1 ≤ lam ∧ lam ≤ K.l2) ∨
        (lam = σ + β ∧ K.l1 ≤ lam ∧ lam ≤ K.l2)) ∧
      lam - 3 * d0 + 2 * β ≤ σ ∧ lam - β ≤ σ := by
    intro hβpos
    have hB' := hB hβpos
    have hβδ' := hβδ hβpos
    have h1 : l ≤ σ + 3 * d0 - 2 * β := by linarith
    have h2 : l ≤ σ + β := by linarith
    rcases le_total K.l2 (σ + 3 * d0 - 2 * β) with hc | hc
    · rcases le_total K.l2 (σ + β) with hc' | hc'
      · exact ⟨K.l2, hl2, Or.inr (Or.inl rfl), by linarith, by linarith⟩
      · exact ⟨σ + β, h2, Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, hc'⟩)), by linarith,
          by linarith⟩
    · rcases le_total (σ + 3 * d0 - 2 * β) (σ + β) with hc' | hc'
      · exact ⟨σ + 3 * d0 - 2 * β, h1, Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, hc⟩)),
          by linarith, by linarith⟩
      · exact ⟨σ + β, h2, Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)), by linarith,
          by linarith⟩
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
    obtain ⟨lam, hllam, hlamc, hlamσ, hlamσ'⟩ := hlam hβpos
    have hβa : da ≤ β := hδa.trans (hβδ hβpos)
    have hc1 : K.l1 - 3 * d0 + 2 * β ≤ σ := by linarith
    have hc1' : K.l1 - β ≤ σ := by linarith
    have hPB := PB σ β hσpos hσmax hβa hβ1
    exact K.Bd_rect hl1 hllam hm1 hm2
      (hPB _ _ (Or.inl rfl) (Or.inl rfl) hc1 hc1') (hPB _ _ hlamc (Or.inl rfl) hlamσ hlamσ')
      (hPB _ _ (Or.inl rfl) (Or.inr rfl) hc1 hc1') (hPB _ _ hlamc (Or.inr rfl) hlamσ hlamσ')
  · -- pattern A: `β = 0 < α`
    subst hβ0
    rw [ite_eq_left hαpos, ite_eq_right (lt_irrefl (0 : ℝ))]
    obtain ⟨mu, hmmu, hmuc, hmuσ, hmuσ'⟩ := hmu hαpos
    have hαa : da ≤ α := hδa.trans (hαδ hαpos)
    have hc1 : K.m1 - 3 * d0 + 2 * α ≤ σ := by linarith
    have hc1' : K.m1 - α ≤ σ := by linarith
    have hPA := PA σ α hσpos hσmax hαa hα1
    exact K.Bd_rect hl1 hl2 hm1 hmmu
      (hPA _ _ (Or.inl rfl) (Or.inl rfl) hc1 hc1') (hPA _ _ (Or.inr rfl) (Or.inl rfl) hc1 hc1')
      (hPA _ _ (Or.inl rfl) hmuc hmuσ hmuσ') (hPA _ _ (Or.inr rfl) hmuc hmuσ hmuσ')
  · -- pattern AB: `α, β > 0`
    rw [ite_eq_left hαpos, ite_eq_left hβpos]
    obtain ⟨mu, hmmu, hmuc, hmuσ, hmuσ'⟩ := hmu hαpos
    obtain ⟨lam, hllam, hlamc, hlamσ, hlamσ'⟩ := hlam hβpos
    have hαa : da ≤ α := hδa.trans (hαδ hαpos)
    have hβa : da ≤ β := hδa.trans (hβδ hβpos)
    have hcm : K.m1 - 3 * d0 + 2 * α ≤ σ := by linarith
    have hcm' : K.m1 - α ≤ σ := by linarith
    have hcl : K.l1 - 3 * d0 + 2 * β ≤ σ := by linarith
    have hcl' : K.l1 - β ≤ σ := by linarith
    have hPAB := PAB σ α β hσpos hσmax hαa hα1 hβa hβ1
    exact K.Bd_rect hl1 hllam hm1 hmmu
      (hPAB _ _ (Or.inl rfl) (Or.inl rfl) hcm hcm' hcl hcl')
      (hPAB _ _ hlamc (Or.inl rfl) hcm hcm' hlamσ hlamσ')
      (hPAB _ _ (Or.inl rfl) hmuc hmuσ hmuσ' hcl hcl')
      (hPAB _ _ hlamc hmuc hmuσ hmuσ' hlamσ hlamσ')

/-! ### The unscaled certificate for a band -/

/-- The hypothesis `hF` of `Extremal.adaptive_bound` for `θ_L`, from `FourierCondB (1 - 3 da)` when
`da R ≤ 1`. -/
theorem toAdaptive_fourier_nonnegB {a b r R da : ℝ} (hR : 0 < R) (hr : r = R - 3)
    (hRa : da * R ≤ 1) (ha : a ≤ K.l2 * R) (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R)
    (hw : K.WNonpos) (hF : K.FourierCondB (1 - 3 * da)) (s x z w : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hxa : x ≤ a) (hzb : z ≤ b) (hsxz : |w| ≤ s * x * z)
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
  have hdom' : s' + x' ≤ m + (1 - 3 * da) ∨ s' + z' ≤ K.l2 + (1 - 3 * da) := by
    rcases hdom with h1 | h1
    · left
      exact le_of_mul_le_mul_left (by linarith : R * (s' + x') ≤ R * (m + (1 - 3 * da))) hR
    · right
      exact le_of_mul_le_mul_left (by linarith : R * (s' + z') ≤ R * (K.l2 + (1 - 3 * da))) hR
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

/-- The hypothesis `hP` of `Extremal.adaptive_bound` for `θ_L` (at real points with
`0 < α → 1 ≤ α`, `0 < β → 1 ≤ β`), from `PhysCondB` when `da R ≤ 1 ≤ d0 R`. -/
theorem toAdaptive_phys_leB {a b r R d0 da : ℝ} (hR : 0 < R) (hr : r = R - 3)
    (ha1 : K.l1 * R ≤ a) (ha2 : a ≤ K.l2 * R) (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R)
    (hRd : 1 ≤ d0 * R) (hRa : da * R ≤ 1) (hP : K.PhysCondB d0 da) (σ α β : ℝ) (hσ : 0 ≤ σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαi : 0 < α → 1 ≤ α) (hβi : 0 < β → 1 ≤ β)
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
  refine hP l m (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR) (1 / R)
    (le_of_mul_le_mul_left (by linarith : R * da ≤ R * (1 / R)) hR)
    (le_of_mul_le_mul_left (by linarith : R * (1 / R) ≤ R * d0) hR) σ' α' β'
    (nonneg_of_mul_nonneg_right hσ hR) (nonneg_of_mul_nonneg_right hα hR)
    (nonneg_of_mul_nonneg_right hβ hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    ?_ ?_ ?_ ?_ ?_ ?_
  · have e : R * (l + m + 1 - 3 * (1 / R)) = R * l + R * m + (R - 3) := by
      linear_combination (-3) * hRδ
    exact le_of_mul_le_mul_left (by rw [e]; linarith) hR
  · intro hpos
    have h1 := hαi (mul_pos hR hpos)
    exact le_of_mul_le_mul_left (by linarith : R * (1 / R) ≤ R * α') hR
  · intro hpos
    have h1 := hβi (mul_pos hR hpos)
    exact le_of_mul_le_mul_left (by linarith : R * (1 / R) ≤ R * β') hR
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

/-- The objective of `θ_L` is negative, from `ObjCondB` when `da R ≤ 1 ≤ d0 R`. -/
theorem toAdaptive_objective_negB {a b r p R d0 da : ℝ} (hR : 0 < R) (hr : r = R - 3)
    (ha1 : K.l1 * R ≤ a) (ha2 : a ≤ K.l2 * R) (hb1 : K.m1 * R ≤ b) (hb2 : b ≤ K.m2 * R)
    (hRa : R ≤ a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) (hb3 : b ≤ 3 * R)
    (hRd : 1 ≤ d0 * R) (hRda : da * R ≤ 1) (hp1 : 63 * R ≤ 4 * p) (hp2 : p ≤ 230 * R)
    (hO : K.ObjCondB d0 da) :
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
    (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith : R * da ≤ R * (1 / R)) hR)
    (le_of_mul_le_mul_left (by linarith) hR) (le_of_mul_le_mul_left (by linarith) hR)
    (le_of_mul_le_mul_left (by linarith) hR)

end CellCert

/-! ### The banded cell theorem -/

variable {p : ℕ} [Fact p.Prime]

/-- **The banded cell theorem.**  If a sorted extremal failure has `(|A|/R, |B|/R)` in the cell,
`R = r + 3` in the band `1/d0 ≤ R ≤ 1/da`, and `63 R ≤ 4p ≤ 920 R`, then the banded cell conditions
give a contradiction through `Extremal.adaptive_bound`. -/
theorem Extremal.cellband_false {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (K : CellCert) (d0 da R : ℝ)
    (hRdef : R = (trioR A B C : ℝ) + 3)
    (hcell : K.l1 * R ≤ A.card ∧ (A.card : ℝ) ≤ K.l2 * R ∧ K.m1 * R ≤ B.card ∧
      (B.card : ℝ) ≤ K.m2 * R)
    (hR : 1 ≤ d0 * R) (hRa : da * R ≤ 1)
    (hp1 : 63 * R ≤ 4 * p) (hp2 : (p : ℝ) ≤ 230 * R)
    (hw : K.WNonpos) (hF : K.FourierCondB (1 - 3 * da)) (hP : K.PhysCondB d0 da)
    (hz : K.ZCond) (hO : K.ObjCondB d0 da) : False := by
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
  have hRa' : R ≤ (A.card : ℝ) := by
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
    (K.toAdaptive_fourier_nonnegB hRpos hr hRa hc2 hc3 hc4 hw hF) (by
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
      have hαi : 0 < (α : ℝ) → 1 ≤ (α : ℝ) := fun hpos => Nat.one_le_cast.2 (Nat.cast_pos.1 hpos)
      have hβi : 0 < (β : ℝ) → 1 ≤ (β : ℝ) := fun hpos => Nat.one_le_cast.2 (Nat.cast_pos.1 hpos)
      have key := K.toAdaptive_phys_leB hRpos hr hc1 hc2 hc3 hc4 hR hRa hP (σ : ℝ) (α : ℝ) (β : ℝ)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hαi hβi hα' hβ' hσ' hA' hB' h0'
      simp only [Nat.cast_pos] at key
      exact key)
  have hneg := K.toAdaptive_objective_negB hRpos hr hc1 hc2 hc3 hc4 hRa' hab' hb2a hb3 hR hRa hp1
    hp2 hO
  linarith

end

end LowDensity

#print axioms LowDensity.CellCert.objCondB_of_ends
#print axioms LowDensity.CellCert.fourierCondB_of_checks
#print axioms LowDensity.CellCert.physCondB_of_checks
#print axioms LowDensity.Extremal.cellband_false
