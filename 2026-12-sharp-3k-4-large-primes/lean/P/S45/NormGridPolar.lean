import P.S45.NormGridLine

/-!
# S45/NormGridPolar — the polar step `Step4P` from `ChartAtTn`, `PolarGap` and `PolarAllGap`

Source: w2-a6 l.854–902 and l.921–927 (`lem:w2-polar`(b): on a regular section with `g ≠ 0` exactly one eigenvalue
`λ_{i₀}` is polar, `s λ_{i₀} ≡ g`, the others are integral), `prop:w2-orbit` first paragraph, and the chart
identification at `T_n` (`ChartAtTn`, `lem:w2-inputs`(b)).

* the polar index does not depend on the section: two regular sections with `g₁, g₂ ≠ 0` and indices `i₁ ≠ i₂`
  give `Y₁ + Y₂` (or `Y₁ + 2Y₂` when `g₁ + g₂ = 0`), a regular section with `g ≠ 0` on which both `λ_{i₁}` and
  `λ_{i₂}` are polar — impossible; a section with `g = 0` is handled through `Y + Y*` (`polar_common`). No graph
  chart is used.
* so on every regular section `s λ_{i₀}` and all `λ_t`, `t ≠ i₀`, are integral, hence (I1 of `ChartAtTn`) on
  `j_n(Y_sec)`; `j_n(f) = ∏_{t∈Δ} λ_t(j_n Y_sec)` and `j_n(T^Q − 1) = κ(z − 1) = s` give `val(j_n((T^Q−1) f)) ≤ 1`;
* (I2) and `T^Q − 1 = (T − T_n) R`, `R(T_n) = Q T_n^{Q−1} ≠ 0`, give `(T − T_n) f` regular at `T_n`.

Proved here (compiles, standard axioms): `polar_common`, `step4PAt_of_chart`, `step4P_of_chart`.
-/

open MvPolynomial Circle S3 S3.PV S3.O15

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)

/-! ### the polar index of a section -/

section Index

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} (ED : EigenData T)

/-- `i` is the (only) polar eigenform on `Y` -/
def IsIdx (Y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (i : Fin ED.n) : Prop :=
  1 < val (lamΩ ED i (fun a => φ (Y a))) ∧ ∀ t, t ≠ i → val (lamΩ ED t (fun a => φ (Y a))) ≤ 1

theorem val_two : val (2 : Ω m₁ m₂ m₃) = 1 := by
  have h : (2 : Ω m₁ m₂ m₃) = φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (MvPolynomial.C 2)) := by
    simp [map_ofNat]
  rw [h]
  exact val_poly_unit (by simp [red0])

theorem isIdx_double {Y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {i : Fin ED.n} (h : IsIdx ED Y i) :
    IsIdx ED (Y + Y) i := by
  have e : ∀ t, lamΩ ED t (fun a => φ ((Y + Y) a)) = 2 * lamΩ ED t (fun a => φ (Y a)) := fun t => by
    rw [lamΩ_add]; ring
  refine ⟨?_, fun t ht => ?_⟩
  · rw [e, map_mul, val_two, one_mul]; exact h.1
  · rw [e, map_mul, val_two, one_mul]; exact h.2 t ht

theorem isIdx_unique {Y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {i j : Fin ED.n} (hi : IsIdx ED Y i)
    (hj : IsIdx ED Y j) : i = j := by
  by_contra h
  exact absurd (hi.2 j (Ne.symm h)) (not_le.2 hj.1)

theorem polar_idx (hd : ∀ s, 1 ≤ ED.d s) {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)}
    (hU : 𝒰 ≤ Hgen T) (hall : PolarAllAt T Rsp 𝒰) {Y : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hY : RegSecE 𝒰 Y) {g : Kvt m₁ m₂ m₃} (hg : g ≠ 0)
    (hs : ∀ l, RegRed (usumE Y l) (rRespE T Rsp l * g)) :
    ∃ i, IsIdx ED Y i ∧ val (sΩ * lamΩ ED i (fun a => φ (Y a)) - ψ g) < 1 := by
  obtain ⟨i, -, h1, h2⟩ := polar_index ED hd 𝒰 hU Y hY.1 hg (hall Y hY g hg hs)
  exact ⟨i, ⟨not_integral_of_polar hg h1, h2⟩, h1⟩

/-- a section `Y₁ + W` with `g ≠ 0` cannot have two polar forms -/
theorem idx_eq_aux (hd : ∀ s, 1 ≤ ED.d s) {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)}
    (hU : 𝒰 ≤ Hgen T) (hall : PolarAllAt T Rsp 𝒰) {Y₁ W : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {i₁ i₂ : Fin ED.n} (h₁ : IsIdx ED Y₁ i₁)
    (h₂ : IsIdx ED W i₂) (hZ : RegSecE 𝒰 (Y₁ + W)) {g : Kvt m₁ m₂ m₃} (hg : g ≠ 0)
    (hs : ∀ l, RegRed (usumE (Y₁ + W) l) (rRespE T Rsp l * g)) : i₁ = i₂ := by
  by_contra hne
  obtain ⟨i, hi, -⟩ := polar_idx ED hd hU hall hZ hg hs
  have k₁ : 1 < val (lamΩ ED i₁ (fun a => φ ((Y₁ + W) a))) := by
    rw [lamΩ_add, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt (h₂.2 i₁ hne) h₁.1)]; exact h₁.1
  have k₂ : 1 < val (lamΩ ED i₂ (fun a => φ ((Y₁ + W) a))) := by
    rw [lamΩ_add, Valuation.map_add_eq_of_lt_right _ (lt_of_le_of_lt (h₁.2 i₂ (Ne.symm hne)) h₂.1)]
    exact h₂.1
  have e₁ : i = i₁ := by
    by_contra h; exact absurd (hi.2 i₁ (Ne.symm h)) (not_le.2 k₁)
  have e₂ : i = i₂ := by
    by_contra h; exact absurd (hi.2 i₂ (Ne.symm h)) (not_le.2 k₂)
  exact hne (e₁.symm.trans e₂)

/-- **the polar index does not depend on the section** -/
theorem idx_eq (hd : ∀ s, 1 ≤ ED.d s) {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)}
    (hU : 𝒰 ≤ Hgen T) (hall : PolarAllAt T Rsp 𝒰) {Y₁ Y₂ : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} (hY₁ : RegSecE 𝒰 Y₁) (hY₂ : RegSecE 𝒰 Y₂)
    {g₁ g₂ : Kvt m₁ m₂ m₃} (hg₂ : g₂ ≠ 0)
    (hs₁ : ∀ l, RegRed (usumE Y₁ l) (rRespE T Rsp l * g₁)) (hs₂ : ∀ l, RegRed (usumE Y₂ l) (rRespE T Rsp l * g₂))
    {i₁ i₂ : Fin ED.n} (h₁ : IsIdx ED Y₁ i₁) (h₂ : IsIdx ED Y₂ i₂) : i₁ = i₂ := by
  by_cases h : g₁ + g₂ = 0
  · refine idx_eq_aux ED hd hU hall h₁ (isIdx_double ED h₂) (regSecE_add hY₁ (regSecE_add hY₂ hY₂))
      (g := g₁ + (g₂ + g₂)) (by rw [← add_assoc, h, zero_add]; exact hg₂) fun l => ?_
    have := regRed_add (hs₁ l) (regRed_add (hs₂ l) (hs₂ l))
    rwa [← usumE_add, ← usumE_add, ← mul_add, ← mul_add] at this
  · refine idx_eq_aux ED hd hU hall h₁ h₂ (regSecE_add hY₁ hY₂) h fun l => ?_
    have := regRed_add (hs₁ l) (hs₂ l)
    rwa [← usumE_add, ← mul_add] at this

/-- **one polar form for all regular sections**: `s λ_{i₀}` and the `λ_t`, `t ≠ i₀`, are integral on every
regular section of `𝒰` -/
theorem polar_common (hd : ∀ s, 1 ≤ ED.d s) {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)}
    (hU : 𝒰 ≤ Hgen T) (hall : PolarAllAt T Rsp 𝒰) (hpol : PolarAt T Rsp 𝒰) :
    ∃ i₀ : Fin ED.n, ∀ Y, RegSecE 𝒰 Y → val (sΩ * lamΩ ED i₀ (fun a => φ (Y a))) ≤ 1 ∧
      ∀ t, t ≠ i₀ → val (lamΩ ED t (fun a => φ (Y a))) ≤ 1 := by
  obtain ⟨hi, Ys, hYs, gs, hgs, hss, -⟩ := polarAt_unpack hpol
  obtain ⟨i₀, hi₀, hpol₀⟩ := polar_idx ED hd hU hall hYs hgs hss
  have hgood : ∀ Y, RegSecE 𝒰 Y → ∀ g : Kvt m₁ m₂ m₃, g ≠ 0 →
      (∀ l, RegRed (usumE Y l) (rRespE T Rsp l * g)) →
      val (sΩ * lamΩ ED i₀ (fun a => φ (Y a))) ≤ 1 ∧
        ∀ t, t ≠ i₀ → val (lamΩ ED t (fun a => φ (Y a))) ≤ 1 := by
    intro Y hY g hg hs
    obtain ⟨i, hiY, hpY⟩ := polar_idx ED hd hU hall hY hg hs
    have e : i = i₀ := idx_eq ED hd hU hall hY hYs hgs hs hss hiY hi₀
    subst e
    refine ⟨?_, hiY.2⟩
    have : sΩ * lamΩ ED i (fun a => φ (Y a)) = (sΩ * lamΩ ED i (fun a => φ (Y a)) - ψ g) + ψ g := by ring
    rw [this]
    exact le_trans (Valuation.map_add _ _ _) (max_le (le_of_lt hpY) (val_ψ_le g))
  refine ⟨i₀, fun Y hY => ?_⟩
  obtain ⟨g, hs⟩ := hi Y hY
  by_cases hg : g = 0
  · have hsum : ∀ l, RegRed (usumE (Y + Ys) l) (rRespE T Rsp l * gs) := by
      intro l
      have := regRed_add (hs l) (hss l)
      rwa [hg, mul_zero, zero_add, ← usumE_add] at this
    obtain ⟨A₁, B₁⟩ := hgood _ (regSecE_add hY hYs) gs hgs hsum
    obtain ⟨A₂, B₂⟩ := hgood _ hYs gs hgs hss
    have e : ∀ t, lamΩ ED t (fun a => φ (Y a)) =
        lamΩ ED t (fun a => φ ((Y + Ys) a)) - lamΩ ED t (fun a => φ (Ys a)) := fun t => by
      rw [lamΩ_add]; ring
    refine ⟨?_, fun t ht => ?_⟩
    · rw [e, mul_sub]
      exact le_trans (Valuation.map_sub _ _ _) (max_le A₁ A₂)
    · rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le (B₁ t ht) (B₂ t ht))
  · exact hgood Y hY g hg hs

end Index

/-! ### dividing `T^Q − 1` by `T − T_n` -/

theorem κz_z : κz (genPt (none : ZX m₁ m₂ m₃) : K) = 1 + sΩ := by
  rw [κz_apply, ι_genPt, polarSubE, aeval_X]
  simp

theorem evalU_T1 (u : ℂˣ) : evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u (LaurentPolynomial.T 1) =
    algebraMap ℂ Rp (u : ℂ) := by
  rw [evalU, LaurentPolynomial.eval₂_T, zpow_one]; rfl

theorem evalU_C (u : ℂˣ) (r : Rp) : evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u (LaurentPolynomial.C r) = r := by
  rw [evalU, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- `PRegAt` of `(T^Q − 1) f` at `w` (`w^Q = 1`) gives `PRegAt` of `(T − w) f` -/
theorem pReg_div (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {u : ℂˣ} (hw : (u : ℂ) ^ Q = 1) (f : Trio.KT m₁ m₂ m₃)
    (h : PRegAt T Q u (phiQ T Q (LaurentPolynomial.T (Q : ℤ) - 1) * f)) :
    PRegAt T Q u (phiQ T Q (lin (u : ℂ)) * f) := by
  obtain ⟨N, D, hND, hD⟩ := h
  set y : LP := LaurentPolynomial.C (algebraMap ℂ Rp (u : ℂ))
  set R : LP := ∑ i ∈ Finset.range Q, LaurentPolynomial.T 1 ^ i * y ^ (Q - 1 - i)
  have hR : R * lin (u : ℂ) = LaurentPolynomial.T (Q : ℤ) - 1 := by
    rw [lin, geom_sum₂_mul, LaurentPolynomial.T_pow, mul_one, ← map_pow, ← map_pow, hw, map_one, map_one]
  refine ⟨N, R * D, ?_, ?_⟩
  · rw [← hND, map_mul, ← hR, map_mul]; ring
  · rw [map_mul]
    refine mul_ne_zero ?_ hD
    have : evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u R = algebraMap ℂ Rp ((Q : ℂ) * (u : ℂ) ^ (Q - 1)) := by
      rw [← geom_sum₂_self, map_sum]
      simp only [R, map_sum, map_mul, map_pow, evalU_T1, evalU_C, y]
    rw [this, Ne, map_eq_zero_iff _ (algebraMap ℂ Rp).injective]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) (pow_ne_zero _ u.ne_zero)

/-! ### the polar step -/

/-- **the polar step at one frame** -/
theorem step4PAt_of_chart {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {dF L Q : ℕ} [NeZero Q] {k : ℕ} (hd : ∀ s, 1 ≤ ED.d s)
    (hU : MM.T.posPlane S3.Rsp Q clO L dF k ≤ Hgen MM.T) (h3 : Step3At MM S3 ED dF L Q k)
    (hch : ∀ n ∈ sPts MM.T Q L, ChartAtTn MM S3 dF L Q k n)
    (hpol : PolarAt MM.T S3.Rsp (MM.T.posPlane S3.Rsp Q clO L dF k))
    (hall : PolarAllAt MM.T S3.Rsp (MM.T.posPlane S3.Rsp Q clO L dF k)) :
    Step4PAt MM S3 ED Δ dF L Q k := by
  classical
  intro _ s hΔs c hc sec hsec n hn
  obtain ⟨i₀, hi₀⟩ := polar_common ED hd hU hall hpol
  obtain ⟨jn, hjψ, hI1, hI2⟩ := hch n hn
  have hsΔ : s ∈ Δ := by
    rw [← hΔs, ← Finset.mem_coe, coe_orbitFinset]; exact mem_orbitSet_self ED s
  have hj1 : 1 ≤ Δ.card := Finset.card_pos.2 ⟨s, hsΔ⟩
  have hjn : Δ.card ≤ ED.n := by simpa using Finset.card_le_univ Δ
  obtain ⟨E, P, hEP⟩ := h3 s Δ.card hj1 hjn c hc sec hsec
  set G := phiQ MM.T Q (LaurentPolynomial.T (Q : ℤ) - 1) * fSec MM.T Q c sec
  have hG : G * phiQ MM.T Q (Dg MM.T Q ^ E) = phiQ MM.T Q ((LaurentPolynomial.T (Q : ℤ) - 1) * P) := by
    rw [map_mul (phiQ MM.T Q) _ P, ← hEP]; ring
  -- `j_n` of the two factors
  have hjT : jn (phiQ MM.T Q (LaurentPolynomial.T (Q : ℤ) - 1)) = sΩ := by
    rw [map_sub, map_one, IK.phi_T, zpow_natCast, ← IK.psiQ_z, map_sub, map_one, hjψ, κz_z]; ring
  obtain ⟨r, β, Ys, hβ, hYs, hw⟩ := hI1 sec hsec
  set w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => jn (MM.T.fieldX Q clO sec a) with hwdef
  have hjf : jn (fSec MM.T Q c sec) =
      MvPolynomial.eval w (MvPolynomial.map (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom c) := by
    have hcomp : jn.comp (IK.psiQ Q) = (κz : K →ₐ[ℂ] Ω m₁ m₂ m₃).toRingHom := RingHom.ext hjψ
    rw [fSec, MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left, hcomp]; rfl
  have hYW : ∀ i, (fun a => φ (Ys i a)) ∈ Wsp MM.T := fun i => (span_facts ED _ hU (Ys i) (hYs i).1).1
  have hwW : w ∈ Wsp MM.T := by
    rw [hw]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYW i)
  have hprod : jn (fSec MM.T Q c sec) = ∏ t ∈ Δ, lamΩ ED t w := by
    rw [hjf, coeffPoly_extend ED hc hwW, hΔs, Finset.esymm_map_val, Finset.powersetCard_self,
      Finset.sum_singleton]
  -- integrality on `w`
  have hint : ∀ t, t ≠ i₀ → lamΩ ED t w ∈ (V : ValuationSubring (Ω m₁ m₂ m₃)) := by
    intro t ht
    rw [hw, lamΩ_sum]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (val_le_one_iff.1 (hβ i))
      (val_le_one_iff.1 ((hi₀ (Ys i) (hYs i)).2 t ht))
  have hint₀ : sΩ * lamΩ ED i₀ w ∈ (V : ValuationSubring (Ω m₁ m₂ m₃)) := by
    rw [hw, lamΩ_sum, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact Subring.mul_mem _ (val_le_one_iff.1 (hβ i)) (val_le_one_iff.1 (hi₀ (Ys i) (hYs i)).1)
  have hs : sΩ ∈ (V : ValuationSubring (Ω m₁ m₂ m₃)) := val_le_one_iff.1 (le_of_lt val_s_lt)
  have hval : val (jn G) ≤ 1 := by
    rw [map_mul, hjT, hprod, val_le_one_iff]
    by_cases h0 : i₀ ∈ Δ
    · rw [← Finset.mul_prod_erase _ _ h0, ← mul_assoc]
      exact Subring.mul_mem _ hint₀ (Subring.prod_mem _ fun t ht => hint t (Finset.ne_of_mem_erase ht))
    · exact Subring.mul_mem _ hs (Subring.prod_mem _ fun t ht => hint t fun h => h0 (h ▸ ht))
  have hreg := hI2 G E _ hG hval
  have hwQ : ((zU Q n : ℂˣ) : ℂ) ^ Q = 1 := by
    rw [zU, Units.val_mk0, ← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
  have := pReg_div MM.T Q hwQ _ hreg
  rwa [zU, Units.val_mk0] at this

/-- **the polar step at every gap frame**, from step 3, `ChartIdent`, `PolarGap` and `PolarAllGap` -/
theorem step4P_of_chart {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (h3 : Step3 MM S3 ED) (hch : ChartIdent MM S3) (hpol : PolarGap MM S3.Rsp)
    (hall : PolarAllGap MM S3.Rsp) (hd : ∀ s, 1 ≤ ED.d s) : Step4P MM S3 ED Δ := by
  intro _ dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := h3 dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := hch dF L q₀ hq hL η hη
  obtain ⟨Q₃, hQ₃⟩ := hpol dF L q₀ hq hL η hη
  obtain ⟨Q₄, hQ₄⟩ := hall dF L q₀ hq hL η hη
  obtain ⟨Q₅, hQ₅⟩ := atGaps_le_H MM S3.Rsp dF L q₀ hq hL η hη
  refine ⟨Q₁ + Q₂ + Q₃ + Q₄ + Q₅, fun Q _ hQ hA hI k hk hg hne => ?_⟩
  exact step4PAt_of_chart hd (hQ₅ Q (by omega) hA hI k hk hg hne) (hQ₁ Q (by omega) hA hI k hk hg hne)
    (hQ₂ Q (by omega) hA hI k hk hg hne) (hQ₃ Q (by omega) hA hI k hk hg hne)
    (hQ₄ Q (by omega) hA hI k hk hg hne)

/-- the degree steps other than the polar one, for every positive active orbit -/
def StepsInputL' : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ →
    Step3 MM S3 ED ∧ Step4B MM S3 ED ∧ Step4O1 MM S3 ED ∧ OrdBound MM S3 ED

/-- **`NormGridHypDL` from `PlaneSection`, the degree steps 3, 4 (band, elsewhere), 5, and the polar inputs
`ChartIdent`, `PolarGap`, `PolarAllGap`** -/
theorem normGridHypDL_of_chart
    (hS : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ → PlaneSection MM S3 ED Δ)
    (h1 : CoeffPolyInput) (hsteps : StepsInputL')
    (hch : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartIdent MM S3)
    (hpol : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃),
      PolarGap MM Rsp)
    (hall : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃),
      PolarAllGap MM Rsp) : NormGridHypDL :=
  normGridHypDL_of_steps hS h1 fun MM S3 ED Δ hPA =>
    let ⟨a, b, c, e⟩ := hsteps MM S3 ED Δ hPA
    ⟨a, b, c, step4P_of_chart a (hch MM S3) (hpol MM S3.Rsp) (hall MM S3.Rsp), e⟩

end NG

end S45

end Circle
