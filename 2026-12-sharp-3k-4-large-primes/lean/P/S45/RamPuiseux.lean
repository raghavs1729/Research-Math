import P.S45.SatBasis
import P.S45.Saturated
import P.S45.MovedEta
import P.S45.RamCore
import P.S45.RamEigenW
import Mathlib.FieldTheory.Galois.Infinite

/-!
# S45/RamPuiseux — B4.5 (ii) in form from the Puiseux data (branch "inertia moves `ℓ`")

`ramification_ii_puiseux`: at a simple point of `D`, with the Puiseux embedding `ι` and two active forms
`AF` (for `ℓ`) and `AF'` (for `μ`) whose products `S`, `S'` satisfy `ι S' = tw (ι S)` (i.e. `S' = σ S` for
the twist inertia element `σ`) and have different logarithmic derivatives, and the logarithmic equations
(i), (ii) for both: **every** extension `v` of the `D`-adic order satisfies (ii),
`v(d_iD(g)) ≤ expNeg 1` for regular `g ∈ G`. All expansion hypotheses of `ramification_ii_of` are
now proved: `hl` from `HT.logDer_expansion`, `hE`, `he`, `he'`, `hπ`, `hc`, `hc'` from `HT.moved_eta`,
`hm` from the two (same `q`, since `S' = σ S`).

The remaining hypothesis `GStable` (every automorphism of `K̄/ℂ(z,x)` maps `G` into itself) is the cover argument's
`act_Gsp` with `galClosed_of_positive`; those live on the Pfaffian side of the name clash of
the finding 3 (`Matrix.gram`), which this file (the Puiseux side) cannot import. So it is a hypothesis
here, discharged there by `act_Gsp (galClosed_of_positive hΔ)` — one line once the clash is removed.
`fixed_mem_bot'`, `kills_transfer'` are copies of `GspSat.fixed_mem_bot`, `kills_transfer` with
`GStable` in place of `GalClosed`.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

attribute [-instance] HahnSeries.powerSeriesAlgebra

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- every automorphism of `K̄` over `ℂ(z,x)` maps `G` into itself -/
def GStable {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, ∀ g ∈ Gsp ED Δ, (fun a => σ (g a)) ∈ Gsp ED Δ

theorem fixed_mem_bot' (y : 𝕂) (hy : ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, σ y = y) :
    ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = y := by
  have h : y ∈ (⊥ : IntermediateField (Kzx m₁ m₂ m₃) 𝕂) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hy σ
  exact IntermediateField.mem_bot.1 h

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

theorem padicExt_agree' (hD : Irreducible D) {v' : Valuation (Kbar m₁ m₂ m₃) Γq} (hv : IsPadicExt D v)
    (hv' : IsPadicExt D v') (c : Kzx m₁ m₂ m₃) :
    v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) = v' (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) := by
  have key : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, v (polyBar r) = v' (polyBar r) := by
    intro r
    by_cases hr : r = 0
    · simp [hr, polyBar]
    obtain ⟨n, r', hr', rfl⟩ := WfDvdMonoid.max_power_factor hr hD
    have hr0 : r' ≠ 0 := by rintro rfl; simp at hr
    rw [hv r' n hr0 hr', hv' r' n hr0 hr']
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  rw [map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (key P) (key Q)

/-- **transfer between extensions** (`kills_transfer` with `GStable`) -/
theorem kills_transfer' (hst : GStable ED Δ) (hD : Irreducible D) {w : Valuation (Kbar m₁ m₂ m₃) Γq}
    (hw : IsPadicExt D w) (hv : IsPadicExt D v) (i : Fin 3)
    (hlt : ∀ g ∈ Gsp ED Δ, (∀ a, w (g a) ≤ 1) → w (dListApply D i g) < 1) :
    ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := by
  obtain ⟨m, hs, J, hG, hreg, hdet⟩ := IF.exists_sat_basis v fixed_mem_bot' (Gsp ED Δ) hst
  intro g hg hgr
  rw [hG] at hg
  refine kills_le_expNeg hD hv i hs J hreg hdet (fun k => ?_) g hg hgr
  have hk : toBar (hs k) ∈ Gsp ED Δ := by rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩
  have hwreg : ∀ a, w (toBar (hs k) a) ≤ 1 := fun a => by
    have h := hreg k a
    change v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (hs k a)) ≤ 1 at h
    change w (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (hs k a)) ≤ 1
    rwa [padicExt_agree' hD hv hw] at h
  have h1 := hlt _ hk hwreg
  rw [dListApply_toBar] at h1 ⊢
  rwa [padicExt_agree' hD hv hw]

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s s' : Fin ED.n}

/-- log equation (ii) at `e_b` (copy of `logEq_single`) -/
theorem logEq_single' (AF : ActiveForm ED Δ Dx s)
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ) (b : Idx m₁ m₂ m₃) :
    ∑ a, Dx b (alphaLog 𝕂 T AF.nv i a) * g a +
      alphaLog 𝕂 T AF.nv i b * ∑ a, alphaLog 𝕂 T AF.nv i a * g a = 0 := by
  classical
  have := hii i (Pi.single b 1) g hg
  simpa only [dDir_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using this

section Point

open HT

variable (hDx : PdExt Dx) (hD : Irreducible D)
  (a : Idx m₁ m₂ m₃) (ξ : Kbar m₁ m₂ m₃)
  (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
  (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Kbar m₁ m₂ m₃))
  (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
  (hint : ∀ b (y : Kbar m₁ m₂ m₃), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))

include hDx hD hDξ hDa hξ hιp hint in
/-- **B4.5 (ii) in form, branch "inertia moves `ℓ`", from the Puiseux data**: for the
active forms `AF` (of `ℓ = ℓ_s`) and `AF'` (of `μ = ℓ_{s'}`) with `ι S' = tw (ι S)` and some
`∂_b log S ≠ ∂_b log S'`, every extension `v` of the `D`-adic order has
`v(d_iD(g)) ≤ expNeg 1` for regular `g ∈ G`. -/
theorem ramification_ii_puiseux (hst : GStable ED Δ)
    (AF : ActiveForm ED Δ Dx s) (AF' : ActiveForm ED Δ Dx s')
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) (hS' : Sval 𝕂 T AF'.ρ AF'.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hi' : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF'.nv i a * Sval 𝕂 T AF'.ρ AF'.nv = Dx a (Sval 𝕂 T AF'.ρ AF'.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hii' : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF'.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF'.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF'.nv i a * g a) = 0)
    (htw : ι (Sval 𝕂 T AF'.ρ AF'.nv) = tw (ι (Sval 𝕂 T AF.ρ AF.nv)))
    (hne : ∃ b, Dx b (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv ≠
      Dx b (Sval 𝕂 T AF'.ρ AF'.nv) / Sval 𝕂 T AF'.ρ AF'.nv)
    (hv : IsPadicExt D v) :
    ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := by
  set S := Sval 𝕂 T AF.ρ AF.nv
  set S' := Sval 𝕂 T AF'.ρ AF'.nv
  set w := (wH 𝕂).comap ι
  have hwv : ∀ y, w y = wH 𝕂 (ι y) := fun y => rfl
  have hw : IsPadicExt D w := isPadicExt_w hD a ξ hDξ hDa hξ ι hιp
  have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
  obtain ⟨q, r, hr, hr2, hexp⟩ := logDer_expansion hDx hD a ξ hDξ hDa hξ ι hιp hint hS
  obtain ⟨η, π, c, e, hη0, hηZ, hπ0, hπT, hπ, hc, hc', hE, he, he', -⟩ :=
    moved_eta hDx hD a ξ hDξ hDa hξ ι hιp hint hS hS' htw hne
  have hπ1 : w π < 1 := by
    rw [hwv, wH_of_orderTop hπT, ← expNeg_zero, expNeg, expNeg, WithZero.coe_lt_coe,
      Multiplicative.ofAdd_lt, neg_lt_neg_iff]
    exact hη0
  have hrat : ∀ x : ℚ, x ≠ 0 → w (x : 𝕂) = 1 := fun x hx => by
    rw [hwv, map_ratCast, ← map_ratCast (HahnSeries.C (R := 𝕂) (Γ := ℚ)),
      wH_of_orderTop (orderTop_C_ne (by exact_mod_cast hx)), expNeg_zero]
  have hdP : ∀ b, w (pb (pderiv (some b) D)) ≤ 1 := fun b => v_polyBar_le_one hD hw _
  -- the expansion of `μ`
  set r' : Idx m₁ m₂ m₃ → 𝕂 := fun b => r b - (η : 𝕂) * c * π * pb (pderiv (some b) D) / pb D - e b
  have hDr' : ∀ b, pb D * r' b = pb D * r b - (η : 𝕂) * c * π * pb (pderiv (some b) D) - pb D * e b :=
    fun b => by simp only [r']; field_simp
  have hlogS : ∀ i b, listOf b = i → alphaLog 𝕂 T AF.nv i b = Dx b S / S := fun i b h => by
    rw [eq_div_iff hS]; exact hi i b h
  have hlogS' : ∀ i b, listOf b = i → alphaLog 𝕂 T AF'.nv i b = Dx b S' / S' := fun i b h => by
    rw [eq_div_iff hS']; exact hi' i b h
  have hDv : w (pb D) < 1 := by rw [pb_eq, v_polyBar_D hD hw]; exact expNeg_one_lt_one
  have ha1 : w (pb (pderiv (some a) D)) = 1 := by
    have hnd : ¬ D ∣ pderiv (some a) D := by
      rintro ⟨r, hr⟩; apply hDa; rw [hr, map_mul, hDξ, zero_mul]
    rw [hwv, hιp, wH_of_orderTop (orderTop_JD hDξ hDa hξ (r := pderiv (some a) D)
      (r' := pderiv (some a) D) (n := 0) (by rw [pow_zero, one_mul]) hnd), Nat.cast_zero,
      expNeg_zero]
  intro i
  refine kills_transfer' hst hD hw hv i fun g hg hgr => ?_
  have := IF.moved_tangency_lt_rat w Dx (Finset.univ.filter fun a => listOf a = i)
    (alphaLog 𝕂 T AF.nv i) (alphaLog 𝕂 T AF'.nv i) (pb D) π c η q
    (fun b => pb (pderiv (some b) D)) r r' e
    (fun b hb => alphaLog_off AF fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    (fun b hb => alphaLog_off AF' fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    hDv hπ0 (fun b => Dx_pb hDx b D) hπ hrat hηZ hc hc' hdP
    (fun b b' => by rw [Dx_pb hDx]; exact v_polyBar_le_one hD hw _) hr (fun b b' => hr2 b' b) (fun b => ?_)
    (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) he he' a ha1 g hgr
    (logEq_single' AF hii i hg) (logEq_single' AF' hii' i hg)
  · simpa only [dListApply, pb_eq] using this
  · -- `w(D r') < 1`
    rw [hDr']
    refine Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (hr b) ?_) (lt_trans (he b) hπ1)
    rw [map_mul, map_mul, map_mul, show w c = 1 from hc, mul_one]
    calc w (η : 𝕂) * w π * w (pb (pderiv (some b) D)) ≤ 1 * w π * 1 := by
          gcongr
          · by_cases h : η = 0
            · simp [h]
            · exact (hrat η h).le
          · exact hdP b
      _ < 1 := by rw [one_mul, mul_one]; exact hπ1
  · have hb' := (Finset.mem_filter.1 hb).2
    rw [hlogS i b hb']; exact hexp b
  · have hb' := (Finset.mem_filter.1 hb).2
    rw [hlogS' i b hb', hDr']
    have h1 := hexp b
    have h2 := hE b
    linear_combination h1 - h2
  · have hb' := (Finset.mem_filter.1 hb).2
    rw [hlogS i b hb', hlogS' i b hb']; exact hE b

theorem ge_of_wH_le {x : HahnSeries ℚ 𝕂} {r : ℚ} (h : wH 𝕂 x ≤ expNeg r) : Ge r x := by
  classical
  by_cases h0 : x = 0
  · unfold Ge; rw [h0, HahnSeries.orderTop_zero]; exact le_top
  rw [wH_def, if_neg h0, expNeg_le_iff] at h
  unfold Ge; rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]; exact_mod_cast h

include hDx hD hDξ hDa hξ hιp hint in
/-- **B4.5 (iii) (for `x`-variables) and `w(ℓ(Y)) < 1`, branch "inertia moves `ℓ`", from the Puiseux
data**, at the Puiseux extension `w = wH ∘ ι`: for a polynomial field `Y` of `G ∩ H` with `ℓ(Y)`
`w`-regular (integrality of eigenvalues of `J_Y`) and nilpotence of `J_Yᵗ` on the combinations of the
`d_iD` modulo the maximal ideal (B3.15). The source's `ord δ ≥ η` (`δ = ℓ(Y) − μ(Y)`) is derived from (ii)
(`HT.moved_eta`, last conclusion). -/
theorem ramification_iii_puiseux (hst : GStable ED Δ)
    (AF : ActiveForm ED Δ Dx s) (AF' : ActiveForm ED Δ Dx s')
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) (hS' : Sval 𝕂 T AF'.ρ AF'.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hi' : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF'.nv i a * Sval 𝕂 T AF'.ρ AF'.nv = Dx a (Sval 𝕂 T AF'.ρ AF'.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hii' : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF'.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF'.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF'.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    (hiii' : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF'.nv i a * g a = ED.lam s' g)
    (htw : ι (Sval 𝕂 T AF'.ρ AF'.nv) = tw (ι (Sval 𝕂 T AF.ρ AF.nv)))
    (hne : ∃ b, Dx b (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv ≠
      Dx b (Sval 𝕂 T AF'.ρ AF'.nv) / Sval 𝕂 T AF'.ρ AF'.nv)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYG : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hγ : wH 𝕂 (ι (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))))  ≤ 1)
    (hnil : ∀ x : Fin 3 → 𝕂, (∀ i, wH 𝕂 (ι (x i)) ≤ 1) →
      ∃ N : ℕ, ∀ b, wH 𝕂 (ι (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec
        (fun a => ∑ i, x i * if listOf a = i then polyBar (pderiv (some a) D) else 0) b)) < 1) :
    wH 𝕂 (ι (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))) < 1 ∧
      ∀ (i : Fin 3) (b : Idx m₁ m₂ m₃), D ∣ ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
        pderiv (some b) (Y a) * pderiv (some a) D := by
  set S := Sval 𝕂 T AF.ρ AF.nv
  set S' := Sval 𝕂 T AF'.ρ AF'.nv
  set w := (wH 𝕂).comap ι
  have hwv : ∀ y, w y = wH 𝕂 (ι y) := fun y => rfl
  have hw : IsPadicExt D w := isPadicExt_w hD a ξ hDξ hDa hξ ι hιp
  have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
  set Yb : Idx m₁ m₂ m₃ → 𝕂 := toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  have hYb : ∀ a, Yb a = pb (Y a) := fun a => rfl
  obtain ⟨q, r, hr, hr2, hexp⟩ := logDer_expansion hDx hD a ξ hDξ hDa hξ ι hιp hint hS
  obtain ⟨η, π, c, e, hη0, hηZ, hπ0, hπT, hπ, hc, hc', hE, he, he', hδb⟩ :=
    moved_eta hDx hD a ξ hDξ hDa hξ ι hιp hint hS hS' htw hne
  have hπ1 : w π < 1 := by
    rw [hwv, wH_of_orderTop hπT, ← expNeg_zero, expNeg, expNeg, WithZero.coe_lt_coe,
      Multiplicative.ofAdd_lt, neg_lt_neg_iff]
    exact hη0
  have hrat : ∀ x : ℚ, x ≠ 0 → w (x : 𝕂) = 1 := fun x hx => by
    rw [hwv, map_ratCast, ← map_ratCast (HahnSeries.C (R := 𝕂) (Γ := ℚ)),
      wH_of_orderTop (orderTop_C_ne (by exact_mod_cast hx)), expNeg_zero]
  have hunit : ∀ x : ℚ, w (x : 𝕂) ≤ 1 := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (hrat x h).le
  have hdP : ∀ b, w (pb (pderiv (some b) D)) ≤ 1 := fun b => v_polyBar_le_one hD hw _
  set r' : Idx m₁ m₂ m₃ → 𝕂 := fun b => r b - (η : 𝕂) * c * π * pb (pderiv (some b) D) / pb D - e b
  have hDr' : ∀ b, pb D * r' b = pb D * r b - (η : 𝕂) * c * π * pb (pderiv (some b) D) - pb D * e b :=
    fun b => by simp only [r']; field_simp
  have hlogS : ∀ i b, listOf b = i → alphaLog 𝕂 T AF.nv i b = Dx b S / S := fun i b h => by
    rw [eq_div_iff hS]; exact hi i b h
  have hlogS' : ∀ i b, listOf b = i → alphaLog 𝕂 T AF'.nv i b = Dx b S' / S' := fun i b h => by
    rw [eq_div_iff hS']; exact hi' i b h
  have hDv : w (pb D) < 1 := by rw [pb_eq, v_polyBar_D hD hw]; exact expNeg_one_lt_one
  have ha1 : w (pb (pderiv (some a) D)) = 1 := by
    have hnd : ¬ D ∣ pderiv (some a) D := by
      rintro ⟨r, hr⟩; apply hDa; rw [hr, map_mul, hDξ, zero_mul]
    rw [hwv, hιp, wH_of_orderTop (orderTop_JD hDξ hDa hξ (r := pderiv (some a) D)
      (r' := pderiv (some a) D) (n := 0) (by rw [pow_zero, one_mul]) hnd), Nat.cast_zero,
      expNeg_zero]
  have hr' : ∀ b, w (pb D * r' b) < 1 := fun b => by
    rw [hDr']
    refine Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (hr b) ?_) (lt_trans (he b) hπ1)
    rw [map_mul, map_mul, map_mul, show w c = 1 from hc, mul_one]
    calc w (η : 𝕂) * w π * w (pb (pderiv (some b) D)) ≤ 1 * w π * 1 := by
          gcongr
          · exact hunit η
          · exact hdP b
      _ < 1 := by rw [one_mul, mul_one]; exact hπ1
  have hm : ∀ i b, listOf b = i →
      pb D * alphaLog 𝕂 T AF'.nv i b = (q : 𝕂) * pb (pderiv (some b) D) + pb D * r' b :=
    fun i b hb => by
      rw [hlogS' i b hb, hDr']
      linear_combination hexp b - hE b
  have hE' : ∀ i b, listOf b = i → pb D * (alphaLog 𝕂 T AF.nv i b - alphaLog 𝕂 T AF'.nv i b) =
      (η : 𝕂) * c * π * pb (pderiv (some b) D) + pb D * e b := fun i b hb => by
    rw [hlogS i b hb, hlogS' i b hb]; exact hE b
  -- (ii) at `w` for `Y`: `D ∣ d_0 D(Y)`
  set L := Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = 0
  have hii0 := ramification_ii_puiseux hDx hD a ξ hDξ hDa hξ ι hιp hint hst AF AF' hS hS' hi hi' hii
    hii' htw hne hw 0 Yb hYG (fun a => by rw [hYb, pb_eq]; exact v_polyBar_le_one hD hw _)
  have hd : Ge 1 (ι (∑ b ∈ L, Yb b * pb (pderiv (some b) D))) := by
    refine ge_of_wH_le ?_
    have e1 : ∑ b ∈ L, Yb b * pb (pderiv (some b) D) = dListApply D 0 Yb := by
      simp only [dListApply, pb_eq, L]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]; exact hii0
  have hYpos : ∀ b, Pos (ι (Yb b)) := fun b => by rw [hYb, hιp]; exact pos_phi_ps _
  have hδge := hδb L Yb hYpos hd
  -- `δ = ℓ(Y) − μ(Y) = Σ_{b ∈ list 0} Y_b (α − α')_b`
  have hsplit : ∀ (α : Fin 3 → Idx m₁ m₂ m₃ → 𝕂), (∀ i b, listOf b ≠ i → α i b = 0) →
      ∑ b, α 0 b * Yb b = ∑ b ∈ L, α 0 b * Yb b := fun α h0 =>
    (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
      rw [h0 0 b fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), zero_mul]).symm
  have hδeq : ED.lam s Yb - ED.lam s' Yb = ∑ b ∈ L, Yb b * (Dx b S / S - Dx b S' / S') := by
    rw [← hiii 0 Yb hYH, ← hiii' 0 Yb hYH, hsplit _ fun i b h => alphaLog_off AF h,
      hsplit _ fun i b h => alphaLog_off AF' h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := (Finset.mem_filter.1 hb).2
    rw [hlogS 0 b hb', hlogS' 0 b hb']; ring
  set bb := (ED.lam s Yb - ED.lam s' Yb) / π
  set u := JD m₁ m₂ m₃ a ξ D
  have hu1 : u.orderTop = (1 : ℚ) := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hu0 : u ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hu1; exact WithTop.top_ne_coe hu1
  have hιπ0 : ι π ≠ 0 := (map_ne_zero ι).2 hπ0
  have hbbpos : Pos (ι bb) := by
    have e1 : ι bb = ι (pb D * (ED.lam s Yb - ED.lam s' Yb)) * u⁻¹ * (ι π)⁻¹ := by
      rw [map_div₀, map_mul, hιp]; field_simp; rfl
    rw [e1, hδeq]
    have := ge_mul (ge_mul hδge (orderTop_inv_eq hu0 hu1).ge rfl)
      (orderTop_inv_eq hιπ0 hπT).ge rfl
    unfold Ge at this; unfold Pos
    rw [show η + 1 + -1 + -η = (0 : ℚ) by ring] at this
    exact this
  have hY' : ∀ a b, w (Dx b (Yb a)) ≤ 1 := fun a b => by
    rw [hYb, Dx_pb hDx]; exact v_polyBar_le_one hD hw _
  have hπpos : (0 : Γq) < w π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hπ0)
  obtain ⟨h1, h2⟩ := IF.moved_positive_w w Dx listOf (fun i => alphaLog 𝕂 T AF.nv i)
    (fun i => alphaLog 𝕂 T AF'.nv i) (fun _ => r') (fun _ => e) (pb D) π (η : 𝕂) c (q : 𝕂)
    bb 0 (ED.lam s Yb) (ED.lam s' Yb) (fun a => pb (pderiv (some a) D)) Yb
    (fun i b h => alphaLog_off AF h) (fun i b h => alphaLog_off AF' h) hDv hπ0 hπ hc
    (hrat η hη0.ne') (hunit q) (by exact_mod_cast hrat 3 (by norm_num)) hdP a ha1
    (fun _ => hr') hm hE' (fun _ => he) hY' (fun i => hiii i Yb hYH) (fun i => hiii' i Yb hYH) hγ
    (by simp only [bb]; field_simp; ring) ((wH_le_one_iff _).2 hbbpos)
    (fun b => by
      show wH 𝕂 (ι (pb D * Dx b bb)) < 1
      rw [iota_Dmul a ξ ι hint]; exact wH_lt_one_of_pos (thB_pos hD a ξ hDξ hDa hξ b hbbpos))
    (by rw [map_zero]; exact hπpos) (fun b => by rw [map_zero, mul_zero, map_zero]; exact hπpos)
    (fun i b => logEq_single' AF hii i hYG b) (fun i b => logEq_single' AF' hii' i hYG b)
    (by simpa only [pb_eq, hwv] using hnil)
  refine ⟨h1, fun i b => ?_⟩
  have h := h2 i b
  have e : ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
      Dx b (Yb a) * pb (pderiv (some a) D) =
      pb (∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
        pderiv (some b) (Y a) * pderiv (some a) D) := by
    simp only [hYb, Dx_pb hDx, map_sum, map_mul]
  rw [e] at h
  by_contra hnd
  by_cases h0 : ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
      pderiv (some b) (Y a) * pderiv (some a) D = 0
  · exact hnd (h0 ▸ dvd_zero D)
  · rw [pb_eq, v_polyBar_eq_one hw h0 hnd] at h; exact lt_irrefl _ h

end Point

end S45

end Circle
