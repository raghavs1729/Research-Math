import P.Circle.ValStatements
import P.S45.InertiaFixed
import P.S45.PderivDvd

/-!
# S45/PoleInertia — B4.9, branch "inertia fixes `ℓ`", in language

`S45.IF.inertia_fixed_branch` (abstract) specialized to `K̄`, an extension `v` of the `D`-adic order
(`IsPadicExt`), `Dx` extending `∂/∂x` (`PdExt`), an `ActiveForm` with `S = Sval`, `α = alphaLog`, and the
conclusions of B4.4 (`logEquations`, taken as hypotheses in exact form).

* `v_polyBar_le_one`, `v_polyBar_eq_one` — polynomials are regular, and units when `D ∤ r`.
* `pole_forces` — a pole of `m = ∂_u ∂_w log S` along `D` with `d log S = q dD/D + r` (`r` regular with
  regular derivatives) forces `q ≠ 0` and `D` to involve `x_u` and `x_w`.
* `inertia_fixed_pole` — then (i) every `d_iD` kills the reduced `G` (`v(d_iD(g)) < 1` for regular
  `g ∈ G`, the source's statement; `≤ expNeg 1` needs more, see NOTES), and (ii) for a
  polynomial field `Y ∈ G ∩ H` with `ℓ(Y)` regular with regular derivatives, nilpotence of `J_Yᵗ` on the
  annihilator of the reduced `G` gives `v(ℓ(Y)) < 1`, and with integral exponents
  `v(D² m) ≤ 1 ∧ v(ℓ(Y)) ≤ v(D)` (the input of `IF.prod_le_one_of_poles`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem expNeg_zero' : expNeg 0 = 1 := by
  rw [expNeg, neg_zero, ofAdd_zero]; rfl

theorem expNeg_le_one {n : ℕ} : expNeg n ≤ 1 := by
  rw [← expNeg_zero', expNeg, expNeg, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff]
  exact_mod_cast Nat.zero_le n

theorem expNeg_one_lt_one : expNeg 1 < 1 := by
  rw [← expNeg_zero', expNeg, expNeg, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, neg_lt_neg_iff]
  norm_num

theorem polyBar_injective : Function.Injective (polyBar (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
  (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp (IsFractionRing.injective _ _)

variable {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

theorem v_polyBar_le_one (hD : Irreducible D) (hv : IsPadicExt D v) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    v (polyBar r) ≤ 1 := by
  by_cases hr : r = 0
  · subst hr
    rw [show polyBar (0 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 by simp [polyBar], map_zero]
    exact zero_le
  obtain ⟨n, r', hr', rfl⟩ := WfDvdMonoid.max_power_factor hr hD
  have hr0 : r' ≠ 0 := by rintro rfl; simp at hr
  rw [hv r' n hr0 hr']
  exact expNeg_le_one

theorem v_polyBar_eq_one (hv : IsPadicExt D v) {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hr : r ≠ 0)
    (hDr : ¬ D ∣ r) : v (polyBar r) = 1 := by
  have := hv r 0 hr hDr
  rwa [pow_zero, one_mul, Nat.cast_zero, expNeg_zero'] at this

theorem v_polyBar_D (hD : Irreducible D) (hv : IsPadicExt D v) : v (polyBar D) = expNeg 1 := by
  have := hv 1 1 one_ne_zero (fun h => hD.not_isUnit (isUnit_of_dvd_one h))
  rwa [pow_one, mul_one, Nat.cast_one] at this

theorem polyBar_pderiv (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx) (a : Idx m₁ m₂ m₃)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Dx a (polyBar r) = polyBar (pderiv (some a) r) :=
  hDx a r

/-- `∂_bD ≠ 0` forces `v(∂_bD) = 1` (lower degree) -/
theorem v_pderiv_eq_one (hv : IsPadicExt D v) {b : Idx m₁ m₂ m₃} (hb : pderiv (some b) D ≠ 0) :
    v (polyBar (pderiv (some b) D)) = 1 := by
  exact v_polyBar_eq_one hv hb (PD.not_dvd_pderiv hb)

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s : Fin ED.n}

theorem alphaLog_off (AF : ActiveForm ED Δ Dx s) {i : Fin 3} {a : Idx m₁ m₂ m₃} (h : listOf a ≠ i) :
    alphaLog 𝕂 T AF.nv i a = 0 := by
  simp only [alphaLog, (AF.conormal i).2.1 a h, zero_div]

theorem dDir_single (b : Idx m₁ m₂ m₃) (c : 𝕂) : dDir Dx (Pi.single b 1) c = Dx b c := by
  classical
  simp only [dDir, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **B4.9, inertia-fixed branch, in language** -/
theorem inertia_fixed_pole (hDx : PdExt Dx) (hD : Irreducible D) (hv : IsPadicExt D v)
    (AF : ActiveForm ED Δ Dx s)
    -- the conclusions (i), (ii), (iii) of `logEquations` (B4.4)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    -- inertia fixes `ℓ`: `d log S = q dD/D + r` with `r` regular with regular derivatives
    (q : ℤ) (r : Idx m₁ m₂ m₃ → 𝕂) (hr : ∀ a, v (r a) ≤ 1) (hr' : ∀ a c, v (Dx c (r a)) ≤ 1)
    (hexp : ∀ i a, listOf a = i → polyBar D * alphaLog 𝕂 T AF.nv i a =
      (q : 𝕂) * polyBar (pderiv (some a) D) + polyBar D * r a)
    -- the pole
    (u w : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w)
    (hpole : 1 < v (Dx u (Dx w (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv))) :
    (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) < 1) ∧
    ∀ Y ∈ Gsp ED Δ, Y ∈ kerF 𝕂 T → (∀ a c, v (Dx c (Y a)) ≤ 1) →
      v (ED.lam s Y) ≤ 1 → (∀ c, v (Dx c (ED.lam s Y)) ≤ 1) →
      (∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v (c a) ≤ 1) →
        (∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (∑ a, c a * g a) < 1) →
        ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a => Dx b (Y a)) ^ N).mulVec c b) < 1) →
      v (ED.lam s Y) < 1 ∧
      ((v (ED.lam s Y) < 1 → v (ED.lam s Y) ≤ expNeg 1) →
        v (polyBar D ^ 2 * Dx u (Dx w (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv)) ≤ 1 ∧
        v (ED.lam s Y) ≤ v (polyBar D)) := by
  set S := Sval 𝕂 T AF.ρ AF.nv
  set α := alphaLog 𝕂 T AF.nv
  set dD : Idx m₁ m₂ m₃ → 𝕂 := fun a => polyBar (pderiv (some a) D)
  have hDv : v (polyBar D) < 1 := by rw [v_polyBar_D hD hv]; exact expNeg_one_lt_one
  have hD0 : polyBar D ≠ 0 := fun h => by
    have := v_polyBar_D hD hv; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this
  have hq' : ∀ b, Dx b (q : 𝕂) = 0 := fun b => Derivation.map_intCast _ q
  have hDx' : ∀ b, Dx b (polyBar D) = dD b := fun b => hDx b D
  have hdD : ∀ a, v (dD a) ≤ 1 := fun a => v_polyBar_le_one hD hv _
  have hdD' : ∀ a c, v (Dx c (dD a)) ≤ 1 := fun a c => by
    show v (Dx c (polyBar _)) ≤ 1
    rw [polyBar_pderiv Dx hDx]; exact v_polyBar_le_one hD hv _
  -- the mixed derivative is `∂_u α_w`
  have hw : Dx w S / S = α (listOf w) w := by
    rw [← hi (listOf w) w rfl, mul_div_assoc, div_self hS, mul_one]
  rw [hw] at hpole
  have hinj : ∀ b, dD b = 0 → pderiv (some b) D = 0 := fun b h =>
    polyBar_injective (by simpa [dD, polyBar] using h)
  obtain ⟨hq0, hu0, hw0⟩ := IF.pole_requires v (Dx u) hD0 (hq' u) (hDx' u)
    (hexp (listOf w) w rfl) (hr' w u) (fun h => by
      have : pderiv (some u) (pderiv (some w) D) = 0 := by
        rcases h with h | h
        · rw [pderiv_comm, hinj u h, map_zero]
        · rw [hinj w h, map_zero]
      show Dx u (polyBar _) = 0
      rw [polyBar_pderiv Dx hDx, this]; simp [polyBar]) hpole
  have hqv : v (q : 𝕂) = 1 := by
    have hqZ : q ≠ 0 := fun h => hq0 (by simp [h])
    have hq0' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hqZ
    have hC : polyBar (C (q : ℂ)) = (q : 𝕂) := by simp [polyBar]
    rw [← hC]
    refine v_polyBar_eq_one hv (C_ne_zero.2 hq0') fun h => hD.not_isUnit ?_
    exact isUnit_of_dvd_unit h (isUnit_iff_ne_zero.2 hq0' |>.map C)
  have hu1 : v (dD u) = 1 := v_pderiv_eq_one hv fun h => hu0 (by simp [dD, h, polyBar])
  have hw1 : v (dD w) = 1 := v_pderiv_eq_one hv fun h => hw0 (by simp [dD, h, polyBar])
  have hE : ∀ i, ∀ g ∈ (Gsp ED Δ : Set (Idx m₁ m₂ m₃ → 𝕂)), ∀ b,
      ∑ a, Dx b (α i a) * g a + α i b * ∑ a, α i a * g a = 0 := by
    intro i g hg b
    have := hii i (Pi.single b 1) g hg
    simpa only [dDir_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using this
  obtain ⟨part1, part2⟩ := IF.inertia_fixed_branch v Dx (polyBar D) (q : 𝕂) dD r listOf α
    (Gsp ED Δ : Set (Idx m₁ m₂ m₃ → 𝕂)) (fun i b h => alphaLog_off AF h) hDv hqv hq' hDx' hdD hdD'
    hr hr' hexp hE u w huw hu1 hw1
  refine ⟨fun i g hg hgr => ?_, fun Y hY hYH hY' hγ hγ' hnil => ?_⟩
  · have := part1 i g hg hgr
    simpa only [dListApply, dD] using this
  · have hlt := part2 Y hY hY' (ED.lam s Y) (fun i => hiii i Y hYH) hγ hγ' hnil
    refine ⟨hlt, fun hdisc => ⟨?_, ?_⟩⟩
    · rw [hw, IF.D_sq_mul_der (Dx u) (hq' u) (hDx' u) (hexp (listOf w) w rfl)]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [Valuation.map_neg, map_mul, map_mul, hqv, hu1, hw1]; simp
      · refine IF.mul_le_one_v v hDv.le (Valuation.map_add_le _ (IF.mul_le_one_v v hqv.le (hdD' w u))
          (IF.mul_le_one_v v hDv.le (hr' w u)))
    · rw [v_polyBar_D hD hv]; exact hdisc hlt
