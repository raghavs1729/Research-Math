import P.S45.PuiseuxReg

/-!
# S45/VertPole — B4.10 (a) without valuations on `K̄`: no poles along `z = z₀` (mixednorm.md l.183–207)

* `wH`: the `t`-order valuation of `HahnSeries ℚ F`.
* `exists_padicExt`: an extension of the `(z − z₀)`-adic order of `ℂ[z,x]` to `K̄` exists (`wH ∘ ι` for
  the Puiseux embedding `ι`), so the hypotheses `IsPadicExt` of the original statements can be met.
* `no_vertical_pole`: if `B · ∏_{s∈Δ} ∂_u ∂_w log S_s = A` with polynomials `A, B`, `B ≠ 0`, and
  `z − z₀ ∤ A`, then `z − z₀ ∤ B`; in the assembly of B4.11 this makes `A = L·M` a polynomial. No
  valuation on `K̄` is assumed: each `∂_u ∂_w log S_s` is integral over the `(z − z₀)`-adic integers of
  `ℂ(z,x)` (its conjugates have `t`-order `≥ 0`), so is the product, which lies in `ℂ(z,x)`.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

attribute [-instance] HahnSeries.powerSeriesAlgebra

theorem expNeg_add (a c : ℚ) : expNeg (a + c) = expNeg a * expNeg c := by
  rw [expNeg, expNeg, expNeg, ← WithZero.coe_mul, ← ofAdd_add, neg_add]

theorem expNeg_le_iff (a c : ℚ) : expNeg a ≤ expNeg c ↔ c ≤ a := by
  rw [expNeg, expNeg, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff]

theorem expNeg_zero : expNeg 0 = 1 := by
  rw [expNeg, neg_zero, ofAdd_zero]; rfl

open Classical in
/-- the `t`-order valuation on Hahn series -/
def wH (F : Type*) [Field F] : Valuation (HahnSeries ℚ F) Γq where
  toFun f := if f = 0 then 0 else expNeg f.order
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, HahnSeries.order_one, expNeg_zero]
  map_mul' f g := by
    by_cases hf : f = 0
    · rw [if_pos (by rw [hf, zero_mul]), if_pos hf, zero_mul]
    by_cases hg : g = 0
    · rw [if_pos (by rw [hg, mul_zero]), if_pos hg, mul_zero]
    rw [if_neg (mul_ne_zero hf hg), if_neg hf, if_neg hg, HahnSeries.order_mul hf hg, expNeg_add]
  map_add_le_max' f g := by
    by_cases hfg : f + g = 0
    · rw [if_pos hfg]; exact zero_le
    by_cases hf : f = 0
    · rw [hf, zero_add, if_pos rfl]; exact le_max_right _ _
    by_cases hg : g = 0
    · rw [hg, add_zero, if_pos rfl]; exact le_max_left _ _
    rw [if_neg hfg, if_neg hf, if_neg hg]
    have h := HahnSeries.min_order_le_order_add hfg
    rcases le_total f.order g.order with hle | hle
    · rw [min_eq_left hle] at h
      exact le_trans ((expNeg_le_iff _ _).2 h) (le_max_left _ _)
    · rw [min_eq_right hle] at h
      exact le_trans ((expNeg_le_iff _ _).2 h) (le_max_right _ _)

open Classical in
theorem wH_le_one_iff {F : Type*} [Field F] (f : HahnSeries ℚ F) : wH F f ≤ 1 ↔ Pos f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]; exact ⟨fun _ => pos_zero, fun _ => zero_le⟩
  change (if f = 0 then 0 else expNeg f.order) ≤ 1 ↔ _
  rw [if_neg hf, ← expNeg_zero, expNeg_le_iff, Pos, HahnSeries.orderTop_of_ne_zero hf,
    ← HahnSeries.order_of_ne hf]
  exact_mod_cast Iff.rfl

open Classical in
theorem wH_of_orderTop {F : Type*} [Field F] {f : HahnSeries ℚ F} {q : ℚ} (h : f.orderTop = q) :
    wH F f = expNeg q := by
  have hf : f ≠ 0 := by
    rintro rfl; rw [HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h
  change (if f = 0 then 0 else expNeg f.order) = _
  rw [if_neg hf, ← WithTop.coe_inj.1 ((HahnSeries.order_eq_orderTop_of_ne_zero hf).trans h)]

/-- the embedding at the point `z₀` -/
theorem exists_iota (z₀ : ℂ) :
    ∃ ι : 𝕂 →+* HahnSeries ℚ 𝕂, ∀ r, ι (pb r) = JH m₁ m₂ m₃ z₀ r := by
  obtain ⟨ι, hι⟩ := exists_embedding (L := 𝕂) 1 one_pos (j₀ m₁ m₂ m₃ z₀)
  refine ⟨ι, fun r => ?_⟩
  show ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (Kzx m₁ m₂ m₃) r)) = _
  rw [hι, j₀_alg]; rfl

/-- `z − z₀ ∤ r` gives `t`-order `0` -/
theorem orderTop_JH_of_not_dvd (z₀ : ℂ) {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hr : r ≠ 0)
    (hd : ¬ sz z₀ ∣ r) : (JH m₁ m₂ m₃ z₀ r).orderTop = (0 : ℚ) := by
  obtain ⟨n, q, hrq, -, hq⟩ := exists_decomp z₀ hr
  rcases n with _ | n
  · rw [orderTop_JH z₀ hrq hq]; simp
  · exact absurd ⟨sz z₀ ^ n * q, by rw [hrq, pow_succ]; ring⟩ hd

/-- an extension of the `(z − z₀)`-adic order to `K̄` -/
theorem exists_padicExt (z₀ : ℂ) : ∃ v : Valuation 𝕂 Γq, IsPadicExt (X none - C z₀) v := by
  obtain ⟨ι, hιp⟩ := exists_iota (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) z₀
  refine ⟨(wH 𝕂).comap ι, fun r n hr hd => ?_⟩
  rw [Valuation.comap_apply, ← pb_eq, hιp]
  have hq : PowerSeries.constantCoeff (jps m₁ m₂ m₃ z₀ r) ≠ 0 := by
    obtain ⟨k, q, hrq, -, hq⟩ := exists_decomp z₀ hr
    rcases k with _ | k
    · rw [hrq, pow_zero, one_mul]; exact hq
    · exact absurd ⟨sz z₀ ^ k * q, by rw [hrq, pow_succ, sz]; ring⟩ hd
  exact wH_of_orderTop (orderTop_JH z₀ (rfl : (sz z₀) ^ n * r = _) hq)

/-- the conjugates of `∂_u ∂_w log f` have `t`-order `≥ 0` under the embedding -/
theorem target_pos {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (z₀ : ℂ)
    (ι : 𝕂 →+* HahnSeries ℚ 𝕂) (hιp : ∀ r, ι (pb r) = JH m₁ m₂ m₃ z₀ r) {f : 𝕂} (hf : f ≠ 0)
    (u w : Idx m₁ m₂ m₃) (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) : Pos (ι (σ (Dx u (Dx w f / f)))) := by
  have hint : ∀ a (y : 𝕂), dmapDer (Dx a) (ι y) = ι (Dx a y) := by
    intro a
    refine Transfer.intertwine (K := Kzx m₁ m₂ m₃) (R := ℂ) ι (Dx a) (dmapDer (Dx a)) fun c => ?_
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    have hb0 : pb q ≠ 0 := (map_ne_zero_iff _ pb_injective).2 (nonZeroDivisors.ne_zero hq)
    rw [map_div₀]
    change dmapDer (Dx a) (ι (pb p / pb q)) = ι (Dx a (pb p / pb q))
    rw [der_div _ _ hb0, map_div₀, der_div _ _ ((map_ne_zero ι).2 hb0), Dx_pb hDx, Dx_pb hDx]
    simp only [map_div₀, map_sub, map_mul, map_pow, hιp, dmapDer_apply, dmap_JH hDx]
  rw [← Dx_conj hDx u σ, map_div₀ σ, ← Dx_conj hDx w σ, ← hint, map_div₀ ι, ← hint]
  have hg : ι (σ f) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero σ).2 hf)
  exact dmap_mem_pos _ (logDer_mem_pos _ hg)

/-- **no poles along `z = z₀`** -/
theorem no_vertical_pole {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (z₀ : ℂ)
    {ι' : Type*} (Δ : Finset ι') (S : ι' → 𝕂) (hS : ∀ s ∈ Δ, S s ≠ 0) (u w : Idx m₁ m₂ m₃)
    {A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hB : B ≠ 0)
    (hAB : polyBar B * ∏ s ∈ Δ, Dx u (Dx w (S s) / S s) = polyBar A) (hA : ¬ sz z₀ ∣ A) :
    ¬ sz z₀ ∣ B := by
  classical
  obtain ⟨ι, hιp⟩ := exists_iota (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) z₀
  set vz : Valuation (Kzx m₁ m₂ m₃) Γq := (wH 𝕂).comap (ι.comp (algebraMap (Kzx m₁ m₂ m₃) 𝕂))
  set O := vz.integer
  let _ : Algebra O 𝕂 := ((algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp O.subtype).toAlgebra
  have hint : ∀ s ∈ Δ, IsIntegral O (Dx u (Dx w (S s) / S s)) := by
    intro s hs
    set y := Dx u (Dx w (S s) / S s)
    have hyi : IsIntegral (Kzx m₁ m₂ m₃) y := Algebra.IsIntegral.isIntegral y
    have hl : minpoly (Kzx m₁ m₂ m₃) y ∈ Polynomial.lifts O.subtype :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, by
        rw [Valuation.mem_integer_iff, Valuation.comap_apply, RingHom.comp_apply, wH_le_one_iff]
        exact Transfer.minpoly_coeff_mem ι (posRing 𝕂) y
          (target_pos hDx z₀ ι hιp (hS s hs) u w) k⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (minpoly.monic hyi)
    refine ⟨q, hqm, ?_⟩
    have : algebraMap O 𝕂 = (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp O.subtype := rfl
    rw [this, ← Polynomial.eval₂_map, hq, ← Polynomial.aeval_def]
    exact minpoly.aeval _ y
  have hprod := IsIntegral.prod _ hint
  have hBb : polyBar B ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hB
  set c₀ : Kzx m₁ m₂ m₃ := algebraMap _ _ A / algebraMap _ _ B
  have hc₀ : algebraMap (Kzx m₁ m₂ m₃) 𝕂 c₀ = ∏ s ∈ Δ, Dx u (Dx w (S s) / S s) := by
    rw [map_div₀]
    change polyBar A / polyBar B = _
    rw [← hAB, mul_div_cancel_left₀ _ hBb]
  rw [← hc₀] at hprod
  obtain ⟨q, hqm, hq0⟩ := hprod
  have hroot : (q.map O.subtype).eval c₀ = 0 := by
    apply (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
    exact hq0
  have hv := Transfer.le_one_of_monic vz (hqm.map _) hroot fun k => by
    rw [Polynomial.coeff_map]; exact (q.coeff k).2
  rw [Valuation.comap_apply, RingHom.comp_apply, wH_le_one_iff, map_div₀, map_div₀] at hv
  change Pos (ι (pb A) / ι (pb B)) at hv
  rw [hιp, hιp] at hv
  by_cases hA0 : A = 0
  · exact absurd (dvd_zero _) (hA0 ▸ hA)
  obtain ⟨n, q', hBq, hq'd, hq'⟩ := exists_decomp z₀ hB
  have hoA := orderTop_JH_of_not_dvd z₀ hA0 hA
  have hoB := orderTop_JH z₀ hBq hq'
  have hJB : JH m₁ m₂ m₃ z₀ B ≠ 0 := by
    rw [← hιp]; exact (map_ne_zero ι).2 hBb
  have h1 : JH m₁ m₂ m₃ z₀ A = (JH m₁ m₂ m₃ z₀ A / JH m₁ m₂ m₃ z₀ B) * JH m₁ m₂ m₃ z₀ B :=
    (div_mul_cancel₀ _ hJB).symm
  have h2 := congrArg HahnSeries.orderTop h1
  rw [HahnSeries.orderTop_mul, hoA, hoB] at h2
  have h3 : ((n : ℚ) : WithTop ℚ) ≤ ((0 : ℚ) : WithTop ℚ) := by
    rw [h2]; exact le_add_of_nonneg_left hv
  have h4 : n = 0 := by
    have := WithTop.coe_le_coe.1 h3
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.cast_nonneg n)
  rw [hBq, h4, pow_zero, one_mul]
  exact hq'd

end S45

end Circle
