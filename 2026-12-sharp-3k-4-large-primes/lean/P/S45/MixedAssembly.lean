import P.S45.PolePuiseux
import P.S45.MixedInt
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# S45/MixedAssembly — B4.11 (`mixed_zero`): the poles step of the source

`prop:w2-mixed` (w2-a7.tex l.403–440): write `M = A₀/B₀` reduced. Every prime factor of `B₀` involves `x`
(`no_vertical_pole`, and `prime_no_x_assoc` here: a prime without `x`-variables is some `z − z₀`
up to a unit), and at each such factor `poleOrder` (i) bounds the multiplicity by that in `N(Y)²`
(`dvd_of_pole_bounds`), so `B₀ ∣ N(Y)²` for every positive field `Y`. Then B4.8 (named hypothesis
`hnorm`) gives `w(B₀) < 1` and `mixed_zero_full` with the vanishing at one (named `hone`)
gives `M = 0` (`mixed_zero_of_poles`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **a prime of `ℂ[z,x]` with no `x`-variable is associated to some `z − z₀`** -/
theorem prime_no_x_assoc {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : Irreducible p)
    (hx : ∀ a, some a ∉ p.vars) : ∃ z₀ : ℂ, Associated (sz z₀) p := by
  have hsub : (p.vars : Set (ZX m₁ m₂ m₃)) ⊆ Set.range (fun _ : PUnit.{1} => (none : ZX m₁ m₂ m₃)) := by
    intro o ho
    cases o with
    | none => exact ⟨PUnit.unit, rfl⟩
    | some a => exact absurd ho (hx a)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p _ (fun _ _ _ => rfl) hsub
  set e := MvPolynomial.uniqueAlgEquiv ℂ PUnit.{1}
  have heC : ∀ c : ℂ, e.symm (Polynomial.C c) = C c := fun c => by
    rw [← Polynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq]; exact AlgEquiv.commutes _ _
  have heX : e.symm Polynomial.X = X PUnit.unit := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, show (X PUnit.unit : MvPolynomial PUnit.{1} ℂ) =
      monomial (Finsupp.single PUnit.unit 1) 1 from rfl, uniqueAlgEquiv_monomial]
    simp [Polynomial.X]
  set q' := e q
  by_cases hdeg : q'.degree = 0
  · exfalso
    have hc := Polynomial.eq_C_of_degree_eq_zero hdeg
    have hqC : q = C (q'.coeff 0) := by
      rw [← heC, ← hc, AlgEquiv.symm_apply_apply]
    rw [hqC, rename_C] at hq
    rw [← hq] at hp
    by_cases h0 : q'.coeff 0 = 0
    · rw [h0, map_zero] at hp; exact hp.ne_zero rfl
    · exact hp.not_isUnit ((isUnit_iff_ne_zero.2 h0).map C)
  have hdeg' : q'.degree ≠ 0 := hdeg
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root q' hdeg'
  refine ⟨z₀, ?_⟩
  have hdvd : sz z₀ ∣ p := by
    have h1 : (Polynomial.X - Polynomial.C z₀) ∣ q' := Polynomial.dvd_iff_isRoot.2 hz₀
    obtain ⟨r, hr⟩ := h1
    refine ⟨rename (fun _ : PUnit.{1} => (none : ZX m₁ m₂ m₃)) (e.symm r), ?_⟩
    rw [← hq, show q = e.symm q' from (e.symm_apply_apply q).symm, hr, map_mul, map_mul]
    congr 1
    rw [map_sub, heX, heC, map_sub, rename_X, rename_C]; rfl
  obtain ⟨r, hr⟩ := hdvd
  have hsz : ¬ IsUnit (sz z₀ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
    intro hu
    have := hu.map (MvPolynomial.eval (fun _ => z₀) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ)
    simp [sz] at this
  rcases hp.isUnit_or_isUnit hr with h | h
  · exact absurd h hsz
  · exact ⟨h.unit, by rw [hr]; rfl⟩

theorem polyBar_ne_zero' {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hr : r ≠ 0) : polyBar r ≠ 0 := by
  rw [← pb_eq]; exact (map_ne_zero_iff _ pb_injective).2 hr

/-- **divisibility from pole bounds**: if `A₀/B₀` is reduced and at every prime `p ∣ B₀` some extension
`v` of the `p`-adic order has `v(A₀/B₀ · Q) ≤ 1`, then `B₀ ∣ Q` -/
theorem dvd_of_pole_bounds {A₀ B₀ Q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hB0 : B₀ ≠ 0)
    (hrel : IsRelPrime A₀ B₀) (hQ0 : Q ≠ 0)
    (hval : ∀ p, Irreducible p → p ∣ B₀ → ∃ v : Valuation 𝕂 Γq, IsPadicExt p v ∧
      v (polyBar A₀ / polyBar B₀ * polyBar Q) ≤ 1) : B₀ ∣ Q := by
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hB0]
  intro p hp
  rw [emultiplicity_le_emultiplicity_iff]
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hpB : p ∣ B₀ := (dvd_pow_self p hn0.ne').trans hn
  have hpi := hp.irreducible
  obtain ⟨v, hv, hle⟩ := hval p hpi hpB
  have hpA : ¬ p ∣ A₀ := fun h => hp.not_unit (hrel h hpB)
  have hA0 : A₀ ≠ 0 := fun h => hpA (h ▸ dvd_zero p)
  obtain ⟨k, B', hB', rfl⟩ := WfDvdMonoid.max_power_factor hB0 hpi
  obtain ⟨e, Q', hQ', rfl⟩ := WfDvdMonoid.max_power_factor hQ0 hpi
  have hB'0 : B' ≠ 0 := by rintro rfl; simp at hB0
  have hQ'0 : Q' ≠ 0 := by rintro rfl; simp at hQ0
  have vA : v (polyBar A₀) = 1 := by
    have := hv A₀ 0 hA0 hpA; rwa [pow_zero, one_mul, Nat.cast_zero, expNeg_zero] at this
  rw [map_mul, map_div₀, vA, hv B' k hB'0 hB', hv Q' e hQ'0 hQ', one_div, ← expNeg_zero] at hle
  have hle' : expNeg (e - k : ℚ) ≤ expNeg 0 := by
    have h1 : expNeg (k : ℚ) * expNeg (e - k : ℚ) = expNeg e := by rw [← expNeg_add]; ring_nf
    have hk0 : expNeg (k : ℚ) ≠ 0 := WithZero.coe_ne_zero
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul] at hle
    exact hle
  rw [expNeg_le_iff] at hle'
  have hke : k ≤ e := by exact_mod_cast (show (k : ℚ) ≤ e by linarith)
  have hnk : n ≤ k := by
    by_contra hlt
    push_neg at hlt
    have h1 : p ^ (k + 1) ∣ p ^ k * B' := (pow_dvd_pow p hlt).trans hn
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k hpi.ne_zero)] at h1
    exact hB' h1
  exact (pow_dvd_pow p (hnk.trans hke)).trans (dvd_mul_right _ _)

theorem sz_not_unit (z₀ : ℂ) : ¬ IsUnit (sz z₀ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  intro hu
  have := hu.map (MvPolynomial.eval (fun _ => z₀) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* ℂ)
  simp [sz] at this

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **B4.11 (`mixed_zero`) from B4.9 at every divisor, B4.8 and the vanishing at one** (the source's
"Poles", "Width", "Vanishing at one"): `M = ∏_{s : Δ} ∂_u ∂_w log S_s = 0`. Named inputs besides those of
`poleOrder_puiseux`: `hnorm` (B4.8: a nonzero `L` dividing `N(Y)²` for every positive field `Y` has
width `< 1`), `hone` (`M` vanishes at `z = 1`: `B M = A` with `B ≠ 0` forces `A(1,x) = 0`), `N(Y)` a
polynomial (integral and rational). -/
theorem mixed_zero_of_poles (hDx : PdExt Dx) (hst : GStable ED Δ) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : Canonical AF)
    (hS : ∀ s : Δ, Sval 𝕂 T (AF s).ρ (AF s).nv ≠ 0)
    (hi : ∀ s : Δ, ∀ i a, listOf a = i →
      alphaLog 𝕂 T (AF s).nv i a * Sval 𝕂 T (AF s).ρ (AF s).nv = Dx a (Sval 𝕂 T (AF s).ρ (AF s).nv))
    (hii : ∀ s : Δ, ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T (AF s).nv i a) * g a +
        (∑ a, alphaLog 𝕂 T (AF s).nv i a * w a) * (∑ a, alphaLog 𝕂 T (AF s).nv i a * g a) = 0)
    (hiii : ∀ s : Δ, ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T (AF s).nv i a * g a = ED.lam s g)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    (hMrat : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w')
    (PosF : (Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) → Prop)
    (hYG : ∀ Y, PosF Y → (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : ∀ Y, PosF Y → (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hMN : ∀ Y, PosF Y → ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w' *
      (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2)
    (hreg : ∀ Y, PosF Y → ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → ∀ s : Δ,
      ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      v' (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ≤ 1)
    (hnil : ∀ Y, PosF Y → ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D →
      ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v' (c a) ≤ 1) →
      (∀ g ∈ Gsp ED Δ, (∀ a, v' (g a) ≤ 1) → v' (∑ a, c a * g a) < 1) →
      ∃ N : ℕ, ∀ b, v' (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec c b) < 1)
    (hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ Y, PosF Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width T 1 L < 1)
    (hone : ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * mixedMΔ AF u w' = polyBar A → atOne A = 0) :
    mixedMΔ AF u w' = 0 := by
  classical
  obtain ⟨c, hc⟩ := hMrat
  obtain ⟨A₀, ⟨B₀, hB₀m⟩, hrel, hmk⟩ :=
    IsFractionRing.exists_reduced_fraction (MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  have hB0 : B₀ ≠ 0 := nonZeroDivisors.ne_zero hB₀m
  have hcab : c = algebraMap _ (Kzx m₁ m₂ m₃) A₀ / algebraMap _ (Kzx m₁ m₂ m₃) B₀ := by
    rw [← hmk, IsFractionRing.mk'_eq_div]
  have hMab : polyBar B₀ * mixedMΔ AF u w' = polyBar A₀ := by
    rw [← hc, hcab, map_div₀]
    simp only [polyBar]
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ (polyBar_ne_zero' hB0)
  have hMdiv : mixedMΔ AF u w' = polyBar A₀ / polyBar B₀ := by
    rw [eq_div_iff (polyBar_ne_zero' hB0), mul_comm]; exact hMab
  set S : Δ → 𝕂 := fun s => Sval 𝕂 T (AF s).ρ (AF s).nv
  have hMprod : mixedMΔ AF u w' = ∏ s ∈ (Finset.univ : Finset Δ), Dx u (Dx w' (S s) / S s) := rfl
  -- `B₀ ∣ N(Y)²`
  have hdvd : ∀ Y, PosF Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
      B₀ ∣ P ^ 2 := by
    intro Y hY P hP
    by_cases hP0 : P ^ 2 = 0
    · rw [hP0]; exact dvd_zero _
    refine dvd_of_pole_bounds hB0 hrel hP0 fun p hp hpB => ?_
    by_cases hx : ∃ a, some a ∈ p.vars
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨ξ, hDξ, hDa, hξ⟩ := exists_simple_point hp ha
      obtain ⟨ι, -, hιp, -⟩ := HT.exists_iota_D hDx hp a ξ hDξ hDa hξ
      have hv := HT.isPadicExt_w hp a ξ hDξ hDa hξ ι hιp
      set v := (wH 𝕂).comap ι
      refine ⟨v, hv, ?_⟩
      have hpA : ¬ p ∣ A₀ := fun h => hp.not_isUnit (hrel h hpB)
      have hA0 : A₀ ≠ 0 := fun h => hpA (h ▸ dvd_zero p)
      have hpole : 1 < v (mixedMΔ AF u w') := by
        rw [hMdiv, map_div₀]
        have vA : v (polyBar A₀) = 1 := by
          have := hv A₀ 0 hA0 hpA; rwa [pow_zero, one_mul, Nat.cast_zero, expNeg_zero] at this
        obtain ⟨k, B', hB', hBk⟩ := WfDvdMonoid.max_power_factor hB0 hp
        have hk : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · exfalso; rw [h0, pow_zero, one_mul] at hBk; rw [hBk] at hpB; exact hB' hpB
          · exact h0
        have hB'0 : B' ≠ 0 := by rintro rfl; rw [mul_zero] at hBk; exact hB0 hBk
        rw [vA, hBk, hv B' k hB'0 hB']
        have hlt : expNeg (k : ℚ) < 1 := by
          rw [← expNeg_zero, lt_iff_le_and_ne, expNeg_le_iff]
          refine ⟨by exact_mod_cast hk.le, fun h => ?_⟩
          have := (expNeg_le_iff _ _).1 h.ge
          have : (k : ℚ) ≤ 0 := this
          exact absurd hk (by exact_mod_cast not_lt.2 this)
        rw [one_div]
        exact one_lt_inv_iff₀.2 ⟨WithZero.zero_lt_coe _, hlt⟩
      have h := (poleOrder_puiseux hDx hst AF hcan hS hi hii hiii u w' huw ⟨c, hc⟩ hp ⟨a, ha⟩ hv hpole
        Y (hYG Y hY) (hYH Y hY) (hMN Y hY) (fun s v' hv' => hreg Y hY p hp s v' hv')
        (hnil Y hY p hp)).1
      rw [show polyBar (P ^ 2) = polyBar P ^ 2 by simp [polyBar]]
      rwa [hMdiv, ← hP] at h
    · push_neg at hx
      exfalso
      obtain ⟨z₀, hz⟩ := prime_no_x_assoc hp hx
      have hszB : sz z₀ ∣ B₀ := hz.dvd.trans hpB
      have hszA : ¬ sz z₀ ∣ A₀ := fun h => sz_not_unit z₀ (hrel h hszB)
      exact no_vertical_pole hDx z₀ (Finset.univ : Finset Δ) S (fun s _ => hS s) u w' hB0
        (by rw [← hMprod]; exact hMab) hszA hszB
  have hw := hnorm B₀ hB0 hdvd
  rw [hMprod]
  exact mixed_zero_full T (Finset.univ : Finset Δ) S (fun s _ => hS s) hDx u w' hB0
    (by rw [← hMprod]; exact hMab) hw (hone A₀ B₀ hB0 hMab)

end S45

end Circle
