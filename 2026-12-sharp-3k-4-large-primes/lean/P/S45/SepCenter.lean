import P.S45.PoleInertia
import P.S45.Cover

/-!
# S45/SepCenter — `ℂ[w,x]` inside `K̄`, and the center of an extension of a `p`-adic order on `ℂ[w,x]`

Source: w2-a7.tex, `prop:w2-sep` (b) (l.748–751, proof l.771–783): "Let `D₀` be a factor of `𝒟`, … the order
`−2` part …" — the argument runs at the `D₀`-adic valuation of `ℂ(w)[x]`, `z = w^d`. Here the bridge from the
valuations of language (extensions `v` of the `p`-adic order of `ℂ[z,x]` to `K̄`, `IsPadicExt`)
to the `D₀`-adic orders of `ℂ[w,x]`:

* `evw w : ℂ[w,x] → K̄`, `w ↦ w`, `x_a ↦ x_a`; `evw_coverSubst` (`f(w^d,x) ↦ f` when `w^d = z`), `evw_rot`
  (`f(ζw,x) ↦ f(ζw,x)`), `gal_evw` (automorphisms over `ℂ(z,x)` act on `w` only), `Dx_evw` (the extended
  `∂/∂x_a` kill `w`, so they act on `evw w f` as `pderiv (some a)`).
* `exists_center`: for `p` irreducible and `v` an extension of the `p`-adic order, there is an irreducible
  `D' ∈ ℂ[w,x]`, `D' ∣ p(w^d,x)`, with `v(evw w f) < 1 ↔ D' ∣ f` for all `f` (incomparability for the integral
  extension `ℂ[z,x] → ℂ[w,x]`, `z ↦ w^d`, Mathlib's `Ideal.comap_lt_comap_of_root_mem_sdiff`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### `polyBar` as an algebra map -/

theorem polyBar_C' (c : ℂ) : polyBar (C c : Pwx m₁ m₂ m₃) = algebraMap ℂ 𝕂 c := by
  show algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃) (algebraMap ℂ _ c)) = _
  rw [← IsScalarTower.algebraMap_apply ℂ (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃),
    ← IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂]

theorem polyBar_add' (f g : Pwx m₁ m₂ m₃) : polyBar (f + g) = polyBar f + polyBar g := by
  simp [polyBar]

theorem polyBar_mul' (f g : Pwx m₁ m₂ m₃) : polyBar (f * g) = polyBar f * polyBar g := by
  simp [polyBar]

theorem polyBar_pow' (f : Pwx m₁ m₂ m₃) (n : ℕ) : polyBar (f ^ n) = polyBar f ^ n := by
  simp [polyBar]

theorem polyBar_sub' (f g : Pwx m₁ m₂ m₃) : polyBar (f - g) = polyBar f - polyBar g := by
  simp [polyBar]

theorem polyBar_zero' : polyBar (0 : Pwx m₁ m₂ m₃) = 0 := by simp [polyBar]

theorem polyBar_one' : polyBar (1 : Pwx m₁ m₂ m₃) = 1 := by simp [polyBar]

/-- `polyBar` as an algebra map over `ℂ` -/
def polyBarAlg : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂 :=
  aeval fun o => polyBar (X o)

theorem polyBarAlg_apply (f : Pwx m₁ m₂ m₃) : polyBarAlg f = polyBar f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [polyBarAlg, polyBar_C']
  | add p q hp hq => rw [map_add, hp, hq, polyBar_add']
  | mul_X p o hp => rw [map_mul, hp, polyBar_mul']; simp [polyBarAlg]

/-! ### Evaluation of `ℂ[w,x]` at `(w, x)` -/

/-- `f(w, x)` in `K̄` -/
def evw (w : 𝕂) : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂 :=
  aeval fun o => Option.elim o w fun a => polyBar (X (some a))

@[simp] theorem evw_X_none (w : 𝕂) : evw w (X none : Pwx m₁ m₂ m₃) = w := by simp [evw]

@[simp] theorem evw_X_some (w : 𝕂) (a : Idx m₁ m₂ m₃) :
    evw w (X (some a) : Pwx m₁ m₂ m₃) = polyBar (X (some a)) := by simp [evw]

theorem evw_C (w : 𝕂) (c : ℂ) : evw w (C c : Pwx m₁ m₂ m₃) = polyBar (C c) := by
  rw [polyBar_C']; simp [evw]

/-- the algebra map `f ↦ f(w^d, x)` -/
def coverHom (d : ℕ) : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃ :=
  aeval fun o => Option.elim o (X none ^ d) fun a => X (some a)

theorem coverHom_apply (d : ℕ) (f : Pwx m₁ m₂ m₃) : coverHom d f = coverSubst d f := rfl

theorem evw_polyBar_z (f : Pwx m₁ m₂ m₃) : evw (polyBar (X none)) f = polyBar f := by
  rw [← polyBarAlg_apply f]
  have e : evw (polyBar (X none)) = (polyBarAlg : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂) :=
    MvPolynomial.algHom_ext fun o => by rcases o with _ | a <;> simp [evw, polyBarAlg]
  rw [e]

/-- **`f(w^d, x) ↦ f(z, x)`** when `w^d = z` -/
theorem evw_coverSubst {w : 𝕂} {d : ℕ} (hw : w ^ d = polyBar (X none)) (f : Pwx m₁ m₂ m₃) :
    evw w (coverSubst d f) = polyBar f := by
  rw [← coverHom_apply, ← AlgHom.comp_apply, ← evw_polyBar_z]
  refine congrArg (fun φ : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂 => φ f) (MvPolynomial.algHom_ext fun o => ?_)
  rcases o with _ | a
  · simp [coverHom, hw]
  · simp [coverHom]

/-- `f(ζw, x)` -/
theorem evw_rot (w : 𝕂) (ζ : ℂ) (f : Pwx m₁ m₂ m₃) :
    evw w (rot ζ f) = evw (algebraMap ℂ 𝕂 ζ * w) f := by
  have e : rot ζ f = (aeval fun o => Option.elim o (C ζ * X none) fun a => X (some a) :
      Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃) f := rfl
  rw [e, ← AlgHom.comp_apply]
  refine congrArg (fun φ : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂 => φ f) (MvPolynomial.algHom_ext fun o => ?_)
  rcases o with _ | a
  · simp [evw]
  · simp [evw]

/-- automorphisms over `ℂ(z,x)` act on `w` only -/
theorem gal_evw (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) (w : 𝕂) (f : Pwx m₁ m₂ m₃) :
    σ (evw w f) = evw (σ w) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [evw_C, evw_C]
    exact σ.commutes _
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases o with _ | a
    · simp
    · simp only [evw_X_some]
      exact congrArg _ (σ.commutes _)

/-! ### Derivations -/

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem polyBar_z_ne : polyBar (X none : Pwx m₁ m₂ m₃) ≠ 0 := by
  intro h
  exact X_ne_zero (none : ZX m₁ m₂ m₃) (polyBar_injective (by rw [h, polyBar_zero']))

theorem w_ne_zero {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) : w ≠ 0 := by
  rintro rfl
  rw [zero_pow hd.ne'] at hw; exact polyBar_z_ne hw.symm

/-- the extended `∂/∂x_a` kill `w` -/
theorem Dx_w (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    (a : Idx m₁ m₂ m₃) : Dx a w = 0 := by
  have h1 : Dx a (w ^ d) = 0 := by
    rw [hw]
    show Dx a (polyBar (X none)) = 0
    rw [polyBar_pderiv Dx hDx, pderiv_X_of_ne (Option.some_ne_none a).symm, polyBar_zero']
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h1
  have hw0 := w_ne_zero hd hw
  have hd0 : ((d : ℕ) : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h hd0
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ hw0)
    · exact h

/-- **`∂_a f(w,x) = (∂_a f)(w,x)`** -/
theorem Dx_evw (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    (a : Idx m₁ m₂ m₃) (f : Pwx m₁ m₂ m₃) : Dx a (evw w f) = evw w (pderiv (some a) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [evw_C, polyBar_pderiv Dx hDx, pderiv_C, map_zero, polyBar_zero']
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p o hp =>
    rw [map_mul, Derivation.leibniz, hp, (pderiv (some a)).leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    rcases o with _ | b
    · rw [evw_X_none, Dx_w hDx hd hw, pderiv_X_of_ne (Option.some_ne_none a).symm, map_zero]
    · rw [evw_X_some]
      have e : Dx a (polyBar (X (some b))) = evw w (pderiv (some a) (X (some b) : Pwx m₁ m₂ m₃)) := by
        rw [polyBar_pderiv Dx hDx, pderiv_X]
        simp only [Pi.single_apply]
        split_ifs <;> simp [polyBar_one', polyBar_zero']
      rw [e]

/-! ### Valuations on `ℂ[w,x]` -/

variable {p : Pwx m₁ m₂ m₃} {v : Valuation (Kbar m₁ m₂ m₃) Γq} {w : (Kbar m₁ m₂ m₃)} {d : ℕ}

theorem v_w_le_one (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) : v w ≤ 1 := by
  have h := v_polyBar_le_one hp hv (X none)
  rw [← hw, map_pow] at h
  exact (pow_le_one_iff_of_nonneg zero_le hd.ne').1 h

theorem v_evw_le_one (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) (f : Pwx m₁ m₂ m₃) : v (evw w f) ≤ 1 := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [evw_C]; exact v_polyBar_le_one hp hv _
  | add p q hp' hq' => rw [map_add]; exact Valuation.map_add_le _ hp' hq'
  | mul_X f o hf =>
    rw [map_mul, map_mul]
    refine _root_.mul_le_one hf ?_
    rcases o with _ | a
    · rw [evw_X_none]; exact v_w_le_one hp hv hd hw
    · rw [evw_X_some]; exact v_polyBar_le_one hp hv _

/-- the center of `v` on `ℂ[w,x]` -/
def cen (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d) (hw : w ^ d = polyBar (X none)) :
    Ideal (Pwx m₁ m₂ m₃) where
  carrier := {f | v (evw w f) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_evw_le_one hp hv hd hw c)) hf

theorem mem_cen (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) (f : Pwx m₁ m₂ m₃) :
    f ∈ cen hp hv hd hw ↔ v (evw w f) < 1 := Iff.rfl

theorem cen_isPrime (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) : (cen hp hv hd hw).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one, mem_cen]; simp
  · intro a b hab
    rw [mem_cen, map_mul, map_mul] at hab
    by_contra h
    push_neg at h
    rw [mem_cen, mem_cen, not_lt, not_lt] at h
    have ha := le_antisymm (v_evw_le_one hp hv hd hw a) h.1
    have hb := le_antisymm (v_evw_le_one hp hv hd hw b) h.2
    rw [ha, hb, mul_one] at hab
    exact lt_irrefl _ hab

theorem dvd_of_v_lt (hv : IsPadicExt p v) {f : Pwx m₁ m₂ m₃} (h : v (polyBar f) < 1) : p ∣ f := by
  by_contra hpf
  have hf0 : f ≠ 0 := by rintro rfl; exact hpf (dvd_zero _)
  rw [v_polyBar_eq_one hv hf0 hpf] at h
  exact lt_irrefl _ h

theorem comap_cen (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) :
    (cen hp hv hd hw).comap (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom =
      Ideal.span {p} := by
  ext f
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mem_cen, coverHom_apply, evw_coverSubst hw]
  constructor
  · exact dvd_of_v_lt hv
  · rintro ⟨g, rfl⟩
    rw [polyBar_mul', map_mul, v_polyBar_D hp hv]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_polyBar_le_one hp hv g)) expNeg_one_lt_one

/-- every element of `ℂ[w,x]` is integral over `ℂ[z,x]`, `z ↦ w^d` -/
theorem isIntegralElem_cover (hd : 0 < d) (f : Pwx m₁ m₂ m₃) :
    (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom.IsIntegralElem f := by
  set φ : Pwx m₁ m₂ m₃ →+* Pwx m₁ m₂ m₃ := (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom
  have hC : ∀ c : ℂ, φ.IsIntegralElem (C c) := fun c => by
    have : φ (C c) = C c := by simp [φ, coverHom, AlgHom.toRingHom_eq_coe]
    rw [← this]; exact φ.isIntegralElem_map
  have hX : ∀ o, φ.IsIntegralElem (X o) := by
    intro o
    rcases o with _ | a
    · refine ⟨Polynomial.X ^ d - Polynomial.C (X none), Polynomial.monic_X_pow_sub_C _ hd.ne', ?_⟩
      simp [φ, coverHom, AlgHom.toRingHom_eq_coe]
    · have : φ (X (some a)) = X (some a) := by simp [φ, coverHom, AlgHom.toRingHom_eq_coe]
      rw [← this]; exact φ.isIntegralElem_map
  induction f using MvPolynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => exact RingHom.IsIntegralElem.add φ hp hq
  | mul_X p o hp => exact RingHom.IsIntegralElem.mul φ hp (hX o)

/-- a nonzero element of a prime ideal of `ℂ[w,x]` has an irreducible factor in the ideal -/
theorem exists_irr_mem {J : Ideal (Pwx m₁ m₂ m₃)} (hJ : J.IsPrime) :
    ∀ x : Pwx m₁ m₂ m₃, x ≠ 0 → x ∈ J → ∃ q, Irreducible q ∧ q ∈ J ∧ q ∣ x := by
  intro x
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hxJ
    exact absurd (J.eq_top_of_isUnit_mem hxJ hx) hJ.ne_top
  | h₃ a q ha hq ih =>
    intro hne hmem
    rcases hJ.mem_or_mem hmem with h | h
    · exact ⟨q, hq.irreducible, h, dvd_mul_right _ _⟩
    · obtain ⟨r, hr, hrJ, hra⟩ := ih (right_ne_zero_of_mul hne) h
      exact ⟨r, hr, hrJ, dvd_mul_of_dvd_right hra _⟩

/-- incomparability: a prime `J` lying over `(p)` and containing the prime `(D')` equals it -/
theorem dvd_of_mem_of_comap {d : ℕ} (hd : 0 < d) {J : Ideal (Pwx m₁ m₂ m₃)} {p D' : Pwx m₁ m₂ m₃}
    (hc : J.comap (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom = Ideal.span {p})
    (hD' : Irreducible D') (hD'J : D' ∈ J) (hD'p : D' ∣ coverSubst d p)
    {f : Pwx m₁ m₂ m₃} (hf : f ∈ J) : D' ∣ f := by
  by_contra hnd
  have hI : (Ideal.span {D'}).IsPrime := (Ideal.span_singleton_prime hD'.ne_zero).2 hD'.prime
  have hIJ : Ideal.span {D'} ≤ J := (Ideal.span_singleton_le_iff_mem _).2 hD'J
  have hfI : f ∉ Ideal.span {D'} := fun h => hnd (Ideal.mem_span_singleton.1 h)
  obtain ⟨P, hPm, hP⟩ := isIntegralElem_cover hd f
  have hIc : ((Ideal.span {D'}).comap
      (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom).IsPrime := Ideal.comap_isPrime _ _
  haveI : Nontrivial (Pwx m₁ m₂ m₃ ⧸ (Ideal.span {D'}).comap
      (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom) := Ideal.Quotient.nontrivial_iff.2 hIc.ne_top
  have hlt := Ideal.comap_lt_comap_of_root_mem_sdiff hIJ ⟨hf, hfI⟩
    (Polynomial.map_monic_ne_zero hPm) (by rw [hP]; exact (Ideal.span {D'}).zero_mem)
  have hle : J.comap (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom ≤
      (Ideal.span {D'}).comap (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom := by
    rw [hc, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.mem_span_singleton.2 hD'p
  exact absurd hle (not_le_of_gt hlt)

/-- **the center**: an irreducible `D' ∣ p(w^d, x)` with `v(f(w,x)) < 1 ↔ D' ∣ f` -/
theorem exists_center (hp : Irreducible p) (hv : IsPadicExt p v) (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) :
    ∃ D' : Pwx m₁ m₂ m₃, Irreducible D' ∧ D' ∣ coverSubst d p ∧
      ∀ f : Pwx m₁ m₂ m₃, v (evw w f) < 1 ↔ D' ∣ f := by
  have hJ := cen_isPrime hp hv hd hw
  have hpJ : coverSubst d p ∈ cen hp hv hd hw := by
    rw [mem_cen, evw_coverSubst hw, v_polyBar_D hp hv]; exact expNeg_one_lt_one
  have hp0 : coverSubst d p ≠ 0 := by
    intro h
    have := congrArg (evw w) h
    rw [evw_coverSubst hw, map_zero] at this
    exact hp.ne_zero (polyBar_injective (by rw [this, polyBar_zero']))
  obtain ⟨D', hD', hD'J, hD'p⟩ := exists_irr_mem hJ _ hp0 hpJ
  refine ⟨D', hD', hD'p, fun f => ⟨fun hf => ?_, fun ⟨g, hg⟩ => ?_⟩⟩
  · exact dvd_of_mem_of_comap hd (comap_cen hp hv hd hw) hD' hD'J hD'p hf
  · rw [hg, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_evw_le_one hp hv hd hw g)) hD'J

end Sep

end S45

end Circle
