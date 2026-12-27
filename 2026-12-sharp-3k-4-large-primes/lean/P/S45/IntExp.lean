import P.S45.PolePoint
import P.S45.HahnTwist
import P.S45.PoleInertia

/-!
# S45/IntExp — integral exponents ⇒ the expansion of the branch "inertia fixes `ℓ`"

At a simple point of `D` (`exists_simple_point`) the Puiseux embedding `ι : K̄ → HahnSeries ℚ K̄`
(`exists_iota_D`, extracted from `pole_order_le_two_of`) carries `θ_b = D ∂_b` to
`Θ_b = ι(D) ∂_b^{coef} + φ_b t d/dt`, and `w = wH ∘ ι` extends the `D`-adic order (`isPadicExt_w`).

* `IntSupp` — integral exponents; `intSupp_iff_twist`: the same as being fixed by the twist
  `t^q ↦ e^{2πiq} t^q`, so integral exponents are closed under `+`, `·`, `⁻¹` for free.
* `thetaT_orderTop` — for integral exponents and order `≥ 0`, `t d/dt` raises the order to `≥ 1` (this is
  the point: no fractional exponents in `(0, 1)`).
* `der_intSupp` — if `ι y` has integral exponents and order `≥ 0`, so has `ι(∂_b y)`:
  `ι(∂_b y) = Θ_b(ι y) / ι(D)`, both summands of `Θ_b(ι y)` have order `≥ 1`.
* `fixed_expansion` — for `S ≠ 0` with integral exponents: `D ∂_a S / S = q ∂_aD + D r_a` with `q ∈ ℤ`,
  `r_a` and `∂_c r_a` regular for `w` (the hypotheses `hexp`, `hr`, `hr'` of `inertia_fixed_pole`).
* `fixed_branch_puiseux`, `inertia_fixed_pole_puiseux` — the package and the fixed branch at `w` with
  "the inertia element fixes `S`" in place of the expansion hypotheses (see the second part below).

(One file, over the usual 400 lines on purpose: a module importing this one, or this one importing a
further intermediate module, makes `lake` exceed the memory limit while assembling the build (the
`setup.json` of these modules is about 8 MiB each), although this file itself builds; keep it a leaf.
* `thB_ge`, `thB_pos`, `exists_pow_rat`, `logDer_expansion` — the Puiseux expansion of a logarithmic
  derivative at the embedding, for every `S ≠ 0` (first section).)
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

attribute [-instance] HahnSeries.powerSeriesAlgebra

namespace HT

/-! ## Logarithmic derivatives at the Puiseux embedding (formerly `S45/LogExp`)


Let `ι : K̄ → HahnSeries ℚ K̄` be the Puiseux embedding at a simple point of `D` (`JD`, `ThB`;
`ι ∘ pb = JD`, `Θ_b ∘ ι = ι ∘ θ_b`, `θ_b = D ∂_b`; built in `S45/IntExp.exists_iota_D`), `w = wH ∘ ι`.

* `thB_ge`, `thB_pos` — `Θ_b` does not lower the order, and raises a nonnegative order to a positive one
  (`t d/dt` kills the constant term).
* `exists_pow_rat` — for every `q ∈ ℚ` an element `π = D^q` of `K̄`: `D ∂_b π = q π ∂_b D`, `ord ι(π) = q`.
* `logDer_expansion` — **every `S ≠ 0`**: `D ∂_b S / S = q ∂_b D + D r_b` with `q = ord S ∈ ℚ`,
  `w(D r_b) < 1` and `w(D² ∂_a r_b) < 1` (remainders `o(D⁻¹)`, derivatives `o(D⁻²)`): the inputs `hl`,
  `hm`, `hr`, `hr''`, `hr'` of the moved branch (`IF.moved_tangency_lt_rat`, `ramification_ii_of`).
-/

section LogExp

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem w_le_one_iff (ι : 𝕂 →+* HahnSeries ℚ 𝕂) (y : 𝕂) :
    (wH 𝕂).comap ι y ≤ 1 ↔ Pos (ι y) := wH_le_one_iff _

/-- logarithmic derivatives -/
theorem ld_mul (d : Derivation ℂ 𝕂 𝕂) {f g : 𝕂} (hf : f ≠ 0) (hg : g ≠ 0) :
    d (f * g) / (f * g) = d f / f + d g / g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem ld_pow (d : Derivation ℂ 𝕂 𝕂) {f : 𝕂} (hf : f ≠ 0) (k : ℕ) :
    d (f ^ k) / f ^ k = k * (d f / f) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases k with _ | k
  · simp
  · rw [pow_succ]
    field_simp
    simp only [Nat.add_sub_cancel]
    ring

theorem orderTop_inv_eq {x : HahnSeries ℚ 𝕂} (hx : x ≠ 0) {c : ℚ} (h : x.orderTop = c) :
    x⁻¹.orderTop = ((-c : ℚ) : WithTop ℚ) := by
  have h1 := orderTop_inv hx
  rw [h] at h1
  have hne : x⁻¹.orderTop ≠ ⊤ := fun h' => inv_ne_zero hx (HahnSeries.orderTop_eq_top.1 h')
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← ht] at h1 ⊢
  have : c + t = 0 := by exact_mod_cast h1
  congr 1; linarith


theorem wH_lt_one_of_pos {f : HahnSeries ℚ 𝕂} (hf : 0 < f.orderTop) : wH 𝕂 f < 1 := by
  classical
  by_cases h0 : f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [wH_def, if_neg h0, ← expNeg_zero, expNeg, expNeg, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    neg_lt_neg_iff]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0] at hf
  exact_mod_cast hf

theorem thetaT_pos {x : HahnSeries ℚ 𝕂} (hx : Pos x) : 0 < (thetaT x).orderTop := by
  by_cases h0 : thetaT x = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top 0
  rw [HahnSeries.orderTop_of_ne_zero h0, WithTop.coe_pos]
  have hmem := Set.IsWF.min_mem (thetaT x).isWF_support
    ((HahnSeries.support_nonempty_iff).2 h0)
  set q := Set.IsWF.min (thetaT x).isWF_support ((HahnSeries.support_nonempty_iff).2 h0)
  have hq : (thetaT x).coeff q ≠ 0 := hmem
  rw [thetaT_coeff] at hq
  have hxq : x.coeff q ≠ 0 := right_ne_zero_of_mul hq
  have hq0 : (q : 𝕂) ≠ 0 := left_ne_zero_of_mul hq
  have h1 : (0 : WithTop ℚ) ≤ (q : WithTop ℚ) := le_trans hx (HahnSeries.orderTop_le_of_coeff_ne_zero hxq)
  have h2 : (0 : ℚ) ≤ q := by exact_mod_cast h1
  rcases h2.lt_or_eq with h | h
  · exact h
  · exact absurd (by rw [← h]; simp) hq0

section Point

variable (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
  (a : Idx m₁ m₂ m₃) (ξ : Kbar m₁ m₂ m₃)
  (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
  (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Kbar m₁ m₂ m₃))
  (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
  (hint : ∀ b (y : Kbar m₁ m₂ m₃), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))

include hD hDξ hDa hξ in
theorem JD_orderTop_one : (JD m₁ m₂ m₃ a ξ D).orderTop = (1 : ℚ) := by
  have := orderTop_JD hDξ hDa hξ (r := D) (r' := 1) (n := 1) (by rw [pow_one, mul_one])
    (fun h => hD.not_isUnit (isUnit_of_dvd_one h))
  simpa using this

include hD hDξ hDa hξ in
theorem phiB_pos (b : Idx m₁ m₂ m₃) : Pos (phiB Dx D a ξ b) := by
  have hD1 := JD_orderTop_one hD a ξ hDξ hDa hξ
  have ht := single_one_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  refine pos_mul ?_ (pos_C _)
  have hts : (HahnSeries.single (1 : ℚ) (1 : 𝕂)).orderTop = (1 : ℚ) :=
    HahnSeries.orderTop_single one_ne_zero
  have hti := orderTop_inv ht
  rw [hts] at hti
  unfold Pos
  rw [HahnSeries.orderTop_mul, hD1]
  calc (0 : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) + (HahnSeries.single (1 : ℚ) (1 : 𝕂))⁻¹.orderTop :=
        hti.symm
    _ ≤ _ := le_rfl

include hD hDξ hDa hξ in
/-- `Θ_b` does not lower the order -/
theorem thB_ge (b : Idx m₁ m₂ m₃) (x : HahnSeries ℚ 𝕂) :
    x.orderTop ≤ (ThB Dx D a ξ b x).orderTop := by
  rw [ThB_apply]
  refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
  · rw [HahnSeries.orderTop_mul, JD_orderTop_one hD a ξ hDξ hDa hξ]
    exact le_trans (orderTop_dmap _ x) (le_add_of_nonneg_left (by exact_mod_cast zero_le_one))
  · rw [HahnSeries.orderTop_mul]
    exact le_trans (orderTop_thetaT x) (le_add_of_nonneg_left (phiB_pos hD a ξ hDξ hDa hξ b))

include hD hDξ hDa hξ in
/-- `Θ_b` raises a nonnegative order to a positive one -/
theorem thB_pos (b : Idx m₁ m₂ m₃) {x : HahnSeries ℚ 𝕂} (hx : Pos x) :
    0 < (ThB Dx D a ξ b x).orderTop := by
  rw [ThB_apply]
  refine lt_of_lt_of_le (lt_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
  · rw [HahnSeries.orderTop_mul, JD_orderTop_one hD a ξ hDξ hDa hξ]
    exact lt_of_lt_of_le (by exact_mod_cast zero_lt_one) (le_add_of_nonneg_right (dmap_mem_pos _ hx))
  · rw [HahnSeries.orderTop_mul]
    exact lt_of_lt_of_le (thetaT_pos hx) (le_add_of_nonneg_left (phiB_pos hD a ξ hDξ hDa hξ b))

include hint in
theorem iota_Dmul (b : Idx m₁ m₂ m₃) (y : 𝕂) : ι (pb D * Dx b y) = ThB Dx D a ξ b (ι y) := by
  rw [hint, thD_apply]

include hD hDξ hDa hξ hιp in
/-- **`π = D^q`** for every rational `q` -/
theorem exists_pow_rat (hDx : PdExt Dx) (q : ℚ) :
    ∃ π : 𝕂, π ≠ 0 ∧ (∀ b, pb D * Dx b π = (q : 𝕂) * π * pb (pderiv (some b) D)) ∧
      (ι π).orderTop = (q : WithTop ℚ) := by
  have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
  have hD1 := JD_orderTop_one hD a ξ hDξ hDa hξ
  -- a root of `π^m = D^n`
  have hroot : ∀ (n m : ℕ), 0 < m → ∃ π : 𝕂, π ≠ 0 ∧
      (∀ b, (m : 𝕂) * (pb D * Dx b π) = (n : 𝕂) * π * pb (pderiv (some b) D)) ∧
      m • (ι π).orderTop = ((n : ℚ) : WithTop ℚ) := by
    intro n m hm
    obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (pb D ^ n) hm
    have hπ0 : π ≠ 0 := by
      rintro rfl; rw [zero_pow hm.ne'] at hπ; exact pow_ne_zero n hD0 hπ.symm
    refine ⟨π, hπ0, fun b => ?_, ?_⟩
    · have h : Dx b (π ^ m) / π ^ m = Dx b (pb D ^ n) / pb D ^ n := by rw [hπ]
      rw [ld_pow (Dx b) hπ0, ld_pow (Dx b) hD0, Dx_pb hDx] at h
      field_simp at h
      linear_combination h
    · have h := congrArg (fun y => (ι y).orderTop) hπ
      simp only [map_pow, hιp, orderTop_pow', hD1] at h
      rw [h, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have hden : (q.den : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
  have hqK : (q : 𝕂) = (q.num : 𝕂) / (q.den : 𝕂) := by rw [Rat.cast_def]
  -- `m • t = n` in `WithTop ℚ` gives `t = n / m`
  have hsolve : ∀ (n : ℕ) (x : HahnSeries ℚ 𝕂), x ≠ 0 → q.den • x.orderTop = ((n : ℚ) : WithTop ℚ) →
      x.orderTop = (((n : ℚ) / q.den : ℚ) : WithTop ℚ) := by
    intro n x hx h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (fun h' => hx (HahnSeries.orderTop_eq_top.1 h'))
    rw [← ht, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at h
    rw [← ht, WithTop.coe_inj, eq_div_iff (by exact_mod_cast q.den_pos.ne'), mul_comm, h]
  rcases le_or_gt 0 q.num with hk | hk
  · obtain ⟨π, hπ0, hder, hord⟩ := hroot q.num.toNat q.den q.den_pos
    have hnum : ((q.num.toNat : ℕ) : 𝕂) = (q.num : 𝕂) := by
      exact_mod_cast congrArg (Int.cast (R := 𝕂)) (Int.toNat_of_nonneg hk)
    have hnumQ : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk
    refine ⟨π, hπ0, fun b => ?_, ?_⟩
    · have hP : pb D * Dx b π = ((q.num.toNat : ℕ) : 𝕂) * π * pb (pderiv (some b) D) / q.den := by
        rw [eq_div_iff hden]; linear_combination hder b
      rw [hP, hqK, hnum]; ring
    · rw [hsolve _ _ ((map_ne_zero ι).2 hπ0) hord, hnumQ, Rat.num_div_den]
  · obtain ⟨π, hπ0, hder, hord⟩ := hroot (-q.num).toNat q.den q.den_pos
    have hnum : (((-q.num).toNat : ℕ) : 𝕂) = -(q.num : 𝕂) := by
      have := congrArg (Int.cast (R := 𝕂)) (Int.toNat_of_nonneg (show 0 ≤ -q.num by omega))
      push_cast at this; exact this
    have hnumQ : (((-q.num).toNat : ℕ) : ℚ) = -(q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -q.num by omega)
    refine ⟨π⁻¹, inv_ne_zero hπ0, fun b => ?_, ?_⟩
    · have hP : pb D * Dx b π = (((-q.num).toNat : ℕ) : 𝕂) * π * pb (pderiv (some b) D) / q.den := by
        rw [eq_div_iff hden]; linear_combination hder b
      have hinv : Dx b π⁻¹ = -(π⁻¹ ^ 2) * Dx b π := by rw [Derivation.leibniz_inv, smul_eq_mul]
      rw [hinv, show pb D * (-(π⁻¹ ^ 2) * Dx b π) = -(π⁻¹ ^ 2) * (pb D * Dx b π) by ring, hP, hqK,
        hnum]
      field_simp
    · rw [map_inv₀, orderTop_inv_eq ((map_ne_zero ι).2 hπ0)
        (hsolve _ _ ((map_ne_zero ι).2 hπ0) hord), hnumQ]
      congr 1
      rw [neg_div, neg_neg, Rat.num_div_den]

include hDx hD hDξ hDa hξ hιp hint in
/-- **the Puiseux expansion of a logarithmic derivative**: for every `S ≠ 0`,
`D ∂_b S / S = q ∂_b D + D r_b` with `q = ord S ∈ ℚ`, `w(D r_b) < 1`, `w(D² ∂_c r_b) < 1` -/
theorem logDer_expansion {S : 𝕂} (hS : S ≠ 0) :
    ∃ (q : ℚ) (r : Idx m₁ m₂ m₃ → 𝕂), (∀ b, wH 𝕂 (ι (pb D * r b)) < 1) ∧
      (∀ c b, wH 𝕂 (ι (pb D ^ 2 * Dx c (r b))) < 1) ∧
      ∀ b, pb D * (Dx b S / S) = (q : 𝕂) * pb (pderiv (some b) D) + pb D * r b := by
  have hD1 := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hιS : ι S ≠ 0 := (map_ne_zero ι).2 hS
  set q := (ι S).order
  have hSo : (ι S).orderTop = (q : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hιS).symm
  obtain ⟨π, hπ0, hder, hord⟩ := exists_pow_rat hD a ξ hDξ hDa hξ ι hιp hDx q
  set U := S / π
  have hU0 : U ≠ 0 := div_ne_zero hS hπ0
  have hιU0 : ι U ≠ 0 := (map_ne_zero ι).2 hU0
  have hUo : (ι U).orderTop = 0 := by
    rw [map_div₀, div_eq_mul_inv, HahnSeries.orderTop_mul, hSo,
      orderTop_inv_eq ((map_ne_zero ι).2 hπ0) hord, ← WithTop.coe_add, add_neg_cancel]
    rfl
  have hUp : Pos (ι U) := by unfold Pos; rw [hUo]
  have hUi : (ι U)⁻¹.orderTop = 0 := by
    have := orderTop_inv hιU0; rwa [hUo, zero_add] at this
  refine ⟨q, fun b => Dx b U / U, fun b => ?_, fun c b => ?_, fun b => ?_⟩
  · apply wH_lt_one_of_pos
    rw [show pb D * (Dx b U / U) = pb D * Dx b U * U⁻¹ by ring, map_mul, iota_Dmul a ξ ι hint,
      map_inv₀, HahnSeries.orderTop_mul, hUi, add_zero]
    exact thB_pos hD a ξ hDξ hDa hξ b hUp
  · apply wH_lt_one_of_pos
    set rb := Dx b U / U
    have h1 : 0 < (ι (pb D * rb)).orderTop := by
      rw [show pb D * (Dx b U / U) = pb D * Dx b U * U⁻¹ by ring, map_mul, iota_Dmul a ξ ι hint,
        map_inv₀, HahnSeries.orderTop_mul, hUi, add_zero]
      exact thB_pos hD a ξ hDξ hDa hξ b hUp
    rw [map_mul, hιp, HahnSeries.orderTop_mul, hD1] at h1
    rw [show pb D ^ 2 * Dx c rb = pb D * (pb D * Dx c rb) by ring, map_mul, iota_Dmul a ξ ι hint, hιp,
      HahnSeries.orderTop_mul, hD1]
    exact lt_of_lt_of_le h1 (add_le_add le_rfl (thB_ge hD a ξ hDξ hDa hξ c _))
  · have hSU : S = π * U := by simp only [U]; field_simp
    have hl : Dx b S / S = Dx b π / π + Dx b U / U := by
      rw [hSU]; exact ld_mul (Dx b) hπ0 hU0
    rw [hl, mul_add]
    congr 1
    rw [mul_div_assoc', hder b]
    field_simp

end Point

end LogExp


section Kbar

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem intSupp_phi (x : LaurentSeries 𝕂) : IntSupp (phi 𝕂 1 one_pos x) := phi_support_int x

theorem intSupp_JD (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    IntSupp (JD m₁ m₂ m₃ a ξ r) := intSupp_phi _

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the Puiseux embedding at a simple point, with the intertwining** (from the cover argument's
`pole_order_le_two_of`) -/
theorem exists_iota_D (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
    (a : Idx m₁ m₂ m₃) (ξ : 𝕂)
    (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
    (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) :
    ∃ ι : 𝕂 →+* HahnSeries ℚ 𝕂,
      (∃ j₀ : Kzx m₁ m₂ m₃ →+* LaurentSeries 𝕂,
        ∀ c, ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) = phi 𝕂 1 one_pos (j₀ c)) ∧
      (∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r) ∧
      (∀ b (y : 𝕂), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y)) := by
  classical
  have hdec : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, r ≠ 0 →
      ∃ (n : ℕ) (r' : MvPolynomial (ZX m₁ m₂ m₃) ℂ), r = D ^ n * r' ∧ ¬ D ∣ r' := fun r hr => by
    obtain ⟨c, hc, hnd⟩ :=
      (FiniteMultiplicity.of_not_isUnit hD.not_isUnit hr).exists_eq_pow_mul_and_not_dvd
    exact ⟨_, c, hc, hnd⟩
  have hJne : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, r ≠ 0 → JD m₁ m₂ m₃ a ξ r ≠ 0 := by
    intro r hr h0
    obtain ⟨n, r', h1, h2⟩ := hdec r hr
    have := orderTop_JD hDξ hDa hξ h1 h2
    rw [h0, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  set jL := (HahnSeries.ofPowerSeries ℤ 𝕂).comp (jxi m₁ m₂ m₃ a ξ)
  have hinj : Function.Injective jL := (injective_iff_map_eq_zero _).2 fun r hr => by
    by_contra h
    apply hJne r h
    show phi 𝕂 1 one_pos (jL r) = 0
    rw [hr, map_zero]
  obtain ⟨ι, hι⟩ := exists_embedding (L := 𝕂) 1 one_pos
    (IsFractionRing.lift (K := Kzx m₁ m₂ m₃) hinj)
  have hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r := fun r => by
    show ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ)
      (Kzx m₁ m₂ m₃) r)) = _
    rw [hι, IsFractionRing.lift_algebraMap]; rfl
  refine ⟨ι, ⟨_, hι⟩, hιp, fun b => ?_⟩
  refine Transfer.intertwine (K := Kzx m₁ m₂ m₃) (R := ℂ) ι (thD D Dx b) (ThB Dx D a ξ b)
    fun c => ?_
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  have hb0 : pb q ≠ 0 := (map_ne_zero_iff _ pb_injective).2 (nonZeroDivisors.ne_zero hq)
  rw [map_div₀]
  change ThB Dx D a ξ b (ι (pb p / pb q)) = ι (thD D Dx b (pb p / pb q))
  have hthp : ∀ r, thD D Dx b (pb r) = pb (D * pderiv (some b) r) := fun r => by
    rw [thD_apply, Dx_pb hDx, map_mul]
  rw [S45.der_div _ _ hb0, map_div₀ ι, S45.der_div _ _ ((map_ne_zero ι).2 hb0), hthp, hthp]
  simp only [map_div₀, map_sub, map_mul, map_pow, hιp, ThB_JD hDx]

/-- **integral exponents and order `≥ 0` are kept by `∂_b`** -/
theorem der_intSupp (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
    (a : Idx m₁ m₂ m₃) (ξ : 𝕂)
    (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
    (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : 𝕂 →+* HahnSeries ℚ 𝕂)
    (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
    (hint : ∀ b (y : 𝕂), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))
    (b : Idx m₁ m₂ m₃) {y : 𝕂} (hy : IntSupp (ι y)) (hyp : Pos (ι y)) :
    IntSupp (ι (Dx b y)) ∧ Pos (ι (Dx b y)) := by
  have hD1 : (JD m₁ m₂ m₃ a ξ D).orderTop = (1 : ℚ) := by
    have := orderTop_JD hDξ hDa hξ (r := D) (r' := 1) (n := 1) (by rw [pow_one, mul_one])
      (fun h => hD.not_isUnit (isUnit_of_dvd_one h))
    simpa using this
  have hJD0 : JD m₁ m₂ m₃ a ξ D ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hD1; exact WithTop.top_ne_coe hD1
  have key : ι (Dx b y) = ThB Dx D a ξ b (ι y) / JD m₁ m₂ m₃ a ξ D := by
    rw [hint, thD_apply, map_mul, hιp, mul_div_cancel_left₀ _ hJD0]
  have ht := single_one_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hphiI : IntSupp (phiB Dx D a ξ b) :=
    ((intSupp_JD a ξ D).mul intSupp_single_one.inv).mul (intSupp_C _)
  have hphiP : Pos (phiB Dx D a ξ b) := by
    refine pos_mul ?_ (pos_C _)
    have hts : (HahnSeries.single (1 : ℚ) (1 : 𝕂)).orderTop = (1 : ℚ) :=
      HahnSeries.orderTop_single one_ne_zero
    have hti := orderTop_inv ht
    rw [hts] at hti
    unfold Pos
    rw [HahnSeries.orderTop_mul, hD1]
    calc (0 : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) + (HahnSeries.single (1 : ℚ) (1 : 𝕂))⁻¹.orderTop :=
          hti.symm
      _ ≤ _ := le_rfl
  have hΘI : IntSupp (ThB Dx D a ξ b (ι y)) := by
    rw [ThB_apply]
    exact ((intSupp_JD a ξ D).mul (hy.dmap _)).add (hphiI.mul hy.thetaT)
  have hΘ1 : ((1 : ℚ) : WithTop ℚ) ≤ (ThB Dx D a ξ b (ι y)).orderTop := by
    rw [ThB_apply]
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · rw [HahnSeries.orderTop_mul, hD1]
      exact le_add_of_nonneg_right (dmap_mem_pos _ hyp)
    · rw [HahnSeries.orderTop_mul]
      exact le_add_of_nonneg_of_le hphiP (thetaT_orderTop hy hyp)
  refine ⟨key ▸ hΘI.div (intSupp_JD a ξ D), ?_⟩
  rw [key]
  unfold Pos
  rw [div_eq_mul_inv, HahnSeries.orderTop_mul]
  have hinv := orderTop_inv hJD0
  rw [hD1] at hinv
  calc (0 : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) + (JD m₁ m₂ m₃ a ξ D)⁻¹.orderTop := hinv.symm
    _ ≤ _ := add_le_add hΘ1 le_rfl

end Kbar

section Fixed

/-! ## The fixed branch at the Puiseux extension

# S45/FixedExp — the branch "inertia fixes `ℓ`" with its expansion proved (Puiseux extension `w`)

For `D` irreducible involving `x` there is an extension `w = wH ∘ ι` of the `D`-adic order to `K̄` (the
Puiseux embedding at a simple point) and an element `σ` of its inertia group whose fixed elements are
exactly those with integral exponents (`HahnTwist`). If `σ` fixes `S`, then `S` has integral exponents and
(`fixed_expansion`) `D ∂_a S / S = q ∂_aD + D r_a` with `q ∈ ℤ` and `r_a`, `∂_c r_a` regular for `w`:
these are the hypotheses `hexp`, `hr`, `hr'` of `inertia_fixed_pole`, now theorems for this `w`.

* `isPadicExt_w` — `w` extends the `D`-adic order.
* `fixed_expansion` — the expansion from integral exponents.
* `fixed_branch_puiseux` — the package: `w`, `σ ∈ InInertia w`, fixed ⇔ integral exponents, and the
  expansion for every `S ≠ 0` fixed by `σ`.
* `inertia_fixed_pole_puiseux` — `inertia_fixed_pole` for `v = w` with "`σ` fixes `S`" in place of the
  expansion hypotheses.

The link to an *arbitrary* extension `v` (the original statements quantify over all) and the step
"`σ` fixes `ℓ` ⇒ `σ` fixes `S_ℓ`" (canonicity of `S_ℓ`) are not done.
-/

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}


section Point

variable (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
  (a : Idx m₁ m₂ m₃) (ξ : Kbar m₁ m₂ m₃)
  (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
  (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Kbar m₁ m₂ m₃))
  (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
  (hint : ∀ b (y : Kbar m₁ m₂ m₃), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))

include hD hDξ hDa hξ hιp in
/-- `w = wH ∘ ι` extends the `D`-adic order -/
theorem isPadicExt_w : IsPadicExt D ((wH 𝕂).comap ι) := by
  intro r n hr hDr
  show wH 𝕂 (ι (pb (D ^ n * r))) = expNeg n
  rw [hιp]
  exact wH_of_orderTop (orderTop_JD hDξ hDa hξ rfl hDr)

include hDx hD hDξ hDa hξ hιp hint in
/-- **the expansion of the fixed branch from integral exponents** -/
theorem fixed_expansion {S : 𝕂} (hS : S ≠ 0) (hSi : IntSupp (ι S)) :
    ∃ (q : ℤ) (r : Idx m₁ m₂ m₃ → 𝕂), (∀ b, (wH 𝕂).comap ι (r b) ≤ 1) ∧
      (∀ b c, (wH 𝕂).comap ι (Dx c (r b)) ≤ 1) ∧
      ∀ b, polyBar D * (Dx b S / S) = (q : 𝕂) * polyBar (pderiv (some b) D) + polyBar D * r b := by
  have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
  have hD1 : (JD m₁ m₂ m₃ a ξ D).orderTop = (1 : ℚ) := by
    have := orderTop_JD hDξ hDa hξ (r := D) (r' := 1) (n := 1) (by rw [pow_one, mul_one])
      (fun h => hD.not_isUnit (isUnit_of_dvd_one h))
    simpa using this
  have hJD0 : JD m₁ m₂ m₃ a ξ D ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hD1; exact WithTop.top_ne_coe hD1
  have hιS : ι S ≠ 0 := (map_ne_zero ι).2 hS
  -- the order of `S` is an integer
  obtain ⟨n, hn⟩ := hSi _ (HahnSeries.coeff_order_eq_zero.not.2 hιS)
  have hSo : (ι S).orderTop = ((n : ℚ) : WithTop ℚ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hιS, hn]
  set k := n.toNat
  set l := (-n).toNat
  have hkl : (n : ℚ) = k - l := by
    have := Int.toNat_sub_toNat_neg n
    rw [← this]; push_cast; ring
  set U := S * pb D ^ l / pb D ^ k
  have hU0 : U ≠ 0 := div_ne_zero (mul_ne_zero hS (pow_ne_zero _ hD0)) (pow_ne_zero _ hD0)
  have hιU : ι U = ι S * JD m₁ m₂ m₃ a ξ D ^ l / JD m₁ m₂ m₃ a ξ D ^ k := by
    simp only [U, map_div₀, map_mul, map_pow, hιp]
  have hUo : (ι U).orderTop = 0 := by
    have hl' : (JD m₁ m₂ m₃ a ξ D ^ l).orderTop = ((l : ℚ) : WithTop ℚ) := by
      rw [orderTop_pow', hD1]; simp
    have hk1 : (JD m₁ m₂ m₃ a ξ D ^ k).orderTop = ((k : ℚ) : WithTop ℚ) := by
      rw [orderTop_pow', hD1]; simp
    have hk' := orderTop_inv_eq (pow_ne_zero k hJD0) hk1
    rw [hιU, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hSo, hl', hk',
      ← WithTop.coe_add, ← WithTop.coe_add, show (n : ℚ) + l + -k = 0 by rw [hkl]; ring]
    rfl
  have hUp : Pos (ι U) := by unfold Pos; rw [hUo]
  have hUinvp : Pos (ι U)⁻¹ := by
    have := orderTop_inv ((map_ne_zero ι).2 hU0)
    rw [hUo, zero_add] at this
    unfold Pos; rw [this]
  have hUi : IntSupp (ι U) := by
    rw [hιU]; exact (hSi.mul ((intSupp_JD a ξ D).pow l)).div ((intSupp_JD a ξ D).pow k)
  refine ⟨n, fun b => Dx b U / U, fun b => ?_, fun b c => ?_, fun b => ?_⟩
  · obtain ⟨-, hp⟩ := der_intSupp hDx hD a ξ hDξ hDa hξ ι hιp hint b hUi hUp
    rw [w_le_one_iff, map_div₀, div_eq_mul_inv]
    exact pos_mul hp hUinvp
  · obtain ⟨hi1, hp1⟩ := der_intSupp hDx hD a ξ hDξ hDa hξ ι hιp hint b hUi hUp
    have hri : IntSupp (ι (Dx b U / U)) := by rw [map_div₀]; exact hi1.div hUi
    have hrp : Pos (ι (Dx b U / U)) := by
      rw [map_div₀, div_eq_mul_inv]; exact pos_mul hp1 hUinvp
    rw [w_le_one_iff]
    exact (der_intSupp hDx hD a ξ hDξ hDa hξ ι hιp hint c hri hrp).2
  · -- `S D^l = D^k U`
    have hSU : S * pb D ^ l = pb D ^ k * U := by
      simp only [U]; field_simp
    have h1 : Dx b (S * pb D ^ l) / (S * pb D ^ l) = Dx b (pb D ^ k * U) / (pb D ^ k * U) := by
      rw [hSU]
    rw [ld_mul (Dx b) hS (pow_ne_zero _ hD0), ld_mul (Dx b) (pow_ne_zero _ hD0) hU0,
      ld_pow (Dx b) hD0, ld_pow (Dx b) hD0, Dx_pb hDx] at h1
    have hcast : ((n : ℤ) : 𝕂) = (k : 𝕂) - (l : 𝕂) := by
      have := Int.toNat_sub_toNat_neg n
      rw [← this]; push_cast; ring
    rw [hcast]
    have e : Dx b S / S = ((k : 𝕂) - l) * (pb (pderiv (some b) D) / pb D) + Dx b U / U := by
      linear_combination h1
    rw [e]
    change pb D * _ = _ * pb _ + pb D * _
    field_simp

end Point

/-- **the fixed branch at the Puiseux extension**: an extension `w` of the `D`-adic order, an element
`σ` of its inertia group fixing exactly the elements with integral exponents, and the expansion
`D ∂_a S / S = q ∂_aD + D r_a` (`q ∈ ℤ`; `r_a`, `∂_c r_a` regular) for every `S ≠ 0` fixed by `σ`. -/
theorem fixed_branch_puiseux (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
    (hDx' : ∃ a, some a ∈ D.vars) :
    ∃ (ι : 𝕂 →+* HahnSeries ℚ 𝕂) (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂),
      IsPadicExt D ((wH 𝕂).comap ι) ∧ InInertia ((wH 𝕂).comap ι) σ ∧
      (∀ y, σ y = y ↔ IntSupp (ι y)) ∧
      ∀ S : 𝕂, S ≠ 0 → σ S = S →
        ∃ (q : ℤ) (r : Idx m₁ m₂ m₃ → 𝕂), (∀ b, (wH 𝕂).comap ι (r b) ≤ 1) ∧
          (∀ b c, (wH 𝕂).comap ι (Dx c (r b)) ≤ 1) ∧
          ∀ b, polyBar D * (Dx b S / S) = (q : 𝕂) * polyBar (pderiv (some b) D) + polyBar D * r b := by
  obtain ⟨a, ha⟩ := hDx'
  obtain ⟨ξ, hDξ, hDa, hξ⟩ := exists_simple_point hD ha
  obtain ⟨ι, ⟨j₀, hj₀⟩, hιp, hint⟩ := exists_iota_D hDx hD a ξ hDξ hDa hξ
  obtain ⟨σ, hσ, hfix⟩ := exists_inertia_kbar j₀ ι hj₀
  refine ⟨ι, σ, isPadicExt_w hD a ξ hDξ hDa hξ ι hιp, hσ, hfix, fun S hS hσS => ?_⟩
  exact fixed_expansion hDx hD a ξ hDξ hDa hξ ι hιp hint hS ((hfix S).1 hσS)

/-- **B4.9, branch "inertia fixes `ℓ`", at the Puiseux extension `w`**: `inertia_fixed_pole` for
`v = w`, with "the inertia element `σ` fixes `S`" in place of the expansion hypotheses. -/
theorem inertia_fixed_pole_puiseux (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars) :
    ∃ (ι : 𝕂 →+* HahnSeries ℚ 𝕂) (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂),
      IsPadicExt D ((wH 𝕂).comap ι) ∧ InInertia ((wH 𝕂).comap ι) σ ∧
      ∀ {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}
        (AF : ActiveForm ED Δ Dx s),
        Sval 𝕂 T AF.ρ AF.nv ≠ 0 →
        (∀ i a, listOf a = i →
          alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv)) →
        (∀ i w, ∀ g ∈ Gsp ED Δ,
          ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
            (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0) →
        (∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g) →
        σ (Sval 𝕂 T AF.ρ AF.nv) = Sval 𝕂 T AF.ρ AF.nv →
        ∀ u w : Idx m₁ m₂ m₃, listOf u ≠ listOf w →
        1 < (wH 𝕂).comap ι (Dx u (Dx w (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv)) →
        ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, (wH 𝕂).comap ι (g a) ≤ 1) →
          (wH 𝕂).comap ι (dListApply D i g) < 1 := by
  obtain ⟨ι, σ, hpad, hin, -, hexp⟩ := fixed_branch_puiseux hDx hD hDx'
  refine ⟨ι, σ, hpad, hin, @fun T ED Δ s AF hS hi hii hiii hσS u w huw hpole => ?_⟩
  obtain ⟨q, r, hr, hr', he⟩ := hexp _ hS hσS
  refine (inertia_fixed_pole hDx hD hpad AF hS hi hii hiii q r hr hr' (fun i a ha => ?_) u w huw
    hpole).1
  have hα : alphaLog 𝕂 T AF.nv i a = Dx a (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv := by
    rw [← hi i a ha, mul_div_assoc, div_self hS, mul_one]
  rw [hα]; exact he a

end Fixed

end HT

end S45

end Circle
