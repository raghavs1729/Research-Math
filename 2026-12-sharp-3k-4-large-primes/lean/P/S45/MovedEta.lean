import P.S45.IntExp

/-!
# S45/MovedEta — the `η`-term of the branch "inertia moves `ℓ`" (B4.5), at the Puiseux embedding

activelog.md l.96–149. At the Puiseux embedding `ι : K̄ → HahnSeries ℚ K̄` of a simple point of `D`
(`HT.exists_iota_D`), let `S, S' ≠ 0` with `ι S' = tw (ι S)` (`S' = σ S` for the inertia element `σ`
of `HT.exists_inertia`, `ι ∘ σ = tw ∘ ι`) and `∂_b log S ≠ ∂_b log S'` for some `b`. Then, with
`R = S/S'`, `ι R = κ (1 + k)` (`κ` a nonzero constant) with `k ≠ 0` of order `η = ord k`, `0 < η ∉ ℤ`
(the coefficient of `t^p` in `ι(S)·χ(q) − tw(ι S)` is `(χ(q) − χ(p)) s_p`, zero for `p ∈ q + ℤ`), and

  `D (∂_b log S − ∂_b log S') = η c π ∂_b D + D e_b`

with `π = D^η` (`HT.exists_pow_rat`), `c` a unit with `w(D ∂c) < 1`, `w(D e_b) < w(π)`,
`w(D² ∂ e_b) < w(π)`: the hypotheses `hπ`, `hc`, `hc'`, `hE`, `he`, `he'`, `hηZ` of
`IF.moved_tangency_lt_rat` / `ramification_ii_of` (`moved_eta`).

The computation: `ι(D ∂_b R / R) = Θ_b(k)/(1+k)` and
`Θ_b(k)/(1+k) ≡ φ_b·(t d/dt)(k) ≡ η k_η t^η φ_b ≡ η k_η t^η ι(∂_b D)` modulo order `> η`, the last
step because `φ_b ≡ ι(∂_b D)` modulo positive order (`phiB_sub_pos`, from `Θ_b(ι D) = ι D · ι(∂_b D)`).
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

attribute [-instance] HahnSeries.powerSeriesAlgebra

namespace HT

section Above

variable {F : Type*} [Field F]

/-- order strictly above `r` -/
def Above (r : ℚ) (x : HahnSeries ℚ F) : Prop := (r : WithTop ℚ) < x.orderTop

theorem wt_lt_add {r s : ℚ} {a b : WithTop ℚ} (ha : (r : WithTop ℚ) < a) (hb : (s : WithTop ℚ) ≤ b) :
    ((r + s : ℚ) : WithTop ℚ) < a + b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      have h1 : r < a := by exact_mod_cast ha
      have h2 : s ≤ b := by exact_mod_cast hb
      linarith

theorem wt_le_add {r s : ℚ} {a b : WithTop ℚ} (ha : (r : WithTop ℚ) ≤ a) (hb : (s : WithTop ℚ) ≤ b) :
    ((r + s : ℚ) : WithTop ℚ) ≤ a + b := by
  rw [WithTop.coe_add]; exact add_le_add ha hb

theorem above_add {r : ℚ} {x y : HahnSeries ℚ F} (hx : Above r x) (hy : Above r y) :
    Above r (x + y) :=
  lt_of_lt_of_le (lt_min hx hy) HahnSeries.min_orderTop_le_orderTop_add

theorem above_sub {r : ℚ} {x y : HahnSeries ℚ F} (hx : Above r x) (hy : Above r y) :
    Above r (x - y) :=
  lt_of_lt_of_le (lt_min hx hy) HahnSeries.min_orderTop_le_orderTop_sub

theorem above_neg {r : ℚ} {x : HahnSeries ℚ F} (hx : Above r x) : Above r (-x) := by
  unfold Above; rwa [HahnSeries.orderTop_neg]

theorem above_mul {r s t : ℚ} {x y : HahnSeries ℚ F} (hx : Above r x) (hy : (s : WithTop ℚ) ≤ y.orderTop)
    (ht : t = r + s) : Above t (x * y) := by
  unfold Above; rw [HahnSeries.orderTop_mul, ht]; exact wt_lt_add hx hy

theorem above_mono {r s : ℚ} {x : HahnSeries ℚ F} (hx : Above r x) (h : s ≤ r) : Above s x :=
  lt_of_le_of_lt (by exact_mod_cast h) hx

theorem above_of_le {r : ℚ} {x y : HahnSeries ℚ F} (hx : Above r x) (h : x.orderTop ≤ y.orderTop) :
    Above r y := lt_of_lt_of_le hx h

/-- the leading term is the series up to higher order -/
theorem above_sub_single {x : HahnSeries ℚ F} (hx : x ≠ 0) :
    Above x.order (x - HahnSeries.single x.order x.leadingCoeff) := by
  have hl : x.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hx
  refine HahnSeries.le_orderTop_of_leadingCoeff_eq (HahnSeries.order_eq_orderTop_of_ne_zero hx).symm
    (HahnSeries.orderTop_single hl) ?_
  rw [HahnSeries.leadingCoeff_of_single]

theorem wH_lt_of_above {r : ℚ} {x y : HahnSeries ℚ F} (hx : Above r x) (hy : y.orderTop = r) :
    wH F x < wH F y := by
  classical
  rw [wH_of_orderTop hy]
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact WithZero.zero_lt_coe _
  rw [wH_def, if_neg h0]
  have h1 : r < x.order := by
    unfold Above at hx
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0] at hx
    exact_mod_cast hx
  refine lt_of_le_of_ne ((expNeg_le_iff _ _).2 h1.le) fun h => ?_
  have := (expNeg_le_iff _ _).1 h.ge
  linarith

/-- order at least `r` -/
def Ge (r : ℚ) (x : HahnSeries ℚ F) : Prop := (r : WithTop ℚ) ≤ x.orderTop

theorem ge_add {r : ℚ} {x y : HahnSeries ℚ F} (hx : Ge r x) (hy : Ge r y) : Ge r (x + y) :=
  le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_add

theorem ge_mul {r s t : ℚ} {x y : HahnSeries ℚ F} (hx : Ge r x) (hy : Ge s y) (ht : t = r + s) :
    Ge t (x * y) := by
  unfold Ge; rw [HahnSeries.orderTop_mul, ht]; exact wt_le_add hx hy

theorem ge_sum {α : Type*} (L : Finset α) {r : ℚ} (f : α → HahnSeries ℚ F) (h : ∀ a ∈ L, Ge r (f a)) :
    Ge r (∑ a ∈ L, f a) := by
  classical
  induction L using Finset.induction_on with
  | empty => unfold Ge; rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact le_top
  | insert a L ha ih =>
    rw [Finset.sum_insert ha]
    exact ge_add (h a (Finset.mem_insert_self a L)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end Above

section Gap

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- `N = χ(q)·A − tw A` -/
def gapN (A : HahnSeries ℚ F) : HahnSeries ℚ F := HahnSeries.C (chiExp A.order) * A - tw A

theorem gapN_coeff (A : HahnSeries ℚ F) (p : ℚ) :
    (gapN A).coeff p = (chiExp A.order - chiExp p) * A.coeff p := by
  rw [gapN, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  change _ - chiExp p * A.coeff p = _
  ring

/-- **the gap is positive and not an integer**: the coefficients of `N` vanish below `ord A` and on
`ord A + ℤ` -/
theorem gap_pos_not_int {A : HahnSeries ℚ F} (hN : gapN A ≠ 0) :
    A.order < (gapN A).order ∧ ∀ n : ℤ, (gapN A).order - A.order ≠ n := by
  have hmem : (gapN A).coeff (gapN A).order ≠ 0 := fun h => hN (HahnSeries.coeff_order_eq_zero.1 h)
  rw [gapN_coeff] at hmem
  have hA : A.coeff (gapN A).order ≠ 0 := right_ne_zero_of_mul hmem
  have hχ : chiExp A.order - chiExp (gapN A).order ≠ (0 : F) := left_ne_zero_of_mul hmem
  have hle : A.order ≤ (gapN A).order := HahnSeries.order_le_of_coeff_ne_zero hA
  have hint : ∀ n : ℤ, (gapN A).order - A.order ≠ n := by
    intro n hn
    apply hχ
    have : (gapN A).order = A.order + n := by linarith
    rw [this, chiExp_add, (chiExp_eq_one_iff (n : ℚ)).2 ⟨n, rfl⟩, mul_one, sub_self]
  refine ⟨lt_of_le_of_ne hle fun h => hint 0 (by rw [h]; simp), hint⟩

theorem orderTop_tw {A : HahnSeries ℚ F} (hA : A ≠ 0) : (tw A).orderTop = (A.order : WithTop ℚ) := by
  have h0 : tw A ≠ 0 := fun h => hA ((twist_eq_zero_iff chiExp_ne A).1 h)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
  exact congrArg _ (order_twist chiExp_ne A)

theorem intSupp_ge_one {x : HahnSeries ℚ F} (hx : IntSupp x) (hp : Above 0 x) : Ge 1 x := by
  by_cases h0 : x = 0
  · unfold Ge; rw [h0, HahnSeries.orderTop_zero]; exact le_top
  have hmem : x.order ∈ x.support := fun h => h0 (HahnSeries.coeff_order_eq_zero.1 h)
  obtain ⟨n, hn⟩ := hx _ hmem
  unfold Above at hp; unfold Ge
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0] at hp ⊢
  have h1 : (0 : ℚ) < x.order := by exact_mod_cast hp
  rw [hn] at h1 ⊢
  have : (1 : ℤ) ≤ n := by exact_mod_cast h1
  exact_mod_cast this

end Gap

section ThetaSingle

variable {F : Type*} [Field F] [CharZero F] [Algebra ℂ F]

theorem thetaT_single (η : ℚ) (c : F) :
    thetaT (HahnSeries.single η c) = HahnSeries.C (η : F) * HahnSeries.single η c := by
  ext p
  rw [thetaT_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · simp

omit [Algebra ℂ F] in
theorem thetaT_sub (f g : HahnSeries ℚ F) : thetaT (f - g) = thetaT f - thetaT g := by
  ext p; simp [mul_sub]

end ThetaSingle

section Point

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

variable (hDx : PdExt Dx) {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
  (a : Idx m₁ m₂ m₃) (ξ : Kbar m₁ m₂ m₃)
  (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
  (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Kbar m₁ m₂ m₃))
  (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
  (hint : ∀ b (y : Kbar m₁ m₂ m₃), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))

theorem pos_le {x : HahnSeries ℚ 𝕂} (h : Pos x) : ((0 : ℚ) : WithTop ℚ) ≤ x.orderTop := by
  simpa [Pos] using h

include hDx hD hDξ hDa hξ in
/-- `φ_b ≡ ι(∂_b D)` modulo positive order (from `Θ_b(ι D) = ι D · ι(∂_b D)`) -/
theorem phiB_sub_pos (b : Idx m₁ m₂ m₃) :
    Above 0 (phiB Dx D a ξ b - JD m₁ m₂ m₃ a ξ (pderiv (some b) D)) := by
  set u := JD m₁ m₂ m₃ a ξ D
  have hu1 : u.orderTop = (1 : ℚ) := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hu0 : u ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hu1; exact WithTop.top_ne_coe hu1
  have hui : u⁻¹.orderTop = ((-1 : ℚ) : WithTop ℚ) := orderTop_inv_eq hu0 hu1
  have hT := ThB_JD hDx D a ξ b D
  rw [ThB_apply, map_mul] at hT
  have hu1' : u.order = 1 := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hu0; rw [hu1] at this; exact_mod_cast this
  have hθ : Above 1 (thetaT u - u) := by
    have hc : (thetaT u).coeff 1 ≠ 0 := by
      rw [thetaT_coeff, Rat.cast_one, one_mul, ← hu1']
      exact fun h => hu0 (HahnSeries.coeff_order_eq_zero.1 h)
    have hθ1 : (thetaT u).orderTop = (1 : ℚ) :=
      le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (hu1 ▸ orderTop_thetaT u)
    have hθ0 : thetaT u ≠ 0 := fun h => hc (by rw [h]; rfl)
    refine HahnSeries.le_orderTop_of_leadingCoeff_eq hθ1 hu1 ?_
    have : (thetaT u).order = 1 := by
      have := HahnSeries.order_eq_orderTop_of_ne_zero hθ0; rw [hθ1] at this; exact_mod_cast this
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, thetaT_coeff, this, hu1', Rat.cast_one,
      one_mul]
  have he : phiB Dx D a ξ b - JD m₁ m₂ m₃ a ξ (pderiv (some b) D) =
      -(dmap (Dx b) u) - phiB Dx D a ξ b * (thetaT u - u) * u⁻¹ := by
    have : JD m₁ m₂ m₃ a ξ (pderiv (some b) D) =
        (u * dmap (Dx b) u + phiB Dx D a ξ b * thetaT u) * u⁻¹ := by
      rw [hT]; field_simp; rfl
    rw [this]; field_simp; ring
  rw [he]
  refine above_sub (above_neg ?_) ?_
  · exact lt_of_lt_of_le (by rw [hu1]; exact_mod_cast zero_lt_one) (orderTop_dmap _ u)
  · have h1 : Above 1 (phiB Dx D a ξ b * (thetaT u - u)) := by
      rw [mul_comm]; exact above_mul hθ (pos_le (phiB_pos hD a ξ hDξ hDa hξ b)) (by ring)
    exact above_mul h1 (le_of_eq hui.symm) (by ring)

include hDx hD hDξ hDa hξ in
/-- `φ_b ≡ ι(∂_b D)` modulo order `≥ 1` (both have integral exponents) -/
theorem phiB_sub_ge (b : Idx m₁ m₂ m₃) :
    Ge 1 (phiB Dx D a ξ b - JD m₁ m₂ m₃ a ξ (pderiv (some b) D)) := by
  have hφ : IntSupp (phiB Dx D a ξ b) := by
    unfold phiB; exact ((intSupp_JD a ξ D).mul intSupp_single_one.inv).mul (intSupp_C _)
  exact intSupp_ge_one (hφ.sub (intSupp_JD _ _ _)) (phiB_sub_pos hDx hD a ξ hDξ hDa hξ b)

include hDx hD hDξ hDa hξ in
/-- **the main estimate**: `Θ_b(k)/(1+k) ≡ η k_η t^η ι(∂_b D)` modulo order `> η = ord k` -/
theorem theta_k_est {k : HahnSeries ℚ 𝕂} (hk : k ≠ 0) (hk0 : 0 < k.order) (b : Idx m₁ m₂ m₃) :
    Above k.order (ThB Dx D a ξ b k / (1 + k) - HahnSeries.C (k.order : 𝕂) *
      HahnSeries.single k.order k.leadingCoeff * JD m₁ m₂ m₃ a ξ (pderiv (some b) D)) := by
  set η := k.order
  set L := HahnSeries.single η k.leadingCoeff
  set u := JD m₁ m₂ m₃ a ξ D
  have hu1 : u.orderTop = (1 : ℚ) := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hkT : k.orderTop = (η : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hk).symm
  have h1k : (1 + k).orderTop = ((0 : ℚ) : WithTop ℚ) := by
    rw [HahnSeries.orderTop_add_eq_left] <;> rw [HahnSeries.orderTop_one]
    · rfl
    · rw [hkT]; exact_mod_cast hk0
  have h1k0 : 1 + k ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at h1k; exact WithTop.top_ne_coe h1k
  have hinv : ((0 : ℚ) : WithTop ℚ) ≤ (1 + k)⁻¹.orderTop := by
    rw [orderTop_inv_eq h1k0 h1k, neg_zero]
  have hΘk : (η : WithTop ℚ) ≤ (ThB Dx D a ξ b k).orderTop := hkT ▸ thB_ge hD a ξ hDξ hDa hξ b k
  have hk0' : Above 0 k := by unfold Above; rw [hkT]; exact_mod_cast hk0
  have hdec : ThB Dx D a ξ b k / (1 + k) - HahnSeries.C (η : 𝕂) * L * JD m₁ m₂ m₃ a ξ (pderiv (some b) D) =
      -(k * ThB Dx D a ξ b k * (1 + k)⁻¹) + u * dmap (Dx b) k +
        phiB Dx D a ξ b * thetaT (k - L) +
        (phiB Dx D a ξ b - JD m₁ m₂ m₃ a ξ (pderiv (some b) D)) * (HahnSeries.C (η : 𝕂) * L) := by
    have e1 : ThB Dx D a ξ b k / (1 + k) = ThB Dx D a ξ b k - k * ThB Dx D a ξ b k * (1 + k)⁻¹ := by
      field_simp; ring
    rw [e1, thetaT_sub, thetaT_single]
    nth_rewrite 1 [ThB_apply]
    ring
  rw [hdec]
  refine above_add (above_add (above_add ?_ ?_) ?_) ?_
  · exact above_neg (above_mul (above_mul hk0' hΘk (zero_add η).symm) hinv (add_zero η).symm)
  · have hu : Above 0 u := by unfold Above; rw [hu1]; exact_mod_cast zero_lt_one
    exact above_mul hu (hkT ▸ orderTop_dmap _ k) (zero_add η).symm
  · have h := above_of_le (above_sub_single hk) (orderTop_thetaT (k - L))
    rw [mul_comm]
    exact above_mul h (pos_le (phiB_pos hD a ξ hDξ hDa hξ b)) (add_zero η).symm
  · refine above_mul (phiB_sub_pos hDx hD a ξ hDξ hDa hξ b) ?_ (zero_add η).symm
    rw [HahnSeries.orderTop_mul, ← zero_add η]
    exact wt_le_add (pos_le (pos_C _)) HahnSeries.orderTop_single_le

theorem orderTop_C_ne {r : 𝕂} (hr : r ≠ 0) : (HahnSeries.C r : HahnSeries ℚ 𝕂).orderTop = ((0 : ℚ) : WithTop ℚ) := by
  rw [HahnSeries.C_apply, HahnSeries.orderTop_single hr]

theorem ThB_C_chi (b : Idx m₁ m₂ m₃) (q : ℚ) :
    ThB Dx D a ξ b (HahnSeries.C (chiExp q : 𝕂)⁻¹) = 0 := by
  rw [chiExp, ← map_inv₀, ← HahnSeries.algebraMap_apply]
  exact Derivation.map_algebraMap _ _

include hDx hD hDξ hDa hξ hιp hint in
/-- **the `η`-term of the moved branch at the Puiseux embedding** (activelog.md l.96–149): for
`S' = σ S` (`ι S' = tw (ι S)`) with a different logarithmic derivative,
`D (∂_b log S − ∂_b log S') = η c π ∂_b D + D e_b` with `π = D^η`, `0 < η ∉ ℤ`, `c` a unit,
`w(D ∂ c) < 1`, `w(D e) < w(π)`, `w(D² ∂ e) < w(π)` (`w = wH ∘ ι`). -/
theorem moved_eta {S S' : 𝕂} (hS : S ≠ 0) (hS' : S' ≠ 0) (htw : ι S' = tw (ι S))
    (hne : ∃ b, Dx b S / S ≠ Dx b S' / S') :
    ∃ (η : ℚ) (π c : 𝕂) (e : Idx m₁ m₂ m₃ → 𝕂),
      0 < η ∧ (∀ n : ℤ, η ≠ n) ∧ π ≠ 0 ∧ (ι π).orderTop = (η : WithTop ℚ) ∧
      (∀ b, pb D * Dx b π = (η : 𝕂) * π * pb (pderiv (some b) D)) ∧
      wH 𝕂 (ι c) = 1 ∧ (∀ b, wH 𝕂 (ι (pb D * Dx b c)) < 1) ∧
      (∀ b, pb D * (Dx b S / S - Dx b S' / S') =
        (η : 𝕂) * c * π * pb (pderiv (some b) D) + pb D * e b) ∧
      (∀ b, wH 𝕂 (ι (pb D * e b)) < wH 𝕂 (ι π)) ∧
      (∀ b b', wH 𝕂 (ι (pb D ^ 2 * Dx b' (e b))) < wH 𝕂 (ι π)) ∧
      (∀ (L : Finset (Idx m₁ m₂ m₃)) (Y : Idx m₁ m₂ m₃ → 𝕂), (∀ b, Pos (ι (Y b))) →
        Ge 1 (ι (∑ b ∈ L, Y b * pb (pderiv (some b) D))) →
        Ge (η + 1) (ι (pb D * ∑ b ∈ L, Y b * (Dx b S / S - Dx b S' / S')))) := by
  have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
  set A := ι S with hAdef
  have hA0 : A ≠ 0 := (map_ne_zero ι).2 hS
  have htA0 : tw A ≠ 0 := fun h => hA0 ((twist_eq_zero_iff chiExp_ne A).1 h)
  set κ : 𝕂 := chiExp A.order
  have hκ : κ ≠ 0 := chiExp_ne _
  set N := gapN A
  set k := N * (tw A)⁻¹ with hkdef
  have hCC : HahnSeries.C κ⁻¹ * HahnSeries.C κ = (1 : HahnSeries ℚ 𝕂) := by
    rw [← map_mul, inv_mul_cancel₀ hκ, map_one]
  have hCi0 : (HahnSeries.C κ⁻¹ : HahnSeries ℚ 𝕂) ≠ 0 := HahnSeries.C_ne_zero (inv_ne_zero hκ)
  set R := S / S'
  have hR0 : R ≠ 0 := div_ne_zero hS hS'
  have hιR : ι R = HahnSeries.C κ⁻¹ * (1 + k) := by
    rw [map_div₀, ← hAdef, htw, hkdef]
    simp only [N, gapN]
    have h1 : 1 + (HahnSeries.C κ * A - tw A) * (tw A)⁻¹ = HahnSeries.C κ * A * (tw A)⁻¹ := by
      field_simp; ring
    rw [h1, ← mul_assoc, ← mul_assoc, hCC, one_mul, div_eq_mul_inv]
  have hΘR : ∀ b, ThB Dx D a ξ b (ι R) = HahnSeries.C κ⁻¹ * ThB Dx D a ξ b k := by
    intro b
    rw [hιR, Derivation.leibniz, ThB_C_chi, smul_zero, add_zero, smul_eq_mul, map_add,
      Derivation.map_one_eq_zero, zero_add]
  have h1k0 : 1 + k ≠ 0 := fun h => hR0 (by
    apply ι.injective; rw [hιR, h, mul_zero, map_zero])
  have hG : ∀ b, ι (pb D * (Dx b S / S - Dx b S' / S')) = ThB Dx D a ξ b k / (1 + k) := by
    intro b
    have hl : Dx b S / S - Dx b S' / S' = Dx b R / R := by
      have h := ld_mul (Dx b) hR0 hS'
      rw [show R * S' = S by simp only [R]; field_simp] at h
      rw [h]; ring
    rw [hl, show pb D * (Dx b R / R) = pb D * Dx b R * R⁻¹ by ring, map_mul, iota_Dmul a ξ ι hint,
      map_inv₀, hΘR, hιR]
    generalize (HahnSeries.C κ⁻¹ : HahnSeries ℚ 𝕂) = cc at hCi0 ⊢
    field_simp
  -- `N ≠ 0`
  have hN0 : N ≠ 0 := by
    intro hN
    obtain ⟨b, hb⟩ := hne
    have hk : k = 0 := by rw [hkdef, hN, zero_mul]
    have h := hG b
    rw [hk, map_zero, zero_div, map_eq_zero_iff ι ι.injective] at h
    exact hb (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hD0))
  obtain ⟨hlt, hnint⟩ := gap_pos_not_int hN0
  set η := N.order - A.order with hηdef
  have hk0 : k ≠ 0 := mul_ne_zero hN0 (inv_ne_zero htA0)
  have hkT : k.orderTop = (η : WithTop ℚ) := by
    rw [hkdef, HahnSeries.orderTop_mul, orderTop_inv_eq htA0 (orderTop_tw hA0),
      ← HahnSeries.order_eq_orderTop_of_ne_zero hN0, ← WithTop.coe_add, ← sub_eq_add_neg]
  have hko : k.order = η := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hk0; rw [hkT] at this; exact_mod_cast this
  have hη0 : 0 < η := by rw [hηdef]; linarith
  -- the estimate `G_b = η' L Q_b + E_b`
  set L := HahnSeries.single η k.leadingCoeff with hLdef
  have hL0 : L ≠ 0 := by
    rw [hLdef, Ne, HahnSeries.single_eq_zero_iff]; exact HahnSeries.leadingCoeff_ne_zero.2 hk0
  have hLT : L.orderTop = (η : WithTop ℚ) :=
    HahnSeries.orderTop_single (HahnSeries.leadingCoeff_ne_zero.2 hk0)
  set Q : Idx m₁ m₂ m₃ → HahnSeries ℚ 𝕂 := fun b => JD m₁ m₂ m₃ a ξ (pderiv (some b) D) with hQdef
  set Cη : HahnSeries ℚ 𝕂 := HahnSeries.C (η : 𝕂) with hCηdef
  have hη0K : (η : 𝕂) ≠ 0 := by exact_mod_cast hη0.ne'
  have hCη0 : Cη ≠ 0 := HahnSeries.C_ne_zero hη0K
  have hCηT : Cη.orderTop = ((0 : ℚ) : WithTop ℚ) := orderTop_C_ne hη0K
  have hιη : ι (η : 𝕂) = Cη := by rw [map_ratCast, hCηdef, map_ratCast]
  set E : Idx m₁ m₂ m₃ → HahnSeries ℚ 𝕂 := fun b => ThB Dx D a ξ b k / (1 + k) - Cη * L * Q b
    with hEdef
  have hEa : ∀ b, Above η (E b) := fun b => by
    have := theta_k_est hDx hD a ξ hDξ hDa hξ hk0 (hko ▸ hη0) b
    rw [hko] at this; exact this
  have hGE : ∀ b, ThB Dx D a ξ b k / (1 + k) = Cη * L * Q b + E b := fun b => by
    simp only [hEdef]; ring
  -- `Q`
  have hQpos : ∀ b, ((0 : ℚ) : WithTop ℚ) ≤ (Q b).orderTop := fun b => pos_le (pos_phi_ps _)
  have hnd : ¬ D ∣ pderiv (some a) D := by
    rintro ⟨r, hr⟩; apply hDa; rw [hr, map_mul, hDξ, zero_mul]
  have hQa : (Q a).orderTop = ((0 : ℚ) : WithTop ℚ) := by
    have := orderTop_JD hDξ hDa hξ (r := pderiv (some a) D) (r' := pderiv (some a) D) (n := 0)
      (by rw [pow_zero, one_mul]) hnd
    simpa using this
  have hQa0 : Q a ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hQa; exact WithTop.top_ne_coe hQa
  -- `π = D^η`
  obtain ⟨π, hπ0, hder, hord⟩ := exists_pow_rat hD a ξ hDξ hDa hξ ι hιp hDx η
  set Pi' := ι π with hPidef
  have hPi0 : Pi' ≠ 0 := (map_ne_zero ι).2 hπ0
  have hPii : Pi'⁻¹.orderTop = ((-η : ℚ) : WithTop ℚ) := orderTop_inv_eq hPi0 hord
  -- `c`
  set c : 𝕂 := pb D * (Dx a S / S - Dx a S' / S') / ((η : 𝕂) * π * pb (pderiv (some a) D)) with hcdef
  have hpa0 : pb (pderiv (some a) D) ≠ 0 := fun h => hQa0 (by rw [hQdef]; simp only; rw [← hιp, h, map_zero])
  set E' := E a * (Cη * Pi' * Q a)⁻¹ with hE'def
  have hE' : Above 0 E' := by
    have hden : (Cη * Pi' * Q a)⁻¹.orderTop = ((-η : ℚ) : WithTop ℚ) := by
      refine orderTop_inv_eq (mul_ne_zero (mul_ne_zero hCη0 hPi0) hQa0) ?_
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hCηT, hord, hQa, ← WithTop.coe_add,
        ← WithTop.coe_add]
      congr 1; ring
    exact above_mul (hEa a) hden.ge (by ring)
  have hιc : ι c = L * Pi'⁻¹ + E' := by
    rw [hcdef, map_div₀, hG]
    simp only [map_mul ι]
    rw [hιη, ← hPidef, hιp, hGE]
    have hQa0' : JD m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0 := hQa0
    simp only [hE'def, hQdef]
    field_simp
  have hcT : (ι c).orderTop = ((0 : ℚ) : WithTop ℚ) := by
    have h1 : (L * Pi'⁻¹).orderTop = ((0 : ℚ) : WithTop ℚ) := by
      rw [HahnSeries.orderTop_mul, hLT, hPii, ← WithTop.coe_add, add_neg_cancel]
    rw [hιc, HahnSeries.orderTop_add_eq_left (by rw [h1]; exact hE'), h1]
  have hcpos : Pos (ι c) := by unfold Pos; rw [hcT]; rfl
  -- `e`
  set e : Idx m₁ m₂ m₃ → 𝕂 := fun b => (pb D * (Dx b S / S - Dx b S' / S') -
    (η : 𝕂) * c * π * pb (pderiv (some b) D)) / pb D with hedef
  have hDe : ∀ b, pb D * e b = pb D * (Dx b S / S - Dx b S' / S') -
      (η : 𝕂) * c * π * pb (pderiv (some b) D) := fun b => by
    simp only [hedef]; field_simp
  have hιe : ∀ b, ι (pb D * e b) = E b - E' * (Cη * Pi' * Q b) := fun b => by
    rw [hDe, map_sub, hG]
    simp only [map_mul ι]
    rw [hιη, hιc, ← hPidef, hιp, hGE]
    simp only [hQdef]
    field_simp
    ring
  have hιeA : ∀ b, Above η (ι (pb D * e b)) := fun b => by
    rw [hιe]
    refine above_sub (hEa b) (above_mul hE' ?_ (zero_add η).symm)
    have h := wt_le_add (wt_le_add hCηT.ge hord.ge) (hQpos b)
    rw [show (0 + η + 0 : ℚ) = η by ring] at h
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul]; exact h
  set u := JD m₁ m₂ m₃ a ξ D
  have hu1 : u.orderTop = (1 : ℚ) := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hu0 : u ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hu1; exact WithTop.top_ne_coe hu1
  -- the `δ`-bound: `ord ι(D Σ_b Y_b (α − α')_b) ≥ η + 1` when `D ∣ Σ_b Y_b ∂_b D`
  have hδ : ∀ (L : Finset (Idx m₁ m₂ m₃)) (Y : Idx m₁ m₂ m₃ → 𝕂), (∀ b, Pos (ι (Y b))) →
      Ge 1 (ι (∑ b ∈ L, Y b * pb (pderiv (some b) D))) →
      Ge (η + 1) (ι (pb D * ∑ b ∈ L, Y b * (Dx b S / S - Dx b S' / S'))) := by
    intro L Y hY hd
    have h1k : (1 + k).orderTop = ((0 : ℚ) : WithTop ℚ) := by
      rw [HahnSeries.orderTop_add_eq_left] <;> rw [HahnSeries.orderTop_one]
      · rfl
      · rw [hkT]; exact_mod_cast hη0
    have hid : ι (pb D * ∑ b ∈ L, Y b * (Dx b S / S - Dx b S' / S')) =
        (u * ∑ b ∈ L, ι (Y b) * dmap (Dx b) k + (ι (∑ b ∈ L, Y b * pb (pderiv (some b) D)) +
          ∑ b ∈ L, ι (Y b) * (phiB Dx D a ξ b - Q b)) * thetaT k) * (1 + k)⁻¹ := by
      rw [Finset.mul_sum, map_sum, map_sum]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show pb D * (Y b * (Dx b S / S - Dx b S' / S')) =
          Y b * (pb D * (Dx b S / S - Dx b S' / S')) by ring, map_mul ι, hG, map_mul ι, hιp, ThB_apply]
      simp only [hQdef]
      ring
    rw [hid]
    refine ge_mul (ge_add (ge_mul (r := 1) (s := η) hu1.ge
      (ge_sum L _ fun b _ => ge_mul (pos_le (hY b))
        (by unfold Ge; rw [← hkT]; exact orderTop_dmap (Dx b) k) (zero_add η).symm)
        rfl) (ge_mul (ge_add hd (ge_sum L _ fun b _ => ge_mul (pos_le (hY b))
          (phiB_sub_ge hDx hD a ξ hDξ hDa hξ b) (zero_add 1).symm))
          (by unfold Ge; rw [← hkT]; exact orderTop_thetaT k) rfl)) (orderTop_inv_eq h1k0 h1k).ge (by ring)
  refine ⟨η, π, c, e, hη0, fun n => by rw [hηdef]; exact hnint n, hπ0, hord, hder,
    by rw [wH_of_orderTop hcT, expNeg_zero], fun b => ?_, fun b => ?_, fun b => ?_, fun b b' => ?_, hδ⟩
  · rw [iota_Dmul a ξ ι hint]; exact wH_lt_one_of_pos (thB_pos hD a ξ hDξ hDa hξ b hcpos)
  · rw [hDe]; ring
  · exact wH_lt_of_above (hιeA b) hord
  · refine wH_lt_of_above ?_ hord
    have h1 : Above (η + -1) (ι (e b)) := by
      have : ι (e b) = ι (pb D * e b) * u⁻¹ := by
        rw [map_mul, hιp]; field_simp; rfl
      rw [this]; exact above_mul (hιeA b) (orderTop_inv_eq hu0 hu1).ge rfl
    have h2 := above_of_le h1 (thB_ge (Dx := Dx) hD a ξ hDξ hDa hξ b' (ι (e b)))
    rw [show pb D ^ 2 * Dx b' (e b) = pb D * Dx b' (e b) * pb D by ring, map_mul,
      iota_Dmul a ξ ι hint, hιp]
    exact above_mul h2 hu1.ge (by ring)


include hDx hD hDξ hDa hξ hιp hint in
/-- **the polar part of a logarithmic derivative is a multiple of `∂_b D`** (activelog: "the polar part
of `α_i` is a multiple of `d_iP` with coefficient of order `≥ −1`"): for `S ≠ 0`,
`ι(D ∂_b S / S) = Φ·ι(∂_b D) + ι(D)·R_b` with `Φ ≡ q = ord ι(S)` modulo positive order and `R_b` regular,
`Φ` independent of `b` -/
theorem logDer_split {S : 𝕂} (hS : S ≠ 0) :
    ∃ (q : ℚ) (Φ : HahnSeries ℚ 𝕂) (R : Idx m₁ m₂ m₃ → HahnSeries ℚ 𝕂),
      Pos Φ ∧ Above 0 (Φ - HahnSeries.C (q : 𝕂)) ∧ (∀ b, Pos (R b)) ∧
      ∀ b, ι (pb D * (Dx b S / S)) = Φ * JD m₁ m₂ m₃ a ξ (pderiv (some b) D) +
        JD m₁ m₂ m₃ a ξ D * R b := by
  set u := JD m₁ m₂ m₃ a ξ D
  have hu1 : u.orderTop = (1 : ℚ) := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hu0 : u ≠ 0 := fun h => by
    rw [h, HahnSeries.orderTop_zero] at hu1; exact WithTop.top_ne_coe hu1
  have hιS : ι S ≠ 0 := (map_ne_zero ι).2 hS
  set q := (ι S).order
  have hSo : (ι S).orderTop = (q : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hιS).symm
  obtain ⟨π, hπ0, hder, hord⟩ := exists_pow_rat hD a ξ hDξ hDa hξ ι hιp hDx q
  set U := S / π
  have hU0 : U ≠ 0 := div_ne_zero hS hπ0
  have hιU0 : ι U ≠ 0 := (map_ne_zero ι).2 hU0
  have hUo : (ι U).orderTop = ((0 : ℚ) : WithTop ℚ) := by
    rw [map_div₀, div_eq_mul_inv, HahnSeries.orderTop_mul, hSo,
      orderTop_inv_eq ((map_ne_zero ι).2 hπ0) hord, ← WithTop.coe_add, add_neg_cancel]
  have hUi : (ι U)⁻¹.orderTop = ((-0 : ℚ) : WithTop ℚ) := orderTop_inv_eq hιU0 hUo
  rw [neg_zero] at hUi
  set ρ : Idx m₁ m₂ m₃ → HahnSeries ℚ 𝕂 := fun b =>
    (phiB Dx D a ξ b - JD m₁ m₂ m₃ a ξ (pderiv (some b) D)) * u⁻¹
  have hρ : ∀ b, Pos (ρ b) := fun b => by
    have := ge_mul (phiB_sub_ge hDx hD a ξ hDξ hDa hξ b) (orderTop_inv_eq hu0 hu1).ge rfl
    unfold Ge at this; unfold Pos; rw [show (1 : ℚ) + -1 = 0 by ring] at this; exact_mod_cast this
  set τ := thetaT (ι U) * (ι U)⁻¹
  have hτ : Above 0 τ := by
    unfold Above; rw [HahnSeries.orderTop_mul, hUi, WithTop.coe_zero, add_zero]
    exact_mod_cast thetaT_pos (show Pos (ι U) by unfold Pos; rw [hUo]; rfl)
  refine ⟨q, HahnSeries.C (q : 𝕂) + τ, fun b => dmap (Dx b) (ι U) * (ι U)⁻¹ + ρ b * τ,
    pos_add (pos_C _) hτ.le, by rw [add_sub_cancel_left]; exact hτ, fun b => ?_, fun b => ?_⟩
  · have hpU : Pos (ι U) := by unfold Pos; rw [hUo]; rfl
    have hpUi : Pos (ι U)⁻¹ := by unfold Pos; rw [hUi]; rfl
    exact pos_add (pos_mul (dmap_mem_pos _ hpU) hpUi) (pos_mul (hρ b) hτ.le)
  · have hSU : S = π * U := by simp only [U]; field_simp
    have hl : Dx b S / S = Dx b π / π + Dx b U / U := by rw [hSU]; exact ld_mul (Dx b) hπ0 hU0
    have hπb : pb D * (Dx b π / π) = (q : 𝕂) * pb (pderiv (some b) D) := by
      rw [mul_div_assoc', hder b]; field_simp
    rw [hl, mul_add, map_add, hπb, show pb D * (Dx b U / U) = pb D * Dx b U * U⁻¹ by ring,
      map_mul ι (pb D * Dx b U), iota_Dmul a ξ ι hint, map_mul ι (q : 𝕂), map_ratCast, hιp, map_inv₀,
      ThB_apply]
    simp only [ρ, τ]
    rw [← map_ratCast (HahnSeries.C (R := 𝕂) (Γ := ℚ))]
    field_simp
    ring

end Point

end HT

end S45

end Circle
