import P.S45.VertPole
import P.S45.PoleOrder

/-!
# S45/HahnTwist — an inertia automorphism whose fixed elements have integral exponents

For a character `χ : ℚ → F` (`χ(a + b) = χ a χ b`, `χ 0 = 1`, `χ ≠ 0`) the twist
`∑ c_q t^q ↦ ∑ χ(q) c_q t^q` is a ring endomorphism of `HahnSeries ℚ F` preserving supports and orders
(`twist`, `twist_mul`). If `ι : L →+* M` embeds an algebraically closed algebraic extension `L/K` into a
field and a ring endomorphism `τ` of `M` fixes `ι(K)`, then `τ ∘ ι = ι ∘ σ` for a `K`-automorphism `σ`
of `L` (`exists_conj_of_fix`: `τ(ι y)` is a root of the image of the minimal polynomial of `y`, whose
roots are the `ι` of its roots in `L`).

With `χ(q) = e^{2πiq}` (`chiExp`) and `ι` the Puiseux embedding at a simple point of `D` (the cover argument's
`exists_embedding`; `ι(ℂ(z,x))` has integral exponents), `σ` lies in the inertia group of
`w = wH ∘ ι` (`inInertia_of_twist`) and fixes exactly the elements whose expansion has integral exponents
(`twist_eq_self_iff`, `chiExp_eq_one_iff`). This is the "inertia fixes `ℓ` ⇒ integral powers" input of
mixednorm.md l.94–96, for the extension `w`.
-/

noncomputable section

namespace Circle

namespace S45

namespace HT

section Twist

variable {F : Type*} [Field F] (χ : ℚ → F)

/-- the twist `c_q ↦ χ(q) c_q` -/
def twist (f : HahnSeries ℚ F) : HahnSeries ℚ F where
  coeff q := χ q * f.coeff q
  isPWO_support' := f.isPWO_support.mono fun q hq h => hq (by
    show χ q * f.coeff q = 0
    rw [h, mul_zero])

@[simp] theorem twist_coeff (f : HahnSeries ℚ F) (q : ℚ) : (twist χ f).coeff q = χ q * f.coeff q := rfl

variable {χ}

theorem support_twist (hχ : ∀ q, χ q ≠ 0) (f : HahnSeries ℚ F) : (twist χ f).support = f.support := by
  ext q
  simp only [HahnSeries.mem_support, twist_coeff, ne_eq, mul_eq_zero, hχ q, false_or]

theorem twist_add (f g : HahnSeries ℚ F) : twist χ (f + g) = twist χ f + twist χ g := by
  ext q; simp [mul_add]

theorem twist_mul (hχ : ∀ q, χ q ≠ 0) (hχa : ∀ a b, χ (a + b) = χ a * χ b) (f g : HahnSeries ℚ F) :
    twist χ (f * g) = twist χ f * twist χ g := by
  classical
  ext q
  rw [twist_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun ij hij => ?_
  · ext ij
    simp only [Finset.mem_addAntidiagonal, support_twist hχ]
  · obtain ⟨-, -, hq⟩ := Finset.mem_addAntidiagonal.1 hij
    rw [twist_coeff, twist_coeff, ← hq, hχa]
    ring

theorem twist_one (hχ0 : χ 0 = 1) : twist χ (1 : HahnSeries ℚ F) = 1 := by
  ext q
  simp only [twist_coeff, HahnSeries.coeff_one]
  split_ifs with h
  · rw [h, hχ0, mul_one]
  · rw [mul_zero]

/-- the twist as a ring endomorphism -/
def twistHom (hχ : ∀ q, χ q ≠ 0) (hχ0 : χ 0 = 1) (hχa : ∀ a b, χ (a + b) = χ a * χ b) :
    HahnSeries ℚ F →+* HahnSeries ℚ F where
  toFun := twist χ
  map_one' := twist_one hχ0
  map_mul' := twist_mul hχ hχa
  map_zero' := by ext q; simp
  map_add' := twist_add

theorem twist_eq_self_iff (f : HahnSeries ℚ F) : twist χ f = f ↔ ∀ q ∈ f.support, χ q = 1 := by
  constructor
  · intro h q hq
    have := congrArg (fun g : HahnSeries ℚ F => g.coeff q) h
    simp only [twist_coeff] at this
    have hq' : f.coeff q ≠ 0 := hq
    exact mul_right_cancel₀ hq' (this.trans (one_mul _).symm)
  · intro h
    ext q
    by_cases hq : f.coeff q = 0
    · simp [hq]
    · simp [h q hq]

theorem twist_eq_zero_iff (hχ : ∀ q, χ q ≠ 0) (f : HahnSeries ℚ F) : twist χ f = 0 ↔ f = 0 := by
  rw [← HahnSeries.support_eq_empty_iff, ← HahnSeries.support_eq_empty_iff, support_twist hχ]

theorem order_twist (hχ : ∀ q, χ q ≠ 0) (f : HahnSeries ℚ F) : (twist χ f).order = f.order := by
  by_cases hf : f = 0
  · rw [hf, (twist_eq_zero_iff hχ 0).2 rfl]
  have hf' : twist χ f ≠ 0 := fun h => hf ((twist_eq_zero_iff hχ f).1 h)
  rw [HahnSeries.order_of_ne hf, HahnSeries.order_of_ne hf']
  refine le_antisymm (Set.IsWF.min_le _ _ ?_) (Set.IsWF.min_le _ _ ?_)
  · rw [support_twist hχ]; exact Set.IsWF.min_mem _ _
  · rw [← support_twist hχ f]; exact Set.IsWF.min_mem _ _

open Classical in
theorem wH_def (f : HahnSeries ℚ F) : wH F f = if f = 0 then 0 else expNeg f.order := rfl

theorem wH_twist (hχ : ∀ q, χ q ≠ 0) (f : HahnSeries ℚ F) : wH F (twist χ f) = wH F f := by
  classical
  rw [wH_def, wH_def, order_twist hχ]
  by_cases hf : f = 0
  · rw [if_pos hf, if_pos ((twist_eq_zero_iff hχ f).2 hf)]
  · rw [if_neg hf, if_neg fun h => hf ((twist_eq_zero_iff hχ f).1 h)]

/-- the twist moves a series of nonnegative order by something of positive order -/
theorem wH_twist_sub_lt (hχ0 : χ 0 = 1) {f : HahnSeries ℚ F} (hf : wH F f ≤ 1) :
    wH F (twist χ f - f) < 1 := by
  rw [wH_le_one_iff] at hf
  by_cases h0 : twist χ f - f = 0
  · rw [h0, map_zero]; exact zero_lt_one
  have hpos : ∀ q : ℚ, q ≤ 0 → (twist χ f - f).coeff q = 0 := by
    intro q hq
    rw [HahnSeries.coeff_sub, twist_coeff]
    rcases hq.lt_or_eq with hq | rfl
    · have : f.coeff q = 0 := by
        by_contra hne
        have := HahnSeries.orderTop_le_of_coeff_ne_zero hne
        exact absurd (le_trans hf this) (by exact_mod_cast not_le.2 hq)
      rw [this, mul_zero, sub_zero]
    · rw [hχ0, one_mul, sub_self]
  have hord : 0 < (twist χ f - f).order := by
    rw [HahnSeries.order_of_ne h0]
    by_contra hle
    rw [not_lt] at hle
    exact (HahnSeries.mem_support _ _).1 (Set.IsWF.min_mem _ _) (hpos _ hle)
  classical
  rw [wH_def, if_neg h0, ← expNeg_zero, expNeg, expNeg, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    neg_lt_neg_iff]
  exact hord

end Twist

section Conj

open Polynomial

/-- **a ring endomorphism fixing `ι(K)` comes from a `K`-automorphism of `L`** -/
theorem exists_conj_of_fix {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (ι : L →+* M) (τ : M →+* M)
    (hτ : ∀ c : K, τ (ι (algebraMap K L c)) = ι (algebraMap K L c)) :
    ∃ σ : L ≃ₐ[K] L, ∀ y, ι (σ y) = τ (ι y) := by
  classical
  have hroot : ∀ y : L, ∃ y' : L, ι y' = τ (ι y) := by
    intro y
    have hyi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    set p := minpoly K y
    have hmon : (p.map (algebraMap K L)).Monic := (minpoly.monic hyi).map _
    have hsp : (p.map (algebraMap K L)).Splits := IsAlgClosed.splits _
    have hprod := hsp.eq_prod_roots_of_monic hmon
    set P := p.map (algebraMap K L)
    have hPy : P.eval y = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K y
    have hQι : (P.map ι).eval (ι y) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, hPy, map_zero]
    have hQτ : (P.map ι).map τ = P.map ι := by
      simp only [P, Polynomial.map_map]
      congr 1
      ext c
      exact hτ c
    have h0 : (P.map ι).eval (τ (ι y)) = 0 := by
      rw [← hQτ, Polynomial.eval_map, Polynomial.eval₂_hom, hQι, map_zero]
    rw [hprod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at h0
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hz'
    refine ⟨r, ?_⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hz0
    exact (sub_eq_zero.1 hz0).symm
  choose σf hσf using hroot
  have hinj := ι.injective
  let σh : L →ₐ[K] L :=
    { toFun := σf
      map_one' := hinj (by rw [hσf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hσf, map_mul, map_mul, map_mul, hσf, hσf])
      map_zero' := hinj (by rw [hσf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hσf, map_add, map_add, map_add, hσf, hσf])
      commutes' := fun c => hinj (by rw [hσf, hτ]) }
  have hbij : Function.Bijective σh := Algebra.IsAlgebraic.algHom_bijective σh
  exact ⟨AlgEquiv.ofBijective σh hbij, fun y => hσf y⟩

end Conj

section Exp

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- `χ(q) = e^{2πiq}` -/
def chiExp (q : ℚ) : F := algebraMap ℂ F (Complex.exp (2 * Real.pi * Complex.I * q))

theorem chiExp_ne (q : ℚ) : (chiExp q : F) ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap ℂ F).injective).2 (Complex.exp_ne_zero _)

theorem chiExp_zero : (chiExp 0 : F) = 1 := by simp [chiExp]

theorem chiExp_add (a b : ℚ) : (chiExp (a + b) : F) = chiExp a * chiExp b := by
  simp only [chiExp, ← map_mul, ← Complex.exp_add, Rat.cast_add]
  congr 2; ring

theorem chiExp_eq_one_iff (q : ℚ) : (chiExp q : F) = 1 ↔ ∃ n : ℤ, q = n := by
  rw [chiExp, ← map_one (algebraMap ℂ F), (algebraMap ℂ F).injective.eq_iff, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((q : ℚ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi; rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

end Exp

section Inertia

variable {K L F : Type*} [Field K] [Field L] [Field F] [Algebra K L] [IsAlgClosed L]
  [Algebra.IsAlgebraic K L] [Algebra ℂ F]

/-- **an inertia automorphism with fixed elements = integral exponents**: if `ι(K)` has integral
exponents, there is `σ ∈ Aut(L/K)` with `ι ∘ σ = twist_{e^{2πiq}} ∘ ι`; it preserves `w = wH ∘ ι`, moves
every `w`-regular element by something of positive order, and fixes exactly the elements whose
expansion has integral exponents. -/
theorem exists_inertia (ι : L →+* HahnSeries ℚ F)
    (hιK : ∀ c : K, ∀ q ∈ (ι (algebraMap K L c)).support, ∃ n : ℤ, q = n) :
    ∃ σ : L ≃ₐ[K] L,
      (∀ y, wH F (ι (σ y)) = wH F (ι y)) ∧
      (∀ y, wH F (ι y) ≤ 1 → wH F (ι (σ y - y)) < 1) ∧
      (∀ y, σ y = y ↔ ∀ q ∈ (ι y).support, ∃ n : ℤ, q = n) := by
  set τ := twistHom (F := F) (χ := chiExp) chiExp_ne chiExp_zero chiExp_add
  have hτ : ∀ c : K, τ (ι (algebraMap K L c)) = ι (algebraMap K L c) := fun c =>
    (twist_eq_self_iff _).2 fun q hq => (chiExp_eq_one_iff q).2 (hιK c q hq)
  obtain ⟨σ, hσ⟩ := exists_conj_of_fix ι τ hτ
  refine ⟨σ, fun y => ?_, fun y hy => ?_, fun y => ?_⟩
  · rw [hσ]; exact wH_twist chiExp_ne _
  · rw [map_sub, hσ]; exact wH_twist_sub_lt chiExp_zero hy
  · rw [← ι.injective.eq_iff, hσ]
    change twist chiExp (ι y) = ι y ↔ _
    rw [twist_eq_self_iff]
    exact forall₂_congr fun q _ => chiExp_eq_one_iff q

end Inertia

section Puiseux

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the image of `phi` has integral exponents -/
theorem phi_support_int (x : LaurentSeries 𝕂) :
    ∀ q ∈ (Hahn.phi 𝕂 1 one_pos x).support, ∃ n : ℤ, q = n := by
  intro q hq
  have := HahnSeries.support_embDomain_subset hq
  obtain ⟨n, -, rfl⟩ := this
  exact ⟨n, by simp [Hahn.divHom_apply]⟩

/-- **the inertia element at a Puiseux embedding** (`InInertia`): for every embedding
`ι : K̄ → HahnSeries ℚ K̄` restricting to `phi ∘ j₀` on `ℂ(z,x)` (`exists_embedding`), there is
`σ` in the inertia group of `w = wH ∘ ι` whose fixed elements are exactly those with integral exponents. -/
theorem exists_inertia_kbar (j₀ : Kzx m₁ m₂ m₃ →+* LaurentSeries 𝕂) (ι : 𝕂 →+* HahnSeries ℚ 𝕂)
    (hι : ∀ c, ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) = Hahn.phi 𝕂 1 one_pos (j₀ c)) :
    ∃ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, InInertia ((wH 𝕂).comap ι) σ ∧
      ∀ y, σ y = y ↔ ∀ q ∈ (ι y).support, ∃ n : ℤ, q = n := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_inertia (K := Kzx m₁ m₂ m₃) ι fun c q hq => by
    rw [hι] at hq; exact phi_support_int _ q hq
  exact ⟨σ, ⟨h1, h2⟩, h3⟩

end Puiseux

section Abstract

open Circle.S45.Hahn

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- integral exponents -/
def IntSupp (x : HahnSeries ℚ F) : Prop := ∀ q ∈ x.support, ∃ n : ℤ, q = n

theorem intSupp_iff_twist (x : HahnSeries ℚ F) : IntSupp x ↔ twist chiExp x = x := by
  rw [twist_eq_self_iff]
  exact forall₂_congr fun q _ => (chiExp_eq_one_iff q).symm

/-- the twist as a ring hom -/
def tw : HahnSeries ℚ F →+* HahnSeries ℚ F :=
  twistHom (χ := chiExp) chiExp_ne chiExp_zero chiExp_add

theorem intSupp_iff_tw (x : HahnSeries ℚ F) : IntSupp x ↔ tw x = x := intSupp_iff_twist x

theorem IntSupp.mul {x y : HahnSeries ℚ F} (hx : IntSupp x) (hy : IntSupp y) : IntSupp (x * y) := by
  rw [intSupp_iff_tw] at *; rw [map_mul, hx, hy]

theorem IntSupp.add {x y : HahnSeries ℚ F} (hx : IntSupp x) (hy : IntSupp y) : IntSupp (x + y) := by
  rw [intSupp_iff_tw] at *; rw [map_add, hx, hy]

theorem IntSupp.sub {x y : HahnSeries ℚ F} (hx : IntSupp x) (hy : IntSupp y) : IntSupp (x - y) := by
  rw [intSupp_iff_tw] at *; rw [map_sub, hx, hy]

theorem IntSupp.inv {x : HahnSeries ℚ F} (hx : IntSupp x) : IntSupp x⁻¹ := by
  rw [intSupp_iff_tw] at *; rw [map_inv₀, hx]

theorem IntSupp.div {x y : HahnSeries ℚ F} (hx : IntSupp x) (hy : IntSupp y) : IntSupp (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem IntSupp.pow {x : HahnSeries ℚ F} (hx : IntSupp x) (k : ℕ) : IntSupp (x ^ k) := by
  rw [intSupp_iff_tw] at *; rw [map_pow, hx]

theorem intSupp_C (c : F) : IntSupp (HahnSeries.C c : HahnSeries ℚ F) := by
  intro q hq
  refine ⟨0, ?_⟩
  by_contra h
  apply hq
  simp only [HahnSeries.C_apply, HahnSeries.coeff_single]
  rw [if_neg (by exact_mod_cast h)]

theorem intSupp_single_one : IntSupp (HahnSeries.single (1 : ℚ) (1 : F)) := by
  intro q hq
  refine ⟨1, ?_⟩
  by_contra h
  apply hq
  rw [HahnSeries.coeff_single, if_neg (by exact_mod_cast h)]

variable {R : Type*} [CommRing R] [Algebra R F]

theorem IntSupp.dmap {x : HahnSeries ℚ F} (hx : IntSupp x) (δ : Derivation R F F) :
    IntSupp (dmap δ x) := fun q hq => hx q (support_dmap δ x hq)

theorem IntSupp.thetaT [CharZero F] {x : HahnSeries ℚ F} (hx : IntSupp x) : IntSupp (thetaT x) :=
  fun q hq => hx q (support_thetaT x hq)

/-- **for integral exponents and order `≥ 0`, `t d/dt` gives order `≥ 1`** -/
theorem thetaT_orderTop [CharZero F] {x : HahnSeries ℚ F} (hx : IntSupp x) (hp : Pos x) :
    ((1 : ℚ) : WithTop ℚ) ≤ (thetaT x).orderTop := by
  refine le_orderTop_ofQ _ 1 fun q hq => ?_
  rw [thetaT_coeff]
  by_cases hc : x.coeff q = 0
  · rw [hc, mul_zero]
  obtain ⟨n, rfl⟩ := hx q hc
  have h0 : (0 : WithTop ℚ) ≤ ((n : ℚ) : WithTop ℚ) :=
    le_trans hp (HahnSeries.orderTop_le_of_coeff_ne_zero hc)
  have hn0 : (0 : ℚ) ≤ n := by exact_mod_cast h0
  have hn1 : (n : ℚ) < 1 := hq
  have : n = 0 := by
    have : (0 : ℤ) ≤ n := by exact_mod_cast hn0
    have : n < 1 := by exact_mod_cast hn1
    omega
  subst this
  simp

end Abstract

end HT

end S45

end Circle
