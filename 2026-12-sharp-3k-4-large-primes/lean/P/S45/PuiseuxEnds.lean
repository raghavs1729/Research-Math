import P.S45.PuiseuxReg

/-!
# S45/PuiseuxEnds — B4.10 (b): regularity at `z = 0` and `z = ∞` (mixednorm.md l.183–207)

(Contains the former `S45/Monomial`, merged to keep import chains short: `jm cz n` sends `z ↦ t^{cz}`,
`x_a ↦ x̄_a t^{n_a}` into Laurent series over `K̄`; its `t`-order is the least weight
`cz·k_z + Σ n_a k_a` over the support (`orderTop_jm`).)

`puiseux_regular_ends_proof` proves `puiseux_regular_ends` (`Circle/ValStatements.lean`):
for every extension `v` of the monomial valuation with weight `cz = ±1` on `z` and real weights `b` on
`x`, `v(x_u x_w ∂_u ∂_w log f) ≤ 1`.

Proof. With the Euler operators `θ_a = x_a ∂_a`,
`x_u x_w ∂_u ∂_w log f = θ_u(θ_w f / f) − [u = w] θ_u f / f` (`euler_identity`).
* Rational weights `b = n/N` (`rat_step`): `z ↦ t^{cz}`, `x_a ↦ x̄_a t^{n_a/N}` sends `ℂ(z,x)` into
  Laurent series in `t^{1/N}`; by Newton–Puiseux it extends to `ι : K̄ → HahnSeries ℚ K̄`, which
  intertwines `θ_a` with the coefficientwise `θ_a`. So the conjugates of `y = x_u x_w ∂_u ∂_w log f`
  have `t`-order `≥ 0`, hence so have the coefficients of its minimal polynomial over `ℂ(z,x)`
  (`Transfer.minpoly_coeff_mem`), and the `t`-order of `ι` on `ℂ[z,x]` is the least weight
  (`orderTop_jm`). Result: for each coefficient `c = P/Q`, `min_P wt ≥ min_Q wt` for the weights `n/N`.
* Real weights (`puiseux_ends_of`): apply this with `n_a = ⌊N b_a⌋` for every `N`; the weights move by
  at most `deg Q / N`, so `min_P wt_b ≥ min_Q wt_b`, i.e. `v(c) ≤ 1` for every coefficient `c`, and
  `y`, a root of a monic polynomial with `v`-integral coefficients, has `v(y) ≤ 1`.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-- integer weight of a monomial -/
def wtZ (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (k : ZX m₁ m₂ m₃ →₀ ℕ) : ℤ :=
  cz * k none + ∑ a, n a * k (some a)

theorem wtZ_zero (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) : wtZ cz n 0 = 0 := by simp [wtZ]

theorem wtZ_add (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (k l : ZX m₁ m₂ m₃ →₀ ℕ) :
    wtZ cz n (k + l) = wtZ cz n k + wtZ cz n l := by
  simp only [wtZ, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]; ring

theorem wtZ_single_none (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (e : ℕ) :
    wtZ cz n (Finsupp.single none e) = e • cz := by
  simp [wtZ, mul_comm]

theorem wtZ_single_some (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) (e : ℕ) :
    wtZ cz n (Finsupp.single (some a) e) = e • n a := by
  simp only [wtZ, Finsupp.single_apply, reduceCtorEq, if_false, Nat.cast_zero, mul_zero, zero_add,
    Option.some.injEq]
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg hb, Nat.cast_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ a) h), if_pos rfl, nsmul_eq_mul, mul_comm]

/-- `x̄^k` (the `z`-part dropped) -/
def xmon (k : ZX m₁ m₂ m₃ →₀ ℕ) : 𝕂 := k.some.prod fun a e => xBar a ^ e

theorem xmon_add (k l : ZX m₁ m₂ m₃ →₀ ℕ) : xmon (k + l) = xmon k * xmon l := by
  rw [xmon, xmon, xmon, Finsupp.some_add]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem xmon_single_none (e : ℕ) : xmon (Finsupp.single (none : ZX m₁ m₂ m₃) e) = 1 := by
  rw [xmon, Finsupp.some_single_none, Finsupp.prod_zero_index]

theorem xmon_single_some (a : Idx m₁ m₂ m₃) (e : ℕ) :
    xmon (Finsupp.single (some a : ZX m₁ m₂ m₃) e) = xBar a ^ e := by
  rw [xmon, Finsupp.some_single_some]
  exact Finsupp.prod_single_index (h := fun a e => xBar a ^ e) (pow_zero _)

/-- the substitution `z ↦ t^{cz}`, `x_a ↦ x̄_a t^{n_a}` -/
def gm (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) : ZX m₁ m₂ m₃ → LaurentSeries 𝕂 :=
  fun o => Option.elim o (HahnSeries.single cz 1) (fun a => HahnSeries.single (n a) (xBar a))

variable (m₁ m₂ m₃) in
/-- `ℂ[z,x] → K̄((t))` -/
def jm (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* LaurentSeries 𝕂 :=
  eval₂Hom (HahnSeries.C.comp (algebraMap ℂ 𝕂)) (gm cz n)

theorem jm_monomial (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (k : ZX m₁ m₂ m₃ →₀ ℕ) (c : ℂ) :
    jm m₁ m₂ m₃ cz n (monomial k c) =
      HahnSeries.single (wtZ cz n k) (algebraMap ℂ 𝕂 c * xmon k) := by
  induction k using Finsupp.induction with
  | zero =>
    rw [monomial_zero', jm, coe_eval₂Hom, eval₂_C, wtZ_zero, xmon, Finsupp.some_zero,
      Finsupp.prod_zero_index, mul_one]
    rfl
  | single_add i e k _ _ ih =>
    rw [monomial_single_add, map_mul, ih, map_pow, jm, coe_eval₂Hom, eval₂_X, wtZ_add, xmon_add]
    cases i with
    | none =>
      rw [gm, Option.elim_none, HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single,
        wtZ_single_none, xmon_single_none, one_mul, one_mul]
    | some a =>
      rw [gm, Option.elim_some, HahnSeries.single_pow, HahnSeries.single_mul_single,
        wtZ_single_some]
      congr 1
      rw [xmon_single_some]
      ring

theorem jm_eq_sum (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    jm m₁ m₂ m₃ cz n r = ∑ k ∈ r.support,
      HahnSeries.single (wtZ cz n k) (algebraMap ℂ 𝕂 (r.coeff k) * xmon k) := by
  conv_lhs => rw [r.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => jm_monomial cz n k _

theorem xmon_eq (k : ZX m₁ m₂ m₃ →₀ ℕ) (c : ℂ) :
    algebraMap ℂ 𝕂 c * xmon k = evx (monomial k.some c) := by
  rw [evx, coe_eval₂Hom, eval₂_monomial]; rfl

theorem coeff_jm (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (w : ℤ) :
    (jm m₁ m₂ m₃ cz n r).coeff w =
      evx (∑ k ∈ r.support.filter (fun k => wtZ cz n k = w), monomial k.some (r.coeff k)) := by
  rw [jm_eq_sum, HahnSeries.coeff_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : wtZ cz n k = w
  · rw [if_pos h.symm, if_pos h, xmon_eq]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- monomials of equal weight and equal `x`-exponent are equal -/
theorem eq_of_wt_some {cz : ℤ} (hcz : cz ≠ 0) (n : Idx m₁ m₂ m₃ → ℤ) {k l : ZX m₁ m₂ m₃ →₀ ℕ}
    (hw : wtZ cz n k = wtZ cz n l) (hs : k.some = l.some) : k = l := by
  have hsa : ∀ a, k (some a) = l (some a) := fun a => by
    rw [← Finsupp.some_apply, ← Finsupp.some_apply, hs]
  have h1 : cz * (k none : ℤ) = cz * l none := by
    have := hw
    simp only [wtZ, hsa] at this
    linarith
  have h2 : k none = l none := by exact_mod_cast mul_left_cancel₀ hcz h1
  ext o
  cases o with
  | none => exact h2
  | some a => exact hsa a

theorem coeff_jm_ne {cz : ℤ} (hcz : cz ≠ 0) (n : Idx m₁ m₂ m₃ → ℤ)
    {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {k₀ : ZX m₁ m₂ m₃ →₀ ℕ} (hk₀ : k₀ ∈ r.support) :
    (jm m₁ m₂ m₃ cz n r).coeff (wtZ cz n k₀) ≠ 0 := by
  rw [coeff_jm]
  intro h0
  have h1 := evx_injective (h0.trans (map_zero _).symm)
  have h2 : (∑ k ∈ r.support with wtZ cz n k = wtZ cz n k₀, (monomial k.some) (r.coeff k)).coeff
      k₀.some = 0 := by rw [h1]; simp
  rw [coeff_sum, Finset.sum_eq_single k₀] at h2
  · rw [coeff_monomial, if_pos rfl] at h2
    exact (mem_support_iff.1 hk₀) h2
  · intro k hk hne
    rw [coeff_monomial, if_neg]
    intro hs
    exact hne (eq_of_wt_some hcz n (Finset.mem_filter.1 hk).2 hs.symm)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hk₀, rfl⟩ :
      k₀ ∈ r.support.filter (fun k => wtZ cz n k = wtZ cz n k₀)) h

theorem le_orderTop_of_coeff {F : Type*} [Field F] (x : LaurentSeries F) (w₀ : ℤ)
    (h : ∀ w : ℤ, w < w₀ → x.coeff w = 0) : (w₀ : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hg] at hlt
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by exact_mod_cast hlt))

/-- the `t`-order of the substitution is the least weight -/
theorem orderTop_jm {cz : ℤ} (hcz : cz ≠ 0) (n : Idx m₁ m₂ m₃ → ℤ)
    {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hr : r ≠ 0) :
    (jm m₁ m₂ m₃ cz n r).orderTop = (r.support.inf' (support_nonempty.2 hr) (wtZ cz n) : ℤ) := by
  obtain ⟨k₀, hk₀, hk₀e⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hr) (wtZ cz n)
  refine le_antisymm ?_ (le_orderTop_of_coeff _ _ fun w hw => ?_)
  · rw [hk₀e]; exact HahnSeries.orderTop_le_of_coeff_ne_zero (coeff_jm_ne hcz n hk₀)
  · rw [coeff_jm]
    convert map_zero evx
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have := Finset.inf'_le (wtZ cz n) hk1
    omega

theorem jm_ne_zero {cz : ℤ} (hcz : cz ≠ 0) (n : Idx m₁ m₂ m₃ → ℤ)
    {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hr : r ≠ 0) : jm m₁ m₂ m₃ cz n r ≠ 0 := by
  intro h
  have := orderTop_jm hcz n hr
  rw [h, HahnSeries.orderTop_zero] at this
  exact WithTop.top_ne_coe this


/-- the Euler operator `θ_u = x_u ∂_u` -/
def eul (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (u : Idx m₁ m₂ m₃) : Derivation ℂ 𝕂 𝕂 :=
  xBar u • Dx u

theorem eul_apply (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (u : Idx m₁ m₂ m₃) (y : 𝕂) :
    eul Dx u y = xBar u * Dx u y := rfl

theorem xBar_eq (a : Idx m₁ m₂ m₃) : xBar a = pb (X (some a)) := rfl

theorem eul_pb {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u : Idx m₁ m₂ m₃)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    eul Dx u (pb r) = pb (X (some u) * pderiv (some u) r) := by
  rw [eul_apply, Dx_pb hDx, map_mul, xBar_eq]

theorem Dx_xBar {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u a : Idx m₁ m₂ m₃) :
    Dx u (xBar a) = if a = u then 1 else 0 := by
  rw [xBar_eq, Dx_pb hDx, pderiv_X, Pi.single_apply]
  by_cases h : a = u
  · rw [if_pos (by rw [h]), if_pos h, map_one]
  · rw [if_neg (by intro h'; exact h (Option.some_injective _ h')), if_neg h, map_zero]

/-- `x_u x_w ∂_u ∂_w log f` through Euler operators -/
theorem euler_identity {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx)
    (u w : Idx m₁ m₂ m₃) (f : 𝕂) :
    xBar u * xBar w * Dx u (Dx w f / f) =
      eul Dx u (eul Dx w f / f) - (if u = w then eul Dx u f / f else 0) := by
  rw [eul_apply, eul_apply, mul_div_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    Dx_xBar hDx]
  by_cases h : u = w
  · subst h; rw [if_pos rfl, if_pos rfl, eul_apply]; ring
  · rw [if_neg (Ne.symm h), if_neg h]; ring

variable (m₁ m₂ m₃) in
/-- `ℂ[z,x] → HahnSeries ℚ K̄` for weights `cz/N`, `n/N` -/
def JW (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (N : ℕ) (hN : 0 < N) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* HahnSeries ℚ 𝕂 :=
  (phi 𝕂 N hN).comp (jm m₁ m₂ m₃ cz n)

theorem phi_single (N : ℕ) (hN : 0 < N) (m : ℤ) (c : 𝕂) :
    phi 𝕂 N hN (HahnSeries.single m c) = HahnSeries.single (divHom N m) c := by
  rw [phi, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]; rfl

theorem JW_C (cz : ℤ) (n : Idx m₁ m₂ m₃ → ℤ) (N : ℕ) (hN : 0 < N) (c : ℂ) :
    JW m₁ m₂ m₃ cz n N hN (C c) = HahnSeries.C (algebraMap ℂ 𝕂 c) := by
  rw [JW, RingHom.comp_apply, jm, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, phi,
    HahnSeries.embDomainRingHom_C]

theorem dmap_JW_X {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (cz : ℤ)
    (n : Idx m₁ m₂ m₃ → ℤ) (N : ℕ) (hN : 0 < N) (u : Idx m₁ m₂ m₃) (i : ZX m₁ m₂ m₃) :
    dmap (eul Dx u) (JW m₁ m₂ m₃ cz n N hN (X i)) =
      JW m₁ m₂ m₃ cz n N hN (X (some u) * pderiv (some u) (X i)) := by
  rw [JW, RingHom.comp_apply, jm, coe_eval₂Hom, eval₂_X]
  cases i with
  | none =>
    rw [gm, Option.elim_none, phi_single, dmap_single, Derivation.map_one_eq_zero, pderiv_X,
      Pi.single_apply, if_neg (Option.some_ne_none u).symm, mul_zero, map_zero]
    simp
  | some a =>
    rw [gm, Option.elim_some, phi_single, dmap_single, eul_apply, Dx_xBar hDx, pderiv_X,
      Pi.single_apply]
    by_cases h : a = u
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_one, mul_one, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, gm,
        Option.elim_some, phi_single]
    · rw [if_neg h, if_neg (by intro h'; exact h (Option.some_injective _ h')), mul_zero,
        mul_zero, map_zero]
      simp

/-- `θ_u` commutes with the map to Hahn series on polynomials -/
theorem dmap_JW {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (cz : ℤ)
    (n : Idx m₁ m₂ m₃ → ℤ) (N : ℕ) (hN : 0 < N) (u : Idx m₁ m₂ m₃)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    dmap (eul Dx u) (JW m₁ m₂ m₃ cz n N hN r) =
      JW m₁ m₂ m₃ cz n N hN (X (some u) * pderiv (some u) r) := by
  induction r using MvPolynomial.induction_on with
  | C c => rw [JW_C, dmap_C, Derivation.map_algebraMap, map_zero, pderiv_C, mul_zero, map_zero]
  | add p q hp hq => rw [map_add, dmap_add, hp, hq, map_add, mul_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, dmap_mul, hp, dmap_JW_X hDx, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [map_mul, map_add, mul_add]
    ring

theorem eul_conj {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u : Idx m₁ m₂ m₃)
    (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) (y : 𝕂) : σ (eul Dx u y) = eul Dx u (σ y) := by
  rw [eul_apply, eul_apply, map_mul, Dx_conj hDx]
  congr 1
  exact σ.commutes _

theorem conj_target {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u w : Idx m₁ m₂ m₃)
    (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) (f : 𝕂) :
    σ (xBar u * xBar w * Dx u (Dx w f / f)) = xBar u * xBar w * Dx u (Dx w (σ f) / σ f) := by
  rw [map_mul, map_mul, ← Dx_conj hDx, map_div₀, ← Dx_conj hDx]
  have hu : σ (xBar u) = xBar u := σ.commutes _
  have hw : σ (xBar w) = xBar w := σ.commutes _
  rw [hu, hw]

/-- **rational weights**: the minimal polynomial's coefficients satisfy the weight inequality -/
theorem rat_step {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) {cz : ℤ} (hcz : cz ≠ 0)
    (n : Idx m₁ m₂ m₃ → ℤ) (N : ℕ) (hN : 0 < N) {f : 𝕂} (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃)
    (k : ℕ) {P Q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hc : algebraMap _ (Kzx m₁ m₂ m₃) P / algebraMap _ (Kzx m₁ m₂ m₃) Q =
      (minpoly (Kzx m₁ m₂ m₃) (xBar u * xBar w * Dx u (Dx w f / f))).coeff k) :
    ∀ kP ∈ P.support, ∃ kQ ∈ Q.support, wtZ cz n kQ ≤ wtZ cz n kP := by
  have hinj : Function.Injective (jm m₁ m₂ m₃ cz n) :=
    (injective_iff_map_eq_zero _).2 fun r hr => by
      by_contra h; exact jm_ne_zero hcz n h hr
  obtain ⟨ι, hι⟩ := exists_embedding (L := 𝕂) N hN (IsFractionRing.lift (K := Kzx m₁ m₂ m₃) hinj)
  have hιp : ∀ r, ι (pb r) = JW m₁ m₂ m₃ cz n N hN r := fun r => by
    show ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ)
      (Kzx m₁ m₂ m₃) r)) = _
    rw [hι, IsFractionRing.lift_algebraMap]; rfl
  have hint : ∀ a (y : 𝕂), dmapDer (eul Dx a) (ι y) = ι (eul Dx a y) := by
    intro a
    refine Transfer.intertwine (K := Kzx m₁ m₂ m₃) (R := ℂ) ι (eul Dx a) (dmapDer (eul Dx a))
      fun c => ?_
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    have hb0 : pb q ≠ 0 := (map_ne_zero_iff _ pb_injective).2 (nonZeroDivisors.ne_zero hq)
    rw [map_div₀]
    change dmapDer (eul Dx a) (ι (pb p / pb q)) = ι (eul Dx a (pb p / pb q))
    rw [der_div _ _ hb0, map_div₀, der_div _ _ ((map_ne_zero ι).2 hb0), eul_pb hDx, eul_pb hDx]
    simp only [map_div₀, map_sub, map_mul, map_pow, hιp, dmapDer_apply, dmap_JW hDx]
  set y := xBar u * xBar w * Dx u (Dx w f / f)
  have hy : ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, ι (σ y) ∈ posRing 𝕂 := by
    intro σ
    have hg : ι (σ f) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero σ).2 hf)
    rw [mem_posRing, conj_target hDx, euler_identity hDx, map_sub, ← hint u, map_div₀ ι,
      ← hint w]
    rw [sub_eq_add_neg, dmapDer_apply, dmapDer_apply]
    refine pos_add (dmap_mem_pos (R := ℂ) (eul Dx u) (logDer_mem_pos (R := ℂ) (eul Dx w) hg))
      (pos_neg ?_)
    split_ifs
    · rw [map_div₀ ι, ← hint, dmapDer_apply]; exact logDer_mem_pos (R := ℂ) (eul Dx u) hg
    · rw [map_zero]; exact pos_zero
  have hmem := Transfer.minpoly_coeff_mem ι (posRing 𝕂) y hy k
  rw [← hc, map_div₀] at hmem
  change ι (pb P / pb Q) ∈ posRing 𝕂 at hmem
  rw [map_div₀, hιp, hιp, mem_posRing] at hmem
  -- from `t`-orders to weights
  have hJQ : jm m₁ m₂ m₃ cz n Q ≠ 0 := jm_ne_zero hcz n hQ
  have hz : 0 ≤ (jm m₁ m₂ m₃ cz n P / jm m₁ m₂ m₃ cz n Q).orderTop := by
    have h1 : JW m₁ m₂ m₃ cz n N hN P / JW m₁ m₂ m₃ cz n N hN Q =
        phi 𝕂 N hN (jm m₁ m₂ m₃ cz n P / jm m₁ m₂ m₃ cz n Q) := by
      rw [map_div₀]; rfl
    rw [h1, Pos, phi, HahnSeries.embDomainRingHom_apply, HahnSeries.orderTop_embDomain] at hmem
    revert hmem
    cases (jm m₁ m₂ m₃ cz n P / jm m₁ m₂ m₃ cz n Q).orderTop with
    | top => intro _; exact le_top
    | coe m =>
      intro hm
      rw [WithTop.map_coe] at hm
      have hm' : (0 : ℚ) ≤ divHom N m := by exact_mod_cast hm
      rw [divHom_apply] at hm'
      have : (0 : ℚ) ≤ m := by
        have hN' : (0 : ℚ) < N := by exact_mod_cast hN
        exact (div_nonneg_iff.1 hm').elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hN')
      exact_mod_cast this
  have hPQ : jm m₁ m₂ m₃ cz n P =
      (jm m₁ m₂ m₃ cz n P / jm m₁ m₂ m₃ cz n Q) * jm m₁ m₂ m₃ cz n Q := (div_mul_cancel₀ _ hJQ).symm
  have h2 := congrArg HahnSeries.orderTop hPQ
  rw [HahnSeries.orderTop_mul, orderTop_jm hcz n hP, orderTop_jm hcz n hQ] at h2
  have h3 : ((Q.support.inf' (support_nonempty.2 hQ) (wtZ cz n) : ℤ) : WithTop ℤ) ≤
      ((P.support.inf' (support_nonempty.2 hP) (wtZ cz n) : ℤ) : WithTop ℤ) := by
    rw [h2]; exact le_add_of_nonneg_left hz
  have h4 := WithTop.coe_le_coe.1 h3
  intro kP hkP
  obtain ⟨kQ, hkQ, hkQe⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hQ) (wtZ cz n)
  exact ⟨kQ, hkQ, hkQe ▸ h4.trans (Finset.inf'_le _ hkP)⟩

/-- real weight of a monomial -/
def wtR (cz : ℤ) (b : Idx m₁ m₂ m₃ → ℝ) (k : ZX m₁ m₂ m₃ →₀ ℕ) : ℝ :=
  (cz : ℝ) * (k none : ℝ) + ∑ a, b a * (k (some a) : ℝ)

/-- `x`-degree of a monomial -/
def degx (k : ZX m₁ m₂ m₃ →₀ ℕ) : ℝ := ∑ a, (k (some a) : ℝ)

/-- rounding the weights down to `⌊N b⌋ / N` moves `N·wt` by at most the `x`-degree -/
theorem wt_bounds (cz : ℤ) (b : Idx m₁ m₂ m₃ → ℝ) (N : ℕ) (k : ZX m₁ m₂ m₃ →₀ ℕ) :
    (N : ℝ) * wtR cz b k - degx k ≤ (wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) k : ℝ) ∧
      (wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) k : ℝ) ≤ N * wtR cz b k := by
  have e : (wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) k : ℝ) =
      (cz : ℝ) * N * k none + ∑ a, (⌊(N : ℝ) * b a⌋ : ℝ) * k (some a) := by
    simp [wtZ]
  have e2 : (N : ℝ) * wtR cz b k = (cz : ℝ) * N * k none + ∑ a, (N : ℝ) * b a * k (some a) := by
    rw [wtR, mul_add, Finset.mul_sum]; ring_nf
  rw [e, e2, degx]
  constructor
  · have : ∑ a, ((N : ℝ) * b a * k (some a) - k (some a)) ≤
        ∑ a, (⌊(N : ℝ) * b a⌋ : ℝ) * k (some a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := Int.sub_one_lt_floor ((N : ℝ) * b a)
      have h2 : (0 : ℝ) ≤ k (some a) := Nat.cast_nonneg _
      nlinarith
    rw [Finset.sum_sub_distrib] at this
    linarith
  · have : ∑ a, (⌊(N : ℝ) * b a⌋ : ℝ) * k (some a) ≤ ∑ a, (N : ℝ) * b a * k (some a) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _)
    linarith

/-- the weight inequality for the coefficients of the minimal polynomial, real weights -/
theorem mu_coeff_le {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) {cz : ℤ}
    (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) {f : 𝕂} (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) (k : ℕ)
    {P Q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hP : P ≠ 0) (hQ0 : Q ≠ 0)
    (hc : algebraMap _ (Kzx m₁ m₂ m₃) P / algebraMap _ (Kzx m₁ m₂ m₃) Q =
      (minpoly (Kzx m₁ m₂ m₃) (xBar u * xBar w * Dx u (Dx w f / f))).coeff k) :
    Q.support.inf' (support_nonempty.2 hQ0) (wtR cz b) ≤
      P.support.inf' (support_nonempty.2 hP) (wtR cz b) := by
  by_contra hlt
  rw [not_le] at hlt
  set μP := P.support.inf' (support_nonempty.2 hP) (wtR cz b)
  set μQ := Q.support.inf' (support_nonempty.2 hQ0) (wtR cz b)
  obtain ⟨kP, hkP, hkPe⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hP) (wtR cz b)
  set D : ℝ := Q.support.sup' (support_nonempty.2 hQ0) degx
  have hD0 : 0 ≤ D := by
    obtain ⟨k₀, hk₀⟩ := support_nonempty.2 hQ0
    exact le_trans (Finset.sum_nonneg fun a _ => Nat.cast_nonneg _) (Finset.le_sup' degx hk₀)
  have hgap : 0 < μQ - μP := sub_pos.2 hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (D / (μQ - μP))
  have hN0 : 0 < N := Nat.cast_pos.1 (lt_of_le_of_lt (div_nonneg hD0 hgap.le) hN)
  have hczN : cz * (N : ℤ) ≠ 0 := mul_ne_zero hcz (by exact_mod_cast hN0.ne')
  obtain ⟨kQ, hkQ, hle⟩ := rat_step hDx hczN (fun a => ⌊(N : ℝ) * b a⌋) N hN0 hf u w k hP hQ0 hc
    kP hkP
  have b1 := (wt_bounds cz b N kQ).1
  have b2 := (wt_bounds cz b N kP).2
  have hleR : (wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) kQ : ℝ) ≤
      wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) kP := by exact_mod_cast hle
  have hQk : μQ ≤ wtR cz b kQ := Finset.inf'_le _ hkQ
  have hD : degx kQ ≤ D := Finset.le_sup' degx hkQ
  have hNQ : (N : ℝ) * μQ ≤ N * wtR cz b kQ := mul_le_mul_of_nonneg_left hQk (Nat.cast_nonneg _)
  have h1 : (N : ℝ) * (μQ - μP) ≤ D := by
    have hP' : μP = wtR cz b kP := hkPe
    rw [← hP'] at b2
    rw [mul_sub]
    linarith
  rw [div_lt_iff₀ hgap] at hN
  linarith

/-- **B4.10 (b)** for one end: weight `cz ≠ 0` on `z`, real weights `b` on `x` -/
theorem puiseux_ends_of (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx) {cz : ℤ}
    (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) (v : Valuation 𝕂 Γr) (hv : IsMonomialExt (cz : ℝ) b v)
    {f : 𝕂} (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) :
    v (xBar u * xBar w * Dx u (Dx w f / f)) ≤ 1 := by
  set y := xBar u * xBar w * Dx u (Dx w f / f)
  have hyi : IsIntegral (Kzx m₁ m₂ m₃) y := Algebra.IsIntegral.isIntegral y
  refine Transfer.le_one_of_monic v ((minpoly.monic hyi).map (algebraMap (Kzx m₁ m₂ m₃) 𝕂))
    (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval _ y) fun k => ?_
  rw [Polynomial.coeff_map]
  obtain ⟨P, Q, hQ, hc⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) ((minpoly (Kzx m₁ m₂ m₃) y).coeff k)
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  rw [← hc]
  by_cases hP : P = 0
  · rw [hP, map_zero, zero_div, map_zero, map_zero]; exact zero_le
  have key := mu_coeff_le hDx hcz b hf u w k hP hQ0 hc
  have e1 := hv P (support_nonempty.2 hP)
  have e2 := hv Q (support_nonempty.2 hQ0)
  rw [map_div₀]
  change v (polyBar P / polyBar Q) ≤ 1
  rw [map_div₀, e1, e2, div_le_one₀ (by simp [expNegR]), expNegR, expNegR, WithZero.coe_le_coe,
    Multiplicative.ofAdd_le, neg_le_neg_iff]
  exact key

/-- the original statement `puiseux_regular_ends` -/
theorem puiseux_regular_ends_proof (T : Trio m₁ m₂ m₃)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx)
    (f : 𝕂) (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) :
    (∀ v : Valuation 𝕂 Γr, IsMonomialExt 1 T.startOf v →
      v (xBar u * xBar w * Dx u (Dx w f / f)) ≤ 1) ∧
    (∀ v : Valuation 𝕂 Γr, IsMonomialExt (-1) (fun a => -T.endOf a) v →
      v (xBar u * xBar w * Dx u (Dx w f / f)) ≤ 1) :=
  ⟨fun v hv => puiseux_ends_of Dx hDx one_ne_zero T.startOf v (by rw [Int.cast_one]; exact hv) hf u w,
   fun v hv => puiseux_ends_of Dx hDx (neg_ne_zero.2 one_ne_zero) (fun a => -T.endOf a) v
    (by rw [Int.cast_neg, Int.cast_one]; exact hv) hf u w⟩

end S45

end Circle
