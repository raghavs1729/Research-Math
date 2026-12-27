import P.S5.MarkedA
import P.S5.RootsIndep

/-!
# S5/MarkedLin — interpolation on the shortened windows at the marked roots; B5.7(b)

* `InterpOK lo hi ξs l`: every vector of values of `u_l(R(ξ_s))` is attained by a family `R` on list
  `l` supported on the shortened windows `[lo, hi − 1]`; `interpOK_of`: true for distinct `Q`-th roots
  `ξ_s` when the digits are distinct modulo `Q` and `m ≤ #digits` (Chebotarev's minors, `interp_roots`).
* `coefOf`: a polynomial family on the windows as a coefficient perturbation (`pertPoly_coefOf`).
* `marked_b`: B5.7(b) (purely linear: the `u`-conditions are kept exactly).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- interpolation of the `u_l`-values at the marked points on the shortened windows -/
def InterpOK (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (l : Fin 3) : Prop :=
  ∀ g : Fin m → ℂ, ∃ R : Idx m₁ m₂ m₃ → ℂ[X], (∀ a, listOf a ≠ l → R a = 0) ∧
    (∀ a n, (R a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) ∧
    ∀ s, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (R a).eval (ξs s) = g s

theorem interpOK_of (Q : ℕ) [hQ : Fact Q.Prime] (lo hi : Idx m₁ m₂ m₃ → ℤ) (l : Fin 3)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    {m : ℕ} (ξs : Fin m → ℂ) (hξ : ∀ s, ξs s ^ Q = 1) (hinj : Function.Injective ξs)
    (hm : m ≤ (digitSet l lo hi).card) : InterpOK lo hi ξs l := by
  classical
  have hprim := zeta_isPrimitiveRoot Q
  have hk : ∀ s, ∃ i < Q, zeta Q ^ i = ξs s := fun s => hprim.eq_pow_of_pow_eq_one (hξ s)
  choose k hkQ hkeq using hk
  have hkinj : Function.Injective fun s => (k s : ZMod Q) := by
    intro s s' h
    have h' : k s = k s' := by
      have := congrArg ZMod.val h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hkQ s), Nat.mod_eq_of_lt (hkQ s')] using this
    apply hinj
    rw [← hkeq s, ← hkeq s', h']
  obtain ⟨Λ, -, hΛ⟩ := interp_roots Q (digitSet l lo hi) Prod.snd hres k hkinj hm
  intro g
  let c : digitSet l lo hi → ℂ := fun d => Λ g d.1
  refine ⟨fieldOf l lo hi c, fun a ha => ?_, fun a n hn => ?_, fun s => ?_⟩
  · ext n
    rw [coeff_fieldOf, coeff_zero, dif_neg]
    intro hd
    exact ha (mem_digitSet.mp hd).1
  · rw [coeff_fieldOf] at hn
    split_ifs at hn with hd
    · obtain ⟨-, h1, h2⟩ := mem_digitSet.mp hd
      constructor
      · rw [← Int.toNat_le]; exact h1
      · have : (n : ℤ) < hi a := by rw [← Int.lt_toNat]; exact h2
        omega
    · exact absurd rfl hn
  · have hwin : ∀ a n, (fieldOf l lo hi c a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1 := by
      intro a n hn
      rw [coeff_fieldOf] at hn
      split_ifs at hn with hd
      · obtain ⟨-, h1, h2⟩ := mem_digitSet.mp hd
        constructor
        · rw [← Int.toNat_le]; exact h1
        · have : (n : ℤ) < hi a := by rw [← Int.lt_toNat]; exact h2
          omega
      · exact absurd rfl hn
    rw [sum_eval_eq_digits l lo hi _ hwin, ← hΛ g s]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [coeff_fieldOf, dif_pos hd, ← hkeq s, ← pow_mul]

/-- a linear selection of interpolating families -/
theorem exists_linear_interp (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (l : Fin 3)
    (h : InterpOK lo hi ξs l) :
    ∃ Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]), ∀ g,
      (∀ a, listOf a ≠ l → Λ g a = 0) ∧
      (∀ a n, (Λ g a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) ∧
      ∀ s, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Λ g a).eval (ξs s) = g s := by
  classical
  choose R hR0 hRw hRe using fun s : Fin m => h (Pi.single s 1)
  let Λ : (Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) :=
    { toFun := fun g => ∑ s, g s • R s
      map_add' := fun g g' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hΛ : ∀ g a, Λ g a = ∑ s, C (g s) * R s a := by
    intro g a
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      Polynomial.smul_eq_C_mul]
  refine ⟨Λ, fun g => ⟨fun a ha => ?_, fun a n hn => ?_, fun s => ?_⟩⟩
  · rw [hΛ]; exact Finset.sum_eq_zero fun s _ => by rw [hR0 s a ha, mul_zero]
  · rw [hΛ, finsetSum_coeff] at hn
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [coeff_C_mul] at hs
    exact hRw s a n (right_ne_zero_of_mul hs)
  · simp only [hΛ, Polynomial.eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hRe]
    simp [Pi.single_apply]

/-- a polynomial family as a coefficient perturbation on the digits -/
def coefOf (lo hi : Idx m₁ m₂ m₃ → ℤ) (R : Idx m₁ m₂ m₃ → ℂ[X]) : digs lo hi → ℂ :=
  fun d => (R d.1.1).coeff d.1.2.toNat

/-- `coefOf` as a linear map -/
def coefL (lo hi : Idx m₁ m₂ m₃ → ℤ) : (Idx m₁ m₂ m₃ → ℂ[X]) →ₗ[ℂ] (digs lo hi → ℂ) :=
  LinearMap.pi fun d => (Polynomial.lcoeff ℂ d.1.2.toNat).comp (LinearMap.proj d.1.1)

theorem coefL_apply (lo hi : Idx m₁ m₂ m₃ → ℤ) (R : Idx m₁ m₂ m₃ → ℂ[X]) :
    coefL lo hi R = coefOf lo hi R := rfl

theorem pertPoly_coefOf (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a)
    (R : Idx m₁ m₂ m₃ → ℂ[X]) (a : Idx m₁ m₂ m₃)
    (hR : ∀ n, (R a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a) :
    pertPoly (coefOf lo hi R) a = R a := by
  ext k
  simp only [pertPoly, coefOf, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_attach (Finset.Icc (lo a) (hi a))
    (fun u => if k = u.toNat then (R a).coeff u.toNat else 0)]
  by_cases hk : (k : ℤ) ∈ Finset.Icc (lo a) (hi a)
  · rw [Finset.sum_eq_single (k : ℤ)]
    · simp
    · intro u hu hne
      rw [if_neg]
      intro h
      apply hne
      have := (Finset.mem_Icc.mp hu).1
      have h0 := hlo a
      omega
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hk (Finset.mem_Icc.mpr (hR k (Ne.symm hne)))
    · intro u hu
      rw [if_neg]
      intro h
      apply hk
      have := (Finset.mem_Icc.mp hu)
      have h0 := hlo a
      have : u = k := by omega
      rw [← this]; exact hu

theorem coefAdd_eval (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (c : digs lo hi → ℂ) (a : Idx m₁ m₂ m₃) (t : ℂ) :
    (digitFamily lo hi (coefAdd ξ0 c) a).eval t =
      (digitFamily lo hi ξ0 a).eval t + (pertPoly c a).eval t := by
  rw [digitFamily_coefAdd, eval_add]

/-- the `u_l`-sums of a solution at the marked points are those of `ξ0` plus those of the perturbation -/
theorem listSum_coefAdd (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (c : digs lo hi → ℂ) (l : Fin 3) (t : ℂ) :
    listSum l (evalFamily (digitFamily lo hi (coefAdd ξ0 c)) t) =
      listSum l (evalFamily (digitFamily lo hi ξ0) t) + listSum l (evalFamily (pertPoly c) t) := by
  rw [← map_add]
  congr 1
  funext a
  exact coefAdd_eval lo hi ξ0 c a t

/-- **B5.7(b)** at an initial tuple: with the marked points fixed, values of one list at an unmarked
`t₀ ≠ 0` can be prescribed near those of `ξ0` (keeping `u_l(X_l(ξ_s)) = 0` exactly) -/
theorem marked_b (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (hwin : ∀ a, lo a ≤ hi a)
    (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {m : ℕ} (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : ∀ l, atOne (f l) = uPoly l * B l) (hξQ : ∀ s, ξs s ^ Q = 1)
    (hsum : ∀ l s, listSum l (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0)
    (hint : ∀ l, InterpOK lo hi ξs l) (ε : ℝ) (hε : 0 < ε) (j : Fin 3) (t₀ : ℂ) (ht₀ : t₀ ≠ 0)
    (hts : ∀ s, t₀ ≠ ξs s) :
    ∃ δ > 0, ∀ w : Idx m₁ m₂ m₃ → ℂ,
      (∀ a, listOf a = j → ‖w a - (digitFamily lo hi ξ0 a).eval t₀‖ < δ) →
      ∃ ξ : Idx m₁ m₂ m₃ → ℤ → ℂ,
        MarkedSystem f Q m lo hi ξs ξ ∧
        (∀ a, listOf a = j → (digitFamily lo hi ξ a).eval t₀ = w a) ∧
        ∀ a u, ‖ξ a u - ξ0 a u‖ < ε := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_linear_interp lo hi ξs j (hint j)
  -- the target values of the interpolation
  let gL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun s =>
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j),
      (-(ξs s / t₀) ^ (lo a).toNat / (ξs s - t₀)) • LinearMap.proj a
  have hgL : ∀ d s, gL d s = ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j),
      -(ξs s / t₀) ^ (lo a).toNat / (ξs s - t₀) * d a := by
    intro d s
    simp [gL, LinearMap.pi_apply, LinearMap.sum_apply]
  -- the monomial part and the correction
  let monoL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) := LinearMap.pi fun a =>
    if listOf a = j then (Polynomial.monomial (lo a).toNat).comp
      ((t₀⁻¹ ^ (lo a).toNat) • LinearMap.proj a) else 0
  let corrL : (Idx m₁ m₂ m₃ → ℂ[X]) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) := LinearMap.pi fun a =>
    (LinearMap.mulLeft ℂ (X - C t₀)).comp (LinearMap.proj a)
  let ΓL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]) := monoL + corrL.comp (Λ.comp gL)
  have hΓ : ∀ d a, ΓL d a = (if listOf a = j then C (t₀⁻¹ ^ (lo a).toNat * d a) * X ^ (lo a).toNat
      else 0) + (X - C t₀) * Λ (gL d) a := by
    intro d a
    simp only [ΓL, monoL, corrL, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.pi_apply,
      Pi.add_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply]
    split_ifs
    · simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, add_left_inj]
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    · simp
  -- the window of `Γ`
  have hΓw : ∀ d a n, (ΓL d a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a := by
    intro d a n hn
    rw [hΓ, coeff_add] at hn
    by_cases h1 : (if listOf a = j then C (t₀⁻¹ ^ (lo a).toNat * d a) * X ^ (lo a).toNat
        else 0).coeff n = 0
    · rw [h1, zero_add, sub_mul, coeff_sub, coeff_C_mul] at hn
      have hw := (hΛ (gL d)).2.1 a
      by_cases h2 : t₀ * (Λ (gL d) a).coeff n = 0
      · rw [h2, sub_zero] at hn
        cases n with
        | zero => simp at hn
        | succ n =>
          rw [coeff_X_mul] at hn
          have := hw n hn
          push_cast; omega
      · have := hw n (right_ne_zero_of_mul h2)
        have h0 := hlo a
        omega
    · split_ifs at h1 with ha
      · rw [coeff_C_mul_X_pow] at h1
        split_ifs at h1 with hn'
        · subst hn'
          have h0 := hlo a; have := hwin a
          constructor <;> omega
        · exact absurd rfl h1
      · exact absurd (coeff_zero n) h1
  -- smallness through the linear map
  let Φ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (digs lo hi → ℂ) := (coefL lo hi).comp ΓL
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hΦ0 : Φ 0 = 0 := map_zero Φ
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.mp hΦc.continuousAt ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  let d : Idx m₁ m₂ m₃ → ℂ := fun a =>
    if listOf a = j then w a - (digitFamily lo hi ξ0 a).eval t₀ else 0
  have hd : dist d 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    intro a
    simp only [d]
    split_ifs with ha
    · exact hw a ha
    · simpa using hδ
  have hΦd := hδΦ hd
  rw [hΦ0, dist_zero_right] at hΦd
  have hpert : ∀ a, pertPoly (Φ d) a = ΓL d a := fun a =>
    pertPoly_coefOf lo hi hlo (ΓL d) a (hΓw d a)
  refine ⟨coefAdd ξ0 (Φ d), ?_, ?_, ?_⟩
  · intro l s
    have hls : listSum l (evalFamily (digitFamily lo hi (coefAdd ξ0 (Φ d))) (ξs s)) = 0 := by
      rw [listSum_coefAdd, hsum l s, zero_add]
      change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (pertPoly (Φ d) a).eval (ξs s) = 0
      simp only [hpert, hΓ, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      by_cases hl : l = j
      · subst hl
        have hcorr := (hΛ (gL d)).2.2 s
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcorr, hgL]
        have hne : ξs s - t₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hts s))
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [if_pos (Finset.mem_filter.mp ha).2, eval_mul, eval_C, eval_pow, eval_X]
        field_simp
        ring
      · refine Finset.sum_eq_zero fun a ha => ?_
        have hal : listOf a ≠ j := by rw [(Finset.mem_filter.mp ha).2]; exact hl
        rw [if_neg hal, (hΛ (gL d)).1 a hal]
        simp
    rw [hξQ s]
    exact eval_at_one_zero l (f l) (B l) (hB l) _ hls
  · intro a ha
    rw [coefAdd_eval, hpert, hΓ, if_pos ha]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, sub_self, zero_mul,
      add_zero, d, if_pos ha]
    have h1 : t₀ ^ (lo a).toNat * t₀⁻¹ ^ (lo a).toNat = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ht₀, one_pow]
    linear_combination (w a - eval t₀ (digitFamily lo hi ξ0 a)) * h1
  · intro a u
    simp only [coefAdd, add_sub_cancel_left]
    split_ifs with hdu
    · exact lt_of_le_of_lt (norm_le_pi_norm (Φ d) _) hΦd
    · simpa using hε

end Circle.S5c
