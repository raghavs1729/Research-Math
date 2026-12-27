import P.S45.BranchLibDeriv
import P.S45.Chart4One

/-!
# S45/BranchLibResidue — `ResidueBridge`, proved from the existence of one extension of the `(z − 1)`-adic order

`residueBridge_of`: `(∃ v, IsPadicExt (z − 1) v) → ResidueBridge m₁ m₂ m₃`; with `PuiseuxAtOne` (proved on
as `LibBundle.puiseuxAtOne`, whose part (i) is this existence) `residueBridge_of_puiseux`.

Proof (algebraic, no Puiseux series). Let `r` be given. If some extension `v` has `v(r) < 1`, take `c = 1`.
Otherwise `v(σ r) ≥ 1` for all `σ ∈ Gal(K̄/ℂ(z,x))` and one extension `v₀` (as `v₀ ∘ σ` is again an extension),
so every root of the minimal polynomial `q` of `r⁻¹` (a conjugate `σ(r⁻¹)`) has `v₀ ≤ 1`, hence so has every
coefficient of `q` (Vieta), i.e. it is `g/h` with `h(1, x) ≠ 0` (`exists_frac`). Clearing denominators in
`r^n q(r⁻¹) = 0`: `H + Σ_{k<n} G_k r^{n−k} = 0` in `K̄` with `H(1, x) ≠ 0` (`exists_rel`). Put `c = H(1, ·)`.
Along a curve of branches ending at `(1, x₀)` the identity holds for the values; if the branch of `r` tends to `0`
the limit gives `H(1, x₀) = 0`, i.e. `c(x₀) = 0`.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- the restriction of a polynomial to `z = 1` -/
def atOne (H : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  Polynomial.eval 1 (optionEquivLeft ℂ (Idx m₁ m₂ m₃) H)

theorem atOne_mul (H₁ H₂ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : atOne (H₁ * H₂) = atOne H₁ * atOne H₂ := by
  simp [atOne]

theorem eval_atOne (H : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (x₀ : Idx m₁ m₂ m₃ → ℂ) :
    eval x₀ (atOne H) = eval (fun o => Option.elim o 1 x₀) H := by
  rw [optionEquivLeft_elim_eval, atOne, Polynomial.eval_map, ← Polynomial.eval₂_hom]
  simp

theorem dvd_of_atOne {H : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h : atOne H = 0) : (X none - 1 : Rp) ∣ H := by
  have h1 : (Polynomial.X - Polynomial.C 1 : Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) ∣
      optionEquivLeft ℂ (Idx m₁ m₂ m₃) H := Polynomial.dvd_iff_isRoot.2 h
  obtain ⟨Q, hQ⟩ := h1
  refine ⟨(optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm Q, ?_⟩
  apply (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective
  rw [hQ, map_mul, AlgEquiv.apply_symm_apply, map_sub, map_one, optionEquivLeft_X_none, map_one]

theorem alg_inj : Function.Injective (algebraMap Rp 𝕂) := by
  rw [IsScalarTower.algebraMap_eq Rp (Kzx m₁ m₂ m₃) 𝕂]
  exact (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp (IsFractionRing.injective _ _)

theorem P1_not_unit : ¬ IsUnit (X none - 1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  intro h
  have := h.map (MvPolynomial.eval (fun _ : ZX m₁ m₂ m₃ => (1 : ℂ)))
  simp at this

theorem polyBar_eq (c : Rp) : (polyBar c : 𝕂) = algebraMap Rp 𝕂 c := by
  rw [polyBar, ← IsScalarTower.algebraMap_apply]

theorem expNeg_div (a b : ℚ) : expNeg a / expNeg b = expNeg (a - b) := by
  simp only [expNeg, ← WithZero.coe_div, ← ofAdd_sub]
  congr 2; ring

theorem expNeg_le_one {a : ℚ} (h : expNeg a ≤ 1) : 0 ≤ a := by
  rw [expNeg, ← WithZero.coe_one, WithZero.coe_le_coe, ← ofAdd_zero, Multiplicative.ofAdd_le] at h
  linarith

/-- elements of `ℂ(z,x)` with `v ≤ 1` are fractions with denominator not vanishing on `z = 1` -/
theorem exists_frac {v : Valuation 𝕂 Γq} (hv : IsPadicExt (X none - 1) v) (a : Kzx m₁ m₂ m₃)
    (ha : v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 a) ≤ 1) :
    ∃ g h : Rp, atOne h ≠ 0 ∧ algebraMap (Kzx m₁ m₂ m₃) 𝕂 a = polyBar g / polyBar h := by
  obtain ⟨g₀, h₀, hh₀, rfl⟩ := IsFractionRing.div_surjective (A := Rp) a
  have hh0 : h₀ ≠ 0 := nonZeroDivisors.ne_zero hh₀
  by_cases hg0 : g₀ = 0
  · refine ⟨0, 1, by simp [atOne], ?_⟩
    simp [hg0, polyBar]
  obtain ⟨i, g₁, hg₁, rfl⟩ := WfDvdMonoid.max_power_factor' hg0 P1_not_unit
  obtain ⟨j, h₁, hh₁, rfl⟩ := WfDvdMonoid.max_power_factor' hh0 P1_not_unit
  have hg₁0 : g₁ ≠ 0 := by rintro rfl; exact hg₁ (dvd_zero _)
  have hh₁0 : h₁ ≠ 0 := by rintro rfl; exact hh₁ (dvd_zero _)
  have hvi := hv g₁ i hg₁0 hg₁
  have hvj := hv h₁ j hh₁0 hh₁
  rw [map_div₀, map_div₀] at ha
  have e : ∀ c : Rp, algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap Rp _ c) = polyBar c := fun c => rfl
  rw [e, e, hvi, hvj, expNeg_div] at ha
  have hij : j ≤ i := by have := expNeg_le_one ha; exact_mod_cast (by linarith : (j : ℚ) ≤ i)
  have hP : (polyBar (X none - 1 : Rp) : 𝕂) ≠ 0 := by
    rw [polyBar_eq]
    exact (map_ne_zero_iff _ (alg_inj)).2 (sub_ne_zero.2 (fun h => by
      have := congrArg (eval fun _ => (0 : ℂ)) h; simp at this))
  refine ⟨(X none - 1) ^ (i - j) * g₁, h₁, fun h0 => hh₁ (dvd_of_atOne h0), ?_⟩
  rw [map_div₀ (algebraMap (Kzx m₁ m₂ m₃) 𝕂), e, e]
  have hpb : ∀ c d : Rp, (polyBar (c * d) : 𝕂) = polyBar c * polyBar d := fun c d => by simp [polyBar]
  have hpp : ∀ (c : Rp) (n : ℕ), (polyBar (c ^ n) : 𝕂) = polyBar c ^ n := fun c n => by simp [polyBar]
  rw [hpb, hpb, hpb, hpp, hpp, hpp, ← Nat.sub_add_cancel hij, pow_add]
  have hh : (polyBar h₁ : 𝕂) ≠ 0 := by
    rw [polyBar_eq]; exact (map_ne_zero_iff _ (alg_inj)).2 hh₁0
  rw [Nat.add_sub_cancel]
  field_simp

/-- valuations of sums and products of elements with `v ≤ 1` -/
theorem v_prod_le {v : Valuation 𝕂 Γq} (s : Multiset 𝕂) (hs : ∀ x ∈ s, v x ≤ 1) : v s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul]
    exact mul_le_one' (hs a (Multiset.mem_cons_self a s)) (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem v_sum_le {v : Valuation 𝕂 Γq} (s : Multiset 𝕂) (hs : ∀ x ∈ s, v x ≤ 1) : v s.sum ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact v.map_add_le (hs a (Multiset.mem_cons_self a s)) (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem v_esymm_le {v : Valuation 𝕂 Γq} (s : Multiset 𝕂) (hs : ∀ x ∈ s, v x ≤ 1) (k : ℕ) :
    v (s.esymm k) ≤ 1 := by
  refine v_sum_le _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  exact v_prod_le t fun y hy => hs y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy)

/-- conjugates of an extension are extensions -/
theorem isPadicExt_comap {v : Valuation 𝕂 Γq} (hv : IsPadicExt (X none - 1) v)
    (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) : IsPadicExt (X none - 1) (v.comap σ.toRingHom) := by
  intro r n hr hd
  rw [Valuation.comap_apply]
  have : σ.toRingHom (polyBar ((X none - 1) ^ n * r)) = polyBar ((X none - 1) ^ n * r) := σ.commutes _
  rw [this]; exact hv r n hr hd

/-- **the algebraic step**: if every extension has `v(y) ≥ 1`, then `y` satisfies a relation
`H + Σ_{k<n} G_k y^{n−k} = 0` with `H(1, x) ≠ 0` -/
theorem exists_rel (hv0 : ∃ v : Valuation 𝕂 Γq, IsPadicExt (X none - 1) v) (y : 𝕂)
    (hy : ∀ v : Valuation 𝕂 Γq, IsPadicExt (X none - 1) v → 1 ≤ v y) :
    ∃ (n : ℕ) (H : Rp) (G : ℕ → Rp), atOne H ≠ 0 ∧
      polyBar H + ∑ k ∈ Finset.range n, polyBar (G k) * y ^ (n - k) = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hv0
  have hy0 : y ≠ 0 := by
    rintro rfl; have := hy v₀ hv₀; rw [map_zero] at this; exact absurd this (by simp)
  set z' := y⁻¹
  have hint : IsIntegral (Kzx m₁ m₂ m₃) z' := Algebra.IsIntegral.isIntegral z'
  set q := minpoly (Kzx m₁ m₂ m₃) z'
  set n := q.natDegree
  set p := q.map (algebraMap (Kzx m₁ m₂ m₃) 𝕂)
  have hpm : p.Monic := (minpoly.monic hint).map _
  have hpn : p.natDegree = n := (minpoly.monic hint).natDegree_map _
  -- every root has `v₀ ≤ 1`
  have hroots : ∀ ρ ∈ p.roots, v₀ ρ ≤ 1 := fun ρ hρ => by
    have hρ' : Polynomial.aeval ρ q = 0 := by
      have := (Polynomial.mem_roots hpm.ne_zero).1 hρ
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := Kzx m₁ m₂ m₃) hint.isAlgebraic hρ'
    have h1 := hy _ (isPadicExt_comap hv₀ σ)
    rw [Valuation.comap_apply] at h1
    change 1 ≤ v₀ (σ y) at h1
    rw [← hσ]
    show v₀ (σ y⁻¹) ≤ 1
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ h1
  -- the coefficients have `v₀ ≤ 1`
  have hcoeff : ∀ k ≤ n, v₀ (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (q.coeff k)) ≤ 1 := fun k hk => by
    have h1 := Polynomial.coeff_eq_esymm_roots_of_card (p := p)
      (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits p)) (hpn ▸ hk)
    rw [Polynomial.coeff_map, hpm.leadingCoeff, one_mul] at h1
    rw [h1, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact v_esymm_le _ hroots _
  choose! g h hh hgh using fun k (hk : k ≤ n) => exists_frac hv₀ (q.coeff k) (hcoeff k hk)
  set H : Rp := ∏ k ∈ Finset.range (n + 1), h k
  refine ⟨n, H, fun k => g k * ∏ l ∈ (Finset.range (n + 1)).erase k, h l, ?_, ?_⟩
  · simp only [H]
    rw [show atOne (∏ k ∈ Finset.range (n + 1), h k) = ∏ k ∈ Finset.range (n + 1), atOne (h k) from
      map_prod ((Polynomial.evalRingHom 1).comp (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toRingHom) _ _]
    exact Finset.prod_ne_zero_iff.2 fun k hk => hh k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · have hq0 : Polynomial.aeval z' q = 0 := minpoly.aeval _ _
    rw [Polynomial.aeval_eq_sum_range] at hq0
    have hpbn : ∀ k, (polyBar (h k) : 𝕂) ≠ 0 ∨ True := fun k => Or.inr trivial
    have hHk : ∀ k ∈ Finset.range (n + 1), (polyBar H : 𝕂) * algebraMap (Kzx m₁ m₂ m₃) 𝕂 (q.coeff k) =
        polyBar (g k * ∏ l ∈ (Finset.range (n + 1)).erase k, h l) := fun k hk => by
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hne : (polyBar (h k) : 𝕂) ≠ 0 := by
        rw [polyBar_eq]
        refine (map_ne_zero_iff _ (alg_inj)).2 fun h0 => hh k hk' ?_
        rw [h0]; simp [atOne]
      simp only [H]
      rw [← Finset.mul_prod_erase _ _ hk, hgh k hk']
      simp only [polyBar_eq, map_mul] at hne ⊢
      field_simp
    have key : (polyBar H : 𝕂) * y ^ n * ∑ k ∈ Finset.range (n + 1), q.coeff k • z' ^ k = 0 := by
      rw [hq0, mul_zero]
    rw [Finset.mul_sum, Finset.sum_range_succ] at key
    have hlast : q.coeff n = 1 := minpoly.monic hint
    rw [hlast, one_smul, show z' ^ n = (y ^ n)⁻¹ from inv_pow y n, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hy0),
      mul_one] at key
    rw [← key, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.1 hk
    rw [← hHk k (Finset.mem_range.2 (Nat.lt_succ_of_lt hkn)), Algebra.smul_def]
    have hy' : y ^ n = y ^ (n - k) * y ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn.le]
    rw [hy', show z' ^ k = (y ^ k)⁻¹ from inv_pow y k]
    field_simp

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}

/-- a ring map on `ℂ[z, x, f]` over the point `q` takes the value `c(q)` on a polynomial `c` -/
theorem hom_poly (φ : specAlg f →ₐ[ℂ] ℂ) {q : ZX m₁ m₂ m₃ → ℂ} (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = q o) (c : Rp) :
    φ ⟨algebraMap Rp 𝕂 c, poly_mem f c⟩ = eval q c := by
  have h : φ.comp ((evK f).rangeRestrict.comp (rename Sum.inl)) = aeval q := by
    ext o
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aeval_X, ← hφ o]
    congr 1
    exact Subtype.ext (by simp [evK])
  have hc : (⟨algebraMap Rp 𝕂 c, poly_mem f c⟩ : specAlg f) = (evK f).rangeRestrict (rename Sum.inl c) :=
    Subtype.ext (evK_rename_inl f c).symm
  rw [hc]
  exact congrArg (fun F => F c) h

/-- **`ResidueBridge` from the existence of one extension of the `(z − 1)`-adic order** -/
theorem residueBridge_of (hv0 : ∃ v : Valuation 𝕂 Γq, IsPadicExt (X none - 1) v) : ResidueBridge m₁ m₂ m₃ := by
  classical
  intro k f r
  by_cases hex : ∃ v : Valuation 𝕂 Γq, IsPadicExt (X none - 1) v ∧ v r < 1
  · exact ⟨1, one_ne_zero, fun _ _ _ => hex⟩
  push_neg at hex
  obtain ⟨n, H, G, hH, hrel⟩ := exists_rel hv0 (r : 𝕂) hex
  refine ⟨atOne H, hH, fun B hc hlim => absurd ?_ hc⟩
  have hcont : ∀ c : Rp, Continuous fun q : ZX m₁ m₂ m₃ → ℂ => eval q c := fun c =>
    (AlgBranch.contDiff_eval c (n := 0)).continuous
  set E : ℝ → ℂ := fun s => eval (B.γ s) H + ∑ k ∈ Finset.range n, eval (B.γ s) (G k) * B.hom s r ^ (n - k)
  have hval : ∀ s ∈ Set.Ioo 0 B.ε, E s = 0 := by
    intro s hs
    have hrel' : (⟨algebraMap Rp 𝕂 H, poly_mem f H⟩ : specAlg f) +
        ∑ k ∈ Finset.range n, (⟨algebraMap Rp 𝕂 (G k), poly_mem f (G k)⟩ : specAlg f) * r ^ (n - k) = 0 := by
      apply Subtype.ext
      push_cast
      simpa only [polyBar_eq] using hrel
    have h1 := congrArg (B.hom s) hrel'
    rw [map_add, map_sum, map_zero] at h1
    simp only [map_mul, map_pow, hom_poly (B.hom s) (B.coord s hs)] at h1
    exact h1
  have hT : Tendsto E (𝓝[>] 0) (𝓝 (eval (fun o => Option.elim o 1 B.x₀) H +
      ∑ k ∈ Finset.range n, eval (fun o => Option.elim o 1 B.x₀) (G k) * 0 ^ (n - k))) :=
    ((hcont H).continuousAt.tendsto.comp B.lim).add (tendsto_finsetSum _ fun k _ =>
      ((hcont (G k)).continuousAt.tendsto.comp B.lim).mul (hlim.pow _))
  have hsum0 : ∑ k ∈ Finset.range n, eval (fun o => Option.elim o 1 B.x₀) (G k) * (0 : ℂ) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [zero_pow (by have := Finset.mem_range.1 hk; omega), mul_zero]
  rw [hsum0, add_zero] at hT
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT B.hε] with s hs
    exact (hval s hs).symm)
  rw [eval_atOne]
  exact tendsto_nhds_unique hT hE0

/-- **`ResidueBridge` from `PuiseuxAtOne`** (proved as `LibBundle.puiseuxAtOne`) -/
theorem residueBridge_of_puiseux (hP : PuiseuxAtOne m₁ m₂ m₃) : ResidueBridge m₁ m₂ m₃ :=
  residueBridge_of hP.1

end BranchLib

/-- `DistOne` from `PuiseuxAtOne` and the chart input `ChartAtOne` alone -/
theorem distOne_of_chart {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    (hDx : PdExt Dx) (hP : PuiseuxAtOne m₁ m₂ m₃) (hC : ChartAtOne N) : Nonempty (DistOne N Dx) :=
  distOne_of_bridges N hDx hP (BranchLib.residueBridge_of_puiseux hP) hC

end S45

end Circle
