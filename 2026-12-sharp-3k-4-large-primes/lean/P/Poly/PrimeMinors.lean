import P.Poly.SparseRoot

/-!
# Chebotarev's theorem: every minor of the Fourier matrix of prime order is nonzero

Used in §5 (focalroots.md l.55, 65, citing kernelvariation.md l.93–110) on a prime grid
(UNCLEAR U13, MISSING M12c). Absent from mathlib.

Proof (the "divisibility by `1 - ζ`" proof). Suppose the minor
`det (ζ^(aᵢ bⱼ))` vanishes. A kernel vector can be taken in `O = ℤ[ζ]` and, dividing by a power
of `π = ζ - 1` (Krull), with an entry not divisible by `π`. Then
`f(X) = Σⱼ wⱼ X^{bⱼ}` vanishes at the `n` distinct points `ζ^{aᵢ}`, so
`∏ᵢ (X - ζ^{aᵢ}) ∣ f`. Reduce along `O → 𝔽_p`, `ζ ↦ 1`: the nonzero polynomial `f̄` of degree
`< p` with at most `n` terms is divisible by `(X - 1)^n`, contradicting
`not_pow_card_support_dvd`.

Main statements:
* `CirclePlan.Poly.det_pow_mul_ne_zero_of_reduction` — the abstract argument;
* `CirclePlan.Poly.det_pow_mul_ne_zero` — `ζ` a primitive `p`-th root of unity in a field of
  characteristic zero, exponents with distinct residues mod `p`;
* `CirclePlan.Poly.det_fourier_submatrix_ne_zero` — the same for minors of the Fourier matrix
  `(ζ^(r c))_{r, c ∈ ℤ/p}`.
-/

open Polynomial

namespace CirclePlan.Poly

/-- The abstract argument: `O` a Noetherian domain with a reduction `φ : O → F` to a domain of
characteristic `p`, with `φ ζ = 1` and kernel inside `(π)`. -/
theorem det_pow_mul_ne_zero_of_reduction {O F : Type*} [CommRing O] [IsDomain O]
    [IsNoetherianRing O] [CommRing F] [IsDomain F] (p : ℕ) [CharP F p] (φ : O →+* F) (π ζ : O)
    (hπ : φ π = 0) (hker : ∀ x, φ x = 0 → π ∣ x) (hζ : φ ζ = 1) {n : ℕ} (a b : Fin n → ℕ)
    (ha : Function.Injective fun i => ζ ^ a i) (hb : Function.Injective b) (hbp : ∀ j, b j < p) :
    (Matrix.of fun i j => ζ ^ (a i * b j)).det ≠ 0 := by
  classical
  intro hdet
  set M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ζ ^ (a i * b j) with hM
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hπu : ¬ IsUnit π := fun h => by
    have := h.map φ
    rw [hπ] at this
    exact not_isUnit_zero this
  obtain ⟨k, w, hvw, j0, hj0⟩ := exists_eq_pow_smul_not_dvd hπu hv0
  have hπk : π ^ k ≠ 0 := by
    intro h; apply hv0; rw [hvw, h, zero_smul]
  have hw : M.mulVec w = 0 := by
    rw [hvw, Matrix.mulVec_smul] at hv
    funext i
    have := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hπk
  set f : O[X] := ∑ j, C (w j) * X ^ (b j) with hf
  have hroot : ∀ i, f.eval (ζ ^ a i) = 0 := by
    intro i
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
    rw [hf, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set g : F[X] := f.map φ with hg
  have hgcoeff : ∀ c, g.coeff c = ∑ j, if c = b j then φ (w j) else 0 := by
    intro c
    rw [hg, coeff_map, hf, finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs <;> simp
  have hgb : ∀ j, g.coeff (b j) = φ (w j) := by
    intro j
    rw [hgcoeff, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [ite_eq_right]
      intro h
      exact hj' (hb h.symm)
    · simp
  have hg0 : g ≠ 0 := by
    intro h0
    have := hgb j0
    rw [h0, coeff_zero] at this
    exact hj0 (hker _ this.symm)
  have hsupp : g.support ⊆ Finset.univ.image b := by
    intro c hc
    rw [mem_support_iff, hgcoeff] at hc
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_univ _, ?_⟩
    by_contra h
    exact hj (ite_eq_right (Ne.symm h))
  have hdeg : g.natDegree < p := by
    have := hsupp (natDegree_mem_support_of_ne_zero hg0)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp this
    rw [← hj]
    exact hbp j
  have hcard : g.support.card ≤ n := by
    calc g.support.card ≤ (Finset.univ.image b).card := Finset.card_le_card hsupp
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have hf0 : f ≠ 0 := by
    intro h
    apply hg0
    rw [hg, h, Polynomial.map_zero]
  have hprod : (∏ i, (X - C (ζ ^ a i))) ∣ f := by
    have hle : (Finset.univ.val.map fun i => ζ ^ a i) ≤ f.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map ha Finset.univ.nodup)]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_roots hf0).mpr (hroot i)
    have := (Multiset.prod_dvd_prod_of_le
      (Multiset.map_le_map (f := fun r => X - C r) hle)).trans (prod_multiset_X_sub_C_dvd f)
    rw [Multiset.map_map] at this
    exact this
  have hmap := Polynomial.map_dvd φ hprod
  rw [Polynomial.map_prod] at hmap
  have hC1 : ∀ m : ℕ, (C 1 : F[X]) ^ m = C 1 := fun m => by rw [← C_pow, one_pow]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow, map_pow,
    hζ, hC1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmap
  exact not_pow_card_support_dvd p hg0 hdeg ((pow_dvd_pow _ hcard).trans hmap)

/-- **Chebotarev's theorem.** For a primitive `p`-th root of unity `ζ` (`p` prime) in a field of
characteristic zero, and exponents `aᵢ`, `bⱼ` with pairwise distinct residues mod `p`, the
determinant of `(ζ^(aᵢ bⱼ))` is nonzero. -/
theorem det_pow_mul_ne_zero {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {n : ℕ} (a b : Fin n → ℕ)
    (ha : Function.Injective fun i => (a i : ZMod p))
    (hb : Function.Injective fun j => (b j : ZMod p)) :
    (Matrix.of fun i j => ζ ^ (a i * b j)).det ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  -- reduce the column exponents mod `p`
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % p) := by
    intro m
    conv_lhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  set b' : Fin n → ℕ := fun j => b j % p with hb'
  have hpow : ∀ i j, ζ ^ (a i * b j) = ζ ^ (a i * b' j) := by
    intro i j
    rw [pow_mul', pow_mul', hmod (b j)]
  -- the ring `O = ℤ[ζ]` and its reduction `O → 𝔽_p`, `ζ ↦ 1`
  set e : ℤ[X] →+* K := (aeval ζ : ℤ[X] →ₐ[ℤ] K).toRingHom with he
  have heval : ∀ g : ℤ[X], e g = aeval ζ g := fun g => rfl
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hp.pos
  have hmin : minpoly ℤ ζ = cyclotomic p ℤ := (cyclotomic_eq_minpoly hζ hp.pos).symm
  set ψ : ℤ[X] →+* ZMod p := eval₂RingHom (Int.castRingHom (ZMod p)) 1 with hψ
  have hψeval : ∀ g : ℤ[X], ψ g = ((g.eval 1 : ℤ) : ZMod p) := by
    intro g
    rw [hψ, coe_eval₂RingHom, ← map_one (Int.castRingHom (ZMod p)), eval₂_hom]
    rfl
  have hΦ : ψ (cyclotomic p ℤ) = 0 := by
    rw [hψeval, eval_one_cyclotomic_prime]
    simp
  have hkerle : RingHom.ker e.rangeRestrict ≤ RingHom.ker ψ := by
    intro g hg
    rw [RingHom.ker_rangeRestrict, RingHom.mem_ker, heval] at hg
    have hdvd := minpoly.isIntegrallyClosed_dvd hint hg
    rw [hmin] at hdvd
    obtain ⟨q, rfl⟩ := hdvd
    rw [RingHom.mem_ker, map_mul, hΦ, zero_mul]
  set φ : e.range →+* ZMod p := e.rangeRestrict.liftOfRightInverse
    (Function.surjInv e.rangeRestrict_surjective) (Function.rightInverse_surjInv _) ⟨ψ, hkerle⟩
    with hφdef
  have hφ : ∀ g, φ (e.rangeRestrict g) = ψ g := fun g =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ g
  set ζO : e.range := e.rangeRestrict X with hζO
  set πO : e.range := e.rangeRestrict (X - C 1) with hπO
  have hζOval : (ζO : K) = ζ := by simp [hζO, heval]
  have hΦ0 : e.rangeRestrict (cyclotomic p ℤ) = 0 := by
    apply Subtype.ext
    rw [RingHom.coe_rangeRestrict, heval, ← hmin, minpoly.aeval]
    rfl
  have hker : ∀ x, φ x = 0 → πO ∣ x := by
    intro x hx
    obtain ⟨g, rfl⟩ := e.rangeRestrict_surjective x
    rw [hφ, hψeval, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨m, hm⟩ := hx
    have hh := mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (g - C (g.eval 1)) 1 by simp [IsRoot])
    have hk := mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (cyclotomic p ℤ - C (p : ℤ)) 1 by simp [IsRoot, eval_one_cyclotomic_prime])
    set h := (g - C (g.eval 1)) /ₘ (X - C 1)
    set kk := (cyclotomic p ℤ - C (p : ℤ)) /ₘ (X - C 1)
    have hcC : C (g.eval 1) = C (p : ℤ) * C m := by rw [hm, C_mul]
    have key : g = C m * cyclotomic p ℤ + (X - C 1) * (h - C m * kk) := by
      linear_combination (-1 : ℤ[X]) * hh + C m * hk + hcC
    refine ⟨e.rangeRestrict (h - C m * kk), ?_⟩
    conv_lhs => rw [key]
    rw [map_add, map_mul, map_mul, hΦ0, mul_zero, zero_add]
  have hπ0 : φ πO = 0 := by
    rw [hπO, hφ, hψeval]
    simp
  have hζ1 : φ ζO = 1 := by
    rw [hζO, hφ, hψeval]
    simp
  have haO : Function.Injective fun i => ζO ^ a i := by
    intro i j hij
    have h1 : ζ ^ a i = ζ ^ a j := by
      have := congrArg (fun y : e.range => (y : K)) hij
      simpa [hζOval] using this
    rw [hmod (a i), hmod (a j)] at h1
    exact ha ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      (hζ.pow_inj (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos) h1))
  have hbO : Function.Injective b' := by
    intro i j hij
    exact hb ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr hij)
  have hbp : ∀ j, b' j < p := fun j => Nat.mod_lt _ hp.pos
  have hO := det_pow_mul_ne_zero_of_reduction p φ πO ζO hπ0 hker hζ1 a b' haO hbO hbp
  intro hdet
  apply hO
  apply Subtype.val_injective
  have hmat : (e.range.subtype).mapMatrix (Matrix.of fun i j => ζO ^ (a i * b' j)) =
      Matrix.of fun i j => ζ ^ (a i * b j) := by
    ext i j
    simp [hζOval, hpow]
  have := RingHom.map_det (e.range.subtype) (Matrix.of fun i j => ζO ^ (a i * b' j))
  rw [hmat, hdet] at this
  simpa using this

/-- **Chebotarev's theorem, Fourier-matrix form.** Every square minor (rows `r`, columns `c`,
both injective) of the matrix `(ζ^(x y))_{x, y ∈ ℤ/p}` is nonzero. -/
theorem det_fourier_submatrix_ne_zero {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {n : ℕ} (r c : Fin n → ZMod p)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    ((Matrix.of fun x y : ZMod p => ζ ^ (x * y).val).submatrix r c).det ≠ 0 := by
  classical
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % p) := by
    intro m
    conv_lhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hmat : (Matrix.of fun x y : ZMod p => ζ ^ (x * y).val).submatrix r c =
      Matrix.of fun i j => ζ ^ ((r i).val * (c j).val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    rw [ZMod.val_mul, ← hmod]
  rw [hmat]
  apply det_pow_mul_ne_zero hζ
  · intro i j h
    apply hr
    simpa using h
  · intro i j h
    apply hc
    simpa using h

end CirclePlan.Poly
