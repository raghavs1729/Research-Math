import P.QD.QD2Spec

/-!
# QD/QD2Grid — no constant point of `L̂` at `𝒮` (`NoConstantPointS`)

`w3-norm.tex` l.133–135: *No `T₁ ∈ ℂ^×` is a constant point … for `T₁ ∈ 𝒮` because `G(T₁)ᵗ p` ranges over `E` and
`L(1,·) ≢ 0` on `E`*, with `lem:w3-grid` (a) (`w3-orbit.tex` l.25–27): *`det G_i` has exactly the simple zeros `𝒮` on
`ℂ^×` …; at `ξ ∈ 𝒮` the image of `G_i(ξ)ᵗ` is `E_i`*.

* `sq_dvd_det_of_rank`: a polynomial matrix whose value at `t` has rank `≤ size − 2` has `(X − t)² ∣ det`.
* `gMat_rank` (the abstract one-list grid, `QC/GridDetCore`): at `q^n`, `n < R`, the grid matrix has rank `≥ m − 1`
  (the zeros of `det G` are simple: `R` distinct roots of a polynomial of degree `≤ R`); hence
  `gMat_transpose_surj`: the image of `G(q^n)ᵗ` is the zero-sum space (it lies in it since `G(q^n) 𝟙 = 0`).
* `noConstantPointS` (**proved**): `L(1, G(ζ^k)ᵗ p) ≢ 0` in `p` for `k < Q/4` when `L(1,·) ≢ 0` on `E`.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.QD2

section PolyMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **rank deficiency two forces a double root of the determinant** -/
theorem sq_dvd_det_of_rank (M : Matrix ι ι ℂ[X]) (t : ℂ)
    (h : (M.map (Polynomial.eval t)).rank + 2 ≤ Fintype.card ι) : (X - C t) ^ 2 ∣ M.det := by
  classical
  let N : Matrix ι ι ℂ := M.map (Polynomial.eval t)
  have hker : 2 ≤ Module.finrank ℂ (LinearMap.ker N.mulVecLin) := by
    change N.rank + 2 ≤ _ at h
    have := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at this
    omega
  let bk := Module.finBasis ℂ (LinearMap.ker N.mulVecLin)
  let w : Fin 2 → (ι → ℂ) := fun j => (bk (Fin.castLE hker j) : ι → ℂ)
  have hw : LinearIndependent ℂ w := by
    have h1 := bk.linearIndependent.comp _ (Fin.castLE_injective hker)
    exact h1.map' (LinearMap.ker N.mulVecLin).subtype (Submodule.ker_subtype _)
  have hwN : ∀ j, N *ᵥ w j = 0 := fun j => (bk (Fin.castLE hker j)).2
  have hs : LinearIndepOn ℂ id (Set.range w) := (linearIndepOn_id_range_iff hw.injective).2 hw
  let b := Module.Basis.extend hs
  let e := b.indexEquiv (Pi.basisFun ℂ ι)
  let U : Matrix ι ι ℂ := Matrix.of fun r c => (e.symm c : ι → ℂ) r
  have hUcol : ∀ c, (fun r => U r c) = b (e.symm c) := fun c => by
    funext r; simp [U, b, Module.Basis.coe_extend]
  have hU : IsUnit U := by
    apply Matrix.linearIndependent_col_iff_isUnit.1
    have : U.col = b ∘ e.symm := by funext c; exact hUcol c
    rw [this]; exact b.linearIndependent.comp _ e.symm.injective
  have hUdet : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U).1 hU).ne_zero
  have hm : ∀ j, w j ∈ hs.extend (Set.subset_univ _) := fun j =>
    Module.Basis.subset_extend hs ⟨j, rfl⟩
  let c₁ := e ⟨w 0, hm 0⟩
  let c₂ := e ⟨w 1, hm 1⟩
  have hc₁₂ : c₁ ≠ c₂ := by
    intro h
    have := congrArg Subtype.val (e.injective h)
    exact absurd (hw.injective this) (by decide)
  have hUc : ∀ j : Fin 2, ∀ r, U r (e ⟨w j, hm j⟩) = w j r := fun j r => by
    simp [U]
  let M' : Matrix ι ι ℂ[X] := M * U.map C
  have hM'0 : ∀ r, ∀ c, (c = c₁ ∨ c = c₂) → (M' r c).IsRoot t := by
    intro r c hc
    have key : ∀ j : Fin 2, (M' r (e ⟨w j, hm j⟩)).eval t = 0 := by
      intro j
      simp only [M', Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, hUc j]
      have := congrFun (hwN j) r
      simpa [Matrix.mulVec, dotProduct, N] using this
    rcases hc with rfl | rfl
    · exact key 0
    · exact key 1
  let d : ι → ℂ[X] := fun c => if c = c₁ ∨ c = c₂ then X - C t else 1
  let M'' : Matrix ι ι ℂ[X] := Matrix.of fun r c => if c = c₁ ∨ c = c₂ then M' r c /ₘ (X - C t) else M' r c
  have hM'' : M' = Matrix.of fun r c => d c * M'' r c := by
    refine Matrix.ext fun r c => ?_
    simp only [M'', d, Matrix.of_apply]
    split_ifs with hc
    · exact ((Polynomial.mul_divByMonic_eq_iff_isRoot).2 (hM'0 r c hc)).symm
    · rw [one_mul]
  have hprod : ∏ c, d c = (X - C t) ^ 2 := by
    have hfilt : Finset.univ.filter (fun c => c = c₁ ∨ c = c₂) = {c₁, c₂} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    simp only [d]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilt, Finset.card_pair hc₁₂]
  have hdet : M.det * C U.det = (X - C t) ^ 2 * M''.det := by
    have h1 : M'.det = M.det * C U.det := by
      rw [Matrix.det_mul]; congr 1; exact (RingHom.map_det Polynomial.C U).symm
    rw [← h1, hM'', Matrix.det_mul_row, hprod]
  have hCu : IsUnit (C U.det : ℂ[X]) := Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hUdet)
  obtain ⟨u, hu⟩ := hCu
  refine ⟨M''.det * ↑u⁻¹, ?_⟩
  calc M.det = M.det * C U.det * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [hdet, mul_assoc]

end PolyMatrix

section Grid

open QC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Q : ℕ} (e : ι ≃ Fin m) {q : ℂ}
  (hq : IsPrimitiveRoot q Q) (hQ : 0 < Q) (B E : ι → ℤ) (hBE : ∀ a, B a ≤ E a)
  (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q)

include hq hQ hBE hord hwrap in
/-- **the zeros of the grid determinant are simple** -/
theorem not_sq_dvd_det_gPol {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) :
    ¬ (X - C (q ^ (n : ℤ))) ^ 2 ∣ (gPol (q := q) e B E).det := by
  classical
  set R := ∑ a, (E a - B a).toNat
  set P := (gPol (q := q) e B E).det
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hP0 : P ≠ 0 := fun h => top_coeff_ne_zero e hq hQ B E hBE hord hwrap (by
    rw [show (gPol (q := q) e B E).det = 0 from h, coeff_zero])
  have hdeg : P.natDegree ≤ R := (coeff_det_of_natDegree_le _ _ (gPol_natDegree (q := q) e B E hBE)).2
  have hcard := card_digU e hQ B E hBE hord hwrap
  have hcardQ := card_digU_le e hq hQ B E hBE hord hwrap
  have hRQ : R ≤ Q := by omega
  have hroot : ∀ n' : ℕ, n' < R → P.eval (q ^ (n' : ℤ)) = 0 := by
    intro n' hn'
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : R = 0 := by simp only [R, Finset.univ_eq_empty, Finset.sum_empty]
      omega
    have h1 : (gMat (q := q) e B E (q ^ (n' : ℤ))).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)),
        gMat_mulVec_one e hq hQ B E hBE hord hwrap hn'⟩
    rw [det_gMat (q := q) e B E hBE _ (zpow_ne_zero _ hq0), mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (zpow_ne_zero _ hq0))
  rintro ⟨W, hW⟩
  have hW0 : W ≠ 0 := by rintro rfl; rw [mul_zero] at hW; exact hP0 hW
  have hdegW : P.natDegree = 2 + W.natDegree := by
    rw [hW, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hW0, natDegree_pow, natDegree_X_sub_C]
  -- `W` has the `R − 1` roots `q^{n'}`, `n' ≠ n`
  set S := Finset.image (fun n' : ℕ => q ^ (n' : ℤ)) ((Finset.range R).erase n)
  have hinj : Set.InjOn (fun n' : ℕ => q ^ (n' : ℤ)) (((Finset.range R).erase n : Finset ℕ) : Set ℕ) := by
    intro a ha a' ha' h
    simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio] at ha ha'
    simp only [zpow_natCast] at h
    exact hq.pow_inj (by omega) (by omega) h
  have hS : S.card = R - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_range.2 hn),
      Finset.card_range]
  have hsub : S ⊆ W.roots.toFinset := by
    intro x hx
    obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_erase, Finset.mem_range] at hn'
    rw [Multiset.mem_toFinset, mem_roots hW0, IsRoot.def]
    have h1 := hroot n' hn'.2
    rw [hW, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exfalso
      rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero, zpow_natCast, zpow_natCast] at h2
      exact hn'.1 (hq.pow_inj (by omega) (by omega) h2)
    · exact h2
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' W))
  omega

include hq hQ hBE hord hwrap in
/-- **corank one at the zeros** -/
theorem gMat_rank {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) :
    Fintype.card ι ≤ (gMat (q := q) e B E (q ^ (n : ℤ))).rank + 1 := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set t : ℂ := q ^ (n : ℤ)
  have ht : t ≠ 0 := zpow_ne_zero _ hq0
  by_contra hlt
  push Not at hlt
  have hD : (Matrix.diagonal fun a => t ^ B a).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ ht
  have hrk : ((gPol (q := q) e B E).map (Polynomial.eval t)).rank =
      (gMat (q := q) e B E t).rank := by
    rw [gMat_eq (q := q) e B E hBE t ht, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hD]
  exact not_sq_dvd_det_gPol e hq hQ B E hBE hord hwrap hn
    (sq_dvd_det_of_rank _ t (by rw [hrk]; omega))

include hq hQ hBE hord hwrap in
/-- **the image of `G(q^n)ᵗ` is the zero-sum space** (`lem:w3-grid` (a)) -/
theorem gMat_transpose_surj {n : ℕ} (hn : n < ∑ a, (E a - B a).toNat) (v : ι → ℂ)
    (hv : ∑ a, v a = 0) : ∃ p : ι → ℂ, (gMat (q := q) e B E (q ^ (n : ℤ)))ᵀ *ᵥ p = v := by
  classical
  have hrk := gMat_rank e hq hQ B E hBE hord hwrap hn
  set G := gMat (q := q) e B E (q ^ (n : ℤ))
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ a, (E a - B a).toNat = 0 := by simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  set σf : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ a, LinearMap.proj a
  have hσ : ∀ w, σf w = ∑ a, w a := fun w => by simp [σf]
  have hrange : LinearMap.range Gᵀ.mulVecLin ≤ LinearMap.ker σf := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mem_ker, hσ]
    have h1 := gMat_mulVec_one e hq hQ B E hBE hord hwrap hn
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [← Finset.sum_mul]
    have := congrFun h1 a'
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at this
    rw [this, zero_mul]
  have hσsurj : LinearMap.range σf = ⊤ := by
    rw [eq_top_iff]
    rintro c -
    obtain ⟨a⟩ := hne
    exact ⟨Pi.single a c, by rw [hσ]; simp [Pi.single_apply]⟩
  have hkerdim : Module.finrank ℂ (LinearMap.ker σf) + 1 = Fintype.card ι := by
    have := LinearMap.finrank_range_add_finrank_ker σf
    rw [hσsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
    omega
  have hrT : Module.finrank ℂ (LinearMap.range Gᵀ.mulVecLin) = G.rank := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have heq : LinearMap.range Gᵀ.mulVecLin = LinearMap.ker σf :=
    Submodule.eq_of_le_of_finrank_le hrange (by omega)
  have hvk : v ∈ LinearMap.ker σf := by rw [LinearMap.mem_ker, hσ]; exact hv
  rw [← heq] at hvk
  obtain ⟨p, hp⟩ := hvk
  exact ⟨p, hp⟩

include hq hQ hBE hord hwrap in
/-- **the zeros of `det G` on `ℂ^×` are exactly `𝒮`** (`lem:w3-grid` (a)): a root of `det G⁰` is some `q^n`, `n < R` -/
theorem gPol_det_root {t : ℂ} (ht : (gPol (q := q) e B E).det.eval t = 0) :
    ∃ n < ∑ a, (E a - B a).toNat, t = q ^ (n : ℤ) := by
  classical
  set R := ∑ a, (E a - B a).toNat
  set P := (gPol (q := q) e B E).det
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hP0 : P ≠ 0 := fun h => top_coeff_ne_zero e hq hQ B E hBE hord hwrap (by
    rw [show (gPol (q := q) e B E).det = 0 from h, coeff_zero])
  have hdeg : P.natDegree ≤ R := (coeff_det_of_natDegree_le _ _ (gPol_natDegree (q := q) e B E hBE)).2
  have hcard := card_digU e hQ B E hBE hord hwrap
  have hcardQ := card_digU_le e hq hQ B E hBE hord hwrap
  have hRQ : R ≤ Q := by omega
  by_contra hno
  push Not at hno
  have hroot : ∀ n' : ℕ, n' < R → P.eval (q ^ (n' : ℤ)) = 0 := by
    intro n' hn'
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : R = 0 := by simp only [R, Finset.univ_eq_empty, Finset.sum_empty]
      omega
    have h1 : (gMat (q := q) e B E (q ^ (n' : ℤ))).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)),
        gMat_mulVec_one e hq hQ B E hBE hord hwrap hn'⟩
    rw [det_gMat (q := q) e B E hBE _ (zpow_ne_zero _ hq0), mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (zpow_ne_zero _ hq0))
  set S := insert t (Finset.image (fun n' : ℕ => q ^ (n' : ℤ)) (Finset.range R))
  have hinj : Set.InjOn (fun n' : ℕ => q ^ (n' : ℤ)) ((Finset.range R : Finset ℕ) : Set ℕ) := by
    intro a ha a' ha' h
    simp only [Finset.coe_range, Set.mem_Iio] at ha ha'
    simp only [zpow_natCast] at h
    exact hq.pow_inj (by omega) (by omega) h
  have hS : S.card = R + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hmem
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hmem
    exact hno n (Finset.mem_range.1 hn) rfl
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ht
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      exact hroot n (Finset.mem_range.1 hn)
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
  omega

end Grid

section NoConst

open MvPolynomial QC

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

theorem aeval_aeval' {σ τ S : Type*} [CommRing S] [Algebra ℂ S] (g : τ → S) (f : σ → MvPolynomial τ ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.aeval g (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun i => MvPolynomial.aeval g (f i)) p := by
  have := comp_aeval (R := ℂ) (f := f) (aeval g)
  exact congrArg (fun φ => φ p) this

/-- the substituted coordinates at `T = ζ^k`: `x_a = Σ_{a'} G_{a',a}(ζ^k) p_{a'}` -/
def xAt (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (k : ℕ) : Idx m₁ m₂ m₃ → R₀ := fun a =>
  ∑ a', MvPolynomial.C (T.gAt Q (fun _ => true) k a' a) * MvPolynomial.X a'

theorem evP_T' (ξ : ℂ) (hξ : ξ ≠ 0) (n : ℤ) :
    evP ξ hξ (LaurentPolynomial.T n : LaurentPolynomial R₀) = MvPolynomial.C (ξ ^ n) := by
  rw [evP, evU_T, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rfl

theorem evP_C' (ξ : ℂ) (hξ : ξ ≠ 0) (r : R₀) : evP ξ hξ (LaurentPolynomial.C r) = r := by
  rw [evP, evU_C]; rfl

theorem evP_g0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (k : ℕ) (a' a : Idx m₁ m₂ m₃) :
    evP (zeta Q ^ k) (zeta_pow_ne_zero Q k) (g0 T Q a' a) =
      MvPolynomial.C (T.gAt Q (fun _ => true) k a' a) := by
  simp only [g0, Trio.gAt]
  split_ifs with h
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evP_C', evP_T', gC, ← map_mul]
    congr 1
    rw [zpow_natCast]
    ring
  · exact (map_zero _).symm

/-- `L̂(ζ^k, p) = L(1, G(ζ^k)ᵗ p)` -/
theorem evP_subst0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (k : ℕ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evP (zeta Q ^ k) (zeta_pow_ne_zero Q k) (subst0 T Q L) = aeval (xAt T Q k) (atOne L) := by
  have h1 : evP (zeta Q ^ k) (zeta_pow_ne_zero Q k) (subst0 T Q L) =
      aeval (fun o => (evP (zeta Q ^ k) (zeta_pow_ne_zero Q k)).restrictScalars ℂ (xs0 T Q o)) L := by
    have := comp_aeval (R := ℂ) (f := xs0 T Q) ((evP (zeta Q ^ k) (zeta_pow_ne_zero Q k)).restrictScalars ℂ)
    exact congrArg (fun φ => φ L) this
  rw [h1, atOne, aeval_aeval']
  refine congrArg (fun f => MvPolynomial.aeval f L) (funext fun o => ?_)
  rcases o with _ | a
  · simp only [xs0, Option.elim, AlgHom.restrictScalars_apply, map_one]
    rw [evP_T', zpow_natCast, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_zeta Q).pow_eq_one, one_pow,
      map_one]
  · simp only [xs0, Option.elim, AlgHom.restrictScalars_apply, map_sum, map_mul]
    rw [MvPolynomial.aeval_X]
    simp only [xAt]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [evP_C', evP_g0, mul_comm]

/-- **no constant point at `𝒮`** -/
theorem noConstantPointS : NoConstantPointS := by
  intro m₁ m₂ m₃ QM Q _ hgrid L hLE k hk
  classical
  rw [evP_subst0]
  intro h0
  apply hLE
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  -- `atOne L` vanishes on the image of `G(ζ^k)ᵗ`
  have hvan : ∀ p₀ : Idx m₁ m₂ m₃ → ℂ,
      aeval (fun a => ∑ a', QM.T.gAt Q (fun _ => true) k a' a * p₀ a') (atOne L) = 0 := by
    intro p₀
    have := congrArg (MvPolynomial.aeval p₀) h0
    rw [aeval_aeval', map_zero] at this
    rw [← this]
    refine congrArg (fun f => MvPolynomial.aeval f (atOne L)) (funext fun a => ?_)
    simp [xAt, map_sum, mul_comm]
  -- every zero-sum point is in that image
  have himg : ∀ v : Idx m₁ m₂ m₃ → ℂ, (∀ l : Fin 3,
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), v a = 0) →
      ∃ p₀ : Idx m₁ m₂ m₃ → ℂ, (fun a => ∑ a', QM.T.gAt Q (fun _ => true) k a' a * p₀ a') = v := by
    intro v hv
    have hl : ∀ l : Fin 3, ∃ pl : ListIdx m₁ m₂ m₃ l → ℂ, ∀ a : ListIdx m₁ m₂ m₃ l,
        ∑ a' : ListIdx m₁ m₂ m₃ l, QM.T.gAt Q (fun _ => true) k a'.1 a.1 * pl a' = v a.1 := by
      intro l
      obtain ⟨m, e, B, E, hBE, hord, hwrap, hdig, hU, hj, hR⟩ := hgrid l
      have hkR : k < ∑ a, (E a - B a).toNat := by rw [hR]; exact hk
      have hsum : ∑ a : ListIdx m₁ m₂ m₃ l, v a.1 = 0 := by
        rw [← hv l]
        exact (Finset.sum_subtype (p := fun a => listOf a = l) _ (fun a => by simp) _).symm
      obtain ⟨pl, hpl⟩ := gMat_transpose_surj e (isPrimitiveRoot_zeta Q) hQ B E hBE hord hwrap hkR
        (fun a => v a.1) hsum
      refine ⟨pl, fun a => ?_⟩
      have := congrFun hpl a
      rw [← gAt_eq_gMat QM Q l e B E hdig hU hj k] at this
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
    choose pl hpl using hl
    have key : ∀ (l : Fin 3) (a' : Idx m₁ m₂ m₃) (h : listOf a' = l), pl (listOf a') ⟨a', rfl⟩ = pl l ⟨a', h⟩ := by
      intro l a' h; subst h; rfl
    refine ⟨fun a' => pl (listOf a') ⟨a', rfl⟩, funext fun a => ?_⟩
    rw [← hpl (listOf a) ⟨a, rfl⟩]
    have hz : ∀ a' : Idx m₁ m₂ m₃, listOf a' ≠ listOf a → QM.T.gAt Q (fun _ => true) k a' a = 0 := by
      intro a' h; simp [Trio.gAt, h]
    rw [← Finset.sum_filter_of_ne (p := fun a' => listOf a' = listOf a) (fun a' _ h => by
      by_contra hc; exact h (by rw [hz a' hc, zero_mul]))]
    rw [Finset.sum_subtype (p := fun a' => listOf a' = listOf a)
      (Finset.univ.filter (fun a' => listOf a' = listOf a)) (fun a' => by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [key (listOf a) x.1 x.2]
  -- the generic point of `E`
  set πp : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun v => MvPolynomial.X v -
    (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), MvPolynomial.X w) *
      MvPolynomial.C (((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : ℂ)⁻¹)
  have hgen : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) = fun v => algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃) (πp v) := by
    funext v
    simp only [genE, πp, genPt, map_sub, map_mul, map_sum, div_eq_mul_inv]
    congr 2
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast]
  have hpoly : MvPolynomial.aeval πp (atOne L) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    show MvPolynomial.aeval x (MvPolynomial.aeval πp (atOne L)) = 0
    rw [aeval_aeval']
    obtain ⟨p₀, hp₀⟩ := himg (fun v => MvPolynomial.aeval x (πp v)) (by
      intro l
      simp only [πp, map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.sum_sub_distrib]
      have hc : ∀ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf a), x w) *
            ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf a)).card : ℂ)⁻¹ =
          (∑ w ∈ Finset.univ.filter (fun w => listOf w = l), x w) *
            ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card : ℂ)⁻¹ := by
        intro a ha
        rw [(Finset.mem_filter.1 ha).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : (Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card = 0
      · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty, Finset.card_empty]; simp
      · field_simp
        ring)
    rw [← hp₀]
    exact hvan p₀
  have := comp_aeval (R := ℂ) (f := πp) (IsScalarTower.toAlgHom ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃))
  have h2 := congrArg (fun φ => φ (atOne L)) this
  simp only [AlgHom.comp_apply, hpoly, map_zero, IsScalarTower.coe_toAlgHom'] at h2
  rw [hgen]
  exact h2.symm

end NoConst

end Circle.QD2
