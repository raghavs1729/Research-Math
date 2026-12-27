import P.S5.MarkedLin

/-!
# QE2/Interp — interpolation at consecutive grid points (`lem:w3-incidence`(a): "consecutive Vandermonde")

For digits with exponents distinct modulo `Q` (any `Q > 0`, not necessarily prime) and the consecutive grid points
`ζ^{s+1}`, `s < m ≤ #digits`, every vector of values is attained by a digit combination, through a linear map. This
is `interp_roots` with the prime Fourier minors replaced by a Vandermonde determinant.
-/

open Polynomial Finset Matrix

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- `det (z_j^{s+1}) ≠ 0` for distinct nonzero `z` -/
theorem det_consec_ne_zero {m : ℕ} (z : Fin m → ℂ) (hz : Function.Injective z) (hz0 : ∀ j, z j ≠ 0) :
    (Matrix.of fun s j : Fin m => z j ^ ((s : ℕ) + 1)).det ≠ 0 := by
  have h : (Matrix.of fun s j : Fin m => z j ^ ((s : ℕ) + 1)) =
      (Matrix.vandermonde z)ᵀ * Matrix.diagonal z := by
    ext s j
    simp [Matrix.vandermonde, Matrix.mul_diagonal, pow_succ]
  rw [h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => hz0 j)
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hz

/-- **interpolation at the consecutive grid points `ζ^{s+1}`** -/
theorem interp_consec (Q : ℕ) [NeZero Q] {ι : Type*} [DecidableEq ι] (Dg : Finset ι)
    (e : ι → ℕ) (he : Set.InjOn (fun i => (e i : ZMod Q)) Dg) {m : ℕ} (hm : m ≤ Dg.card) :
    ∃ Λ : (Fin m → ℂ) →ₗ[ℂ] (ι → ℂ), (∀ g i, i ∉ Dg → Λ g i = 0) ∧
      ∀ g (s : Fin m), ∑ i ∈ Dg, Λ g i * zeta Q ^ (((s : ℕ) + 1) * e i) = g s := by
  classical
  obtain ⟨S, hSD, hSc⟩ := Finset.exists_subset_card_eq hm
  let σ : Fin m ≃ S := (S.equivFin.trans (finCongr hSc)).symm
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun s j => zeta Q ^ (((s : ℕ) + 1) * e (σ j))
  have hprim := zeta_isPrimitiveRoot Q
  have hA : A.det ≠ 0 := by
    have hA' : A = Matrix.of fun s j : Fin m => (zeta Q ^ e (σ j)) ^ ((s : ℕ) + 1) := by
      ext s j; simp [A, ← pow_mul, mul_comm]
    rw [hA']
    refine det_consec_ne_zero _ (fun j j' h => ?_) (fun j => pow_ne_zero _ (hprim.ne_zero (NeZero.ne Q)))
    have hmd : ∀ a : ℕ, zeta Q ^ a = zeta Q ^ (a % Q) := fun a => by
      conv_lhs => rw [← Nat.div_add_mod a Q, pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
    have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : e (σ j) % Q = e (σ j') % Q := by
      rw [hmd (e (σ j)), hmd (e (σ j'))] at h
      exact hprim.pow_inj (Nat.mod_lt _ hQ) (Nat.mod_lt _ hQ) h
    have h2 : (e (σ j) : ZMod Q) = e (σ j') := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
    have := he (hSD (σ j).2) (hSD (σ j').2) h2
    exact σ.injective (Subtype.ext this)
  let ext : (Fin m → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi fun i => if h : i ∈ S then LinearMap.proj (σ.symm ⟨i, h⟩) else 0
  have hext : ∀ c i, ext c i = if h : i ∈ S then c (σ.symm ⟨i, h⟩) else 0 := by
    intro c i
    by_cases h : i ∈ S <;> simp [ext, h]
  refine ⟨ext ∘ₗ (A⁻¹).mulVecLin, fun g i hi => ?_, fun g s => ?_⟩
  · rw [LinearMap.comp_apply, hext, dif_neg (fun h => hi (hSD h))]
  · set c := A⁻¹ *ᵥ g
    have h1 : ∑ i ∈ Dg, ext c i * zeta Q ^ (((s : ℕ) + 1) * e i) =
        ∑ i ∈ S, ext c i * zeta Q ^ (((s : ℕ) + 1) * e i) := by
      refine (Finset.sum_subset hSD fun i _ hi => ?_).symm
      rw [hext, dif_neg hi, zero_mul]
    have h2 : ∑ i ∈ S, ext c i * zeta Q ^ (((s : ℕ) + 1) * e i) = (A *ᵥ c) s := by
      rw [← Finset.sum_coe_sort S]
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hext, dif_pos (σ j).2]
      simp [mul_comm]
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, h1, h2]
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]

/-- the consecutive grid points `ζ^{s+1}` -/
def gpZ (Q m : ℕ) (s : Fin m) : ℂ := zeta Q ^ ((s : ℕ) + 1)

/-- **`InterpOK` at the consecutive grid points** (digits of list `l` distinct modulo `Q`, `m ≤ #digits`) -/
theorem interpOK_consec (Q : ℕ) [NeZero Q] (lo hi : Idx m₁ m₂ m₃ → ℤ) (l : Fin 3)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    {m : ℕ} (hm : m ≤ (digitSet l lo hi).card) : InterpOK lo hi (gpZ Q m) l := by
  classical
  obtain ⟨Λ, -, hΛ⟩ := interp_consec Q (digitSet l lo hi) Prod.snd hres hm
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
    rw [coeff_fieldOf, dif_pos hd, gpZ, ← pow_mul]

end Circle.QE2
