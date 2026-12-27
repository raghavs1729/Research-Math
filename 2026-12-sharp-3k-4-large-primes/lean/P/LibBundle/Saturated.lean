import P.LibBundle.Core

/-!
# LibBundle/Saturated — the circle's library fact `SaturatedSection'`, proved

`eMat`, `plk`, `SaturatedSection'` are copies (same bodies) of those of `S5/PfPlucker` and `S5/KerSec2`;
`P/LibBundle/SaturatedS5.lean` transfers the result to the original.

Proof. `plk e B (eMat J) = ± det B_σ` for `σ` enumerating the complement of `J` (`plk_eq`). Clear the
denominators of `B` (`δ`) and shift row `v` by `X^{Lmax − L_v}`: `Y₁` is a polynomial basis of
`diag(X^{−L}) V`, whose Plücker vector is a rational multiple of `(g_J / X^{L_σ})`, polynomials of degree
`≤ U_σ − L_σ`. The core gives a nonzero polynomial `z ∈ diag(X^{−L}) V` with `deg z_v ≤ U_v − L_v`;
`y_v = X^{L_v} z_v`.
-/

open Polynomial Matrix

noncomputable section

namespace LibBundle

section Copies

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- copy of `S5c.eMat` -/
def eMat {q : ℕ} (J : Fin q → n) : Matrix n (Fin q) K := Matrix.of fun i k => if i = J k then 1 else 0

/-- copy of `S5c.plk` -/
def plk {p q : ℕ} (e : n ≃ Fin p ⊕ Fin q) (B : Matrix n (Fin p) K) (u : Matrix n (Fin q) K) : K :=
  ((Matrix.fromCols B u).submatrix id e).det

/-- the unit-vector Plücker coordinate is a signed maximal minor -/
theorem plk_eq {p q : ℕ} (e : n ≃ Fin p ⊕ Fin q) (σ : Fin p → n) (J : Fin q → n)
    (hσ : Function.Injective σ) (hJ : Function.Injective J)
    (hc : ∀ v, v ∈ Set.range J ↔ v ∉ Set.range σ) :
    ∃ ε : ℤˣ, ∀ M : Matrix n (Fin p) K, plk e M (eMat J) = (ε : K) * (M.submatrix σ id).det := by
  classical
  have hbij : Function.Bijective (Sum.elim σ J) := by
    refine ⟨fun x y h => ?_, fun v => ?_⟩
    · rcases x with a | a <;> rcases y with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [hσ h]
      · exact absurd ⟨a, h⟩ ((hc (J b)).mp ⟨b, rfl⟩)
      · exact absurd ⟨b, h.symm⟩ ((hc (J a)).mp ⟨a, rfl⟩)
      · rw [hJ h]
    · by_cases hv : v ∈ Set.range σ
      · obtain ⟨a, rfl⟩ := hv; exact ⟨Sum.inl a, rfl⟩
      · obtain ⟨a, rfl⟩ := (hc v).mpr hv; exact ⟨Sum.inr a, rfl⟩
  let ρ : Fin p ⊕ Fin q ≃ n := Equiv.ofBijective _ hbij
  refine ⟨Equiv.Perm.sign (ρ.trans e), fun M => ?_⟩
  set N := Matrix.fromCols M (eMat (K := K) J)
  have h1 : plk e M (eMat J) = ((N.submatrix ρ id).submatrix id (ρ.trans e)).det := by
    rw [plk, ← Matrix.det_submatrix_equiv_self ρ]
    rfl
  have h2 : N.submatrix ρ id = Matrix.fromBlocks (M.submatrix σ id) 0 (M.submatrix J id) 1 := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · rfl
    · simp only [N, ρ, submatrix_apply, Equiv.ofBijective_apply, Sum.elim_inl, id,
        fromCols_apply_inr, fromBlocks_apply₁₂, Matrix.zero_apply, eMat, Matrix.of_apply]
      rw [if_neg]
      intro h; exact (hc (σ a)).mp ⟨b, h.symm⟩ ⟨a, rfl⟩
    · rfl
    · simp only [N, ρ, submatrix_apply, Equiv.ofBijective_apply, Sum.elim_inr, id,
        fromCols_apply_inr, fromBlocks_apply₂₂, eMat, Matrix.of_apply, Matrix.one_apply]
      exact if_congr ⟨fun h => hJ h, fun h => h ▸ rfl⟩ rfl rfl
  rw [h1, Matrix.det_permute', h2, Matrix.det_fromBlocks_zero₁₂, det_one, mul_one]

end Copies

/-- copy of `S5c.SaturatedSection'` -/
def SaturatedSection' : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (p q : ℕ) (e : n ≃ Fin p ⊕ Fin q)
    (B : Matrix n (Fin p) (RatFunc ℂ)), (∀ a : Fin p → RatFunc ℂ, B *ᵥ a = 0 → a = 0) →
    ∀ (L U : n → ℕ) (c : RatFunc ℂ), c ≠ 0 →
    (∀ J : Fin q → n, Function.Injective J → ∃ g : ℂ[X],
      c * plk e B (eMat J) = algebraMap ℂ[X] (RatFunc ℂ) g ∧
      ∀ k, g.coeff k ≠ 0 → ∑ v ∈ (Finset.univ.image J)ᶜ, L v ≤ k ∧
        k ≤ ∑ v ∈ (Finset.univ.image J)ᶜ, U v) →
    0 < p →
    ∃ y : n → ℂ[X], (∃ v, y v ≠ 0) ∧ (∀ v k, (y v).coeff k ≠ 0 → L v ≤ k ∧ k ≤ U v) ∧
      ∃ a : Fin p → RatFunc ℂ, (fun v => algebraMap ℂ[X] (RatFunc ℂ) (y v)) = B *ᵥ a


section Lemmas

variable {n : Type} [Fintype n] [DecidableEq n]

theorem clear_denom {p : ℕ} (B : Matrix n (Fin p) (RatFunc ℂ)) :
    ∃ δ : ℂ[X], δ ≠ 0 ∧ ∃ y0 : n → Fin p → ℂ[X],
      ∀ v j, algebraMap ℂ[X] (RatFunc ℂ) (y0 v j) = algebraMap ℂ[X] (RatFunc ℂ) δ * B v j := by
  classical
  obtain ⟨⟨δ, hδm⟩, hδ⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℂ[X]) (Finset.univ.image fun x : n × Fin p => B x.1 x.2)
  refine ⟨δ, nonZeroDivisors.ne_zero hδm, ?_⟩
  have hy0 : ∀ v j, ∃ y : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) y =
      algebraMap ℂ[X] (RatFunc ℂ) δ * B v j := fun v j => by
    obtain ⟨y, hy⟩ := hδ (B v j) (Finset.mem_image_of_mem _ (Finset.mem_univ (v, j)))
    refine ⟨y, ?_⟩
    rw [hy, Algebra.smul_def]
  choose y0 hy0 using hy0
  exact ⟨y0, hy0⟩

theorem exists_compl {p q : ℕ} (hcardn : Fintype.card n = p + q) (σ : Fin p → n)
    (hσ : Function.Injective σ) :
    ∃ J : Fin q → n, Function.Injective J ∧ (∀ v, v ∈ Set.range J ↔ v ∉ Set.range σ) ∧
      (Finset.univ.image J)ᶜ = Finset.univ.image σ := by
  classical
  set T := (Finset.univ.image σ)ᶜ with hTdef
  have hT : T.card = q := by
    rw [hTdef, Finset.card_compl, Finset.card_image_of_injective _ hσ, Finset.card_univ,
      Fintype.card_fin, hcardn]
    omega
  let J : Fin q → n := fun k => (T.equivFin.symm (Fin.cast hT.symm k) : n)
  have hJ : Function.Injective J := fun a b h => by
    have h1 := T.equivFin.symm.injective (Subtype.val_injective h)
    exact Fin.cast_injective _ h1
  have hmemT : ∀ v, v ∈ T ↔ v ∉ Set.range σ := fun v => by
    rw [hTdef, Finset.mem_compl, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Set.mem_range]
  have hcJ : ∀ v, v ∈ Set.range J ↔ v ∉ Set.range σ := fun v => by
    rw [← hmemT]
    constructor
    · rintro ⟨k, rfl⟩; exact (T.equivFin.symm _).2
    · intro hv
      refine ⟨Fin.cast hT (T.equivFin ⟨v, hv⟩), ?_⟩
      show ((T.equivFin.symm (Fin.cast hT.symm (Fin.cast hT (T.equivFin ⟨v, hv⟩)))) : n) = v
      rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  refine ⟨J, hJ, hcJ, ?_⟩
  ext v
  have := hcJ v
  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] at this ⊢
  tauto

/-- the field identity behind the Plücker hypothesis -/
theorem plk_identity {K : Type*} [Field K] (c c1 c2 d A Bx G P XpL ε : K)
    (h5 : XpL = A * Bx) (hk : c * (ε * P) = Bx * G) (hc12 : c * c2 = c1) (hεε : ε * ε = 1) :
    XpL * d * c2 * (ε * G) = c1 * (A * d * P) := by
  linear_combination (d * c2 * ε * G) * h5 - (A * d * c2 * ε) * hk + (A * d * P * ε ^ 2) * hc12
    + (A * d * P * c1) * hεε

end Lemmas

/-- **`SaturatedSection'`, proved** (copy form) -/
theorem saturatedSection' : SaturatedSection' := by
  intro n _ _ p q e B hB L U c hc hplk hp
  classical
  set α := algebraMap ℂ[X] (RatFunc ℂ) with hα
  have hαinj : Function.Injective α := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  obtain ⟨δ, hδ0, y0, hy0⟩ := clear_denom B
  set Lmax := ∑ v, L v with hLmax
  have hLle : ∀ v, L v ≤ Lmax := fun v =>
    Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  let Y1 : Matrix n (Fin p) ℂ[X] := Matrix.of fun v j => X ^ (Lmax - L v) * y0 v j
  have hY1 : ∀ v j, α (Y1 v j) = α (X ^ (Lmax - L v) * δ) * B v j := fun v j => by
    simp only [Y1, Matrix.of_apply]
    rw [map_mul, map_mul, hy0, mul_assoc]
  have hXδ : ∀ v, α (X ^ (Lmax - L v) * δ) ≠ 0 := fun v => by
    rw [map_ne_zero_iff _ hαinj]; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hδ0
  have hInd : Indep Y1 := by
    intro f hf
    have h1 : B *ᵥ (fun j => α (f j)) = 0 := by
      funext v
      have := congrArg α (congrFun hf v)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hY1, Pi.zero_apply,
        map_zero] at this
      have h2 : α (X ^ (Lmax - L v) * δ) * (B *ᵥ fun j => α (f j)) v = 0 := by
        rw [← this]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
      exact (mul_eq_zero.mp h2).resolve_left (hXδ v)
    funext j
    have := congrFun (hB _ h1) j
    exact hαinj (by simpa using this)
  set c1 := c.num
  set c2 := c.denom
  have hc2 : c2 ≠ 0 := RatFunc.denom_ne_zero c
  have hc12 : c * α c2 = α c1 := by
    have := RatFunc.num_div_denom c
    rw [← this, div_mul_cancel₀ _ ((map_ne_zero_iff _ hαinj).mpr hc2)]
  have hc1 : c1 ≠ 0 := RatFunc.num_ne_zero hc
  set D := ∑ v, U v with hD
  have hUle : ∀ v, U v ≤ D := fun v =>
    Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  set s : n → ℕ := fun v => D + L v - U v with hs
  have hcardn : Fintype.card n = p + q := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hH : PlkHyp Y1 s D := by
    refine ⟨X ^ (p * Lmax) * δ ^ p * c2, c1,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hδ0)) hc2, hc1,
      fun σ hσ => ?_⟩
    obtain ⟨J, hJ, hcJ, himg⟩ := exists_compl hcardn σ hσ
    obtain ⟨ε, hε⟩ := plk_eq (K := RatFunc ℂ) e σ J hσ hJ hcJ
    obtain ⟨g, hg, hwin⟩ := hplk J hJ
    rw [himg, Finset.sum_image (fun x _ y _ h => hσ h),
      Finset.sum_image (fun x _ y _ h => hσ h)] at hwin
    set Lσ := ∑ k, L (σ k) with hLσ
    set Uσ := ∑ k, U (σ k) with hUσ
    have hdvd : X ^ Lσ ∣ g := by
      rw [X_pow_dvd_iff]
      intro d hd
      by_contra h0
      have := (hwin d h0).1
      omega
    obtain ⟨g', hg'⟩ := hdvd
    have hεne : ((ε : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    refine ⟨C ((ε : ℤ) : ℂ) * g', ?_, ?_⟩
    · by_cases h0 : g' = 0
      · rw [h0, mul_zero, mul_zero, natDegree_zero]; exact Nat.zero_le _
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero (by simpa using hεne) h0),
        natDegree_X_pow, natDegree_C_mul hεne]
      have hg0 : g ≠ 0 := by rw [hg']; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) h0
      have hgd : g.natDegree = Lσ + g'.natDegree := by
        rw [hg', natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow]
      have hgU := (hwin g.natDegree (leadingCoeff_ne_zero.mpr hg0)).2
      have hsk : ∀ k, ((s (σ k) : ℕ) : ℤ) = D + L (σ k) - U (σ k) := fun k => by
        have := hUle (σ k)
        simp only [hs]
        omega
      have hsσ : ((∑ k, s (σ k) : ℕ) : ℤ) = p * D + Lσ - Uσ := by
        push_cast
        rw [Finset.sum_congr rfl fun k _ => hsk k, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hLσ, hUσ]
        push_cast; ring
      have : ((∑ k, s (σ k) + g'.natDegree : ℕ) : ℤ) ≤ ((p * D : ℕ) : ℤ) := by
        push_cast at hsσ ⊢
        have : (g.natDegree : ℤ) = Lσ + g'.natDegree := by exact_mod_cast hgd
        have : (g.natDegree : ℤ) ≤ Uσ := by exact_mod_cast hgU
        linarith
      exact_mod_cast this
    · apply hαinj
      have hdetY : α (Y1.submatrix σ id).det =
          α (X ^ (∑ a, (Lmax - L (σ a)))) * α δ ^ p * (B.submatrix σ id).det := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
        have : (Y1.submatrix σ id).map α =
            Matrix.of fun a b => α (X ^ (Lmax - L (σ a)) * δ) * B (σ a) b := by
          ext a b; simp only [map_apply, submatrix_apply, id, hY1, of_apply]
        have e1 : (Matrix.of fun a b => α (X ^ (Lmax - L (σ a)) * δ) * B (σ a) b).det =
            (∏ a, α (X ^ (Lmax - L (σ a)) * δ)) * (B.submatrix σ id).det :=
          Matrix.det_mul_column (fun a => α (X ^ (Lmax - L (σ a)) * δ)) (B.submatrix σ id)
        rw [this, e1, ← map_prod, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          map_mul, map_pow, map_pow]
      have hE : X ^ (p * Lmax) = X ^ (∑ a, (Lmax - L (σ a))) * (X ^ Lσ : ℂ[X]) := by
        rw [← pow_add]
        congr 1
        rw [hLσ, ← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hLle (σ a))]
        simp
      have hεε : ((ε : ℤ) : RatFunc ℂ) * ((ε : ℤ) : RatFunc ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      have hk : c * (((ε : ℤ) : RatFunc ℂ) * (B.submatrix σ id).det) = α (X ^ Lσ) * α g' := by
        rw [← hε, hg, hg', map_mul]
      have h5 := congrArg α hE
      rw [map_mul] at h5
      have hCε : α (C ((ε : ℤ) : ℂ)) = ((ε : ℤ) : RatFunc ℂ) := by
        rw [show C ((ε : ℤ) : ℂ) = ((ε : ℤ) : ℂ[X]) by simp, map_intCast]
      rw [map_mul α (X ^ (p * Lmax) * δ ^ p * c2), map_mul α (X ^ (p * Lmax) * δ ^ p),
        map_mul α (X ^ (p * Lmax)), map_mul α (C _), map_pow α δ p, hCε, map_mul α c1, hdetY]
      exact plk_identity c (α c1) (α c2) (α δ ^ p) _ _ _ _ _ _ h5 hk hc12 hεε
  -- the core
  obtain ⟨κ, hκ, z, hcardκ, hli, hdeg, hsp⟩ := core Y1 hInd hH
  obtain ⟨i0⟩ : Nonempty κ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hp hcardκ)
  have hz0 : z i0 ≠ 0 := hli.ne_zero i0
  refine ⟨fun v => X ^ L v * z i0 v, ?_, fun v k hk => ?_, ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, z i0 v ≠ 0 := by
      by_contra h; push Not at h; exact hz0 (funext h)
    exact ⟨v, mul_ne_zero (pow_ne_zero _ X_ne_zero) hv⟩
  · rw [coeff_X_pow_mul'] at hk
    by_cases hLk : L v ≤ k
    · rw [if_pos hLk] at hk
      refine ⟨hLk, ?_⟩
      have hzv : z i0 v ≠ 0 := fun h => hk (by rw [h, coeff_zero])
      have h1 := le_natDegree_of_ne_zero hk
      have h2 := hdeg i0 v
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hzv, natDegree_X_pow] at h2
      have h3 := hUle v
      have h4 : s v = D + L v - U v := rfl
      omega
    · rw [if_neg hLk] at hk; exact absurd rfl hk
  · obtain ⟨β, hβ, f, hf⟩ := hsp i0
    have hβ' : α β ≠ 0 := (map_ne_zero_iff _ hαinj).mpr hβ
    refine ⟨fun j => α (X ^ Lmax) * α δ * α (f j) / α β, ?_⟩
    funext v
    have hv := congrArg α (congrFun hf v)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.mulVec, dotProduct, map_sum,
      hY1] at hv
    have hXL : α (X ^ L v) * α (X ^ (Lmax - L v)) = α (X ^ Lmax) := by
      rw [← map_mul, ← pow_add, Nat.add_sub_cancel' (hLle v)]
    have hz : α (z i0 v) =
        (∑ x, α (X ^ (Lmax - L v)) * α δ * B v x * α (f x)) / α β := by
      rw [eq_div_iff hβ']
      linear_combination hv
    simp only [Matrix.mulVec, dotProduct, map_mul]
    rw [hz, mul_div_assoc', Finset.mul_sum, Finset.sum_div, ← hXL]
    refine Finset.sum_congr rfl fun x _ => by ring

end LibBundle
