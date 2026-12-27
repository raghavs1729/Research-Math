import P.LibBundle.Window

/-!
# LibBundle/Bundle — the quarter's library fact `BundleSections`, proved

`BundleSections` is a copy (same body, with the copied window definitions) of `QB.BundleSections`;
`P/LibBundle/BundleQB.lean` transfers it to the original by `rfl`-level unfolding.

Proof. Let `Σ_τ = ε_τ Σ_{im τ}` be the signed Plücker coordinates on injective row maps
`τ : Fin p → ι`; on `ℂ^×` they are `t^{lo_τ} wp_τ(t)` with polynomials `wp_τ`. Fix `τ₀` with
`Σ_{τ₀} ≢ 0`. By Cramer's rule, at generic `t` the matrix `B(t) adj(B(t)_{τ₀})` (columns in `ker A(t)`)
has entries `Σ_{τ₀[k ↦ v]}(t)`, i.e. `t^{…} Ỹ_{vk}(t)` with the polynomial matrix
`Ỹ_{vk} = wp_{τ₀[k ↦ v]}`. Then: `Ỹ_{τ₀} = wp_{τ₀} · 1` (independent columns), `Â Ỹ = 0` for the
polynomial form `Â` of `A`, and `det Ỹ_σ = wp_{τ₀}^{p−1} wp_σ` (Plücker hypothesis of the core with the
weights `hi − lo`). The core (`LibBundle.core`) gives `p` independent polynomial sections of the window
degrees in the span of `Ỹ`, which are window tuples in the kernel (`card_le_winKer`).
-/

open Polynomial Matrix

noncomputable section

namespace LibBundle

/-- copy of `QB.BundleSections` (with the copied window definitions) -/
def BundleSections : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ) (lo hi : ι → ℤ) (p : ℕ)
    (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) (Sig : Finset ι → ℂ → ℂ),
    (∃ a b : ℤ, ∀ i j, LaurentOn (fun t => A t i j) a b) →
    (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → Module.finrank ℂ (LinearMap.ker (A t).mulVecLin) = p) →
    (∀ I, I.card = p → LaurentOn (Sig I) (∑ i ∈ I, lo i) (∑ i ∈ I, hi i)) →
    (∃ I t, I.card = p ∧ t ≠ 0 ∧ Sig I t ≠ 0) →
    (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → ∃ B : Matrix ι (Fin p) ℂ,
      (∀ k, A t *ᵥ (fun i => B i k) = 0) ∧
      ∀ I (hI : I.card = p), Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det) →
    p ≤ Module.finrank ℂ (winKer A lo hi)

theorem poly_eq_zero_of_generic (q : ℂ[X]) (S : Finset ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → t ∉ S → q.eval t = 0) : q = 0 := by
  classical
  apply eq_zero_of_infinite_isRoot
  have hfin : (↑(insert 0 S) : Set ℂ).Finite := Finset.finite_toSet _
  refine hfin.infinite_compl.mono fun t ht => ?_
  simp only [Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
    not_or] at ht
  exact h t ht.1 ht.2

theorem prod_zpow' {t : ℂ} (ht : t ≠ 0) {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ a ∈ s, t ^ f a = t ^ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}

theorem perm_sign (ord : ∀ I : Finset ι, I.card = p → Fin p ≃ I) (τ : Fin p → ι)
    (hτ : Function.Injective τ) (hI : (Finset.univ.image τ).card = p) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ M : Matrix ι (Fin p) ℂ, (M.submatrix τ id).det =
      ε * (Matrix.of fun a b => M (ord _ hI a) b).det := by
  classical
  set e := ord _ hI
  let f : Fin p → (Finset.univ.image τ) := fun a => ⟨τ a, Finset.mem_image_of_mem τ (Finset.mem_univ a)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => hτ (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a, rfl⟩
  let π : Equiv.Perm (Fin p) := (Equiv.ofBijective f hf).trans e.symm
  have hπ : ∀ a, (e (π a) : ι) = τ a := fun a => by simp [π, f]
  refine ⟨((Equiv.Perm.sign π : ℤ) : ℂ), ?_, fun M => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  · have : M.submatrix τ id = (Matrix.of fun a b => M (e a) b).submatrix π id := by
      ext a b; simp [hπ]
    rw [this, Matrix.det_permute]

theorem det_update_eq (M : Matrix ι (Fin p) ℂ) (τ₀ : Fin p → ι) (k : Fin p) (v : ι) :
    (M.submatrix (Function.update τ₀ k v) id).det = (M * adjugate (M.submatrix τ₀ id)) v k := by
  have h1 : M.submatrix (Function.update τ₀ k v) id = (M.submatrix τ₀ id).updateRow k (M v) := by
    ext a b
    by_cases h : a = k
    · subst h; simp
    · simp [Function.update_of_ne h, Matrix.updateRow_ne h]
  rw [h1, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]

theorem sum_update (f : ι → ℤ) (τ₀ : Fin p → ι) (k : Fin p) (v : ι) :
    ∑ a, f (Function.update τ₀ k v a) = ∑ a, f (τ₀ a) - f (τ₀ k) + f v := by
  have : (fun a => f (Function.update τ₀ k v a)) = Function.update (fun a => f (τ₀ a)) k (f v) := by
    funext a
    by_cases h : a = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [this, Finset.sum_update_of_mem (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun a => f (τ₀ a)) (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
  ring

/-- **`BundleSections`, proved** (copy form) -/
theorem bundleSections : BundleSections := by
  intro ι _ _ A lo hi p ord Sig hA _hK hS hne hB
  classical
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; exact Nat.zero_le _
  obtain ⟨a, b, hAl⟩ := hA
  choose Ap hAp _ using fun i j => laurent_poly (hAl i j)
  choose P hP hPdeg using fun (I : Finset ι) (hI : I.card = p) => laurent_poly (hS I hI)
  have hcard : ∀ τ : Fin p → ι, Function.Injective τ → (Finset.univ.image τ).card = p :=
    fun τ hτ => by rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  choose ε hε0 hε using fun (τ : Fin p → ι) (hτ : Function.Injective τ) =>
    perm_sign ord τ hτ (hcard τ hτ)
  set lo' : (Fin p → ι) → ℤ := fun τ => ∑ k, lo (τ k) with hlo'
  set hi' : (Fin p → ι) → ℤ := fun τ => ∑ k, hi (τ k) with hhi'
  let wp : (Fin p → ι) → ℂ[X] := fun τ =>
    if hτ : Function.Injective τ then C (ε τ hτ) * P _ (hcard τ hτ) else 0
  have hsum_img : ∀ (f : ι → ℤ) (τ : Fin p → ι), Function.Injective τ →
      ∑ i ∈ Finset.univ.image τ, f i = ∑ k, f (τ k) :=
    fun f τ hτ => Finset.sum_image (fun x _ y _ h => hτ h)
  have hwpdeg : ∀ τ, wp τ ≠ 0 → ((wp τ).natDegree : ℤ) ≤ hi' τ - lo' τ := by
    intro τ hne
    by_cases hτ : Function.Injective τ
    · have hw : wp τ = C (ε τ hτ) * P _ (hcard τ hτ) := dif_pos hτ
      rw [hw] at hne ⊢
      have hP0 : P _ (hcard τ hτ) ≠ 0 := fun h => hne (by rw [h, mul_zero])
      rw [natDegree_C_mul (hε0 τ hτ)]
      have := hPdeg _ (hcard τ hτ) hP0
      rw [hsum_img _ _ hτ, hsum_img _ _ hτ] at this
      exact this
    · exact absurd (dif_neg hτ) hne
  obtain ⟨S, hSB⟩ := hB
  have hgen : ∀ t : ℂ, t ≠ 0 → t ∉ S → ∃ B : Matrix ι (Fin p) ℂ, A t * B = 0 ∧
      (∀ τ, (B.submatrix τ id).det = t ^ lo' τ * (wp τ).eval t) ∧
      (∀ I (hI : I.card = p), Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det) := by
    intro t ht htS
    obtain ⟨B, hBk, hBS⟩ := hSB t ht htS
    refine ⟨B, ?_, fun τ => ?_, hBS⟩
    · ext i k
      have := congrFun (hBk k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    · by_cases hτ : Function.Injective τ
      · rw [hε τ hτ B, ← hBS _ (hcard τ hτ), hP _ (hcard τ hτ) t ht, hsum_img _ _ hτ]
        simp only [wp, dif_pos hτ, eval_mul, eval_C]
        ring
      · simp only [wp, dif_neg hτ, eval_zero, mul_zero]
        simp only [Function.Injective, not_forall] at hτ
        obtain ⟨x, y, hxy, hne⟩ := hτ
        exact Matrix.det_zero_of_row_eq hne (by funext j; simp [hxy])
  obtain ⟨I0, t0, hI0, ht0, hsig0⟩ := hne
  set τ₀ : Fin p → ι := fun a => (ord I0 hI0 a : ι) with hτ₀
  have hP0 : P I0 hI0 ≠ 0 := by
    intro h; apply hsig0; rw [hP I0 hI0 t0 ht0, h, eval_zero, mul_zero]
  have hw0 : wp τ₀ ≠ 0 := by
    intro h
    apply hP0
    refine poly_eq_zero_of_generic _ S fun t ht htS => ?_
    obtain ⟨B, -, hdet, hBS⟩ := hgen t ht htS
    have h1 := hdet τ₀
    rw [h, eval_zero, mul_zero] at h1
    have h2 : Sig I0 t = 0 := by rw [hBS I0 hI0]; exact h1
    rw [hP I0 hI0 t ht] at h2
    exact (mul_eq_zero.mp h2).resolve_left (zpow_ne_zero _ ht)
  -- the polynomial kernel basis
  let Yt : Matrix ι (Fin p) ℂ[X] := Matrix.of fun v k => wp (Function.update τ₀ k v)
  have hYrow : ∀ l k, Yt (τ₀ l) k = if l = k then wp τ₀ else 0 := by
    intro l k
    simp only [Yt, Matrix.of_apply]
    by_cases hlk : l = k
    · subst hlk; rw [if_pos rfl, Function.update_eq_self]
    · rw [if_neg hlk]
      have hni : ¬ Function.Injective (Function.update τ₀ k (τ₀ l)) := fun hinj =>
        hlk (hinj (by rw [Function.update_of_ne hlk, Function.update_self]))
      simp only [wp, dif_neg hni]
  have hInd : Indep Yt := by
    intro f hf
    funext l
    have := congrFun hf (τ₀ l)
    simp only [Matrix.mulVec, dotProduct, hYrow, Pi.zero_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.mp this).resolve_left hw0
  have hYgen : ∀ t : ℂ, t ≠ 0 → ∀ B : Matrix ι (Fin p) ℂ,
      (∀ τ, (B.submatrix τ id).det = t ^ lo' τ * (wp τ).eval t) → ∀ v k,
      (B * adjugate (B.submatrix τ₀ id)) v k =
        t ^ (lo' τ₀ - lo (τ₀ k)) * (t ^ lo v * (Yt v k).eval t) := by
    intro t ht B hdet v k
    rw [← det_update_eq, hdet]
    have : lo' (Function.update τ₀ k v) = lo' τ₀ - lo (τ₀ k) + lo v := sum_update lo τ₀ k v
    rw [this, zpow_add₀ ht]
    simp only [Yt, Matrix.of_apply]
    ring
  -- the polynomial form of `A`
  set m : ℤ := -∑ v, |lo v| with hm
  have hm' : ∀ v, 0 ≤ lo v - m := fun v => by
    have h1 := Finset.single_le_sum (f := fun v => |lo v|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ v)
    have h2 := neg_abs_le (lo v)
    rw [hm]; linarith
  let Ah : Matrix ι ι ℂ[X] := Matrix.of fun i v => Ap i v * X ^ (lo v - m).toNat
  have hAh : ∀ t : ℂ, t ≠ 0 → ∀ i v, A t i v * t ^ lo v = t ^ (a + m) * (Ah i v).eval t := by
    intro t ht i v
    rw [hAp i v t ht]
    simp only [Ah, Matrix.of_apply, eval_mul, eval_pow, eval_X]
    rw [← zpow_natCast, Int.toNat_of_nonneg (hm' v)]
    have h : t ^ (a + m) * t ^ (lo v - m) = t ^ a * t ^ lo v := by
      rw [← zpow_add₀ ht, ← zpow_add₀ ht]; ring_nf
    linear_combination (-(eval t (Ap i v))) * h
  have hAY : Ah * Yt = 0 := by
    refine Matrix.ext fun i k => ?_
    rw [Matrix.zero_apply]
    refine poly_eq_zero_of_generic _ S fun t ht htS => ?_
    obtain ⟨B, hAB, hdet, -⟩ := hgen t ht htS
    have h0 : (A t * (B * adjugate (B.submatrix τ₀ id))) i k = 0 := by
      rw [← Matrix.mul_assoc, hAB, Matrix.zero_mul, Matrix.zero_apply]
    rw [Matrix.mul_apply] at h0
    simp_rw [hYgen t ht B hdet] at h0
    have h3 : ((Ah * Yt) i k).eval t * (t ^ (a + m) * t ^ (lo' τ₀ - lo (τ₀ k))) = 0 := by
      rw [Matrix.mul_apply, eval_finsetSum, Finset.sum_mul, ← h0]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [eval_mul]
      have := hAh t ht i v
      linear_combination (-(eval t (Yt v k) * t ^ (lo' τ₀ - lo (τ₀ k)))) * this
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ ht))
  have hminor : ∀ σ : Fin p → ι, (Yt.submatrix σ id).det = wp τ₀ ^ (p - 1) * wp σ := by
    intro σ
    refine sub_eq_zero.mp (poly_eq_zero_of_generic _ S fun t ht htS => ?_)
    obtain ⟨B, -, hdet, -⟩ := hgen t ht htS
    rw [eval_sub, sub_eq_zero]
    have h1 : ((B * adjugate (B.submatrix τ₀ id)).submatrix σ id).det =
        t ^ lo' σ * (wp σ).eval t * (t ^ lo' τ₀ * (wp τ₀).eval t) ^ (p - 1) := by
      rw [Matrix.submatrix_mul _ _ σ id id Function.bijective_id, Matrix.submatrix_id_id, det_mul,
        det_adjugate, Fintype.card_fin, hdet, hdet]
    have h2 : ((B * adjugate (B.submatrix τ₀ id)).submatrix σ id).det =
        t ^ lo' σ * (∏ k, t ^ (lo' τ₀ - lo (τ₀ k))) * ((Yt.submatrix σ id).det).eval t := by
      set M' := (Yt.submatrix σ id).map (eval t) with hM'
      have : (B * adjugate (B.submatrix τ₀ id)).submatrix σ id = Matrix.of fun x k =>
          t ^ lo (σ x) * (t ^ (lo' τ₀ - lo (τ₀ k)) * M' x k) := by
        ext x k
        simp only [submatrix_apply, hYgen t ht B hdet, of_apply, hM', map_apply, id]
        ring
      have e1 : (Matrix.of fun x k => t ^ lo (σ x) * (t ^ (lo' τ₀ - lo (τ₀ k)) * M' x k)).det =
          (∏ x, t ^ lo (σ x)) * (Matrix.of fun x k => t ^ (lo' τ₀ - lo (τ₀ k)) * M' x k).det :=
        Matrix.det_mul_column (fun x => t ^ lo (σ x)) (Matrix.of fun x k => t ^ (lo' τ₀ - lo (τ₀ k)) * M' x k)
      have e2 : (Matrix.of fun x k => t ^ (lo' τ₀ - lo (τ₀ k)) * M' x k).det =
          (∏ k, t ^ (lo' τ₀ - lo (τ₀ k))) * M'.det :=
        Matrix.det_mul_row (fun k => t ^ (lo' τ₀ - lo (τ₀ k))) M'
      have e3 : M'.det = ((Yt.submatrix σ id).det).eval t := by
        rw [hM', ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
      rw [this, e1, e2, e3, prod_zpow' ht]
      simp only [hlo']
      ring
    have h3 : ∏ k, t ^ (lo' τ₀ - lo (τ₀ k)) = (t ^ lo' τ₀) ^ (p - 1) := by
      rw [prod_zpow' ht, ← zpow_natCast, ← _root_.zpow_mul]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hp, nsmul_eq_mul]
      simp only [hlo', Nat.cast_one]
      ring
    rw [h3] at h2
    have h4 := h1.symm.trans h2
    have hne : t ^ lo' σ * (t ^ lo' τ₀) ^ (p - 1) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ ht) (pow_ne_zero _ (zpow_ne_zero _ ht))
    apply mul_left_cancel₀ hne
    rw [eval_mul, eval_pow]
    linear_combination -h4 + 0 * (mul_pow (t ^ lo' τ₀) ((wp τ₀).eval t) (p - 1))
  -- weights and the core
  set D : ℕ := ∑ v, (hi v - lo v).toNat with hD
  have hDle : ∀ v, hi v - lo v ≤ (D : ℤ) := fun v => by
    have h1 := Finset.single_le_sum (f := fun v => (hi v - lo v).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
    have h2 := Int.self_le_toNat (hi v - lo v)
    rw [hD]; omega
  set s : ι → ℕ := fun v => ((D : ℤ) - (hi v - lo v)).toNat with hs
  have hs' : ∀ v, (s v : ℤ) = D - (hi v - lo v) := fun v =>
    Int.toNat_of_nonneg (by linarith [hDle v])
  have hH : PlkHyp Yt s D := by
    refine ⟨wp τ₀ ^ (p - 1), 1, pow_ne_zero _ hw0, one_ne_zero, fun σ hσ =>
      ⟨wp σ, ?_, by rw [hminor, one_mul]⟩⟩
    by_cases h0 : wp σ = 0
    · rw [h0, mul_zero, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow]
      have h1 := hwpdeg σ h0
      have h2 : ((∑ k, s (σ k) : ℕ) : ℤ) = p * D - (hi' σ - lo' σ) := by
        push_cast
        simp only [hs', hhi', hlo', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have : ((∑ k, s (σ k) + (wp σ).natDegree : ℕ) : ℤ) ≤ ((p * D : ℕ) : ℤ) := by
        push_cast at h2 ⊢; linarith
      exact_mod_cast this
  obtain ⟨κ, hκ, z, hcardκ, hli, hdeg, hsp⟩ := core Yt hInd hH
  refine hcardκ.trans (card_le_winKer A lo hi z hli (fun i => ?_) (fun i t ht => ?_))
  · intro v k hk
    have h1 := hdeg i v
    rw [← coeff_X_pow_mul (z i v) (s v) k]
    apply coeff_eq_zero_of_natDegree_lt
    have := hs' v
    omega
  · obtain ⟨α, hα, f, hf⟩ := hsp i
    have hAz : Ah *ᵥ z i = 0 := by
      have : α • (Ah *ᵥ z i) = 0 := by
        rw [← Matrix.mulVec_smul, hf, Matrix.mulVec_mulVec, hAY, Matrix.zero_mulVec]
      exact (smul_eq_zero.mp this).resolve_left hα
    funext j
    have h0 := congrArg (eval t) (congrFun hAz j)
    simp only [Matrix.mulVec, dotProduct, eval_finsetSum, eval_mul, Pi.zero_apply,
      eval_zero] at h0 ⊢
    have : ∑ v, A t j v * (t ^ lo v * (z i v).eval t) =
        t ^ (a + m) * ∑ v, (Ah j v).eval t * (z i v).eval t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_assoc, hAh t ht j v]
      ring
    rw [this, h0, mul_zero]

end LibBundle
