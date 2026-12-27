import P.QC.ShortCore2

/-!
# QC/ShortCore3 — the constant kernel `L₀` (Q22)

`short_core`: under the hypotheses of prop:w3-short in abstract form, there is a proper constant subspace
`L₀ ⊂ k^κ`, invariant under every coefficient matrix of `N(T)` (in particular `N(0)` and `N_top`), containing
some `H_t` (`t ∈ S`), and killed by `P₀`. The degree of the Plücker vector is `0` by the eigenvalue
comparison (`hroots` carries the arithmetic `q^{4q₀j₀} = 1 ⇒ j₀ = 0`); the kernel is then given by a
constant Cramer echelon matrix `E`.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.QC

variable {k : Type*} [Field k] [DecidableEq k] [CharZero k] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem pl_rowMat (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (k0 : ℕ) (f : Fin k0 → κ) :
    pl (rowMat q N P0 k0)ᵀ f = (Matrix.of fun (l : Fin k0) r => rws q N P0 l (f r)).det := by
  rw [pl, ← det_transpose]; rfl

theorem two_roots_data {κ' r₁ r₂ : k} {a b : ℕ} (hκ' : κ' ≠ 0) :
    (C κ' * (X - C r₁) ^ a * (X - C r₂) ^ b).leadingCoeff = κ' ∧
    (C κ' * (X - C r₁) ^ a * (X - C r₂) ^ b).natDegree = a + b ∧
    (C κ' * (X - C r₁) ^ a * (X - C r₂) ^ b).eval 0 = κ' * ((-r₁) ^ a * (-r₂) ^ b) := by
  have h1 : (X - C r₁ : k[X]) ^ a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r₁)
  have h2 : (X - C r₂ : k[X]) ^ b ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r₂)
  have hC : (C κ' : k[X]) ≠ 0 := C_ne_zero.2 hκ'
  refine ⟨by simp [leadingCoeff_mul], ?_, by simp [eval_mul]; ring⟩
  rw [natDegree_mul (mul_ne_zero hC h1) h2, natDegree_mul hC h1]
  simp

/-- **the constant kernel** -/
theorem short_core (q : k) (hq : q ≠ 0) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (hP0 : P0 ≠ 0)
    {d J : ℕ} (hP0d : ∀ c, (P0 c).natDegree ≤ d) (hN : ∀ c c', (N c c').natDegree ≤ 2)
    (hJ : Fintype.card κ * (d + 2 * Fintype.card κ) ≤ J)
    (S : Finset k) (hSJ : J < S.card) (H : k → κ → k) (hH0 : ∀ t ∈ S, H t ≠ 0)
    (hH : ∀ t ∈ S, ∀ l < Fintype.card κ, ∑ c, (rws q N P0 l c).eval t * H t c = 0)
    {q₀ : ℕ} (hq₀ : 0 < q₀) {μ : k} (hμ : μ ≠ 0)
    (hN0 : (N.map (evalRingHom 0)) ^ q₀ = 1) (hN2 : (N.map fun p => p.coeff 2) ^ q₀ = μ • 1)
    {κd r₁ r₂ : k} {α β : ℕ} (hκd : κd ≠ 0) (hdet : N.det = C κd * (X - C r₁) ^ α * (X - C r₂) ^ β)
    (hroots : ∀ a b j n : ℕ, a + b = 2 * n → j ≤ J →
      μ ^ n * q ^ (j * q₀) * ((-r₁) ^ a * (-r₂) ^ b) ^ q₀ = 1 → j = 0) :
    ∃ L : Submodule k (κ → k), L ≠ ⊤ ∧ (∀ i, ∀ y ∈ L, (N.map fun p => p.coeff i) *ᵥ y ∈ L) ∧
      (∃ t ∈ S, H t ∈ L) ∧ ∀ y ∈ L, ∑ c, P0 c * C (y c) = 0 := by
  set b := Fintype.card κ
  set ι := algebraMap k[X] (Fr k)
  have hinj : Function.Injective ι := IsFractionRing.injective k[X] (Fr k)
  obtain ⟨k0, hk01, hk0b, hli, hspan⟩ := exists_k0 q N P0 hP0
    (rows_dependent q N P0 hP0d hN hJ S hSJ H hH0 hH)
  set D := pl (rowMat q N P0 k0)ᵀ
  have hnonempty : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  -- degrees of the Plücker coordinates
  have hDdeg : ∀ f, (D f).natDegree ≤ J := by
    intro f
    rw [show D f = _ from pl_rowMat q N P0 k0 f]
    refine (natDegree_det_le_rows _ (fun _ => d + 2 * b) fun l r => ?_).trans ?_
    · refine (rws_deg q N P0 hP0d hN _ _).trans ?_
      have := l.2; omega
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hk0b.le).trans hJ
  obtain ⟨f0, hf0⟩ : ∃ f0, D f0 ≠ 0 := by
    obtain ⟨f, hf⟩ := exists_minor_ne_zero _ hli
    refine ⟨f, fun h => hf ?_⟩
    have : ι (D f) = 0 := by rw [h, map_zero]
    rw [show D f = _ from pl_rowMat q N P0 k0 f, RingHom.map_det] at this
    exact this
  have hD0 : D ≠ 0 := fun h => hf0 (congrFun h f0)
  obtain ⟨g, hg, D', hprim, hgD⟩ := exists_prim D hD0
  have hD'0 : D' ≠ 0 := hprim.ne_zero
  have hDalt : Alt D := pl_alt _
  have hD'alt : Alt D' := alt_cancel hg (by
    rw [show g • D' = D from funext fun f => by rw [hgD, Pi.smul_apply, smul_eq_mul]]; exact hDalt)
  obtain ⟨z, hz⟩ := z_exists q hq N D (plucker_rel q N P0 k0 hk01 hspan) g hg D' hprim hD'0 hgD
  have hzdvd := z_dvd_det q hq N D' hprim hD'alt z hz
  rw [hdet, show (C κd * (X - C r₁) ^ α * (X - C r₂) ^ β) ^ k0 =
    C (κd ^ k0) * (X - C r₁) ^ (α * k0) * (X - C r₂) ^ (β * k0) by rw [C_pow]; ring] at hzdvd
  obtain ⟨κ', hκ', a, a', hzform⟩ := dvd_two_roots (pow_ne_zero _ hκd) hzdvd
  obtain ⟨hlead, hdegz, heval⟩ := two_roots_data (r₁ := r₁) (r₂ := r₂) (a := a) (b := a') hκ'
  rw [← hzform] at hlead hdegz heval
  have hz0 : z ≠ 0 := fun h => by rw [h, leadingCoeff_zero] at hlead; exact hκ' hlead.symm
  have E0 := eigen_zero q N D' hprim hD'alt z hz hq₀ hN0
  obtain ⟨hdeg2, Etop⟩ := eigen_top q hq N hN D' hD'0 hD'alt z hz0 hz hq₀ hμ hN2
  set j0 := Finset.univ.sup fun f => (D' f).natDegree
  -- `j₀ = 0`
  have hj0J : j0 ≤ J := by
    refine Finset.sup_le fun f _ => ?_
    by_cases h : D' f = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · refine le_trans ?_ (hDdeg f)
      rw [hgD, natDegree_mul hg h]; exact Nat.le_add_left _ _
  have hj0 : j0 = 0 := by
    apply hroots a a' j0 k0 (by omega) hj0J
    rw [heval, hlead] at *
    have hF : ((k0.factorial : k)) ^ q₀ ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero k0)
    rw [mul_pow, inv_pow] at Etop
    have hqj : (q ^ j0) ^ q₀ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
    have hκq : κ' ^ q₀ = (k0.factorial : k) ^ q₀ * μ ^ k0 * (q ^ j0) ^ q₀ := by
      field_simp at Etop; linear_combination Etop
    rw [mul_pow, hκq] at E0
    apply mul_left_cancel₀ hF
    rw [pow_mul]
    linear_combination E0
  -- the Plücker vector is constant
  have hconst : ∀ f, D' f = C ((D' f).coeff 0) := fun f =>
    eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hj0 ▸ Finset.le_sup (f := fun f => (D' f).natDegree)
      (Finset.mem_univ f)))
  set D0 : (Fin k0 → κ) → k := fun f => (D' f).coeff 0
  have hD0f0 : D0 f0 ≠ 0 := by
    intro h
    apply hf0
    rw [hgD, hconst f0, show (D' f0).coeff 0 = D0 f0 from rfl, h, C_0, mul_zero]
  set E : Matrix (Fin k0) κ k := Matrix.of fun r c => D0 (Function.update f0 r c) / D0 f0
  set A : Matrix (Fin k0) (Fin k0) k[X] := Matrix.of fun l r => rws q N P0 l (f0 r)
  have hAdet : A.det = D f0 := (pl_rowMat q N P0 k0 f0).symm
  -- Cramer: the rows are `A E`
  have hrowE : ∀ (l : Fin k0) c, rws q N P0 l c = ∑ r, rws q N P0 l (f0 r) * C (E r c) := by
    intro l c
    have hcr := congrFun (mulVec_cramer A (fun l => rws q N P0 l c)) l
    have hcol : ∀ r, cramer A (fun l => rws q N P0 l c) r = D (Function.update f0 r c) := by
      intro r
      rw [cramer_apply, show D (Function.update f0 r c) = _ from pl_rowMat q N P0 k0 _]
      congr 1
      ext l' r'
      simp only [updateCol_apply, A, Matrix.of_apply, Function.update_apply]
      split_ifs <;> rfl
    simp only [mulVec, dotProduct, hcol, Pi.smul_apply, smul_eq_mul, hAdet] at hcr
    simp only [A, Matrix.of_apply] at hcr
    have hDC : ∀ f, D f = g * C (D0 f) := fun f => by rw [hgD f]; exact congrArg (g * ·) (hconst f)
    simp only [hDC] at hcr
    have hcr' : g * ∑ r, rws q N P0 l (f0 r) * C (D0 (Function.update f0 r c)) =
        g * (C (D0 f0) * rws q N P0 l c) := by
      rw [← mul_assoc, ← hcr, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    have := mul_left_cancel₀ hg hcr'
    simp only [E, Matrix.of_apply, div_eq_mul_inv, C_mul]
    have hC : (C (D0 f0) : k[X]) ≠ 0 := C_ne_zero.2 hD0f0
    apply mul_left_cancel₀ hC
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show C (D0 f0) * (rws q N P0 l (f0 r) * (C (D0 (Function.update f0 r c)) * C (D0 f0)⁻¹)) =
      rws q N P0 l (f0 r) * C (D0 (Function.update f0 r c)) * (C (D0 f0) * C (D0 f0)⁻¹) by ring,
      ← C_mul, mul_inv_cancel₀ hD0f0, C_1, mul_one]
  set L : Submodule k (κ → k) := LinearMap.ker E.mulVecLin
  have hmemL : ∀ y, y ∈ L ↔ E *ᵥ y = 0 := fun y => by simp [L]
  have hkill : ∀ (l : Fin k0), ∀ y ∈ L, ∑ c, rws q N P0 l c * C (y c) = 0 := by
    intro l y hy
    have hy' := (hmemL y).1 hy
    rw [Finset.sum_congr rfl fun c _ => by rw [hrowE l c]]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have := congrFun hy' r
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [show ∑ c, rws q N P0 l (f0 r) * C (E r c) * C (y c) = rws q N P0 l (f0 r) * C (∑ c, E r c * y c) by
      rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [C_mul]; ring, this, C_0,
      mul_zero]
  have hkill' : ∀ l ≤ k0, ∀ y ∈ L, ∑ c, rws q N P0 l c * C (y c) = 0 := by
    intro l hl y hy
    rcases lt_or_eq_of_le hl with hlt | heq
    · exact hkill ⟨l, hlt⟩ y hy
    · subst heq
      obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun (Fr k)).1 hspan
      apply hinj
      rw [map_zero, map_sum]
      have : ∀ c, ι (rws q N P0 l c) = ∑ l', γ l' * ι (rws q N P0 l' c) := fun c => by
        have := congrFun hγ c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rv] at this
        exact this.symm
      simp only [map_mul, this, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l' _ => ?_
      have h0 := congrArg ι (hkill l' y hy)
      rw [map_zero, map_sum] at h0
      simp only [map_mul] at h0
      rw [show (∑ c, γ l' * ι (rws q N P0 l' c) * ι (C (y c))) = γ l' * ∑ c, ι (rws q N P0 l' c) * ι (C (y c)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring, h0, mul_zero]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · -- `L ≠ ⊤`
    intro htop
    apply hP0
    have hE : E = 0 := by
      ext r c
      have := (hmemL (Pi.single c 1)).1 (by rw [htop]; trivial)
      have := congrFun this r
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    funext c
    rw [show P0 c = rws q N P0 (⟨0, by omega⟩ : Fin k0) c from rfl, hrowE, hE]
    simp
  · -- invariance under the coefficient matrices
    intro i y hy
    rw [hmemL]
    set w : κ → k[X] := fun c' => ∑ c, N c' c * C (y c)
    have hshift : ∀ l : Fin k0, ∑ c', sub q (rws q N P0 l c') * w c' = 0 := by
      intro l
      have := hkill' (l + 1) (by have := l.2; omega) y hy
      simp only [rws_succ, Finset.sum_mul] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [w, Finset.mul_sum, mul_assoc]
    have hu : (A.map (sub q)) *ᵥ (fun r => ∑ c', C (E r c') * w c') = 0 := by
      funext l
      have := hshift l
      rw [Finset.sum_congr rfl fun c' _ => by rw [hrowE l c']] at this
      simp only [map_sum, map_mul, Finset.sum_mul] at this
      rw [Finset.sum_comm] at this
      simp only [mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Pi.zero_apply, Finset.mul_sum]
      rw [← this]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [show sub q (C (E r c')) = C (E r c') by simp [sub_apply]]
      ring
    have hdetA : (A.map (sub q)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hAdet]
      exact fun h => hf0 (sub_injective hq (by rw [h, map_zero]))
    have hu0 := eq_zero_of_mulVec_eq_zero hdetA hu
    funext r
    have := congrArg (fun p => p.coeff i) (congrFun hu0 r)
    simp only [Pi.zero_apply, coeff_zero, finsetSum_coeff, coeff_C_mul, w] at this
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coeff_mul_C]
  · -- a point of `S`
    obtain ⟨t, ht, hte⟩ : ∃ t ∈ S, (D f0).eval t ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hf0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S hc (by have := hDdeg f0; omega))
    refine ⟨t, ht, (hmemL _).2 ?_⟩
    have hdetAt : (A.map (evalRingHom t)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hAdet]; exact hte
    apply eq_zero_of_mulVec_eq_zero hdetAt
    funext l
    have := hH t ht l (by have := l.2; omega)
    rw [Finset.sum_congr rfl fun c _ => by rw [hrowE l c]] at this
    simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul] at this
    rw [Finset.sum_comm] at this
    simp only [mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Pi.zero_apply, coe_evalRingHom,
      Finset.mul_sum]
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · -- `P₀` kills `L`
    intro y hy
    exact hkill ⟨0, by omega⟩ y hy

end Circle.QC
