import P.QC.ShortCore3

/-!
# QF2/ShortCoreE — `short_core` for a recurrence matrix of degree `≤ e`

Copy of `QC/ShortCore`, `QC/ShortCore2`, `QC/ShortCore3` (prop:w3-short, "A recurrent kernel", "The kernel is
constant") with the degree bound `2` of `N(T)` replaced by a parameter `e` (the source's proof of `lem:w3-inj`
runs the argument with `𝖬 = Sym^b M`, entries of degree `≤ b`).
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.QF2

open Circle.QC

variable {k : Type*} [Field k] [DecidableEq k] {κ : Type*} [Fintype κ] [DecidableEq κ] {dg : ℕ}

theorem rws_degE (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) {d : ℕ} (hP0 : ∀ c, (P0 c).natDegree ≤ d)
    (hN : ∀ c c', (N c c').natDegree ≤ dg) : ∀ l c, (rws q N P0 l c).natDegree ≤ d + dg * l := by
  intro l
  induction l with
  | zero => exact hP0
  | succ l ih =>
    intro c
    rw [rws_succ]
    refine natDegree_sum_le_of_forall_le _ _ fun c' _ => natDegree_mul_le.trans ?_
    have := (natDegree_sub_le q _).trans (ih c')
    have := hN c' c
    rw [Nat.mul_succ]
    omega

/-- **the first `b` rows are dependent** -/
theorem rows_dependentE (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) {d J : ℕ}
    (hP0d : ∀ c, (P0 c).natDegree ≤ d) (hN : ∀ c c', (N c c').natDegree ≤ dg)
    (hJ : Fintype.card κ * (d + dg * Fintype.card κ) ≤ J)
    (S : Finset k) (hSJ : J < S.card) (H : k → κ → k) (hH0 : ∀ t ∈ S, H t ≠ 0)
    (hH : ∀ t ∈ S, ∀ l < Fintype.card κ, ∑ c, (rws q N P0 l c).eval t * H t c = 0) :
    ¬ LinearIndependent (Fr k) (fun l : Fin (Fintype.card κ) => rv q N P0 l) := by
  set b := Fintype.card κ
  set e := Fintype.equivFin κ
  set M : Matrix κ κ k[X] := Matrix.of fun c' c => rws q N P0 (e c') c
  have hdeg : M.det.natDegree ≤ J := by
    refine (natDegree_det_le_rows M (fun _ => d + dg * b) fun c' c => ?_).trans ?_
    · refine (rws_degE q N P0 hP0d hN _ c).trans ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_left dg (e c').2.le) d
    · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; exact hJ
  have hM : M.det = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun t ht => ?_) (by omega)
    rw [← coe_evalRingHom, RingHom.map_det]
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨H t, hH0 t ht, funext fun c' => ?_⟩
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
      coe_evalRingHom, Pi.zero_apply]
    exact hH t ht _ (e c').2
  intro hli
  have hMF : (M.map (algebraMap k[X] (Fr k))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hM, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hMF
  have := Fintype.linearIndependent_iff.1 hli (fun l => v (e.symm l)) (by
    funext c
    have := congrFun hv c
    simp only [vecMul, dotProduct, Matrix.map_apply, M, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rv, Pi.zero_apply]
    rw [← this]
    exact Fintype.sum_equiv e.symm _ _ fun l => by simp)
  exact hv0 (funext fun c => by simpa using this (e c))


variable [CharZero k]

/-- **the eigenvalue at `∞`**: `deg z = 2k₀`, and `z_top q^{−j₀}` is an eigenvalue of `Λ^{k₀}N_topᵀ` -/
theorem eigen_topE (q : k) (hq : q ≠ 0) {n : ℕ} (N : Matrix κ κ k[X]) (hN : ∀ c c', (N c c').natDegree ≤ dg)
    (D' : (Fin n → κ) → k[X]) (hD' : D' ≠ 0) (halt : Alt D') (z : k[X]) (hz0 : z ≠ 0)
    (hz : cmp n Nᵀ *ᵥ (fun f => sub q (D' f)) = z • D')
    {q₀ : ℕ} (hq₀ : 0 < q₀) {μ : k} (hμ : μ ≠ 0) (hN2 : (N.map fun p => p.coeff dg) ^ q₀ = μ • 1) :
    z.natDegree = dg * n ∧
      (z.leadingCoeff * (q ^ (Finset.univ.sup fun f => (D' f).natDegree))⁻¹) ^ q₀ =
        (n.factorial : k) ^ q₀ * μ ^ n := by
  set j0 := Finset.univ.sup fun f => (D' f).natDegree
  set N2 := N.map fun p => p.coeff dg
  set Dt : (Fin n → κ) → k := fun f => (D' f).coeff j0
  have hdegD : ∀ f, (D' f).natDegree ≤ j0 := fun f =>
    Finset.le_sup (f := fun f => (D' f).natDegree) (Finset.mem_univ f)
  have hDt0 : Dt ≠ 0 := by
    obtain ⟨f1, hf1⟩ : ∃ f1, D' f1 ≠ 0 := by
      by_contra hc; push Not at hc; exact hD' (funext hc)
    obtain ⟨f, -, hf⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨f1, Finset.mem_univ _⟩
      (fun f => (D' f).natDegree)
    have hf' : j0 = (D' f).natDegree := hf
    intro h0
    by_cases hDf : D' f = 0
    · have hj : j0 = 0 := by rw [hf', hDf, natDegree_zero]
      have h1 := hdegD f1
      rw [hj] at h1
      have h2 : (D' f1).coeff j0 = 0 := congrFun h0 f1
      rw [hj] at h2
      have : (D' f1).leadingCoeff = 0 := by
        rw [leadingCoeff, show (D' f1).natDegree = 0 by omega]; exact h2
      exact hf1 (leadingCoeff_eq_zero.1 this)
    · have h2 : (D' f).coeff j0 = 0 := congrFun h0 f
      rw [hf'] at h2
      exact hDf (leadingCoeff_eq_zero.1 h2)
  have hDtalt : Alt Dt := alt_addHom (lcoeff k j0).toAddMonoidHom halt
  have hcmp : ∀ f h, (cmp n Nᵀ f h).natDegree ≤ dg * n ∧ (cmp n Nᵀ f h).coeff (dg * n) = cmp n N2ᵀ f h := by
    intro f h
    have := coeff_det_of_natDegree_le_g (Nᵀ.submatrix f h) (fun _ => dg) (fun i j => hN (h j) (f i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [mul_comm] at this
    exact ⟨this.2, this.1⟩
  -- the two sides at their top degrees
  set w := cmp n N2ᵀ *ᵥ Dt
  have hL : ∀ f, ((cmp n Nᵀ *ᵥ fun f => sub q (D' f)) f).natDegree ≤ dg * n + j0 ∧
      ((cmp n Nᵀ *ᵥ fun f => sub q (D' f)) f).coeff (dg * n + j0) = q ^ j0 * w f := by
    intro f
    simp only [mulVec, dotProduct]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun h _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hcmp f h).1 ((natDegree_sub_le q _).trans (hdegD h))), ?_⟩
    rw [finsetSum_coeff]
    simp only [w, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [coeff_mul_of_natDegree_le_g (hcmp f h).1 ((natDegree_sub_le q _).trans (hdegD h)), (hcmp f h).2,
      QC.coeff_sub]
    ring
  have hR : ∀ f, (z * D' f).natDegree ≤ z.natDegree + j0 ∧
      (z * D' f).coeff (z.natDegree + j0) = z.leadingCoeff * Dt f := fun f =>
    ⟨natDegree_mul_le.trans (Nat.add_le_add le_rfl (hdegD f)),
      coeff_mul_of_natDegree_le_g le_rfl (hdegD f)⟩
  have hLR : ∀ f, (cmp n Nᵀ *ᵥ fun f => sub q (D' f)) f = z * D' f := fun f => by
    rw [hz, Pi.smul_apply, smul_eq_mul]
  have hdetN2 : N2.det ≠ 0 := by
    intro h
    have := congrArg det hN2
    rw [det_pow, h, zero_pow hq₀.ne', det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hμ this.symm
  have hw0 : w ≠ 0 := by
    intro h
    have := cmp_adj_mulVec N2 hDtalt
    rw [show cmp n N2ᵀ *ᵥ Dt = w from rfl, h, mulVec_zero] at this
    have hc : ((n.factorial : k) * N2.det ^ n * n.factorial) ≠ 0 := by
      have := Nat.factorial_ne_zero n
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast this) (pow_ne_zero _ hdetN2)) (by exact_mod_cast this)
    exact hDt0 ((smul_eq_zero.1 this.symm).resolve_left hc)
  have hdeg : z.natDegree = dg * n := by
    rcases lt_trichotomy z.natDegree (dg * n) with hlt | heq | hgt
    · exfalso
      obtain ⟨f, hf⟩ : ∃ f, w f ≠ 0 := by by_contra hc; push Not at hc; exact hw0 (funext hc)
      have h1 := (hL f).2
      rw [hLR, coeff_eq_zero_of_natDegree_lt (by have := (hR f).1; omega)] at h1
      exact mul_ne_zero (pow_ne_zero _ hq) hf h1.symm
    · exact heq
    · exfalso
      obtain ⟨f, hf⟩ : ∃ f, Dt f ≠ 0 := by by_contra hc; push Not at hc; exact hDt0 (funext hc)
      have h1 := (hR f).2
      rw [← hLR, coeff_eq_zero_of_natDegree_lt (by have := (hL f).1; omega)] at h1
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hz0) hf h1.symm
  refine ⟨hdeg, ?_⟩
  have heig : cmp n N2ᵀ *ᵥ Dt = (z.leadingCoeff * (q ^ j0)⁻¹) • Dt := by
    funext f
    have h1 := (hL f).2
    rw [hLR, ← hdeg, (hR f).2] at h1
    rw [Pi.smul_apply, smul_eq_mul, show (cmp n N2ᵀ *ᵥ Dt) f = w f from rfl]
    field_simp
    rw [h1]; ring
  exact cmp_eigen N2ᵀ hDtalt hDt0 heig hq₀ (by rw [← transpose_pow, hN2, transpose_smul, transpose_one])

/-- **the constant kernel** -/
theorem short_coreE (q : k) (hq : q ≠ 0) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (hP0 : P0 ≠ 0)
    {d J : ℕ} (hP0d : ∀ c, (P0 c).natDegree ≤ d) (hN : ∀ c c', (N c c').natDegree ≤ dg)
    (hJ : Fintype.card κ * (d + dg * Fintype.card κ) ≤ J)
    (S : Finset k) (hSJ : J < S.card) (H : k → κ → k) (hH0 : ∀ t ∈ S, H t ≠ 0)
    (hH : ∀ t ∈ S, ∀ l < Fintype.card κ, ∑ c, (rws q N P0 l c).eval t * H t c = 0)
    {q₀ : ℕ} (hq₀ : 0 < q₀) {μ : k} (hμ : μ ≠ 0)
    (hN0 : (N.map (evalRingHom 0)) ^ q₀ = 1) (hN2 : (N.map fun p => p.coeff dg) ^ q₀ = μ • 1)
    {κd r₁ r₂ : k} {α β : ℕ} (hκd : κd ≠ 0) (hdet : N.det = C κd * (X - C r₁) ^ α * (X - C r₂) ^ β)
    (hroots : ∀ a b j n : ℕ, a + b = dg * n → j ≤ J →
      μ ^ n * q ^ (j * q₀) * ((-r₁) ^ a * (-r₂) ^ b) ^ q₀ = 1 → j = 0) :
    ∃ L : Submodule k (κ → k), L ≠ ⊤ ∧ (∀ i, ∀ y ∈ L, (N.map fun p => p.coeff i) *ᵥ y ∈ L) ∧
      (∃ t ∈ S, H t ∈ L) ∧ ∀ y ∈ L, ∑ c, P0 c * C (y c) = 0 := by
  set b := Fintype.card κ
  set ι := algebraMap k[X] (Fr k)
  have hinj : Function.Injective ι := IsFractionRing.injective k[X] (Fr k)
  obtain ⟨k0, hk01, hk0b, hli, hspan⟩ := exists_k0 q N P0 hP0
    (rows_dependentE q N P0 hP0d hN hJ S hSJ H hH0 hH)
  set D := pl (rowMat q N P0 k0)ᵀ
  have hnonempty : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  -- degrees of the Plücker coordinates
  have hDdeg : ∀ f, (D f).natDegree ≤ J := by
    intro f
    rw [show D f = _ from pl_rowMat q N P0 k0 f]
    refine (natDegree_det_le_rows _ (fun _ => d + dg * b) fun l r => ?_).trans ?_
    · refine (rws_degE q N P0 hP0d hN _ _).trans ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_left dg (l.2.trans hk0b).le) d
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
  obtain ⟨hdeg2, Etop⟩ := eigen_topE q hq N hN D' hD'0 hD'alt z hz0 hz hq₀ hμ hN2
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
      rw [show sub q (C (E r c')) = C (E r c') by simp [QC.sub_apply]]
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
      push Not at hc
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

end Circle.QF2
