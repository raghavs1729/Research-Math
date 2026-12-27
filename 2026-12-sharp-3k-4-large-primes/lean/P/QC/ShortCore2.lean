import P.QC.ShortCore

/-!
# QC/ShortCore2 — the kernel is constant (Q22, "The kernel is constant")

With `D = g · D'`, `D'` primitive: `Λ^{k₀}Nᵀ D'(qT) = z(T) D'(T)` for a polynomial `z` (`z_exists`), `z` divides
`det N^{k₀}` (`z_dvd_det`), `z(0)` is an eigenvalue of `Λ^{k₀}N(0)ᵀ` (`eigen_zero`), and comparing top
coefficients `deg z = 2k₀` and `z_top q^{−j₀}` is an eigenvalue of `Λ^{k₀}N_topᵀ` (`eigen_top`), `j₀ = deg D'`.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.QC

theorem alt_addHom {R S : Type*} [CommRing R] [CommRing S] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : R →+ S) {n : ℕ} {v : (Fin n → κ) → R} (hv : Alt v) : Alt (fun f => φ (v f)) :=
  ⟨fun f π => by simp only [hv.1 f π, Units.smul_def, map_zsmul], fun f hf => by simp [hv.2 f hf]⟩

theorem alt_cancel {R : Type*} [CommRing R] [IsDomain R] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {v : (Fin n → κ) → R} {g : R} (hg : g ≠ 0) (hv : Alt (g • v)) : Alt v := by
  refine ⟨fun f π => ?_, fun f hf => ?_⟩
  · have := hv.1 f π
    simp only [Pi.smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul] at this ⊢
    exact mul_left_cancel₀ hg (by rw [this]; ring)
  · have := hv.2 f hf
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hg

variable {k : Type*} [Field k] [DecidableEq k] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `cmp (adj A)ᵀ · cmp Aᵀ = n!² (det A)^n` on alternating vectors -/
theorem cmp_adj_mulVec {R : Type*} [CommRing R] {n : ℕ} (A : Matrix κ κ R) {v : (Fin n → κ) → R} (hv : Alt v) :
    cmp n (adjugate A)ᵀ *ᵥ (cmp n Aᵀ *ᵥ v) = ((n.factorial : R) * A.det ^ n * n.factorial) • v := by
  rw [mulVec_mulVec, ← cmp_mul, ← transpose_mul, mul_adjugate, smul_mulVec, transpose_smul, transpose_one,
    cmp_smul, smul_mulVec, cmp_one_mulVec hv, smul_smul, smul_smul]

/-- **the multiplier is a polynomial** -/
theorem z_exists (q : k) (hq : q ≠ 0) {n : ℕ} (N : Matrix κ κ k[X]) (D : (Fin n → κ) → k[X])
    (hrel : ∃ y : Fr k, ∀ f, algebraMap k[X] (Fr k) ((cmp n Nᵀ *ᵥ fun f => sub q (D f)) f) =
      y * algebraMap k[X] (Fr k) (D f))
    (g : k[X]) (hg : g ≠ 0) (D' : (Fin n → κ) → k[X]) (hprim : Prim D') (hD' : D' ≠ 0)
    (hgD : ∀ f, D f = g * D' f) :
    ∃ z : k[X], cmp n Nᵀ *ᵥ (fun f => sub q (D' f)) = z • D' := by
  obtain ⟨y, hy⟩ := hrel
  set ι := algebraMap k[X] (Fr k)
  have hinj : Function.Injective ι := IsFractionRing.injective k[X] (Fr k)
  set u := cmp n Nᵀ *ᵥ (fun f => sub q (D' f))
  have hsplit : (cmp n Nᵀ *ᵥ fun f => sub q (D f)) = sub q g • u := by
    rw [show (fun f => sub q (D f)) = sub q g • fun f => sub q (D' f) from by
      funext f; simp [hgD, map_mul], mulVec_smul]
  have hsg : sub q g ≠ 0 := fun h => hg (sub_injective hq (by rw [h, map_zero]))
  have hcross : ∀ f f1, u f * D' f1 = u f1 * D' f := by
    intro f f1
    have e1 := hy f
    have e2 := hy f1
    rw [hsplit, Pi.smul_apply, smul_eq_mul, map_mul, hgD, map_mul] at e1 e2
    apply hinj
    have hι : ι (sub q g) * ι g ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ hinj).2 hsg) ((map_ne_zero_iff _ hinj).2 hg)
    apply mul_left_cancel₀ hι
    rw [map_mul, map_mul]
    linear_combination ι g * ι (D' f1) * e1 - ι g * ι (D' f) * e2
  obtain ⟨f1, hf1⟩ : ∃ f1, D' f1 ≠ 0 := by
    by_contra hc; push_neg at hc; exact hD' (funext hc)
  obtain ⟨z, hz⟩ : D' f1 ∣ u f1 := hprim.dvd fun f => ⟨u f, by rw [← hcross f f1]; ring⟩
  refine ⟨z, funext fun f => ?_⟩
  have := hcross f f1
  rw [hz] at this
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_right_cancel₀ hf1 (by rw [this]; ring)

variable [CharZero k]

theorem factorial_isUnit (n : ℕ) : IsUnit ((n.factorial : k[X])) := by
  rw [← map_natCast C]
  exact isUnit_C.2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))

/-- **`z` divides `det N^{k₀}`** -/
theorem z_dvd_det (q : k) (hq : q ≠ 0) {n : ℕ} (N : Matrix κ κ k[X]) (D' : (Fin n → κ) → k[X])
    (hprim : Prim D') (halt : Alt D') (z : k[X]) (hz : cmp n Nᵀ *ᵥ (fun f => sub q (D' f)) = z • D') :
    z ∣ N.det ^ n := by
  have halt' : Alt (fun f => sub q (D' f)) := alt_map (sub q) halt
  have h := cmp_adj_mulVec N halt'
  rw [hz, mulVec_smul] at h
  have hdvd : ∀ f, z ∣ ((n.factorial : k[X]) * N.det ^ n * n.factorial) * sub q (D' f) := by
    intro f
    have := congrFun h f
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact ⟨_, this.symm⟩
  have := (hprim.subst hq).dvd hdvd
  have e : (n.factorial : k[X]) * N.det ^ n * n.factorial = (n.factorial * n.factorial) * N.det ^ n := by ring
  rw [e, ((factorial_isUnit n).mul (factorial_isUnit n)).dvd_mul_left] at this
  exact this

/-- **the eigenvalue at `0`** -/
theorem eigen_zero (q : k) {n : ℕ} (N : Matrix κ κ k[X]) (D' : (Fin n → κ) → k[X])
    (hprim : Prim D') (halt : Alt D') (z : k[X]) (hz : cmp n Nᵀ *ᵥ (fun f => sub q (D' f)) = z • D')
    {q₀ : ℕ} (hq₀ : 0 < q₀) (hN0 : (N.map (evalRingHom 0)) ^ q₀ = 1) :
    z.eval 0 ^ q₀ = (n.factorial : k) ^ q₀ := by
  set ev := evalRingHom (0 : k)
  set v : (Fin n → κ) → k := fun f => ev (D' f)
  have hv : Alt v := alt_map ev halt
  have hv0 : v ≠ 0 := by
    obtain ⟨f, hf⟩ := hprim.exists_eval_zero_ne
    exact fun h => hf (congrFun h f)
  have heig : cmp n (N.map ev)ᵀ *ᵥ v = z.eval 0 • v := by
    funext f
    have := congrArg ev (congrFun hz f)
    rw [RingHom.map_mulVec] at this
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at this ⊢
    show _ = ev z * ev (D' f)
    rw [← this]
    simp only [mulVec, dotProduct, Function.comp_def, Matrix.map_apply, v]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← transpose_map, cmp_map]
    congr 1
    exact (eval_zero_sub q (D' h)).symm
  have := cmp_eigen (N.map ev)ᵀ hv hv0 heig hq₀ (μ := 1) (by rw [← transpose_pow, hN0, transpose_one, one_smul])
  rw [this, one_pow, mul_one]

/-- **the eigenvalue at `∞`**: `deg z = 2k₀`, and `z_top q^{−j₀}` is an eigenvalue of `Λ^{k₀}N_topᵀ` -/
theorem eigen_top (q : k) (hq : q ≠ 0) {n : ℕ} (N : Matrix κ κ k[X]) (hN : ∀ c c', (N c c').natDegree ≤ 2)
    (D' : (Fin n → κ) → k[X]) (hD' : D' ≠ 0) (halt : Alt D') (z : k[X]) (hz0 : z ≠ 0)
    (hz : cmp n Nᵀ *ᵥ (fun f => sub q (D' f)) = z • D')
    {q₀ : ℕ} (hq₀ : 0 < q₀) {μ : k} (hμ : μ ≠ 0) (hN2 : (N.map fun p => p.coeff 2) ^ q₀ = μ • 1) :
    z.natDegree = 2 * n ∧
      (z.leadingCoeff * (q ^ (Finset.univ.sup fun f => (D' f).natDegree))⁻¹) ^ q₀ =
        (n.factorial : k) ^ q₀ * μ ^ n := by
  set j0 := Finset.univ.sup fun f => (D' f).natDegree
  set N2 := N.map fun p => p.coeff 2
  set Dt : (Fin n → κ) → k := fun f => (D' f).coeff j0
  have hdegD : ∀ f, (D' f).natDegree ≤ j0 := fun f =>
    Finset.le_sup (f := fun f => (D' f).natDegree) (Finset.mem_univ f)
  have hDt0 : Dt ≠ 0 := by
    obtain ⟨f1, hf1⟩ : ∃ f1, D' f1 ≠ 0 := by
      by_contra hc; push_neg at hc; exact hD' (funext hc)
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
  have hcmp : ∀ f h, (cmp n Nᵀ f h).natDegree ≤ 2 * n ∧ (cmp n Nᵀ f h).coeff (2 * n) = cmp n N2ᵀ f h := by
    intro f h
    have := coeff_det_of_natDegree_le_g (Nᵀ.submatrix f h) (fun _ => 2) (fun i j => hN (h j) (f i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [mul_comm] at this
    exact ⟨this.2, this.1⟩
  -- the two sides at their top degrees
  set w := cmp n N2ᵀ *ᵥ Dt
  have hL : ∀ f, ((cmp n Nᵀ *ᵥ fun f => sub q (D' f)) f).natDegree ≤ 2 * n + j0 ∧
      ((cmp n Nᵀ *ᵥ fun f => sub q (D' f)) f).coeff (2 * n + j0) = q ^ j0 * w f := by
    intro f
    simp only [mulVec, dotProduct]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun h _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hcmp f h).1 ((natDegree_sub_le q _).trans (hdegD h))), ?_⟩
    rw [finsetSum_coeff]
    simp only [w, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [coeff_mul_of_natDegree_le_g (hcmp f h).1 ((natDegree_sub_le q _).trans (hdegD h)), (hcmp f h).2,
      coeff_sub]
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
  have hdeg : z.natDegree = 2 * n := by
    rcases lt_trichotomy z.natDegree (2 * n) with hlt | heq | hgt
    · exfalso
      obtain ⟨f, hf⟩ : ∃ f, w f ≠ 0 := by by_contra hc; push_neg at hc; exact hw0 (funext hc)
      have h1 := (hL f).2
      rw [hLR, coeff_eq_zero_of_natDegree_lt (by have := (hR f).1; omega)] at h1
      exact mul_ne_zero (pow_ne_zero _ hq) hf h1.symm
    · exact heq
    · exfalso
      obtain ⟨f, hf⟩ : ∃ f, Dt f ≠ 0 := by by_contra hc; push_neg at hc; exact hDt0 (funext hc)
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

end Circle.QC
