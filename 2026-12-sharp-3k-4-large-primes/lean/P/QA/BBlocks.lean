import P.QA.BSetup

/-!
# QA/BBlocks — the adapted basis over `O` and the block `A` (`lem:w3-pole`, the matrix of `M₀` on `Y`)

Columns: `P_R = [cv hb | av 0 l]` (radical, approximately), `P_W = cv wb`, `P_U = av 0 λ_{1,2}`; the block
`A = P_Yᵀ (ι_x Φ) P_Y` satisfies `ABlk` (`blocks_ABlk`), the radical rows are `O(X³)` (`blocks_g`), and the basis is
invertible over `O` (`blocks_inv`).
-/

open Matrix Circle PowerSeries Module

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] {T : Trio m₁ m₂ m₃}

section defs

variable (T) {dH : ℕ} (hb : Fin dH → Idx m₁ m₂ m₃ → L) (wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L)
  (l : Idx m₁ m₂ m₃ → L) (lam : Fin 3 → Idx m₁ m₂ m₃ → L)

/-- the radical columns -/
def Pr0 : Matrix (Idx m₁ m₂ m₃) (Fin dH ⊕ Unit) L⟦X⟧ :=
  Matrix.of fun a r => Sum.elim (fun j => cv (hb j) a) (fun _ => av T 0 l a) r

/-- the `W` columns -/
def PWm : Matrix (Idx m₁ m₂ m₃) (Fin (twoK T)) L⟦X⟧ := Matrix.of fun a j => cv (wb j) a

/-- the `U` columns -/
def PUm : Matrix (Idx m₁ m₂ m₃) (Fin 2) L⟦X⟧ := Matrix.of fun a i => av T 0 (lam i.succ) a

end defs

theorem cc_cv (p : Idx m₁ m₂ m₃ → L) (a : Idx m₁ m₂ m₃) : constantCoeff (cv p a) = p a := by simp [cv]

theorem cc_av (p m : Idx m₁ m₂ m₃ → L) (a : Idx m₁ m₂ m₃) :
    constantCoeff (av T p m a) = (p + (m - pwL T L *ᵥ m)) a := by simp [av, cv]

theorem J_lam (h : MassPos T) {l : Idx m₁ m₂ m₃ → L} {σ : Fin 3 → L} (hσ : uvec l = σ)
    {lam : Fin 3 → Idx m₁ m₂ m₃ → L} (hu : ∀ i, uvec (lam i) = Pi.single i 1) :
    (Matrix.of fun i j : Fin 2 => tri (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) l
      (lam i.succ) (lam j.succ)).det = σ 0 ^ 2 := by
  rw [det_fin_two]
  simp only [of_apply, tri_J, hσ, hu]
  simp [crossProduct, vecHead, vecTail, Fin.succ, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  ring

variable {Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧}
  (hΦ : ∀ p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L, p₁ ∈ EL m₁ m₂ m₃ L → p₂ ∈ EL m₁ m₂ m₃ L → p₃ ∈ EL m₁ m₂ m₃ L →
    ∀ q₁ q₂ q₃, MX 3 (tR Φ (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃)) (ev3 T p₁ q₁ p₂ q₂ p₃ q₃))
  {v l : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) (hl : l ∈ KL T v)
  {dH : ℕ} {hb : Fin dH → Idx m₁ m₂ m₃ → L} {wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L}
  (hhb : ∀ j, hb j ∈ HL T v) (hwb : ∀ j, wb j ∈ EL m₁ m₂ m₃ L)
  {lam : Fin 3 → Idx m₁ m₂ m₃ → L} (hlam : ∀ i, lam i ∈ KL T v)

include hΦ M hl hwb hlam in
/-- **the block `A`** -/
theorem blocks_ABlk (h : MassPos T) {σ : Fin 3 → L} (hσ : uvec l = σ) (hσ0 : σ 0 ≠ 0)
    (hu : ∀ i, uvec (lam i) = Pi.single i 1) (hgram : (Matrix.of fun i j => S3 T v (wb i) (wb j)).det ≠ 0) :
    ∃ Ω, ABlk ((fromCols (PWm T wb) (PUm T lam))ᵀ * Fuchs.ctrS Φ (av T v l) * fromCols (PWm T wb) (PUm T lam)) Ω := by
  set A := (fromCols (PWm T wb) (PUm T lam))ᵀ * Fuchs.ctrS Φ (av T v l) * fromCols (PWm T wb) (PUm T lam)
  have eA : ∀ i j, A i j = tR Φ (av T v l) (fun k => fromCols (PWm T wb) (PUm T lam) k i)
      (fun k => fromCols (PWm T wb) (PUm T lam) k j) := fun i j => conj_ctrS _ _ _ _ i j
  have cW : ∀ j, (fun k => fromCols (PWm T wb) (PUm T lam) k (Sum.inl j)) = cv (wb j) := fun j => rfl
  have cU : ∀ i, (fun k => fromCols (PWm T wb) (PUm T lam) k (Sum.inr i)) = av T 0 (lam i.succ) := fun i => rfl
  have hWW : ∀ w w', MX 3 (A (Sum.inl w) (Sum.inl w'))
      (X * C (S3 T v (wb w) (wb w')) + X ^ 2 * C (S3 T l (wb w) (wb w'))) := fun w w' => by
    rw [eA, cW, cW]; exact A_WW hΦ M hl (hwb w) (hwb w')
  have hdiv : ∀ w w', X ∣ A (Sum.inl w) (Sum.inl w') := fun w w' => by
    have := (hWW w w').mono (k' := 1) (by norm_num)
    unfold MX at this
    rw [pow_one] at this
    have h2 := dvd_add this (show X ∣ X * C (S3 T v (wb w) (wb w')) + X ^ 2 * C (S3 T l (wb w) (wb w')) from
      dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _))
    simpa using h2
  choose Ω hΩ using hdiv
  refine ⟨Ω, ⟨fun w w' => hΩ w w', ?_, fun w u => ?_, fun u w => ?_, ?_⟩⟩
  · -- the constant term of `Ω` is the Gram matrix
    have hc : ∀ w w', constantCoeff (Ω w w') = S3 T v (wb w) (wb w') := by
      intro w w'
      have h1 := hWW w w'
      rw [hΩ w w'] at h1
      unfold MX at h1
      have h2 : X * C (S3 T v (wb w) (wb w')) + X ^ 2 * C (S3 T l (wb w) (wb w')) =
          X * (C (S3 T v (wb w) (wb w')) + X * C (S3 T l (wb w) (wb w'))) := by ring
      rw [h2, ← mul_sub, pow_succ'] at h1
      have h3 := (mul_dvd_mul_iff_left X_ne_zero).mp h1
      have h4 := X_dvd_iff.mp ((dvd_pow_self X two_ne_zero).trans h3)
      simpa [sub_eq_zero] using h4
    have : constantCoeff (Matrix.of fun w w' => Ω w w').det = (Matrix.of fun i j => S3 T v (wb i) (wb j)).det := by
      rw [show (Matrix.of fun w w' => Ω w w') = Ω from rfl]
      refine (RingHom.map_det (constantCoeff (R := L)) Ω).trans ?_
      congr 1; ext i j; exact hc i j
    rw [show (Matrix.of fun w w' => Ω w w') = Ω from rfl] at this
    rw [this]; exact hgram
  · have := A_WU hΦ M hl (hwb w) (hlam u.succ)
    rw [← cW, ← cU, ← eA] at this
    simpa [MX] using this
  · have := A_UW hΦ M hl (hwb w) (hlam u.succ)
    rw [← cW, ← cU, ← eA] at this
    simpa [MX] using this
  · have hc : ∀ i j, constantCoeff (A (Sum.inr i) (Sum.inr j)) = tri Jform l (lam i.succ) (lam j.succ) := by
      intro i j
      have h1 := (A_UU hΦ M hl (lam i.succ) (lam j.succ)).mono (k' := 1) (by norm_num)
      rw [← cU, ← cU, ← eA] at h1
      unfold MX at h1
      rw [pow_one] at h1
      have := X_dvd_iff.mp h1
      simpa [sub_eq_zero] using this
    have : constantCoeff (A.toBlocks₂₂).det = (Matrix.of fun i j : Fin 2 => tri (Jform :
        Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) l (lam i.succ) (lam j.succ)).det := by
      rw [RingHom.map_det]
      congr 1; ext i j; simp [toBlocks₂₂, hc]
    rw [this, J_lam h hσ hu]
    exact pow_ne_zero 2 hσ0

include hΦ M hl hhb hwb hlam in
/-- **the radical rows** -/
theorem blocks_g : DvdM ((X : L⟦X⟧) ^ 3)
    ((fromCols (PWm T wb) (PUm T lam))ᵀ * Fuchs.ctrS Φ (av T v l) * Pr0 T hb l) := by
  intro i r
  rw [conj_ctrS]
  rcases i with w | u <;> rcases r with j | _
  · have := g_WH hΦ M hl (hwb w) (hhb j); unfold MX at this; rw [sub_zero] at this; exact this
  · have := g_Wl hΦ M hl (hwb w); unfold MX at this; rw [sub_zero] at this; exact this
  · have := g_UH hΦ M hl (u := lam u.succ) (hhb j); unfold MX at this; rw [sub_zero] at this; exact this
  · have := g_Ul hΦ M hl (lam u.succ); unfold MX at this; rw [sub_zero] at this; exact this

omit [Algebra ℝ L] [CharZero L] in
theorem uvec_sub_pwL (h : MassPos T) (m : Idx m₁ m₂ m₃ → L) : uvec (m - pwL T L *ᵥ m) = uvec m := by
  rw [map_sub, uvec_pwL h, sub_zero]

include hhb hwb in
/-- **the basis is invertible over `O`** -/
theorem blocks_inv (h : MassPos T) {σ : Fin 3 → L} (hσ : uvec l = σ) (hσ0 : σ 0 ≠ 0)
    (hu : ∀ i, uvec (lam i) = Pi.single i 1)
    (hind : ∀ (a : Fin dH → L) (c : Fin (twoK T) → L), ∑ j, a j • hb j + ∑ j, c j • wb j = 0 → a = 0 ∧ c = 0)
    (hdH : dH + twoK T + 3 = Fintype.card (Idx m₁ m₂ m₃)) :
    ∃ Θi : Matrix ((Fin dH ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2)) (Idx m₁ m₂ m₃) L⟦X⟧,
      fromCols (Pr0 T hb l) (fromCols (PWm T wb) (PUm T lam)) * Θi = 1 ∧
      Θi * fromCols (Pr0 T hb l) (fromCols (PWm T wb) (PUm T lam)) = 1 := by
  have hcard : Fintype.card ((Fin dH ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2)) = Fintype.card (Idx m₁ m₂ m₃) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unit]; omega
  refine exists_inv_of_const (Fintype.equivOfCardEq hcard) _ fun c hc => ?_
  set cH : Fin dH → L := fun j => c (Sum.inl (Sum.inl j))
  set cl : L := c (Sum.inl (Sum.inr ()))
  set cW : Fin (twoK T) → L := fun j => c (Sum.inr (Sum.inl j))
  set cU : Fin 2 → L := fun i => c (Sum.inr (Sum.inr i))
  have hvec : (∑ j, cH j • hb j + ∑ j, cW j • wb j) + (cl • (l - pwL T L *ᵥ l) +
      ∑ i, cU i • (lam i.succ - pwL T L *ᵥ lam i.succ)) = 0 := by
    rw [← hc]
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
      Pr0, PWm, PUm, of_apply, Sum.elim_inl, Sum.elim_inr, cc_cv, cc_av, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, mul_zero, zero_mul,
      add_zero, zero_add, cH, cl, cW, cU]
    simp only [mul_comm]; ring
  have hE : ∀ x ∈ EL m₁ m₂ m₃ L, uvec x = 0 := fun x hx => uvec_of_mem hx
  have huv := congrArg uvec hvec
  simp only [map_add, map_sum, map_smul, hE _ (HL_le_EL (hhb _)), hE _ (hwb _), smul_zero, Finset.sum_const_zero,
    zero_add, uvec_sub_pwL h, hσ, hu, map_zero] at huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  have h2 := congrFun huv 2
  simp [Fin.sum_univ_two, Pi.single_apply] at h0 h1 h2
  have hcl : cl = 0 := by
    rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 hσ0
  rw [hcl] at h1 h2
  simp at h1 h2
  have hcU : cU = 0 := by funext i; fin_cases i <;> simp [cU, h1, h2]
  rw [hcl, hcU] at hvec
  simp only [zero_smul, Pi.zero_apply, Finset.sum_const_zero, add_zero] at hvec
  obtain ⟨hcH, hcW⟩ := hind cH cW hvec
  funext x
  rcases x with (j | _) | (j | i)
  · exact congrFun hcH j
  · exact hcl
  · exact congrFun hcW j
  · exact congrFun hcU i

end QA
