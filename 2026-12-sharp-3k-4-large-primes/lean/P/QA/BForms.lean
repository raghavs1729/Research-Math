import P.QA.BBlocks

/-!
# QA/BForms — the second form of one pair modulo `X³` (`lem:w3-pole`, the expansions of `B'_s`)

With the corrected radical `P_R = P_R⁰ − P_Y y` and `A t' = P_Yᵀ N' P_R` (`N = ι_{av p n} Φ`, `N' = ι_{av q n'} Φ`),
`P_Rᵀ N P_Y t' ≡ Cval (mod X³)` (`pair_C`), where `Cval` has entries `X S(p,h_a,z_b) + X²(S(n,h_a,z_b) + S(p,h_a,w_b))`,
`X² (S(p,h_a,z_l) − S(p,h_a,n'))`, `X² S(p,l,z_b)` and `0`; here `S(v,·,z_b) = S(q,·,h_b)`,
`S(v,·,w_b) = S(n',·,h_b) − S(l,·,z_b)` and `S(v,·,z_l) = S(q,·,l) + S(v,·,n')` on `E`.
-/

open Matrix Circle PowerSeries Module

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] {T : Trio m₁ m₂ m₃}

section mats

variable {O : Type*} [CommRing O] {a R Wt Ut : Type*} [Fintype Wt] [Fintype Ut]

theorem mul_fromRows' (Q : Matrix a (Wt ⊕ Ut) O) (y : Matrix (Wt ⊕ Ut) R O) :
    Q * y = Q.submatrix id Sum.inl * y.submatrix Sum.inl id + Q.submatrix id Sum.inr * y.submatrix Sum.inr id := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

end mats

/-- the second-form matrix modulo `X³` -/
def Cval {dH : ℕ} (hb : Fin dH → Idx m₁ m₂ m₃ → L) (l p n n' : Idx m₁ m₂ m₃ → L) (z w : Fin dH → Idx m₁ m₂ m₃ → L)
    (zl : Idx m₁ m₂ m₃ → L) (T : Trio m₁ m₂ m₃) : Matrix (Fin dH ⊕ Unit) (Fin dH ⊕ Unit) L⟦X⟧ :=
  Matrix.of fun r r' => Sum.elim
    (fun a => Sum.elim (fun b => X * C (S3 T p (hb a) (z b)) + X ^ 2 * C (S3 T n (hb a) (z b) + S3 T p (hb a) (w b)))
      (fun _ => X ^ 2 * C (S3 T p (hb a) zl - S3 T p (hb a) n')) r')
    (fun _ => Sum.elim (fun b => X ^ 2 * C (S3 T p l (z b))) (fun _ => 0) r') r

/-- the approximate solution, constant part -/
def W1m {dH : ℕ} (T : Trio m₁ m₂ m₃) (z : Fin dH → Idx m₁ m₂ m₃ → L) (n' : Idx m₁ m₂ m₃ → L) :
    Matrix (Idx m₁ m₂ m₃) (Fin dH ⊕ Unit) L⟦X⟧ :=
  Matrix.of fun k r => Sum.elim (fun b => cv (z b) k) (fun _ => av T 0 (-n') k) r

/-- the approximate solution, first-order part -/
def W2m {dH : ℕ} (w : Fin dH → Idx m₁ m₂ m₃ → L) (zl : Idx m₁ m₂ m₃ → L) :
    Matrix (Idx m₁ m₂ m₃) (Fin dH ⊕ Unit) L⟦X⟧ :=
  Matrix.of fun k r => Sum.elim (fun b => cv (w b) k) (fun _ => cv zl k) r

theorem conj_W {a : Type*} {dH : ℕ} (Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧) (y : Idx m₁ m₂ m₃ → L⟦X⟧)
    (P : Matrix (Idx m₁ m₂ m₃) a L⟦X⟧) (W₁ W₂ : Matrix (Idx m₁ m₂ m₃) (Fin dH ⊕ Unit) L⟦X⟧) (i : a) (r : Fin dH ⊕ Unit) :
    (Pᵀ * Fuchs.ctrS Φ y * (W₁ + (X : L⟦X⟧) • W₂) : Matrix a (Fin dH ⊕ Unit) L⟦X⟧) i r =
      tR Φ y (fun k => P k i) (fun k => W₁ k r) + X * tR Φ y (fun k => P k i) (fun k => W₂ k r) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, conj_ctrS, conj_ctrS, smul_eq_mul]

variable {Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧}
  (hΦ : ∀ p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L, p₁ ∈ EL m₁ m₂ m₃ L → p₂ ∈ EL m₁ m₂ m₃ L → p₃ ∈ EL m₁ m₂ m₃ L →
    ∀ q₁ q₂ q₃, MX 3 (tR Φ (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃)) (ev3 T p₁ q₁ p₂ q₂ p₃ q₃))
  {v l : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) (hl : l ∈ KL T v)
  {dH : ℕ} {hb : Fin dH → Idx m₁ m₂ m₃ → L} {wb : Fin (twoK T) → Idx m₁ m₂ m₃ → L}
  (hhb : ∀ j, hb j ∈ HL T v) (hwb : ∀ j, wb j ∈ EL m₁ m₂ m₃ L)
  {lam : Fin 3 → Idx m₁ m₂ m₃ → L} (hlam : ∀ i, lam i ∈ KL T v)

include hΦ hwb in
/-- `W`-rows of a direction are `O(X)` -/
theorem dvd_W_left {p n : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) {a : Type*}
    (P : Matrix (Idx m₁ m₂ m₃) a L⟦X⟧) (hP : ∀ i, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => P k i) = av T p' q') :
    DvdM X ((PWm T wb)ᵀ * Fuchs.ctrS Φ (av T p n) * P) := by
  intro w i
  rw [conj_ctrS]
  obtain ⟨p', q', hp', he⟩ := hP i
  rw [he]
  have := Fav_cv2 hΦ hp (hwb w) hp' n q'
  unfold MX at this; rw [sub_zero, pow_one] at this; exact this

include hΦ hwb in
/-- `W`-columns of a direction are `O(X)` -/
theorem dvd_W_right {p n : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) {a : Type*}
    (P : Matrix (Idx m₁ m₂ m₃) a L⟦X⟧) (hP : ∀ i, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => P k i) = av T p' q') :
    DvdM X (Pᵀ * Fuchs.ctrS Φ (av T p n) * PWm T wb) := by
  intro i w
  rw [conj_ctrS]
  obtain ⟨p', q', hp', he⟩ := hP i
  rw [he]
  have := Fav_cv3 hΦ hp hp' (hwb w) n q'
  unfold MX at this; rw [sub_zero, pow_one] at this; exact this

theorem adapted_Pr0 (hhb : ∀ j, hb j ∈ HL T v) :
    ∀ i, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => Pr0 T hb l k i) = av T p' q' := by
  rintro (j | _)
  · exact ⟨hb j, 0, HL_le_EL (hhb j), by funext k; simp [Pr0, av_zero]⟩
  · exact ⟨0, l, Submodule.zero_mem _, rfl⟩

theorem adapted_PW (hwb : ∀ j, wb j ∈ EL m₁ m₂ m₃ L) :
    ∀ i, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => PWm T wb k i) = av T p' q' :=
  fun j => ⟨wb j, 0, hwb j, by funext k; simp [PWm, av_zero]⟩

theorem adapted_PU : ∀ i, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => PUm T lam k i) = av T p' q' :=
  fun i => ⟨0, lam i.succ, Submodule.zero_mem _, rfl⟩

theorem adapted_PY (hwb : ∀ j, wb j ∈ EL m₁ m₂ m₃ L) :
    ∀ i, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => fromCols (PWm T wb) (PUm T lam) k i) = av T p' q' := by
  rintro (j | i)
  · exact adapted_PW hwb j
  · exact adapted_PU i

theorem rowW_fromCols_mul {O : Type*} [CommRing O] {a Wt Ut : Type*} [Fintype Wt] [Fintype Ut] {n : Type*} [Fintype n]
    (Q : Matrix a n O) (PW : Matrix n Wt O) (PU : Matrix n Ut O) :
    (Q * fromCols PW PU).submatrix id Sum.inl = Q * PW := by ext i j; simp [Matrix.mul_apply]

theorem rowU_fromCols_mul {O : Type*} [CommRing O] {a Wt Ut : Type*} [Fintype Wt] [Fintype Ut] {n : Type*} [Fintype n]
    (Q : Matrix a n O) (PW : Matrix n Wt O) (PU : Matrix n Ut O) :
    (Q * fromCols PW PU).submatrix id Sum.inr = Q * PU := by ext i j; simp [Matrix.mul_apply]

/-- `Q y ≡ 0 (mod X³)` when the `W`-columns of `Q` are `O(X)` -/
theorem dvd_mul_corr {a R : Type*} [Fintype R] {Q : Matrix a (Fin (twoK T) ⊕ Fin 2) L⟦X⟧}
    (hQ : DvdM X (Q.submatrix id Sum.inl)) {y : Matrix (Fin (twoK T) ⊕ Fin 2) R L⟦X⟧}
    (hyW : DvdM (X ^ 2) (rowW y)) (hyU : DvdM (X ^ 3) (rowU y)) : DvdM ((X : L⟦X⟧) ^ 3) (Q * y) := by
  rw [mul_fromRows']
  refine DvdM.add ?_ (DvdM.mul_left _ hyU)
  have := DvdM.mul hQ hyW
  rwa [← pow_succ'] at this

include hΦ M hl hhb hwb hlam in
/-- **the second form of one pair modulo `X³`** -/
theorem pair_C (y_c : Matrix (Fin (twoK T) ⊕ Fin 2) (Fin dH ⊕ Unit) L⟦X⟧) (hyW : DvdM (X ^ 2) (rowW y_c))
    (hyU : DvdM (X ^ 3) (rowU y_c)) {p q n n' : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L)
    (hq : q ∈ EL m₁ m₂ m₃ L) (hJ : tri Jform n l n' = 0)
    {z w : Fin dH → Idx m₁ m₂ m₃ → L} {zl : Idx m₁ m₂ m₃ → L} (hz : ∀ b, z b ∈ EL m₁ m₂ m₃ L)
    (hzs : ∀ b, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (z b) = S3 T q a (hb b)) (hw : ∀ b, w b ∈ EL m₁ m₂ m₃ L)
    (hws : ∀ b, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (w b) = S3 T n' a (hb b) - S3 T l a (z b))
    (hzl : zl ∈ EL m₁ m₂ m₃ L) (hzls : ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a zl = S3 T q a l + S3 T v a n')
    (Θi : Matrix ((Fin dH ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2)) (Idx m₁ m₂ m₃) L⟦X⟧)
    (hΘ : fromCols (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c) (fromCols (PWm T wb) (PUm T lam)) * Θi = 1)
    (hΘ' : Θi * fromCols (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c) (fromCols (PWm T wb) (PUm T lam)) = 1)
    (hskew : (Fuchs.ctrS Φ (av T v l))ᵀ = -Fuchs.ctrS Φ (av T v l))
    (hG : Fuchs.ctrS Φ (av T v l) * (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c) = 0)
    (hN : (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c)ᵀ * Fuchs.ctrS Φ (av T p n) *
      (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c) = 0)
    (hN' : (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c)ᵀ * Fuchs.ctrS Φ (av T q n') *
      (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c) = 0)
    {Ω : Matrix (Fin (twoK T)) (Fin (twoK T)) L⟦X⟧}
    (hA : ABlk ((fromCols (PWm T wb) (PUm T lam))ᵀ * Fuchs.ctrS Φ (av T v l) * fromCols (PWm T wb) (PUm T lam)) Ω)
    (t' : Matrix (Fin (twoK T) ⊕ Fin 2) (Fin dH ⊕ Unit) L⟦X⟧)
    (ht' : (fromCols (PWm T wb) (PUm T lam))ᵀ * Fuchs.ctrS Φ (av T v l) * fromCols (PWm T wb) (PUm T lam) * t' =
      (fromCols (PWm T wb) (PUm T lam))ᵀ * Fuchs.ctrS Φ (av T q n') *
        (Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c)) :
    DvdM ((X : L⟦X⟧) ^ 3) ((Pr0 T hb l - fromCols (PWm T wb) (PUm T lam) * y_c)ᵀ * Fuchs.ctrS Φ (av T p n) *
      fromCols (PWm T wb) (PUm T lam) * t' - Cval hb l p n n' z w zl T) := by
  set PW := PWm T wb
  set PU := PUm T lam
  set PY := fromCols PW PU
  set P0 := Pr0 T hb l
  set Pr := P0 - PY * y_c
  set G := Fuchs.ctrS Φ (av T v l)
  set N := Fuchs.ctrS Φ (av T p n)
  set N' := Fuchs.ctrS Φ (av T q n')
  set W1 := W1m T z n'
  set W2 := W2m w zl
  set wt := W1 + (X : L⟦X⟧) • W2
  have aW1 : ∀ r, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => W1 k r) = av T p' q' := by
    rintro (b | _)
    · exact ⟨z b, 0, hz b, by funext k; simp [W1, W1m, av_zero]⟩
    · exact ⟨0, -n', Submodule.zero_mem _, rfl⟩
  have aW2 : ∀ r, ∃ p' q', p' ∈ EL m₁ m₂ m₃ L ∧ (fun k => W2 k r) = av T p' q' := by
    rintro (b | _)
    · exact ⟨w b, 0, hw b, by funext k; simp [W2, W2m, av_zero]⟩
    · exact ⟨zl, 0, hzl, by funext k; simp [W2, W2m, av_zero]⟩
  have hPrT : Prᵀ = P0ᵀ - y_cᵀ * PYᵀ := by rw [transpose_sub, transpose_mul]
  -- the residuals
  have eres : ∀ {a : Type} (P : Matrix (Idx m₁ m₂ m₃) a L⟦X⟧),
      Pᵀ * (G * wt - N' * Pr) = (Pᵀ * G * wt - Pᵀ * N' * P0) + (Pᵀ * N' * PY) * y_c := by
    intro a P
    simp only [Pr, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hW : DvdM ((X : L⟦X⟧) ^ 3) (PWᵀ * (G * wt - N' * Pr)) := by
    rw [eres]
    refine DvdM.add (fun w₀ r => ?_) (dvd_mul_corr (by
      rw [rowW_fromCols_mul]; exact dvd_W_left hΦ hwb hq PW (adapted_PW hwb)) hyW hyU)
    rw [Matrix.sub_apply, conj_W, conj_ctrS]
    rcases r with b | _
    · have := D_hW hΦ M hl hq (hhb b) (hz b) (hw b) (hwb w₀) (hzs b _ (hwb w₀)) (hws b _ (hwb w₀))
      unfold MX at this; rw [sub_zero] at this; exact this
    · have := D_lW hΦ M hl (n' := n') hq hzl (hwb w₀) (hzls _ (hwb w₀))
      unfold MX at this; rw [sub_zero] at this; exact this
  have hU : DvdM ((X : L⟦X⟧) ^ 3) (PUᵀ * (G * wt - N' * Pr)) := by
    rw [eres]
    refine DvdM.add (fun u r => ?_) (dvd_mul_corr (by
      rw [rowW_fromCols_mul]; exact dvd_W_right hΦ hwb hq PU adapted_PU) hyW hyU)
    rw [Matrix.sub_apply, conj_W, conj_ctrS]
    rcases r with b | _
    · have := D_hU hΦ M hl (n' := n') hq (hhb b) (hz b) (hw b) (hlam u.succ)
      unfold MX at this; rw [sub_zero] at this; exact this
    · have := D_lU hΦ M hl (n' := n') hq hzl (hlam u.succ)
      unfold MX at this; rw [sub_zero] at this; exact this
  have hNW : DvdM X (Prᵀ * N * PW) := by
    rw [hPrT, Matrix.sub_mul, Matrix.sub_mul]
    refine DvdM.sub (dvd_W_right hΦ hwb hp P0 (adapted_Pr0 hhb)) ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    refine DvdM.mul_left _ ?_
    rw [← Matrix.mul_assoc]
    exact dvd_W_right hΦ hwb hp PY (adapted_PY hwb)
  have key := second_mod Pr PW PU Θi hΘ hΘ' hskew hG hN hN' hA t' ht' wt hW hU hNW
  -- transfer to `P_R⁰`
  have htr : DvdM ((X : L⟦X⟧) ^ 3) (Prᵀ * N * wt - P0ᵀ * N * wt) := by
    have e : Prᵀ * N * wt - P0ᵀ * N * wt = -((y_cᵀ * (PYᵀ * N * wt))) := by
      rw [hPrT]; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [e]
    intro i j
    rw [Matrix.neg_apply, dvd_neg]
    have e2 : y_cᵀ * (PYᵀ * N * wt) = (rowW y_c)ᵀ * (PWᵀ * N * wt) + (rowU y_c)ᵀ * (PUᵀ * N * wt) := by
      ext i' j'
      simp [Matrix.mul_apply, Fintype.sum_sum_type, rowW, rowU, PY, transpose_apply]
    rw [e2]
    refine (DvdM.add ?_ (DvdM.mul_right (fun a b => hyU b a) _)) i j
    have h1 : DvdM X (PWᵀ * N * wt) := by
      intro w₀ r
      rw [conj_W]
      obtain ⟨p₁, q₁, hp₁, e₁⟩ := aW1 r
      obtain ⟨p₂, q₂, hp₂, e₂⟩ := aW2 r
      rw [e₁, e₂]
      have a1 := Fav_cv2 hΦ hp (hwb w₀) hp₁ n q₁
      have a2 := Fav_cv2 hΦ hp (hwb w₀) hp₂ n q₂
      unfold MX at a1 a2; rw [sub_zero, pow_one] at a1 a2
      exact dvd_add a1 (Dvd.dvd.mul_left a2 _)
    have := DvdM.mul (fun a b => hyW b a : DvdM (X ^ 2) (rowW y_c)ᵀ) h1
    rwa [← pow_succ] at this
  -- the entries
  have hent : DvdM ((X : L⟦X⟧) ^ 3) (P0ᵀ * N * wt - Cval hb l p n n' z w zl T) := by
    intro r r'
    rw [Matrix.sub_apply, conj_W]
    rcases r with a | _ <;> rcases r' with b | _
    · have := E_hh hΦ M hl (n := n) hp (hhb a) (hz b) (hw b); exact this
    · have := E_hl hΦ M hl (n := n) (n' := n') hp (hhb a) hzl; exact this
    · have := E_lh hΦ M hl (n := n) hp (hz b) (hw b); exact this
    · have := E_ll hΦ M hl (n := n) (n' := n') hp hzl
      unfold MX at this
      simp only [hJ, neg_zero, map_zero, sub_zero] at this
      simp only [Cval, of_apply, Sum.elim_inr, sub_zero]
      exact this
  have := (DvdM.add key htr).add hent
  convert this using 1
  simp only [PY]; abel

end QA
