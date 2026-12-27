import P.QA.SchurApprox

/-!
# QA/SecondMod — second forms modulo `X³` from approximate solutions (`lem:w3-pole`, the forms)

Over `O = L⟦X⟧`, a basis `Θ = [P_R | P_W | P_U]` (with inverse), `G` skew with `G P_R = 0`, `A = P_Yᵀ G P_Y = diag(X, 1) A₀`
(`ABlk`). If `A t' = P_Yᵀ N' P_R` and `w̃` solves `G w̃ = N' P_R` up to `X³` in the `W`- and `U`-components, then
`P_Rᵀ N P_Y t' ≡ P_Rᵀ N w̃ (mod X³)` as soon as `P_Rᵀ N P_R = 0`, `P_Rᵀ N' P_R = 0` and `X ∣ P_Rᵀ N P_W` (`second_mod`).
Also: existence of `t'` (`exists_t`) and the exact radical correction (`radical_correct`).
-/

open Matrix

open scoped PowerSeries

noncomputable section

namespace QA

/-- all entries divisible by `d` -/
def DvdM {O a b : Type*} [CommRing O] (d : O) (M : Matrix a b O) : Prop := ∀ i j, d ∣ M i j

section dvdm

variable {O : Type*} [CommRing O] {a b c : Type*} [Fintype b] {d : O}

theorem DvdM.add {M M' : Matrix a b O} (h : DvdM d M) (h' : DvdM d M') : DvdM d (M + M') :=
  fun i j => dvd_add (h i j) (h' i j)

theorem DvdM.sub {M M' : Matrix a b O} (h : DvdM d M) (h' : DvdM d M') : DvdM d (M - M') :=
  fun i j => dvd_sub (h i j) (h' i j)

theorem DvdM.mul_left (M : Matrix a b O) {M' : Matrix b c O} (h : DvdM d M') : DvdM d (M * M') :=
  fun i j => Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (h k j) _

theorem DvdM.mul_right {M : Matrix a b O} (h : DvdM d M) (M' : Matrix b c O) : DvdM d (M * M') :=
  fun i j => Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (h i k) _

theorem DvdM.mul {d' : O} {M : Matrix a b O} {M' : Matrix b c O} (h : DvdM d M) (h' : DvdM d' M') :
    DvdM (d * d') (M * M') :=
  fun i j => Finset.dvd_sum fun k _ => mul_dvd_mul (h i k) (h' k j)

theorem DvdM.zero : DvdM d (0 : Matrix a b O) := fun _ _ => dvd_zero _

theorem DvdM.of_eq_zero {M : Matrix a b O} (h : M = 0) : DvdM d M := by rw [h]; exact DvdM.zero

theorem DvdM.mono {d' : O} {M : Matrix a b O} (h : DvdM d M) (hd : d' ∣ d) : DvdM d' M :=
  fun i j => hd.trans (h i j)

end dvdm

variable {L : Type*} [Field L] {n R Wt Ut : Type*} [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R]
  [Fintype Wt] [DecidableEq Wt] [Fintype Ut] [DecidableEq Ut]

local notation "O" => L⟦X⟧

/-- the `W`-rows of a matrix on `W ⊕ U` -/
def rowW {c : Type*} (M : Matrix (Wt ⊕ Ut) c O) : Matrix Wt c O := M.submatrix Sum.inl id
/-- the `U`-rows -/
def rowU {c : Type*} (M : Matrix (Wt ⊕ Ut) c O) : Matrix Ut c O := M.submatrix Sum.inr id

theorem fromCols_transpose_mul {c : Type*} (PW : Matrix n Wt O) (PU : Matrix n Ut O) (M : Matrix n c O) :
    (fromCols PW PU)ᵀ * M = fromRows (PWᵀ * M) (PUᵀ * M) := by
  rw [transpose_fromCols, fromRows_mul]

/-- existence of `t'` -/
theorem exists_t {A : Matrix (Wt ⊕ Ut) (Wt ⊕ Ut) O} {Ω : Matrix Wt Wt O} (hA : ABlk A Ω)
    (γ : Matrix (Wt ⊕ Ut) R O) (hγ : DvdM (PowerSeries.X : O) (rowW γ)) : ∃ t : Matrix (Wt ⊕ Ut) R O, A * t = γ := by
  obtain ⟨A₀, hu, h1⟩ := hA.factor
  choose g hg using hγ
  set γ'' : Matrix (Wt ⊕ Ut) R O := fun i r => Sum.elim (fun w => g w r) (fun u => γ (Sum.inr u) r) i
  refine ⟨A₀⁻¹ * γ'', ?_⟩
  have h2 : A₀ * (A₀⁻¹ * γ'') = γ'' := mul_nonsing_inv_cancel_left _ _ hu
  refine Matrix.ext fun i r => ?_
  have h3 := congrFun (congrFun h2 i) r
  rw [Matrix.mul_apply] at h3 ⊢
  simp only [h1, mul_assoc]
  rw [← Finset.mul_sum, h3]
  rcases i with w | u
  · simp only [Sum.isLeft_inl, if_true, γ'', Sum.elim_inl]
    have := hg w r
    simp only [rowW, submatrix_apply, id] at this
    exact this.symm
  · simp [γ'']

/-- the exact radical correction -/
theorem radical_correct {G : Matrix n n O} (Pr : Matrix n R O) (PW : Matrix n Wt O) (PU : Matrix n Ut O)
    {Ω : Matrix Wt Wt O} (hA : ABlk ((fromCols PW PU)ᵀ * G * fromCols PW PU) Ω)
    (hg : DvdM ((PowerSeries.X : O) ^ 3) ((fromCols PW PU)ᵀ * G * Pr)) :
    ∃ y : Matrix (Wt ⊕ Ut) R O, DvdM ((PowerSeries.X : O) ^ 2) (rowW y) ∧ DvdM ((PowerSeries.X : O) ^ 3) (rowU y) ∧
      (fromCols PW PU)ᵀ * G * (Pr - fromCols PW PU * y) = 0 := by
  obtain ⟨y, hy, h2, h3⟩ := hA.solve _ hg
  refine ⟨y, fun w r => h2 w r, fun u r => h3 u r, ?_⟩
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hy, sub_self]

/-- **second forms modulo `X³`** -/
theorem second_mod {G N N' : Matrix n n O} (Pr : Matrix n R O) (PW : Matrix n Wt O) (PU : Matrix n Ut O)
    (Θi : Matrix (R ⊕ (Wt ⊕ Ut)) n O) (hΘ : fromCols Pr (fromCols PW PU) * Θi = 1)
    (hΘ' : Θi * fromCols Pr (fromCols PW PU) = 1)
    (hskew : Gᵀ = -G) (hG : G * Pr = 0) (hN : Prᵀ * N * Pr = 0) (hN' : Prᵀ * N' * Pr = 0)
    {Ω : Matrix Wt Wt O} (hA : ABlk ((fromCols PW PU)ᵀ * G * fromCols PW PU) Ω)
    (t' : Matrix (Wt ⊕ Ut) R O) (ht' : (fromCols PW PU)ᵀ * G * fromCols PW PU * t' = (fromCols PW PU)ᵀ * N' * Pr)
    (w : Matrix n R O) (hW : DvdM ((PowerSeries.X : O) ^ 3) (PWᵀ * (G * w - N' * Pr)))
    (hU : DvdM ((PowerSeries.X : O) ^ 3) (PUᵀ * (G * w - N' * Pr)))
    (hNW : DvdM (PowerSeries.X : O) (Prᵀ * N * PW)) :
    DvdM ((PowerSeries.X : O) ^ 3) (Prᵀ * N * fromCols PW PU * t' - Prᵀ * N * w) := by
  set PY := fromCols PW PU
  set Θ := fromCols Pr PY
  set A := PYᵀ * G * PY
  set w'' := PY * t'
  -- `G w'' = N' P_R`
  have hRG : Prᵀ * G = 0 := by
    have := congrArg transpose hG
    rw [transpose_mul, hskew, Matrix.mul_neg, transpose_zero, neg_eq_zero] at this
    exact this
  have hTw : Θᵀ * (G * w'') = Θᵀ * (N' * Pr) := by
    simp only [Θ, transpose_fromCols, fromRows_mul]
    congr 1
    · rw [← Matrix.mul_assoc, hRG, Matrix.zero_mul, ← Matrix.mul_assoc, hN']
    · simp only [w'', ← Matrix.mul_assoc]; exact ht'
  have hinvT : Θiᵀ * Θᵀ = 1 := by rw [← transpose_mul, hΘ, transpose_one]
  have hGw : G * w'' = N' * Pr := by
    have := congrArg (Θiᵀ * ·) hTw
    simp only [← Matrix.mul_assoc, hinvT, Matrix.one_mul] at this
    exact this
  -- the difference `d = w − w''`
  set d := w - w''
  set δ := G * w - N' * Pr
  have hGd : G * d = δ := by simp only [d, δ, Matrix.mul_sub, hGw]
  set c := Θi * d
  have hd : d = Θ * c := by simp only [c, ← Matrix.mul_assoc, hΘ, Matrix.one_mul]
  set cR : Matrix R R O := c.submatrix Sum.inl id
  set cY : Matrix (Wt ⊕ Ut) R O := c.submatrix Sum.inr id
  have hc : Θ * c = Pr * cR + PY * cY := by
    have : c = fromRows cR cY := by ext i j; rcases i with i | i <;> rfl
    rw [this, fromCols_mul_fromRows]
  have hAc : A * cY = PYᵀ * δ := by
    rw [← hGd, hd, hc, Matrix.mul_add, ← Matrix.mul_assoc G Pr, hG, Matrix.zero_mul, zero_add]
    simp only [A, Matrix.mul_assoc]
  -- orders of `cY`
  obtain ⟨A₀, hu, h1⟩ := hA.factor
  have hδY : ∀ i r, (PowerSeries.X : O) ^ 3 ∣ (PYᵀ * δ) i r := by
    intro i r
    rw [fromCols_transpose_mul]
    rcases i with w₀ | u
    · exact hW w₀ r
    · exact hU u r
  set c' : Matrix (Wt ⊕ Ut) R O := fun i r => PowerSeries.mk fun k => PowerSeries.coeff (k + 2) (cY i r)
  have hA₀c : ∀ i r, (if i.isLeft then (PowerSeries.X : O) else 1) * (A₀ * cY) i r = (PYᵀ * δ) i r := by
    intro i r
    rw [← hAc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    simp only [h1, mul_assoc]
  have hX2 : ∀ i r, (PowerSeries.X : O) ^ 2 ∣ (A₀ * cY) i r := by
    intro i r
    have h2 := hA₀c i r
    have h3 := hδY i r
    rw [← h2] at h3
    split_ifs at h3
    · rw [pow_succ', mul_comm (PowerSeries.X : O)] at h3
      exact (mul_dvd_mul_iff_right PowerSeries.X_ne_zero).mp (by simpa [mul_comm] using h3)
    · rw [one_mul] at h3; exact (pow_dvd_pow _ (by norm_num)).trans h3
  have hcY2 : DvdM ((PowerSeries.X : O) ^ 2) cY := by
    intro i r
    have : cY = A₀⁻¹ * (A₀ * cY) := by rw [nonsing_inv_mul_cancel_left _ _ hu]
    rw [this]
    exact DvdM.mul_left _ hX2 i r
  have hcY : cY = (PowerSeries.X : O) ^ 2 • c' := by
    ext i r
    obtain ⟨e, he⟩ := hcY2 i r
    rw [Matrix.smul_apply, smul_eq_mul]
    have : c' i r = e := by
      ext k
      simp only [c', PowerSeries.coeff_mk, he, PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_left 2 k),
        Nat.add_sub_cancel]
    rw [this, he]
  -- `U`-rows: `A₀ c' ≡ 0 (mod X)` in the `U`-rows, so `c'_U ≡ 0`
  have hcU : ∀ u r, (PowerSeries.X : O) ∣ c' (Sum.inr u) r := by
    have h4 : ∀ u r, (PowerSeries.X : O) ∣ (A₀ * c') (Sum.inr u) r := by
      intro u r
      have h5 := hA₀c (Sum.inr u) r
      simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_mul] at h5
      have h6 := hδY (Sum.inr u) r
      rw [← h5, hcY, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, pow_succ] at h6
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 PowerSeries.X_ne_zero)).mp h6
    have hUW : ∀ u w₀, (PowerSeries.X : O) ∣ A₀ (Sum.inr u) (Sum.inl w₀) := by
      intro u w₀
      have := hA.UW u w₀
      have h7 := h1 (Sum.inr u) (Sum.inl w₀)
      simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_mul] at h7
      rw [h7] at this
      exact (dvd_pow_self _ (by norm_num)).trans this
    -- reduce mod `X`
    have hJ := hA.hJ
    set J₀ := (A.toBlocks₂₂).map (PowerSeries.constantCoeff (R := L))
    have hJu : IsUnit J₀.det := by
      rw [isUnit_iff_ne_zero]
      have : J₀ = (PowerSeries.constantCoeff (R := L)).mapMatrix A.toBlocks₂₂ := rfl
      rw [this, ← RingHom.map_det]; exact hJ
    have h8 : J₀ * (Matrix.of fun u r => PowerSeries.constantCoeff (c' (Sum.inr u) r)) = 0 := by
      ext u r
      have h9 := h4 u r
      rw [PowerSeries.X_dvd_iff, Matrix.mul_apply, map_sum, Fintype.sum_sum_type] at h9
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have h10 : ∑ w₀, PowerSeries.constantCoeff (A₀ (Sum.inr u) (Sum.inl w₀) * c' (Sum.inl w₀) r) = 0 :=
        Finset.sum_eq_zero fun w₀ _ => by
          rw [map_mul, PowerSeries.X_dvd_iff.mp (hUW u w₀), zero_mul]
      rw [h10, zero_add] at h9
      rw [← h9]
      refine Finset.sum_congr rfl fun u' _ => ?_
      have h11 := h1 (Sum.inr u) (Sum.inr u')
      simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_mul] at h11
      simp only [J₀, Matrix.map_apply, toBlocks₂₂, of_apply, map_mul, h11, A]
    have h12 := congrArg (J₀⁻¹ * ·) h8
    simp only [Matrix.mul_zero, nonsing_inv_mul_cancel_left _ _ hJu] at h12
    intro u r
    rw [PowerSeries.X_dvd_iff]
    exact congrFun (congrFun h12 u) r
  -- assembly
  have hfinal : Prᵀ * N * d = Prᵀ * N * PW * (cY.submatrix Sum.inl id) + Prᵀ * N * PU * (cY.submatrix Sum.inr id) := by
    rw [hd, hc, Matrix.mul_add, ← Matrix.mul_assoc, hN, Matrix.zero_mul, zero_add]
    have : PY * cY = PW * cY.submatrix Sum.inl id + PU * cY.submatrix Sum.inr id := by
      have e : cY = fromRows (cY.submatrix Sum.inl id) (cY.submatrix Sum.inr id) := by
        ext i j; rcases i with i | i <;> rfl
      conv_lhs => rw [e]
      rw [fromCols_mul_fromRows]
    rw [this, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hdvd : DvdM ((PowerSeries.X : O) ^ 3) (Prᵀ * N * d) := by
    rw [hfinal]
    refine DvdM.add ?_ ?_
    · have := DvdM.mul hNW (d' := (PowerSeries.X : O) ^ 2) (M' := cY.submatrix Sum.inl id) fun i j => hcY2 _ j
      simpa [pow_succ, mul_comm] using this
    · refine DvdM.mul_left _ fun u r => ?_
      have : cY (Sum.inr u) r = (PowerSeries.X : O) ^ 2 * c' (Sum.inr u) r := by
        rw [hcY]; rfl
      change _ ∣ cY (Sum.inr u) r
      rw [this, pow_succ]
      exact mul_dvd_mul_left _ (hcU u r)
  have : Prᵀ * N * PY * t' - Prᵀ * N * w = -(Prᵀ * N * d) := by
    simp only [d, w'', Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [this]
  intro i j
  rw [Matrix.neg_apply, dvd_neg]
  exact hdvd i j

end QA
