import P.LibBundle.Minor

/-!
# LibBundle/Core — sections of a subbundle of `⊕ 𝒪(d_v)` on `ℙ¹` with a nonzero Plücker section

Setting (all over `ℂ[X]`): `Y` an `n × p` polynomial matrix with independent columns (a basis of a
`p`-dimensional subspace `V ⊆ ℂ(X)ⁿ`), weights `s : n → ℕ`, a bound `D`. The weighted degree of a
vector `z` is measured by `natDegree (X^{s v} z_v) ≤ D` (this is `deg z_v ≤ D − s_v`).
**Plücker hypothesis** (`PlkHyp`): a fixed nonzero rational multiple `w/u` of the Plücker vector
`(det Y_σ)_σ` is polynomial, with `natDegree (X^{Σ s_{σ k}} g_σ) ≤ p D`.
**Conclusion** (`Concl`): at least `p` vectors of `V ∩ ℂ[X]ⁿ` of weighted degree `≤ D`, linearly
independent over `ℂ`.

This is the statement `h⁰(ℋ) ≥ deg ℋ + p ≥ p` for a rank `p` subbundle `ℋ` of a split bundle on `ℙ¹`
whose determinant has a nonzero section (Grothendieck's splitting theorem). Proof: reduce `Y` by
column operations until it is *reduced at every finite point* (`Y(t)` has independent columns) and
*column reduced at infinity* (the leading coefficient matrix of `X^s Y` has independent columns).
Both moves lower `Σ_j cdeg_j`. For a reduced `Y` the Plücker vector is primitive, so `w/u` is a
polynomial (`cancel`), and some minor of `X^s Y` has degree exactly `Σ cdeg_j`; hence
`Σ cdeg_j ≤ p D`, and the vectors `X^k y_j` (`k + cdeg_j ≤ D`) are at least `p` in number.
-/

open Polynomial Matrix

namespace LibBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}

/-- independent columns over `ℂ[X]` -/
def Indep (Y : Matrix n (Fin p) ℂ[X]) : Prop := ∀ f : Fin p → ℂ[X], Y *ᵥ f = 0 → f = 0

/-- a nonzero rational multiple of the Plücker vector of `Y` is polynomial with weighted degree `≤ p D` -/
def PlkHyp (Y : Matrix n (Fin p) ℂ[X]) (s : n → ℕ) (D : ℕ) : Prop :=
  ∃ u w : ℂ[X], u ≠ 0 ∧ w ≠ 0 ∧ ∀ σ : Fin p → n, Function.Injective σ →
    ∃ g : ℂ[X], (X ^ (∑ k, s (σ k)) * g).natDegree ≤ p * D ∧ u * g = w * (Y.submatrix σ id).det

/-- `z` lies in the `ℂ(X)`-span of the columns of `Y` -/
def InSpan (Y : Matrix n (Fin p) ℂ[X]) (z : n → ℂ[X]) : Prop :=
  ∃ a : ℂ[X], a ≠ 0 ∧ ∃ f : Fin p → ℂ[X], a • z = Y *ᵥ f

/-- the conclusion: `p` independent sections of weighted degree `≤ D` -/
def Concl (Y : Matrix n (Fin p) ℂ[X]) (s : n → ℕ) (D : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : ι → n → ℂ[X]), p ≤ Fintype.card ι ∧ LinearIndependent ℂ z ∧
    (∀ i v, (X ^ s v * z i v).natDegree ≤ D) ∧ ∀ i, InSpan Y (z i)

/-- rows shifted by `X^{s v}` -/
noncomputable def sh (s : n → ℕ) (Y : Matrix n (Fin p) ℂ[X]) : Matrix n (Fin p) ℂ[X] :=
  Matrix.of fun v j => X ^ s v * Y v j

/-- column degree -/
noncomputable def cdeg (Z : Matrix n (Fin p) ℂ[X]) (j : Fin p) : ℕ :=
  Finset.univ.sup fun v => (Z v j).natDegree

theorem natDegree_le_cdeg (Z : Matrix n (Fin p) ℂ[X]) (v : n) (j : Fin p) :
    (Z v j).natDegree ≤ cdeg Z j :=
  Finset.le_sup (f := fun v => (Z v j).natDegree) (Finset.mem_univ v)

/-- leading coefficient matrix -/
noncomputable def lead (Z : Matrix n (Fin p) ℂ[X]) : Matrix n (Fin p) ℂ :=
  Matrix.of fun v j => (Z v j).coeff (cdeg Z j)

/-! ### one step: `a • Y' = Y F` with `F` injective -/

theorem step {s : n → ℕ} {D : ℕ} {Y Y' : Matrix n (Fin p) ℂ[X]} (a : ℂ[X]) (ha : a ≠ 0)
    (F : Matrix (Fin p) (Fin p) ℂ[X]) (hY' : a • Y' = Y * F) (hF : ∀ f, F *ᵥ f = 0 → f = 0)
    (hI : Indep Y) (hH : PlkHyp Y s D) :
    Indep Y' ∧ PlkHyp Y' s D ∧ (Concl Y' s D → Concl Y s D) := by
  classical
  have hmv : ∀ f, a • (Y' *ᵥ f) = Y *ᵥ (F *ᵥ f) := fun f => by
    rw [← Matrix.smul_mulVec, hY', Matrix.mulVec_mulVec]
  refine ⟨fun f hf => ?_, ?_, ?_⟩
  · apply hF
    apply hI
    rw [← hmv, hf, smul_zero]
  · obtain ⟨u, w, hu, hw, h⟩ := hH
    have hdetF : F.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hv0 (hF v hv)
    refine ⟨u * F.det, w * a ^ p, mul_ne_zero hu hdetF, mul_ne_zero hw (pow_ne_zero _ ha),
      fun σ hσ => ?_⟩
    obtain ⟨g, hg, hug⟩ := h σ hσ
    refine ⟨g, hg, ?_⟩
    have hm : a ^ p * (Y'.submatrix σ id).det = (Y.submatrix σ id).det * F.det := by
      have h1 : (a • Y').submatrix σ id = Y.submatrix σ id * F := by
        rw [hY', Matrix.submatrix_mul _ _ σ id id Function.bijective_id]
        rfl
      have h2 := congrArg Matrix.det h1
      rw [show (a • Y').submatrix σ id = a • Y'.submatrix σ id from rfl, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul] at h2
      exact h2
    calc u * F.det * g = (u * g) * F.det := by ring
      _ = w * ((Y.submatrix σ id).det * F.det) := by rw [hug]; ring
      _ = w * a ^ p * (Y'.submatrix σ id).det := by rw [← hm]; ring
  · rintro ⟨ι, hι, z, hcard, hli, hdeg, hsp⟩
    refine ⟨ι, hι, z, hcard, hli, hdeg, fun i => ?_⟩
    obtain ⟨b, hb, f, hf⟩ := hsp i
    refine ⟨a * b, mul_ne_zero ha hb, F *ᵥ f, ?_⟩
    rw [← hmv, ← hf, smul_smul]

/-! ### the cancellation of `u` against a primitive Plücker vector -/

theorem cancel {ι : Type*} (m g : ι → ℂ[X]) (hm : ∀ t : ℂ, ∃ i, (m i).eval t ≠ 0) :
    ∀ u w : ℂ[X], u ≠ 0 → w ≠ 0 → (∀ i, u * g i = w * m i) →
      ∃ w' : ℂ[X], w' ≠ 0 ∧ ∀ i, g i = w' * m i := by
  intro u
  induction hN : u.natDegree using Nat.strong_induction_on generalizing u with
  | _ N ih =>
  intro w hu hw h
  by_cases hN0 : N = 0
  · subst hN0
    have hc : u.coeff 0 ≠ 0 := by
      intro h0
      apply hu
      rw [eq_C_of_natDegree_eq_zero hN, h0, C_0]
    refine ⟨C (u.coeff 0)⁻¹ * w, mul_ne_zero (by simpa using hc) hw, fun i => ?_⟩
    have hui := h i
    rw [eq_C_of_natDegree_eq_zero hN] at hui
    calc g i = C (u.coeff 0)⁻¹ * (C (u.coeff 0) * g i) := by
            rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      _ = C (u.coeff 0)⁻¹ * w * m i := by rw [hui, mul_assoc]
  · have hdeg : u.degree ≠ 0 := by
      intro h0
      apply hN0
      rw [← hN, natDegree_eq_of_degree_eq_some h0]; rfl
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root u hdeg
    obtain ⟨i0, hi0⟩ := hm t
    have hwt : w.IsRoot t := by
      have h1 := congrArg (Polynomial.eval t) (h i0)
      rw [eval_mul, eval_mul, ht.eq_zero, zero_mul] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hi0
    set u0 := u /ₘ (X - C t)
    set w0 := w /ₘ (X - C t)
    have hu0 : (X - C t) * u0 = u := mul_divByMonic_eq_iff_isRoot.mpr ht
    have hw0 : (X - C t) * w0 = w := mul_divByMonic_eq_iff_isRoot.mpr hwt
    have hu0' : u0 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hu0; exact hu hu0.symm
    have hw0' : w0 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hw0; exact hw hw0.symm
    have hlt : u0.natDegree < N := by
      rw [← hN, ← hu0, natDegree_mul (X_sub_C_ne_zero t) hu0', natDegree_X_sub_C]
      omega
    refine ih _ hlt u0 rfl w0 hu0' hw0' fun i => ?_
    apply mul_left_cancel₀ (X_sub_C_ne_zero t)
    rw [← mul_assoc, ← mul_assoc, hu0, hw0]
    exact h i

/-! ### degree bookkeeping for a column replacement -/

theorem col_ne_zero {Y : Matrix n (Fin p) ℂ[X]} (hI : Indep Y) (j : Fin p) : ∃ v, Y v j ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have h1 : Y *ᵥ Pi.single j 1 = 0 := by
    funext v
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, h v]
  have h2 := congrFun (hI _ h1) j
  simp at h2

theorem natDegree_le_pred {q : ℂ[X]} {c : ℕ} (h1 : q.natDegree ≤ c) (h2 : q.coeff c = 0) :
    q.natDegree ≤ c - 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · have : q.natDegree ≠ c := by
      intro h; apply hq
      rw [← leadingCoeff_eq_zero, leadingCoeff, h, h2]
    omega

theorem sum_cdeg_lt {s : n → ℕ} {Y Y' : Matrix n (Fin p) ℂ[X]} (j₀ : Fin p)
    (hsame : ∀ v j, j ≠ j₀ → Y' v j = Y v j) (hpos : 1 ≤ cdeg (sh s Y) j₀)
    (hdeg : ∀ v, (X ^ s v * Y' v j₀).natDegree ≤ cdeg (sh s Y) j₀ - 1) :
    ∑ j, cdeg (sh s Y') j < ∑ j, cdeg (sh s Y) j := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = j₀
    · subst hj
      refine Finset.sup_le fun v _ => (hdeg v).trans (Nat.sub_le _ _)
    · refine Finset.sup_le fun v _ => ?_
      show (X ^ s v * Y' v j).natDegree ≤ _
      rw [hsame v j hj]
      exact natDegree_le_cdeg (sh s Y) v j
  · refine ⟨j₀, Finset.mem_univ _, ?_⟩
    have : cdeg (sh s Y') j₀ ≤ cdeg (sh s Y) j₀ - 1 := Finset.sup_le fun v _ => hdeg v
    omega

/-! ### the move at infinity: the leading coefficient matrix has dependent columns -/

theorem lc_step {s : n → ℕ} {Y : Matrix n (Fin p) ℂ[X]} (γ : Fin p → ℂ) (hγ : γ ≠ 0)
    (hL : lead (sh s Y) *ᵥ γ = 0) :
    ∃ F : Matrix (Fin p) (Fin p) ℂ[X], (∀ f, F *ᵥ f = 0 → f = 0) ∧
      (Indep (Y * F) → ∑ j, cdeg (sh s (Y * F)) j < ∑ j, cdeg (sh s Y) j) := by
  classical
  set c := cdeg (sh s Y) with hc
  have hS : (Finset.univ.filter fun j => γ j ≠ 0).Nonempty := by
    by_contra h
    apply hγ
    funext j
    by_contra hj
    exact h ⟨j, by simpa using hj⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image _ c hS
  have hγ₀ : γ j₀ ≠ 0 := by simpa using hj₀
  have hmax' : ∀ l, γ l ≠ 0 → c l ≤ c j₀ := fun l hl => hmax l (by simpa using hl)
  let F : Matrix (Fin p) (Fin p) ℂ[X] := Matrix.of fun l j =>
    if j = j₀ then C (γ l / γ j₀) * X ^ (c j₀ - c l) else if l = j then 1 else 0
  refine ⟨F, fun f hf => ?_, fun hI' => ?_⟩
  · have hj0 : f j₀ = 0 := by
      have := congrFun hf j₀
      simp only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj, Ne.symm hj]) (by simp)] at this
      simpa [hγ₀] using this
    funext l
    have := congrFun hf l
    simp only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [Finset.sum_eq_single l (fun j _ hj => by
      by_cases h : j = j₀
      · simp [h, hj0]
      · simp [h, Ne.symm hj]) (by simp)] at this
    by_cases hl : l = j₀
    · rw [hl]; exact hj0
    · simpa [hl] using this
  · have hsame : ∀ v j, j ≠ j₀ → (Y * F) v j = Y v j := by
      intro v j hj
      simp only [Matrix.mul_apply, F, Matrix.of_apply, if_neg hj]
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
      simp
    have hcol : ∀ v, X ^ s v * (Y * F) v j₀ =
        ∑ l, C (γ l / γ j₀) * (X ^ (c j₀ - c l) * sh s Y v l) := by
      intro v
      simp only [Matrix.mul_apply, F, Matrix.of_apply, Finset.mul_sum, sh]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [if_true]
      ring
    have hdeg : ∀ v, (X ^ s v * (Y * F) v j₀).natDegree ≤ c j₀ := by
      intro v
      rw [hcol]
      refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      by_cases hl : γ l = 0
      · simp [hl]
      · have h1 : (sh s Y v l).natDegree ≤ c l := natDegree_le_cdeg (sh s Y) v l
        have h2 := hmax' l hl
        have h3 : (X ^ (c j₀ - c l) : ℂ[X]).natDegree ≤ c j₀ - c l := natDegree_X_pow_le _
        have h4 : (X ^ (c j₀ - c l) * sh s Y v l).natDegree ≤ c j₀ - c l + c l :=
          natDegree_mul_le_of_le h3 h1
        refine (natDegree_C_mul_le _ _).trans (h4.trans ?_)
        omega
    have hcoeff : ∀ v, (X ^ s v * (Y * F) v j₀).coeff (c j₀) = 0 := by
      intro v
      rw [hcol, finsetSum_coeff]
      have : ∀ l, (C (γ l / γ j₀) * (X ^ (c j₀ - c l) * sh s Y v l)).coeff (c j₀) =
          (γ j₀)⁻¹ * (lead (sh s Y) v l * γ l) := by
        intro l
        rw [coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le _ _)]
        by_cases hl : γ l = 0
        · simp [hl]
        · rw [Nat.sub_sub_self (hmax' l hl)]
          simp only [lead, Matrix.of_apply]
          field_simp
          rfl
      rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.mul_sum]
      have h0 := congrFun hL v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [h0, mul_zero]
    have hpos : 1 ≤ c j₀ := by
      by_contra h0
      push Not at h0
      have hc0 : c j₀ = 0 := by omega
      obtain ⟨v, hv⟩ := col_ne_zero hI' j₀
      have h1 := hdeg v
      have h2 := hcoeff v
      rw [hc0] at h1 h2
      have : X ^ s v * (Y * F) v j₀ = 0 := by
        rw [eq_C_of_natDegree_le_zero h1, h2, C_0]
      exact hv ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ X_ne_zero))
    exact sum_cdeg_lt j₀ hsame hpos fun v => natDegree_le_pred (hdeg v) (hcoeff v)

/-! ### the move at a finite point: `Y(t)` has dependent columns -/

theorem fin_step {s : n → ℕ} {Y : Matrix n (Fin p) ℂ[X]} (t : ℂ) (γ : Fin p → ℂ) (hγ : γ ≠ 0)
    (hY : (Y.map (eval t)) *ᵥ γ = 0) :
    ∃ (Y' : Matrix n (Fin p) ℂ[X]) (F : Matrix (Fin p) (Fin p) ℂ[X]), (X - C t) • Y' = Y * F ∧
      (∀ f, F *ᵥ f = 0 → f = 0) ∧
      (Indep Y' → ∑ j, cdeg (sh s Y') j < ∑ j, cdeg (sh s Y) j) := by
  classical
  set c := cdeg (sh s Y) with hc
  have hS : (Finset.univ.filter fun j => γ j ≠ 0).Nonempty := by
    by_contra h
    apply hγ
    funext j
    by_contra hj
    exact h ⟨j, by simpa using hj⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image _ c hS
  have hγ₀ : γ j₀ ≠ 0 := by simpa using hj₀
  have hmax' : ∀ l, γ l ≠ 0 → c l ≤ c j₀ := fun l hl => hmax l (by simpa using hl)
  set vec : n → ℂ[X] := fun v => ∑ l, Y v l * C (γ l) with hvec
  have hroot : ∀ v, (vec v).IsRoot t := by
    intro v
    have h0 := congrFun hY v
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h0
    simp only [IsRoot, hvec, eval_finsetSum, eval_mul, eval_C]
    exact h0
  set q : n → ℂ[X] := fun v => vec v /ₘ (X - C t) with hq
  have hqv : ∀ v, (X - C t) * q v = vec v := fun v => mul_divByMonic_eq_iff_isRoot.mpr (hroot v)
  let Y' : Matrix n (Fin p) ℂ[X] := Matrix.of fun v j => if j = j₀ then q v else Y v j
  let F : Matrix (Fin p) (Fin p) ℂ[X] := Matrix.of fun l j =>
    if j = j₀ then C (γ l) else if l = j then X - C t else 0
  refine ⟨Y', F, ?_, fun f hf => ?_, fun hI' => ?_⟩
  · ext v j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    by_cases hj : j = j₀
    · subst hj
      simp only [Y', F, Matrix.of_apply, if_true]
      rw [hqv]
    · simp only [Y', F, Matrix.of_apply, if_neg hj]
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
      simp only [if_true]
      ring
  · have hj0 : f j₀ = 0 := by
      have := congrFun hf j₀
      simp only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj, Ne.symm hj]) (by simp)] at this
      simp only [if_true] at this
      exact (mul_eq_zero.mp this).resolve_left (by simpa using hγ₀)
    funext l
    have := congrFun hf l
    simp only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [Finset.sum_eq_single l (fun j _ hj => by
      by_cases h : j = j₀
      · simp [h, hj0]
      · simp [h, Ne.symm hj]) (by simp)] at this
    by_cases hl : l = j₀
    · rw [hl]; exact hj0
    · simp only [if_neg hl, if_true] at this
      exact (mul_eq_zero.mp this).resolve_left (X_sub_C_ne_zero t)
  · have hsame : ∀ v j, j ≠ j₀ → Y' v j = Y v j := fun v j hj => by simp [Y', hj]
    have hcol : ∀ v, (X - C t) * (X ^ s v * Y' v j₀) = ∑ l, C (γ l) * sh s Y v l := by
      intro v
      have : Y' v j₀ = q v := by simp [Y']
      rw [this, mul_left_comm, hqv, hvec]
      simp only [Finset.mul_sum, sh, Matrix.of_apply]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hb : ∀ v, ((X - C t) * (X ^ s v * Y' v j₀)).natDegree ≤ c j₀ := by
      intro v
      rw [hcol]
      refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      by_cases hl : γ l = 0
      · simp [hl]
      · exact (natDegree_C_mul_le _ _).trans
          ((natDegree_le_cdeg (sh s Y) v l).trans (hmax' l hl))
    have hdeg1 : ∀ v, X ^ s v * Y' v j₀ ≠ 0 →
        (X ^ s v * Y' v j₀).natDegree + 1 ≤ c j₀ := by
      intro v hv
      have := hb v
      rw [natDegree_mul (X_sub_C_ne_zero t) hv, natDegree_X_sub_C] at this
      omega
    obtain ⟨v₀, hv₀⟩ := col_ne_zero hI' j₀
    have hpos : 1 ≤ c j₀ := by
      have := hdeg1 v₀ (mul_ne_zero (pow_ne_zero _ X_ne_zero) hv₀)
      omega
    refine sum_cdeg_lt j₀ hsame hpos fun v => ?_
    by_cases hz : X ^ s v * Y' v j₀ = 0
    · rw [hz, natDegree_zero]; exact Nat.zero_le _
    · have := hdeg1 v hz
      have h2 : (X ^ s v * Y' v j₀).natDegree ≤ c j₀ - 1 := by omega
      exact h2

/-! ### the reduced case -/

theorem final {s : n → ℕ} {D : ℕ} {Y : Matrix n (Fin p) ℂ[X]} (hI : Indep Y) (hH : PlkHyp Y s D)
    (hlead : ∀ γ, lead (sh s Y) *ᵥ γ = 0 → γ = 0)
    (hfin : ∀ t : ℂ, ∀ γ, (Y.map (eval t)) *ᵥ γ = 0 → γ = 0) : Concl Y s D := by
  classical
  set c := cdeg (sh s Y) with hc
  have hsum : ∑ j, c j ≤ p * D := by
    obtain ⟨σ, hσ, hdet⟩ := exists_minor_ne_zero (lead (sh s Y)) hlead
    have hL := coeff_det_colDeg ((sh s Y).submatrix σ id) c
      (fun i j => natDegree_le_cdeg (sh s Y) (σ i) j)
    have hZ : ((sh s Y).submatrix σ id).det = X ^ (∑ k, s (σ k)) * (Y.submatrix σ id).det := by
      have : (sh s Y).submatrix σ id =
          Matrix.of fun i j => X ^ s (σ i) * (Y.submatrix σ id) i j := rfl
      rw [this, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum]
    have hcoef : ((sh s Y).submatrix σ id).det.coeff (∑ j, c j) ≠ 0 := by
      rw [hL.2]; exact hdet
    have hZ0 : ((sh s Y).submatrix σ id).det ≠ 0 := fun h0 => hcoef (by rw [h0, coeff_zero])
    obtain ⟨u, w, hu, hw, h⟩ := hH
    choose g hg hug using h
    have hm : ∀ t : ℂ, ∃ τ : {τ : Fin p → n // Function.Injective τ},
        ((Y.submatrix τ.1 id).det).eval t ≠ 0 := by
      intro t
      obtain ⟨τ, hτ, hτd⟩ := exists_minor_ne_zero (Y.map (eval t)) (hfin t)
      refine ⟨⟨τ, hτ⟩, ?_⟩
      rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
      exact hτd
    obtain ⟨w', hw', hgw⟩ := cancel (fun τ : {τ : Fin p → n // Function.Injective τ} =>
      (Y.submatrix τ.1 id).det) (fun τ => g τ.1 τ.2) hm u w hu hw (fun τ => hug τ.1 τ.2)
    have h1 := hg σ hσ
    rw [show g σ hσ = _ from hgw ⟨σ, hσ⟩] at h1
    have h2 : (w' * ((sh s Y).submatrix σ id).det).natDegree ≤ p * D := by
      rw [hZ]
      convert h1 using 2
      ring
    rw [natDegree_mul hw' hZ0] at h2
    have h3 := le_natDegree_of_ne_zero hcoef
    omega
  let ι := Σ j : Fin p, Fin (D + 1 - c j)
  let z : ι → n → ℂ[X] := fun i v => X ^ (i.2 : ℕ) * Y v i.1
  refine ⟨ι, inferInstance, z, ?_, ?_, ?_, ?_⟩
  · simp only [ι, Fintype.card_sigma, Fintype.card_fin]
    have h1 : ∑ j : Fin p, (D + 1) ≤ ∑ j, (D + 1 - c j) + ∑ j, c j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => by omega
    have h0 : ∑ j : Fin p, (D + 1) = p * D + p := by simp; ring
    rw [h0] at h1
    generalize p * D = M at *
    omega
  · rw [Fintype.linearIndependent_iff]
    rintro g hg ⟨j, k⟩
    set f : Fin p → ℂ[X] := fun j => ∑ k : Fin (D + 1 - c j), C (g ⟨j, k⟩) * X ^ (k : ℕ) with hf
    have hYf : Y *ᵥ f = 0 := by
      rw [← hg]
      funext v
      simp only [Matrix.mulVec, dotProduct, hf, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply,
        z, smul_eq_C_mul]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have := congrArg (fun q => q.coeff k) (congrFun (hI f hYf) j)
    simp only [hf, finsetSum_coeff, coeff_C_mul_X_pow, Pi.zero_apply, coeff_zero] at this
    rw [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [if_neg (fun h => hk' (Fin.ext h).symm)]) (by simp)] at this
    simpa using this
  · rintro ⟨j, k⟩ v
    show (X ^ s v * (X ^ (k : ℕ) * Y v j)).natDegree ≤ D
    have hk := k.2
    have h1 : (sh s Y v j).natDegree ≤ c j := natDegree_le_cdeg _ _ _
    have : X ^ s v * (X ^ (k : ℕ) * Y v j) = X ^ (k : ℕ) * sh s Y v j := by
      simp only [sh, Matrix.of_apply]; ring
    rw [this]
    refine (natDegree_mul_le_of_le (natDegree_X_pow_le _) h1).trans ?_
    omega
  · rintro ⟨j, k⟩
    refine ⟨1, one_ne_zero, Pi.single j (X ^ (k : ℕ)), ?_⟩
    funext v
    simp [z, Matrix.mulVec_single, mul_comm]

/-! ### the core theorem -/

theorem core_aux {s : n → ℕ} {D : ℕ} : ∀ N (Y : Matrix n (Fin p) ℂ[X]),
    ∑ j, cdeg (sh s Y) j = N → Indep Y → PlkHyp Y s D → Concl Y s D := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Y hN hI hH
  by_cases hlead : ∀ γ, lead (sh s Y) *ᵥ γ = 0 → γ = 0
  · by_cases hfin : ∀ t : ℂ, ∀ γ, (Y.map (eval t)) *ᵥ γ = 0 → γ = 0
    · exact final hI hH hlead hfin
    · push Not at hfin
      obtain ⟨t, γ, hγ, hγ0⟩ := hfin
      obtain ⟨Y', F, hY', hF, hlt⟩ := fin_step (s := s) t γ hγ0 hγ
      obtain ⟨hI', hH', hC⟩ := step _ (X_sub_C_ne_zero t) F hY' hF hI hH
      exact hC (ih _ (hN ▸ hlt hI') Y' rfl hI' hH')
  · push Not at hlead
    obtain ⟨γ, hγ, hγ0⟩ := hlead
    obtain ⟨F, hF, hlt⟩ := lc_step (s := s) γ hγ0 hγ
    obtain ⟨hI', hH', hC⟩ := step 1 one_ne_zero F (by rw [one_smul]) hF hI hH
    exact hC (ih _ (hN ▸ hlt hI') _ rfl hI' hH')

/-- **Core theorem** (sections of a subbundle of a split bundle on `ℙ¹` whose determinant has a
nonzero section). -/
theorem core {s : n → ℕ} {D : ℕ} (Y : Matrix n (Fin p) ℂ[X]) (hI : Indep Y) (hH : PlkHyp Y s D) :
    Concl Y s D :=
  core_aux _ Y rfl hI hH

end LibBundle
