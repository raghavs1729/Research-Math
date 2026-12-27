import P.S3.FocalMatrix

/-!
# The adapted basis `E ⊕ span{e_l}` (B3.1, focallocus.md l.33–37)

With nonempty lists, `rep l` is the first coordinate of list `l` and `eVec l = e_{rep l}`. The basis
matrix `Bm = 1 − N` has columns `e_{rep l}` at the representatives and `e_a − e_{rep (list a)}`
elsewhere (a basis of `E`); `N² = 0`, so `Bm⁻¹ = 1 + N`. In these coordinates the list sums are the
coordinates at the representatives (`listSum_Bm`), and `J(x, ·, ·) = 0` once one argument is in `E`.
-/

open Matrix Circle Fuchs

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- nonempty lists -/
structure Nonempty3 (m₁ m₂ m₃ : ℕ) : Prop where
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃

/-- the representative (first coordinate) of each list -/
def rep (hn : Nonempty3 m₁ m₂ m₃) : Fin 3 → Idx m₁ m₂ m₃ :=
  ![Sum.inl ⟨0, hn.h₁⟩, Sum.inr (Sum.inl ⟨0, hn.h₂⟩), Sum.inr (Sum.inr ⟨0, hn.h₃⟩)]

theorem listOf_rep (hn : Nonempty3 m₁ m₂ m₃) (l : Fin 3) : listOf (rep hn l) = l := by
  fin_cases l <;> rfl

theorem rep_injective (hn : Nonempty3 m₁ m₂ m₃) : Function.Injective (rep hn) := fun l l' h => by
  rw [← listOf_rep hn l, ← listOf_rep hn l', h]

theorem eVec_eq_single (hn : Nonempty3 m₁ m₂ m₃) (l : Fin 3) :
    (eVec l : Idx m₁ m₂ m₃ → ℂ) = Pi.single (rep hn l) 1 := by
  funext a
  fin_cases l <;> rcases a with i | j | k <;>
    simp [eVec, rep, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- `a` is a representative -/
def IsRep (hn : Nonempty3 m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) : Prop := a = rep hn (listOf a)

instance (hn : Nonempty3 m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) : Decidable (IsRep hn a) := by
  unfold IsRep; infer_instance

/-- `N`: column `b` (non-representative) is `e_{rep (list b)}` -/
def Nmat (hn : Nonempty3 m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun a b =>
  if ¬ IsRep hn b ∧ a = rep hn (listOf b) then 1 else 0

/-- the adapted basis matrix -/
def Bm (hn : Nonempty3 m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := 1 - Nmat hn

theorem Nmat_sq (hn : Nonempty3 m₁ m₂ m₃) : Nmat hn * Nmat hn = 0 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : ¬ IsRep hn c ∧ b = rep hn (listOf c)
  · have hb : IsRep hn b := by
      unfold IsRep; rw [h.2, listOf_rep]
    simp [Nmat, hb]
  · simp [Nmat, h]

theorem Bm_mul_inv (hn : Nonempty3 m₁ m₂ m₃) : Bm hn * (1 + Nmat hn) = 1 := by
  rw [Bm, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Nmat_sq]; abel

theorem isUnit_det_Bm (hn : Nonempty3 m₁ m₂ m₃) : IsUnit (Bm hn).det :=
  isUnit_iff_ne_zero.mpr fun h0 => by
    have := congrArg det (Bm_mul_inv hn)
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this

theorem sum_filter_Nmat (hn : Nonempty3 m₁ m₂ m₃) (l : Fin 3) (b : Idx m₁ m₂ m₃) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Nmat hn a b =
      if ¬ IsRep hn b ∧ listOf b = l then 1 else 0 := by
  classical
  by_cases hb : IsRep hn b
  · simp [Nmat, hb]
  · simp only [Nmat, hb, not_false_eq_true, true_and]
    rw [Finset.sum_ite_eq']
    simp [listOf_rep]

theorem sum_filter_eq_rep (hn : Nonempty3 m₁ m₂ m₃) (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x b =
      x (rep hn l) + ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l),
        if ¬ IsRep hn b then x b else 0 := by
  classical
  have hmem : rep hn l ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l) := by
    simp [listOf_rep]
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hr : IsRep hn (rep hn l) := by unfold IsRep; rw [listOf_rep]
  rw [if_neg (not_not.mpr hr), zero_add]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_erase.mp hb
  have hl : listOf b = l := (Finset.mem_filter.mp hb'.2).2
  have : ¬ IsRep hn b := fun h => hb'.1 (by rw [h, hl])
  rw [if_pos this]

/-- the list sums in adapted coordinates are the coordinates at the representatives -/
theorem listSum_Bm (hn : Nonempty3 m₁ m₂ m₃) (x : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) :
    listSum l (Bm hn *ᵥ x) = x (rep hn l) := by
  classical
  show ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), (Bm hn *ᵥ x) v = _
  have hN : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Nmat hn *ᵥ x) a =
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l),
        if ¬ IsRep hn b then x b else 0 := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_filter_Nmat, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : IsRep hn b <;> by_cases h2 : listOf b = l <;> simp [h1, h2]
  simp only [Bm, sub_mulVec, one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib, hN]
  rw [sum_filter_eq_rep hn l x]; ring

/-- a column of `Bm` paired with a function of the list -/
theorem sum_Bm_col (hn : Nonempty3 m₁ m₂ m₃) (g : Fin 3 → ℂ) (a : Idx m₁ m₂ m₃) :
    ∑ c, Bm hn c a * g (listOf c) = if IsRep hn a then g (listOf a) else 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ listOf]
  have hfib : ∀ l : Fin 3, ∑ c ∈ Finset.univ.filter (fun c : Idx m₁ m₂ m₃ => listOf c = l),
      Bm hn c a * g (listOf c) = g l * (if rep hn l = a then 1 else 0) := by
    intro l
    have e : ∀ c ∈ Finset.univ.filter (fun c : Idx m₁ m₂ m₃ => listOf c = l),
        Bm hn c a * g (listOf c) = g l * (Bm hn *ᵥ Pi.single a 1) c := fun c hc => by
      rw [(Finset.mem_filter.mp hc).2, mulVec_single_one]; simp [mul_comm]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have := listSum_Bm hn (Pi.single a 1) l
    rw [show listSum l (Bm hn *ᵥ Pi.single a 1) = ∑ v ∈ Finset.univ.filter
      (fun v : Idx m₁ m₂ m₃ => listOf v = l), (Bm hn *ᵥ Pi.single a 1) v from rfl] at this
    rw [this, Pi.single_apply]
  simp only [hfib]
  by_cases ha : IsRep hn a
  · rw [if_pos ha]
    rw [Finset.sum_eq_single (listOf a)]
    · rw [if_pos ha.symm, mul_one]
    · intro l _ hl
      rw [if_neg (fun h => hl (by rw [← h, listOf_rep])), mul_zero]
    · simp
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg (fun h => ha (by unfold IsRep; rw [← h, listOf_rep])), mul_zero]

/-- a form depending only on the lists, in adapted coordinates -/
theorem sum_Bm_Bm (hn : Nonempty3 m₁ m₂ m₃) (f : Fin 3 → Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃) :
    ∑ c, ∑ d, Bm hn c a * f (listOf c) (listOf d) * Bm hn d b =
      if IsRep hn a ∧ IsRep hn b then f (listOf a) (listOf b) else 0 := by
  have h1 : ∀ c, ∑ d, Bm hn c a * f (listOf c) (listOf d) * Bm hn d b =
      Bm hn c a * (if IsRep hn b then f (listOf c) (listOf b) else 0) := fun c => by
    rw [← sum_Bm_col hn (fun l => f (listOf c) l) b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  simp only [h1]
  by_cases hb : IsRep hn b
  · simp only [if_pos hb]
    rw [sum_Bm_col hn (fun l => f l (listOf b)) a]
    by_cases ha : IsRep hn a <;> simp [ha, hb]
  · simp [hb]

/-- the `J`-part of `M(0, w, p)` in adapted coordinates lives on the representatives -/
theorem adapted_J (hn : Nonempty3 m₁ m₂ m₃) (p : Fin 3 → ℂ) (a b : Idx m₁ m₂ m₃) :
    (((Bm hn)ᵀ * contract (Jform (F := ℂ)) (eOf p) * Bm hn : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)) a b =
      if IsRep hn a ∧ IsRep hn b then ∑ l, p l * lcF l (listOf a) (listOf b) else 0 := by
  have hJ : ∀ c d : Idx m₁ m₂ m₃, contract (Jform (F := ℂ)) (eOf p) c d =
      ∑ l, p l * lcF l (listOf c) (listOf d) := by
    intro c d
    simp only [contract, eOf, Finset.sum_apply, Pi.smul_apply, eVec_eq_single hn, smul_eq_mul,
      Jform_eq_lcF, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (rep hn l)]
    · simp [listOf_rep]
    · intro u _ hu; simp [hu]
    · simp
  rw [← sum_Bm_Bm hn (fun l l' => ∑ l'', p l'' * lcF l'' l l') a b]
  simp only [Matrix.mul_apply, transpose_apply, hJ, Finset.sum_mul]
  rw [Finset.sum_comm]

end S3
