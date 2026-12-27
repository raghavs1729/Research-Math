import P.Linalg.ModelDefs

/-!
# Linalg/ModelOpt — B1.7 (balancing)

* `ratio`: at a feasible point with `Big`, `m_l T < 4` for every list `l` (trios.md l.57).
* `balance`: the listwise shift of the ends to equal masses keeps feasibility and `Big` (l.59).
* `Opt`: a feasible balanced point with `Big` maximizing `W` on the whole polytope (l.61); existence
  and the matchings are in `ModelMatch.lean`.
-/

open Matrix Module Set Topology

noncomputable section

namespace Circle

namespace Model

variable {m₁ m₂ m₃ : ℕ}

theorem cnt_pos (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    (0 : ℝ) < cnt m₁ m₂ m₃ l := by
  fin_cases l <;> simpa [cnt]

theorem TT_pos (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) : 0 < TT m₁ m₂ m₃ :=
  Finset.sum_pos (fun l _ => one_div_pos.2 (cnt_pos h₁ h₂ h₃ l)) Finset.univ_nonempty

theorem Tri.path_of_sum_zero {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ} {b e : Idx m₁ m₂ m₃ → ℝ}
    (h : Tri K b e) {c : Fin 3 → ℝ} (hc : ∑ l, c l = 0) (t : ℝ) :
    Tri K (b + t • (0 : Idx m₁ m₂ m₃ → ℝ)) (e + t • lift c) := by
  intro i j k
  rw [map_add, map_add, map_smul, map_smul, tri_lift, hc]
  simpa using h i j k

/-- **B1.7, count ratio** `m_l T < 4` -/
theorem ratio (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ}
    (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h0 : Ord b e) (ht : Tri K b e) (hB : Big b e)
    (l : Fin 3) : cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃ < 4 := by
  by_contra hcon
  push Not at hcon
  have hpos := cnt_pos h₁ h₂ h₃
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : Fin 3, l₁ ≠ l := exists_ne l
  set N := ms b e l₁ + 1
  have hN : 0 < N := by have := ms_nonneg h0 l₁; positivity
  set c : Fin 3 → ℝ := fun l' => if l' = l then N * (TT m₁ m₂ m₃ - 1 / cnt m₁ m₂ m₃ l)
    else -(N * (1 / cnt m₁ m₂ m₃ l'))
  have hc : ∑ l', c l' = 0 := by
    have : ∀ l', c l' = (if l' = l then N * TT m₁ m₂ m₃ else 0) - N * (1 / cnt m₁ m₂ m₃ l') := by
      intro l'
      by_cases h : l' = l
      · subst h; simp only [c, ite_true]; ring
      · simp only [c, ite_eq_right h]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, TT]
    ring
  have hu : ∀ l', uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) l' =
      if l' = l then N * (cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃ - 1) else -N := by
    intro l'
    rw [uvec_lift]
    have := (hpos l').ne'
    by_cases h : l' = l
    · subst h; simp only [c, ite_true]; field_simp
    · simp only [c, ite_eq_right h]; field_simp
  have hsum : ∑ l', uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) l' =
      N * (cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃) - 3 * N := by
    have : ∀ l', uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) l' =
        (if l' = l then N * (cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃) else 0) - N := by
      intro l'; rw [hu]; by_cases h : l' = l <;> simp [h]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have key : N * 4 ≤ N * (cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃) := mul_le_mul_of_nonneg_left hcon hN.le
  have hO := path hK (δb := 0) (δe := lift c) h0 (fun t _ => ht.path_of_sum_zero hc t) (by
    intro t ht01 l'
    simp only [ms_path, Finset.sum_add_distrib, ← Finset.mul_sum, map_zero, Pi.zero_apply,
      sub_zero, hsum]
    have h1 := hB l'
    have h2 : 0 ≤ (N * (cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃) - 3 * N) +
        uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) l' := by
      rw [hu]; by_cases h : l' = l
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_right h]; linarith
    have h3 := mul_nonneg ht01.1 h2
    linarith)
  have h4 := ms_nonneg hO l₁
  rw [ms_add, hu, ite_eq_right hl₁, map_zero, Pi.zero_apply] at h4
  simp only [N] at h4
  linarith

/-- all three masses equal (to `W/T`) -/
def Bal (b e : Idx m₁ m₂ m₃ → ℝ) : Prop := ∀ l, ms b e l = Wf b e / TT m₁ m₂ m₃

/-- the listwise constants moving the masses to `W/T` -/
def balc (b e : Idx m₁ m₂ m₃ → ℝ) : Fin 3 → ℝ := fun l =>
  (Wf b e / TT m₁ m₂ m₃ - ms b e l) / cnt m₁ m₂ m₃ l

theorem sum_balc (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (b e : Idx m₁ m₂ m₃ → ℝ) :
    ∑ l, balc b e l = 0 := by
  have hT := (TT_pos h₁ h₂ h₃).ne'
  simp only [balc, sub_div, Finset.sum_sub_distrib, ← Wf_eq]
  have : ∑ l, Wf b e / TT m₁ m₂ m₃ / (cnt m₁ m₂ m₃ l : ℝ) =
      Wf b e / TT m₁ m₂ m₃ * TT m₁ m₂ m₃ := by
    calc _ = ∑ l, Wf b e / TT m₁ m₂ m₃ * (1 / (cnt m₁ m₂ m₃ l : ℝ)) :=
          Finset.sum_congr rfl fun l _ => by ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [this, div_mul_cancel₀ _ hT, sub_self]

theorem uvec_balc (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (b e : Idx m₁ m₂ m₃ → ℝ) (l : Fin 3) :
    uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (balc b e)) l =
      Wf b e / TT m₁ m₂ m₃ - ms b e l := by
  rw [uvec_lift, balc, mul_div_cancel₀ _ (cnt_pos h₁ h₂ h₃ l).ne']

theorem Wf_shift (b e : Idx m₁ m₂ m₃ → ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {c : Fin 3 → ℝ} (hc : ∑ l, c l = 0) : Wf b (e + lift c) = Wf b e := by
  simp only [Wf_eq]
  have : ∀ l, ms b (e + lift c) l / cnt m₁ m₂ m₃ l = ms b e l / cnt m₁ m₂ m₃ l + c l := by
    intro l
    have h := ms_add b e 0 (lift c) l
    rw [add_zero, map_zero, Pi.zero_apply, sub_zero, uvec_lift] at h
    rw [h, add_div, mul_div_cancel_left₀ _ (cnt_pos h₁ h₂ h₃ l).ne']
  rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, hc, add_zero]

theorem bal_balance (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (b e : Idx m₁ m₂ m₃ → ℝ) :
    Bal b (e + lift (balc b e)) := by
  intro l
  rw [Wf_shift b e h₁ h₂ h₃ (sum_balc h₁ h₂ h₃ b e)]
  have h := ms_add b e 0 (lift (balc b e)) l
  rw [add_zero, map_zero, Pi.zero_apply, sub_zero, uvec_balc h₁ h₂ h₃] at h
  rw [h]; ring

theorem big_of_bal {b e : Idx m₁ m₂ m₃ → ℝ} (h : Bal b e) :
    Big b e ↔ 1 < 4 * (Wf b e / TT m₁ m₂ m₃) := by
  constructor
  · intro hB
    have := hB 0
    rw [Fin.sum_univ_three, h 0, h 1, h 2] at this; linarith
  · intro hW l
    rw [Fin.sum_univ_three, h 0, h 1, h 2, h l]; linarith

/-- `4 W/T > 1` at any feasible point with `Big` -/
theorem four_W (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ}
    (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h0 : Ord b e) (ht : Tri K b e) (hB : Big b e) :
    1 < 4 * (Wf b e / TT m₁ m₂ m₃) := by
  have hT := TT_pos h₁ h₂ h₃
  have hpos := cnt_pos h₁ h₂ h₃
  set la : Fin 3 → ℝ := fun l => 4 / (cnt m₁ m₂ m₃ l * TT m₁ m₂ m₃) with hla
  have hla1 : ∀ l, 1 < la l := fun l => by
    rw [hla, one_lt_div (mul_pos (hpos l) hT)]; exact ratio h₁ h₂ h₃ hK h0 ht hB l
  have hlas : ∑ l, la l = 4 := by
    have : ∀ l, la l = 4 / TT m₁ m₂ m₃ * (1 / cnt m₁ m₂ m₃ l) := fun l => by
      have := (hpos l).ne'
      simp only [hla]; field_simp
    rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hT.ne'
  have hW : 4 * (Wf b e / TT m₁ m₂ m₃) = ∑ l, la l * ms b e l := by
    rw [Wf_eq, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hpos l).ne'
    simp only [hla]; field_simp
  rw [hW]
  have h4 : ∀ l, (la l - 1) * (1 - ∑ l', ms b e l') < (la l - 1) * ms b e l := fun l =>
    mul_lt_mul_of_pos_left (by have := hB l; linarith) (by have := hla1 l; linarith)
  have a0 := h4 0; have a1 := h4 1; have a2 := h4 2
  rw [Fin.sum_univ_three] at hlas a0 a1 a2 ⊢
  have hid : (la 0 - 1) * (1 - (ms b e 0 + ms b e 1 + ms b e 2)) +
      (la 1 - 1) * (1 - (ms b e 0 + ms b e 1 + ms b e 2)) +
      (la 2 - 1) * (1 - (ms b e 0 + ms b e 1 + ms b e 2)) =
      1 - (ms b e 0 + ms b e 1 + ms b e 2) := by
    linear_combination (1 - (ms b e 0 + ms b e 1 + ms b e 2)) * hlas
  linarith

/-- **B1.7, balancing** -/
theorem balance (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ}
    (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h0 : Ord b e) (ht : Tri K b e) (hB : Big b e) :
    Ord b (e + lift (balc b e)) ∧ Tri K b (e + lift (balc b e)) ∧
      Big b (e + lift (balc b e)) := by
  have hs := sum_balc h₁ h₂ h₃ b e
  have hW := four_W h₁ h₂ h₃ hK h0 ht hB
  have h1 := path hK (δb := 0) (δe := lift (balc b e)) h0 (fun t _ => ht.path_of_sum_zero hs t) (by
    intro t ht01 l'
    simp only [ms_path, Finset.sum_add_distrib, ← Finset.mul_sum, map_zero, Pi.zero_apply,
      sub_zero, uvec_balc h₁ h₂ h₃]
    have h1 := hB l'
    rw [Fin.sum_univ_three] at h1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h2 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ht01.2)
    have h3 := mul_le_mul_of_nonneg_left hW.le ht01.1
    rcases ht01.1.eq_or_lt with h | h
    · subst h; linarith
    · have h4 := mul_lt_mul_of_pos_left hW h
      linarith)
  have h2 := ht.path_of_sum_zero hs 1
  simp only [smul_zero, add_zero, one_smul] at h1 h2
  exact ⟨h1, h2, (big_of_bal (bal_balance h₁ h₂ h₃ b e)).2
    (by rw [Wf_shift b e h₁ h₂ h₃ hs]; exact hW)⟩

/-- a balanced feasible point with `Big` maximizing `W` on the polytope -/
structure Opt (K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ) (b e : Idx m₁ m₂ m₃ → ℝ) : Prop where
  ord : Ord b e
  tri : Tri K b e
  bal : Bal b e
  big : Big b e
  max : ∀ b' e', Ord b' e' → Tri K b' e' → Wf b' e' ≤ Wf b e

end Model

end Circle
