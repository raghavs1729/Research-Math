import P.Linalg.ModelRank
import P.RationalSolution

/-!
# Linalg/ModelRat — B1.10: rational endpoints, and the linear part of B1.7–B1.10 in one statement

With full rank on both sides, equal masses, and integer right-hand sides, one translation of sum zero
makes all endpoints rational (PROOF.md l.53–61, minimuminputs.md l.14–20): the starts agree with a
rational solution up to such a translation; after it the ends agree with a rational solution up to
listwise constants `c_l` of sum zero; `c_l = (a − rational)/m_l` gives `a·Σ 1/m_l ∈ ℚ`.

`exists_model` collects B1.7–B1.10.
-/

open Matrix Module Set Topology

noncomputable section

namespace Circle

namespace Model

variable {m₁ m₂ m₃ : ℕ} {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ}

/-- the rational numbers inside `ℝ` -/
def QQ : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem mem_QQ {x : ℝ} : x ∈ QQ ↔ ∃ q : ℚ, x = q := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩

/-- a consistent system of triple equations with integer right-hand sides has a rational solution -/
theorem exists_rat (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) (κ : Fin m₁ → Fin m₂ → Fin m₃ → ℤ)
    (x : Idx m₁ m₂ m₃ → ℝ) (hx : ∀ i j k, P i j k → tri i j k x = κ i j k) :
    ∃ y : Idx m₁ m₂ m₃ → ℝ, (∀ v, y v ∈ QQ) ∧ ∀ i j k, P i j k → tri i j k y = κ i j k := by
  classical
  set A : Matrix (Fin m₁ × Fin m₂ × Fin m₃) (Idx m₁ m₂ m₃) ℚ := Matrix.of fun t v =>
    if P t.1 t.2.1 t.2.2 then (if v = Sum.inl t.1 then 1 else 0) +
      (if v = Sum.inr (Sum.inl t.2.1) then 1 else 0) +
      (if v = Sum.inr (Sum.inr t.2.2) then 1 else 0) else 0
  obtain ⟨y, hy⟩ := exists_rat_solution A
    (fun t => if P t.1 t.2.1 t.2.2 then (κ t.1 t.2.1 t.2.2 : ℚ) else 0) x (by
      funext ⟨i, j, k⟩
      by_cases h : P i j k
      · have := hx i j k h
        rw [tri_apply] at this
        have hA : ∀ v, ((A (i, j, k) v : ℚ) : ℝ) = (if v = Sum.inl i then 1 else 0) +
            (if v = Sum.inr (Sum.inl j) then 1 else 0) +
            (if v = Sum.inr (Sum.inr k) then 1 else 0) := fun v => by
          simp only [A, of_apply, h, ite_true]; split_ifs <;> norm_num
        show ∑ v, ((A (i, j, k) v : ℚ) : ℝ) * x v = _
        simp only [hA, h, ite_true, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        rw [this]; push_cast; rfl
      · simp [A, mulVec, dotProduct, h])
  refine ⟨fun v => y v, fun v => mem_QQ.2 ⟨_, rfl⟩, fun i j k h => ?_⟩
  have h1 := congrFun hy (i, j, k)
  simp only [A, mulVec, dotProduct, of_apply, h, ite_true, add_mul, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ] at h1
  rw [tri_apply]
  exact_mod_cast h1

theorem uvec_mem_QQ {x : Idx m₁ m₂ m₃ → ℝ} (hx : ∀ v, x v ∈ QQ) (l : Fin 3) : uvec x l ∈ QQ := by
  rw [uvec_apply]; exact sum_mem fun v _ => hx v

/-- **B1.10** -/
theorem exists_translate_rat (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {b e : Idx m₁ m₂ m₃ → ℝ}
    (hbal : Bal b e) (hL : rk (fun i j k => tri i j k b = K i j k) + 2 = m₁ + m₂ + m₃)
    (hR : rk (fun i j k => tri i j k e = K i j k + 1) + 2 = m₁ + m₂ + m₃) :
    ∃ c : Fin 3 → ℝ, ∑ l, c l = 0 ∧ ∀ v, b v + c (listOf v) ∈ QQ ∧ e v + c (listOf v) ∈ QQ := by
  obtain ⟨y, hyQ, hy⟩ := exists_rat (fun i j k => tri i j k b = K i j k) K b fun _ _ _ h => h
  obtain ⟨z, hzQ, hz⟩ := exists_rat (fun i j k => tri i j k e = K i j k + 1)
    (fun i j k => K i j k + 1) e fun _ _ _ h => by rw [h]; push_cast; ring
  obtain ⟨c, hc, hbc⟩ := lift_of_ann h₁ h₂ h₃ (v := y - b)
    (ker_of_full h₁ h₂ h₃ hL fun i j k h => by rw [map_sub, hy i j k h, h, sub_self])
  obtain ⟨c', hc', hec⟩ := lift_of_ann h₁ h₂ h₃ (v := z - e)
    (ker_of_full h₁ h₂ h₃ hR fun i j k h => by
      rw [map_sub, hz i j k h, h]; push_cast; ring)
  have hb : b + lift c = y := by rw [← hbc]; abel
  have hcntQ : ∀ l, (cnt m₁ m₂ m₃ l : ℝ) ∈ QQ := fun l => natCast_mem _ _
  -- masses
  set a := Wf b e / TT m₁ m₂ m₃
  have hm : ∀ l, c l - c' l = (a - (uvec z l - uvec y l)) / cnt m₁ m₂ m₃ l := by
    intro l
    have hl := hbal l
    have h1 : uvec y l = uvec b l + cnt m₁ m₂ m₃ l * c l := by
      rw [← hb, map_add, Pi.add_apply, uvec_lift]
    have h2 : uvec z l = uvec e l + cnt m₁ m₂ m₃ l * c' l := by
      rw [← uvec_lift, ← hec, map_sub, Pi.sub_apply]; ring
    rw [ms, map_sub, Pi.sub_apply] at hl
    change _ = a at hl
    rw [eq_div_iff (cnt_pos h₁ h₂ h₃ l).ne', ← hl, h1, h2]; ring
  have hTQ : TT m₁ m₂ m₃ ∈ QQ := sum_mem fun l _ => div_mem (one_mem _) (hcntQ l)
  have hrQ : ∀ l, uvec z l - uvec y l ∈ QQ := fun l =>
    sub_mem (uvec_mem_QQ hzQ l) (uvec_mem_QQ hyQ l)
  have haT : a * TT m₁ m₂ m₃ = ∑ l, (uvec z l - uvec y l) / cnt m₁ m₂ m₃ l := by
    have h0 : ∑ l, (c l - c' l) = 0 := by rw [Finset.sum_sub_distrib, hc, hc', sub_zero]
    simp only [hm, sub_div a, Finset.sum_sub_distrib] at h0
    have h1 : ∑ l, a / (cnt m₁ m₂ m₃ l : ℝ) = a * TT m₁ m₂ m₃ := by
      rw [TT, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1] at h0
    linarith
  have haQ : a ∈ QQ := by
    have h1 : a * TT m₁ m₂ m₃ ∈ QQ := by
      rw [haT]; exact sum_mem fun l _ => div_mem (hrQ l) (hcntQ l)
    have h2 := div_mem h1 hTQ
    rwa [mul_div_cancel_right₀ _ (TT_pos h₁ h₂ h₃).ne'] at h2
  refine ⟨c, hc, fun v => ⟨by have := hyQ v; rwa [← hb] at this, ?_⟩⟩
  have h1 : e v + c (listOf v) = z v + (c (listOf v) - c' (listOf v)) := by
    have := congrFun hec v
    simp only [Pi.sub_apply, lift] at this
    linarith
  rw [h1, hm]
  exact add_mem (hzQ v) (div_mem (sub_mem haQ (hrQ _)) (hcntQ _))

/-- **B1.7–B1.10**, linear part: from one feasible point with `F > 1`, a feasible point with `F > 1`,
equal masses, uniform matchings and full ranks on both sides, and rational endpoints. -/
theorem exists_model (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hK : Nondeg K)
    {b₀ e₀ : Idx m₁ m₂ m₃ → ℝ} (h0 : Ord b₀ e₀) (ht : Tri K b₀ e₀) (hB : Big b₀ e₀) :
    ∃ b e, Ord b e ∧ Tri K b e ∧ Big b e ∧ (∀ l l', ms b e l = ms b e l') ∧
      Matching (fun i j k => tri i j k b = K i j k) ∧
      Matching (fun i j k => tri i j k e = K i j k + 1) ∧
      rk (fun i j k => tri i j k b = K i j k) + 2 = m₁ + m₂ + m₃ ∧
      rk (fun i j k => tri i j k e = K i j k + 1) + 2 = m₁ + m₂ + m₃ ∧
      ∀ v, b v ∈ QQ ∧ e v ∈ QQ := by
  obtain ⟨b₁, e₁, hO₁⟩ := exists_opt h₁ h₂ h₃ hK h0 ht hB
  obtain ⟨b, e, hO, hL, hR⟩ := exists_full h₁ h₂ h₃ hK hO₁
  obtain ⟨c, hc, hQ⟩ := exists_translate_rat h₁ h₂ h₃ hO.bal hL hR
  have ht : ∀ (x : Idx m₁ m₂ m₃ → ℝ) i j k, tri i j k (x + lift c) = tri i j k x := fun x i j k => by
    rw [map_add, tri_lift, hc, add_zero]
  refine ⟨b + lift c, e + lift c, hO.ord.translate c, hO.tri.translate hc, fun l => ?_,
    fun l l' => ?_, ?_, ?_, ?_, ?_, hQ⟩
  · simp only [ms_translate]; exact hO.big l
  · rw [ms_translate, ms_translate, hO.bal l, hO.bal l']
  · simp only [ht]; exact hO.left_matching hK
  · simp only [ht]; exact hO.right_matching hK
  · simp only [ht]; exact hL
  · simp only [ht]; exact hR

end Model

end Circle
