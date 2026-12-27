import P.S3.OrbitDims
import P.S3.OrbitSection

/-!
# S3/OrbitCond — B3.11: the value conditions are multihomogeneous

Source: w2-a6.tex, Proposition `lem:w2-posfields`, "Global sections": "After clearing the (fixed) denominators of the
responses, which are homogeneous of degree one in their own list, the conditions are multihomogeneous polynomial
identities in `p` of multidegree at most `𝖽 + c` in each list."

With `e_l` the unit multidegree of list `l` and `d_l` the degree of the denominator of the response of list `l`:
`x_a(T_s, p) ∈ Hs(e_{list a})`, `u_l(x) ∈ Hs(e_l)`, `rDen_l ∈ Hs(d_l e_l)`, `rNum_l ∈ Hs((d_l+1) e_l)`, and for a section
`y_l ∈ Hs(d_F + e_l)`; hence the condition on `Ω'` lies in `Hs(d_F + e_l + e_{l'})` and the one on `𝒮` in
`Hs(d_F + (d_l+1) e_l + (d_{l'}+1) e_{l'})`.
-/

open Finset Circle MvPolynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- the unit multidegree of list `l` -/
def eL (l : Fin 3) : Fin 3 → ℕ := Pi.single l 1

theorem wt_eq (a : Idx m₁ m₂ m₃) : wt a = eL (listOf a) := rfl

theorem degA_eq (dF : ℕ) (a : Idx m₁ m₂ m₃) : degA dF a = (fun _ => dF) + eL (listOf a) := by
  funext l
  simp only [degA, Pi.add_apply, eL, Pi.single_apply]
  split_ifs <;> simp

/-- substitution of list-local linear forms into a polynomial whose monomials have weight `δ` -/
theorem aeval_mem_Hs {f : Rp} {δ : Fin 3 → ℕ} (hf : ∀ m ∈ f.support, Finsupp.weight wt m = δ)
    (v : Idx m₁ m₂ m₃ → Rp) (hv : ∀ a, v a ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (wt a)) :
    aeval v f ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← hf m hm, Finsupp.weight_apply, Finsupp.prod]
  rw [show (Finsupp.sum m fun i c => c • wt i) = 0 + ∑ i ∈ m.support, m i • wt i by
    rw [zero_add]; rfl]
  exact (isWeightedHomogeneous_C wt _).mul (IsWeightedHomogeneous.prod _ _ _ fun a _ => (hv a).pow _)

theorem weight_of_local {f : Rp} {l : Fin 3} {d : ℕ} (hloc : ∀ m ∈ f.support, ∀ a, m a ≠ 0 → listOf a = l)
    (hd : f.IsHomogeneous d) : ∀ m ∈ f.support, Finsupp.weight wt m = d • eL l := by
  intro m hm
  funext l'
  rw [weight_wt]
  have hdeg : ∑ a, m a = d := by
    have := hd (mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, eL, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · subst h
    rw [← hdeg]
    refine sum_subset (filter_subset _ _) fun a _ ha => ?_
    simp only [mem_filter, mem_univ, true_and] at ha
    by_contra h0; exact ha (hloc m hm a h0)
  · refine sum_eq_zero fun a ha => ?_
    simp only [mem_filter, mem_univ, true_and] at ha
    by_contra h0; exact h (ha ▸ hloc m hm a h0)

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)

theorem xAt_mem (s : ℕ) (a : Idx m₁ m₂ m₃) : T.xAt Q closed s a ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (wt a) := by
  refine Submodule.sum_mem _ fun a' _ => ?_
  by_cases h : listOf a' = listOf a
  · have : wt a' = wt a := by rw [wt_eq, wt_eq, h]
    rw [← this]
    simpa using (isWeightedHomogeneous_C (R := ℂ) (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
      (T.gAt Q closed s a' a)).mul (isWeightedHomogeneous_X ℂ wt a')
  · rw [Trio.gAt, if_neg h, map_zero, zero_mul]; exact Submodule.zero_mem _

theorem xDerAt_mem (s : ℕ) (a : Idx m₁ m₂ m₃) : T.xDerAt Q closed s a ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (wt a) := by
  refine Submodule.sum_mem _ fun a' _ => ?_
  by_cases h : listOf a' = listOf a
  · have : wt a' = wt a := by rw [wt_eq, wt_eq, h]
    rw [← this]
    simpa using (isWeightedHomogeneous_C (R := ℂ) (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
      (T.gDerAt Q closed s a' a)).mul (isWeightedHomogeneous_X ℂ wt a')
  · rw [Trio.gDerAt, if_neg h, map_zero, zero_mul]; exact Submodule.zero_mem _

theorem lsum_mem {v : Idx m₁ m₂ m₃ → Rp} {l : Fin 3} {δ : Fin 3 → ℕ}
    (hv : ∀ a, listOf a = l → v a ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) : lsum l v ∈ Hs δ :=
  Submodule.sum_mem _ fun a ha => hv a (mem_filter.1 ha).2

theorem lsum_xAt_mem (s : ℕ) (l : Fin 3) :
    lsum l (T.xAt Q closed s) ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (eL l) :=
  lsum_mem fun a ha => by rw [← ha, ← wt_eq]; exact xAt_mem T Q closed s a

theorem rDen_mem (Rsp : SeparatedResponse m₁ m₂ m₃) (s : ℕ) (l : Fin 3) {d : ℕ} (hd : (Rsp.den l).IsHomogeneous d) :
    T.rDen Rsp Q closed s l ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (d • eL l) :=
  aeval_mem_Hs (weight_of_local (fun m hm a ha => Rsp.local_vars l m (Finset.mem_union_right _ hm) a ha) hd) _
    (xAt_mem T Q closed s)

theorem rNum_mem (Rsp : SeparatedResponse m₁ m₂ m₃) (s : ℕ) (l : Fin 3) {d : ℕ}
    (hn : (Rsp.num l).IsHomogeneous (d + 1)) (hd : (Rsp.den l).IsHomogeneous d) :
    T.rNum Rsp Q closed s l ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ((d + 1) • eL l) := by
  have hden := rDen_mem T Q closed Rsp s l hd
  have hnum : aeval (T.xAt Q closed s) (Rsp.num l) ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ((d + 1) • eL l) :=
    aeval_mem_Hs (weight_of_local (fun m hm a ha => Rsp.local_vars l m (Finset.mem_union_left _ hm) a ha) hn) _
      (xAt_mem T Q closed s)
  have ht : lsum l (T.xDerAt Q closed s) * MvPolynomial.C (1 / ((Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1))) ∈
      Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (eL l) := by
    have := (lsum_mem (l := l) (δ := eL l) (fun a ha => by rw [← ha, ← wt_eq]; exact xDerAt_mem T Q closed s a)).mul
      (isWeightedHomogeneous_C (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (1 / ((Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1))))
    simpa using this
  have hbv : lsum l (fun a => MvPolynomial.C ((T.startOf a : ℝ) : ℂ) * T.xAt Q closed s a) ∈
      Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (eL l) := by
    refine lsum_mem fun a ha => ?_
    have := (isWeightedHomogeneous_C (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ((T.startOf a : ℝ) : ℂ)).mul
      (xAt_mem T Q closed s a)
    rw [zero_add, wt_eq, ha] at this; exact this
  have e : (d + 1) • eL l = eL l + d • eL l := by rw [add_smul, one_smul, add_comm]
  simp only [Trio.rNum]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ hnum) ?_
  · rw [e]; exact ht.mul hden
  · rw [e]; exact hbv.mul hden

theorem yAt_mem {dF : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) (s : ℕ)
    (l : Fin 3) : T.yAt Q closed c s l ∈ Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ((fun _ => dF) + eL l) := by
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun u _ => ?_
  have hl : listOf a = l := (mem_filter.1 ha).2
  have := ((multiHomog_iff _ _).1 (hh a u)).mul (isWeightedHomogeneous_C (wt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
    ((zeta Q ^ (s : ℤ)) ^ u))
  rw [add_zero, degA_eq, hl] at this; exact this

/-- multidegree of the condition on `Ω'` -/
def degΩ (dF : ℕ) (l l' : Fin 3) : Fin 3 → ℕ := (fun _ => dF) + eL l + eL l'

/-- multidegree of the condition on `𝒮` -/
def degS (dF : ℕ) (d : Fin 3 → ℕ) (l l' : Fin 3) : Fin 3 → ℕ :=
  (fun _ => dF) + (d l + 1) • eL l + (d l' + 1) • eL l'

theorem condΩ_mem {dF : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) (s : ℕ)
    (l l' : Fin 3) :
    T.yAt Q closed c s l * lsum l' (T.xAt Q closed s) - T.yAt Q closed c s l' * lsum l (T.xAt Q closed s) ∈
      Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (degΩ dF l l') := by
  refine Submodule.sub_mem _ ?_ ?_
  · exact (yAt_mem T Q closed hh s l).mul (lsum_xAt_mem T Q closed s l')
  · have := (yAt_mem T Q closed hh s l').mul (lsum_xAt_mem T Q closed s l)
    rwa [show (fun _ => dF) + eL l' + eL l = degΩ dF l l' by rw [degΩ]; abel] at this

theorem condS_mem (Rsp : SeparatedResponse m₁ m₂ m₃) {dF : ℕ} {d : Fin 3 → ℕ}
    (hdeg : ∀ l, (Rsp.num l).IsHomogeneous (d l + 1) ∧ (Rsp.den l).IsHomogeneous (d l))
    {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hh : ∀ a u, MultiHomog (c a u) (degA dF a)) (s : ℕ) (l l' : Fin 3) :
    T.yAt Q closed c s l * T.rNum Rsp Q closed s l' * T.rDen Rsp Q closed s l -
      T.yAt Q closed c s l' * T.rNum Rsp Q closed s l * T.rDen Rsp Q closed s l' ∈
      Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (degS dF d l l') := by
  refine Submodule.sub_mem _ ?_ ?_
  · have := ((yAt_mem T Q closed hh s l).mul (rNum_mem T Q closed Rsp s l' (hdeg l').1 (hdeg l').2)).mul
      (rDen_mem T Q closed Rsp s l (hdeg l).2)
    have e : degS dF d l l' = (fun _ => dF) + eL l + (d l' + 1) • eL l' + d l • eL l := by
      funext i; simp only [degS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eL, Pi.single_apply]; split_ifs <;> ring
    rw [e]; exact this
  · have := ((yAt_mem T Q closed hh s l').mul (rNum_mem T Q closed Rsp s l (hdeg l).1 (hdeg l).2)).mul
      (rDen_mem T Q closed Rsp s l' (hdeg l').2)
    have e : degS dF d l l' = (fun _ => dF) + eL l' + (d l + 1) • eL l + d l' • eL l' := by
      funext i; simp only [degS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eL, Pi.single_apply]; split_ifs <;> ring
    rw [e]; exact this

theorem degΩ_le (dF : ℕ) (l l' : Fin 3) (i : Fin 3) : degΩ dF l l' i ≤ dF + 2 := by
  simp only [degΩ, Pi.add_apply, eL, Pi.single_apply]; split_ifs <;> omega

theorem degS_le (dF : ℕ) (d : Fin 3 → ℕ) (D : ℕ) (hD : ∀ l, d l ≤ D) (l l' : Fin 3) (i : Fin 3) :
    degS dF d l l' i ≤ dF + 2 * (D + 1) := by
  have h1 := hD l; have h2 := hD l'
  simp only [degS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eL, Pi.single_apply]; split_ifs <;> nlinarith

end S3.Orb
