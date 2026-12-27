import P.S5.MarkedGen

/-!
# S5/MarkedProj — the linear space of initial tuples and witnesses for genericity

* `uValL l`: `c ↦ (u_l(Γ_c(ξ_s)))_s`, linear; `projW`: a linear projection onto the tuples with all
  `u_l(Γ(ξ_s)) = 0` (graphroots.md l.64–69), identity on them.
* `prescribe_at`: on list `l`, the values at a point `t₀ ≠ 0` can be prescribed (in `ker u_l` if `t₀`
  is marked) keeping `u_l = 0` at the marked points (l.71–80: "values at one point at a time").
* `bump_at`: a perturbation vanishing at `ξ_s` whose derivative there has `u_l`-sum `1`, with all
  `u`-sums zero at the marked points ("the component derivatives there can be prescribed as well").
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem eval_pertPoly {lo hi : Idx m₁ m₂ m₃ → ℤ} (c : digs lo hi → ℂ) (a : Idx m₁ m₂ m₃) (t : ℂ) :
    (pertPoly c a).eval t = ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
      c ⟨(a, u.1), mem_digs.mpr u.2⟩ * t ^ u.1.toNat := by
  simp only [pertPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

/-- `c ↦ (u_l(Γ_c(ξ_s)))_s` as a linear map -/
def uValL (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (l : Fin 3) :
    (digs lo hi → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun s => ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
      (ξs s ^ u.1.toNat) • LinearMap.proj (⟨(a, u.1), mem_digs.mpr u.2⟩ : digs lo hi)

theorem uValL_apply (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (l : Fin 3)
    (c : digs lo hi → ℂ) (s : Fin m) :
    uValL lo hi ξs l c s = listSum l (evalFamily (pertPoly c) (ξs s)) := by
  change _ = ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (pertPoly c a).eval (ξs s)
  simp only [uValL, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, eval_pertPoly]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- the `u_l`-sums of `coefOf R` for `R` on list `l'` and the windows `[lo, hi − 1]` -/
theorem uValL_coefOf (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) {m : ℕ} (ξs : Fin m → ℂ)
    (l l' : Fin 3) (R : Idx m₁ m₂ m₃ → ℂ[X]) (hR0 : ∀ a, listOf a ≠ l' → R a = 0)
    (hRw : ∀ a n, (R a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) (s : Fin m) :
    uValL lo hi ξs l (coefOf lo hi R) s =
      if l = l' then ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (R a).eval (ξs s)
      else 0 := by
  rw [uValL_apply]
  change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    (pertPoly (coefOf lo hi R) a).eval (ξs s) = _
  have hp : ∀ a, pertPoly (coefOf lo hi R) a = R a := fun a =>
    pertPoly_coefOf lo hi hlo R a (fun n hn => ⟨(hRw a n hn).1, by have := (hRw a n hn).2; omega⟩)
  simp only [hp]
  split_ifs with h
  · rfl
  · exact Finset.sum_eq_zero fun a ha => by
      rw [hR0 a (by rw [(Finset.mem_filter.mp ha).2]; exact h), eval_zero]

theorem uValL_zero_of_support (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (l : Fin 3)
    (c : digs lo hi → ℂ) (hc : ∀ d : digs lo hi, listOf d.1.1 = l → c d = 0) :
    uValL lo hi ξs l c = 0 := by
  funext s
  rw [uValL_apply]
  change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    (pertPoly c a).eval (ξs s) = 0
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [eval_pertPoly]
  exact Finset.sum_eq_zero fun u _ => by rw [hc _ (Finset.mem_filter.mp ha).2, zero_mul]

/-- the interpolation data of the three lists -/
structure InterpData (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) where
  Λ : Fin 3 → ((Fin m → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ[X]))
  supp : ∀ l g a, listOf a ≠ l → Λ l g a = 0
  win : ∀ l g a n, (Λ l g a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1
  val : ∀ l g s, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    (Λ l g a).eval (ξs s) = g s

theorem nonempty_interpData (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ)
    (hint : ∀ l, InterpOK lo hi ξs l) : Nonempty (InterpData lo hi ξs) := by
  choose Λ hΛ using fun l => exists_linear_interp lo hi ξs l (hint l)
  exact ⟨⟨Λ, fun l g => (hΛ l g).1, fun l g => (hΛ l g).2.1, fun l g => (hΛ l g).2.2⟩⟩

/-- **the projection onto the initial tuples** -/
def projW (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (I : InterpData lo hi ξs) :
    (digs lo hi → ℂ) →ₗ[ℂ] (digs lo hi → ℂ) :=
  LinearMap.id - ∑ l, (coefL lo hi).comp ((I.Λ l).comp (uValL lo hi ξs l))

theorem uValL_projW (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) {m : ℕ} (ξs : Fin m → ℂ)
    (I : InterpData lo hi ξs) (l : Fin 3) (c : digs lo hi → ℂ) :
    uValL lo hi ξs l (projW lo hi ξs I c) = 0 := by
  funext s
  simp only [projW, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, coefL_apply]
  simp only [uValL_coefOf lo hi hlo ξs l _ _ (I.supp _ _) (I.win _ _) s]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, I.val, sub_self, Pi.zero_apply]

theorem projW_of (lo hi : Idx m₁ m₂ m₃ → ℤ) {m : ℕ} (ξs : Fin m → ℂ) (I : InterpData lo hi ξs)
    (c : digs lo hi → ℂ) (hc : ∀ l, uValL lo hi ξs l c = 0) : projW lo hi ξs I c = c := by
  simp [projW, hc]

/-- the `u`-sums of `projW c` at the marked points vanish (as list sums) -/
theorem listSum_projW (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) {m : ℕ}
    (ξs : Fin m → ℂ) (I : InterpData lo hi ξs) (l : Fin 3) (c : digs lo hi → ℂ) (s : Fin m) :
    listSum l (evalFamily (pertPoly (projW lo hi ξs I c)) (ξs s)) = 0 := by
  rw [← uValL_apply, uValL_projW lo hi hlo ξs I l c]; rfl

/-- the window of `(X − C t) R` for `R` on `[lo, hi − 1]` -/
theorem win_corr (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (t : ℂ) (R : ℂ[X])
    (a : Idx m₁ m₂ m₃) (hR : ∀ n, R.coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) (n : ℕ)
    (hn : ((X - C t) * R).coeff n ≠ 0) : lo a ≤ n ∧ (n : ℤ) ≤ hi a := by
  rw [sub_mul, coeff_sub, coeff_C_mul] at hn
  by_cases h2 : t * R.coeff n = 0
  · rw [h2, sub_zero] at hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [coeff_X_mul] at hn
      have := hR n hn
      push_cast; omega
  · have := hR n (right_ne_zero_of_mul h2)
    have h0 := hlo a
    omega

/-- **prescribed values at a point** on list `l`, keeping all `u_l`-sums at the marked points zero -/
theorem prescribe_at (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (hwin : ∀ a, lo a ≤ hi a)
    {m : ℕ} (ξs : Fin m → ℂ) (l : Fin 3) (hint : InterpOK lo hi ξs l) (t₀ : ℂ) (ht₀ : t₀ ≠ 0)
    (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), v a = 0) :
    ∃ c : digs lo hi → ℂ, (∀ d : digs lo hi, listOf d.1.1 ≠ l → c d = 0) ∧
      (∀ a, listOf a = l → (pertPoly c a).eval t₀ = v a) ∧ ∀ l', uValL lo hi ξs l' c = 0 := by
  classical
  obtain ⟨R, hR0, hRw, hRv⟩ := hint fun s => if ξs s = t₀ then 0 else
    -(∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      v a * (ξs s / t₀) ^ (lo a).toNat) / (ξs s - t₀)
  let Γ : Idx m₁ m₂ m₃ → ℂ[X] := fun a => if listOf a = l then
    C (v a * t₀⁻¹ ^ (lo a).toNat) * X ^ (lo a).toNat + (X - C t₀) * R a else 0
  have hΓw : ∀ a n, (Γ a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a := by
    intro a n hn
    simp only [Γ] at hn
    split_ifs at hn with ha
    · rw [coeff_add] at hn
      by_cases h1 : (C (v a * t₀⁻¹ ^ (lo a).toNat) * X ^ (lo a).toNat).coeff n = 0
      · rw [h1, zero_add] at hn
        exact win_corr lo hi hlo t₀ (R a) a (hRw a) n hn
      · rw [coeff_C_mul_X_pow] at h1
        split_ifs at h1 with hn'
        · subst hn'
          have h0 := hlo a; have := hwin a
          constructor <;> omega
        · exact absurd rfl h1
    · exact absurd (coeff_zero n) hn
  have hp : ∀ a, pertPoly (coefOf lo hi Γ) a = Γ a := fun a => pertPoly_coefOf lo hi hlo Γ a (hΓw a)
  refine ⟨coefOf lo hi Γ, fun d hd => ?_, fun a ha => ?_, fun l' => ?_⟩
  · simp only [coefOf, Γ, if_neg hd, coeff_zero]
  · rw [hp]
    simp only [Γ, if_pos ha, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, sub_self,
      zero_mul, add_zero]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht₀, one_pow, mul_one]
  · by_cases hl : l' = l
    · subst hl
      funext s
      rw [uValL_apply]
      change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'),
        (pertPoly (coefOf lo hi Γ) a).eval (ξs s) = 0
      have hsplit : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'),
          (pertPoly (coefOf lo hi Γ) a).eval (ξs s) =
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'),
            v a * (ξs s / t₀) ^ (lo a).toNat +
          (ξs s - t₀) * ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'),
            (R a).eval (ξs s) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hp]
        simp only [Γ, if_pos (Finset.mem_filter.mp ha).2, eval_add, eval_mul, eval_C, eval_pow,
          eval_X, eval_sub, div_pow]
        ring
      rw [hsplit, hRv s]
      split_ifs with hs
      · rw [hs, div_self ht₀]
        simp only [one_pow, mul_one, sub_self, zero_mul, add_zero]
        exact hv
      · have hne : ξs s - t₀ ≠ 0 := sub_ne_zero.mpr hs
        field_simp
        ring
    · refine uValL_zero_of_support lo hi ξs l' _ fun d hd => ?_
      simp only [coefOf, Γ, if_neg (show listOf d.1.1 ≠ l by rw [hd]; exact hl), coeff_zero]

/-- **a derivative bump** at the marked point `ξ_{s₀}` on list `l` -/
theorem bump_at (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) {m : ℕ} (ξs : Fin m → ℂ)
    (l : Fin 3) (hint : InterpOK lo hi ξs l) (s₀ : Fin m) :
    ∃ c : digs lo hi → ℂ, (∀ a, (pertPoly c a).eval (ξs s₀) = 0) ∧
      (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (pertPoly c a).derivative.eval (ξs s₀) = 1) ∧ ∀ l', uValL lo hi ξs l' c = 0 := by
  classical
  obtain ⟨S, hS0, hSw, hSv⟩ := hint (Pi.single s₀ 1)
  let Γ : Idx m₁ m₂ m₃ → ℂ[X] := fun a => (X - C (ξs s₀)) * S a
  have hp : ∀ a, pertPoly (coefOf lo hi Γ) a = Γ a := fun a =>
    pertPoly_coefOf lo hi hlo Γ a (win_corr lo hi hlo (ξs s₀) (S a) a (hSw a))
  refine ⟨coefOf lo hi Γ, fun a => ?_, ?_, fun l' => ?_⟩
  · rw [hp]; simp [Γ]
  · simp only [hp, Γ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    rw [hSv s₀]
    simp
  · funext s
    rw [uValL_apply]
    change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'),
      (pertPoly (coefOf lo hi Γ) a).eval (ξs s) = 0
    simp only [hp, Γ, eval_mul, eval_sub, eval_X, eval_C]
    by_cases hl : l' = l
    · subst hl
      rw [← Finset.mul_sum, hSv s]
      by_cases hs : s = s₀
      · subst hs; simp
      · simp [Pi.single_apply, hs]
    · exact Finset.sum_eq_zero fun a ha => by
        rw [hS0 a (by rw [(Finset.mem_filter.mp ha).2]; exact hl), eval_zero, mul_zero]

end Circle.S5c
