import P.S5.JacSpecial

/-!
# S5/JacInj — B5.5, first half: a coefficient vector where `Y ↦ J_X(Y)` is injective

Assembly of S5/JacSpecial: `B` restricted to list `l` is nonzero somewhere on `u = 0`
(`exists_ker_list`); at each `ζ^k` the values of `X` on list `l` can be prescribed in `ker u` while
`u(X(ζ^j)) = 0` for all `j < M` (`exists_prescribed`); a common point (`exists_common_ne`); then
`final_step`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `B` (from `f(1,x) = u B`, `f` on list `l` only, `u ∤ B`) is nonzero at a point of `ker u` that
vanishes off list `l` -/
theorem exists_ker_list (l : Fin 3) (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList l f) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne f = uPoly l * B) (huB : ¬ uPoly l ∣ B) :
    ∃ v : Idx m₁ m₂ m₃ → ℂ, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), v a = 0 ∧
      MvPolynomial.eval (fun a => if listOf a = l then v a else 0) B ≠ 0 := by
  classical
  let ζm : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    MvPolynomial.aeval fun b => if listOf b = l then MvPolynomial.X b else 0
  have hu : ζm (uPoly l) = uPoly l := by
    simp only [ζm, uPoly, map_sum, MvPolynomial.aeval_X]
    exact Finset.sum_congr rfl (fun a ha => by rw [if_pos (Finset.mem_filter.mp ha).2])
  have hf1 : ζm (atOne f) = atOne f := by
    simp only [ζm, atOne]
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    cases i with
    | none => simp
    | some a =>
      have : listOf a = l := hf c (MvPolynomial.mem_support_iff.mpr hc) a
        (Finsupp.mem_support_iff.mp hi)
      simp [this]
  have hu0 : uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := hl
    have := congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h
    rw [eval_uPoly, map_zero] at this
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, mem_univ, true_implies] at this
    exact this ha
  have hζB : ζm B = B := by
    have h1 : uPoly l * ζm B = uPoly l * B := by
      rw [← hB, ← hf1, hB, map_mul, hu]
    exact mul_left_cancel₀ hu0 h1
  have huB' : ¬ (∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ∣ ζm B := by
    rw [hζB]; exact huB
  obtain ⟨v, hv, hvB⟩ := exists_ker_eval_ne_zero _ (ζm B) huB'
  refine ⟨v, hv, ?_⟩
  have : MvPolynomial.eval v (ζm B) =
      MvPolynomial.eval (fun a => if listOf a = l then v a else 0) B := by
    rw [← MvPolynomial.coe_aeval_eq_eval]
    change ((MvPolynomial.aeval v).comp ζm) B = _
    simp only [ζm]
    rw [MvPolynomial.comp_aeval]
    change MvPolynomial.eval _ B = _
    congr 2
    funext a
    split_ifs <;> simp
  rw [← this]; exact hvB


variable {Q : ℕ} [hQ : Fact Q.Prime]

theorem zeta_pow_ne_zero (k : ℕ) : zeta Q ^ k ≠ 0 :=
  pow_ne_zero _ ((zeta_isPrimitiveRoot Q).ne_zero hQ.out.ne_zero)

/-- prescribing the values of list `l` at `ζ^{k₀}` in `ker u`, keeping `u(X(ζ^k)) = 0` for `k < M`
(focalroots.md l.50–56) -/
theorem exists_prescribed (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    (k₀ : ℕ) (hk₀ : k₀ < (digitSet l lo hi).card) (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), v a = 0) :
    ∃ ξ : Idx m₁ m₂ m₃ → ℤ → ℂ,
      (∀ k < (digitSet l lo hi).card, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (digitFamily lo hi ξ a).eval (zeta Q ^ k) = 0) ∧
      ∀ a, (digitFamily lo hi ξ a).eval (zeta Q ^ k₀) = if listOf a = l then v a else 0 := by
  classical
  set Dg := digitSet l lo hi with hDg
  set s₀ := zeta Q ^ k₀ with hs₀def
  have hs₀ : s₀ ≠ 0 := zeta_pow_ne_zero k₀
  have hM := card_le_of_injOn Dg Prod.snd hres
  let F : ℂ → ℂ := fun t =>
    ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), v a * (t / s₀) ^ (lo a).toNat
  let g : ℕ → ℂ := fun k => if k = k₀ then 0 else -F (zeta Q ^ k) / (zeta Q ^ k - s₀)
  obtain ⟨c, -, hc⟩ := fourier_surj Dg Prod.snd hres g
  let p : Idx m₁ m₂ m₃ → ℂ[X] := fun a => if listOf a = l then
      C (v a / s₀ ^ (lo a).toNat) * X ^ (lo a).toNat +
        ∑ d ∈ Dg, if d.1 = a then (X - C s₀) * (C (c d) * X ^ d.2) else 0
    else 0
  have hpw : ∀ a, p a ≠ 0 → 0 ≤ lo a ∧
      ∀ n : ℕ, (p a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a := by
    intro a hpa
    have ha : listOf a = l := by
      by_contra h; exact hpa (by simp only [p, if_neg h])
    obtain ⟨hlo, hlohi⟩ := hwin a ha
    have hpa' : p a = C (v a / s₀ ^ (lo a).toNat) * X ^ (lo a).toNat +
        ∑ d ∈ Dg, if d.1 = a then (X - C s₀) * (C (c d) * X ^ d.2) else 0 := by
      simp only [p, if_pos ha]
    have hdvd : X ^ (lo a).toNat ∣ p a := by
      rw [hpa']
      refine dvd_add (dvd_mul_left _ _) (Finset.dvd_sum fun d hd => ?_)
      split_ifs with hda
      · refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _) _
        have := (mem_digitSet.mp hd).2.1
        rw [hda] at this; exact this
      · exact dvd_zero _
    have hdeg : (p a).natDegree ≤ (hi a).toNat := by
      rw [hpa']
      refine natDegree_add_le_of_degree_le ((natDegree_C_mul_X_pow_le _ _).trans ?_)
        (natDegree_sum_le_of_forall_le _ _ fun d hd => ?_)
      · exact Int.toNat_le_toNat hlohi
      · split_ifs with hda
        · refine (natDegree_mul_le).trans ?_
          have h1 := natDegree_X_sub_C_le s₀
          have h2 := natDegree_C_mul_X_pow_le (c d) d.2
          have := (mem_digitSet.mp hd).2.2
          rw [hda] at this
          omega
        · simp
    refine ⟨hlo, fun n hn => ⟨?_, ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      exact hn ((X_pow_dvd_iff.mp hdvd) n (by omega))
    · have := le_natDegree_of_ne_zero hn
      have h2 : ((hi a).toNat : ℤ) = hi a := Int.toNat_of_nonneg (le_trans hlo hlohi)
      omega
  have hdf := digitFamily_of_poly lo hi p hpw
  -- evaluation of `p a`
  have hev : ∀ a t, (p a).eval t = if listOf a = l then
      v a / s₀ ^ (lo a).toNat * t ^ (lo a).toNat +
        ∑ d ∈ Dg, if d.1 = a then (t - s₀) * (c d * t ^ d.2) else 0 else 0 := by
    intro a t
    simp only [p]
    split_ifs
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum, apply_ite (eval t),
        eval_sub, eval_zero]
    · simp
  have hsum : ∀ t, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (p a).eval t =
      F t + (t - s₀) * ∑ d ∈ Dg, c d * t ^ d.2 := by
    intro t
    rw [Finset.sum_congr rfl (fun a ha => by rw [hev, if_pos (Finset.mem_filter.mp ha).2]),
      Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [div_pow]; ring
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.sum_ite_eq]
      have h1 := (mem_digitSet.mp hd).1
      simp [h1]
  refine ⟨fun a u => (p a).coeff u.toNat, ?_, ?_⟩ <;> rw [hdf]
  · intro k hk
    rw [hsum]
    have hck := hc k hk
    have hck' : ∑ d ∈ Dg, c d * (zeta Q ^ k) ^ d.2 = g k := by
      rw [← hck]; exact Finset.sum_congr rfl (fun d _ => by rw [← pow_mul])
    rw [hck']
    by_cases hkk : k = k₀
    · have h1 : zeta Q ^ k / s₀ = 1 := by rw [hkk]; exact div_self hs₀
      simp only [g, if_pos hkk, mul_zero, add_zero, F, h1, one_pow, mul_one]
      exact hv
    · have hne : zeta Q ^ k - s₀ ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hkk ((zeta_isPrimitiveRoot Q).pow_inj (lt_of_lt_of_le hk hM)
          (lt_of_lt_of_le hk₀ hM) h)
      simp only [g, if_neg hkk]
      field_simp
      ring
  · intro a
    rw [hev]
    split_ifs with ha
    · simp only [sub_self, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      field_simp
    · rfl


/-- **B5.5, first half (focalroots.md l.41–65).** There is a coefficient vector `ξ₀` such that
`Y ↦ d_x f(T^Q, X_{ξ₀}(T))[Y]` is injective on fields `Y` of list `l` supported on the shortened
windows `[lo a, hi a − 1]`, provided the shortened digits are distinct modulo the prime `Q`. -/
theorem jac_injective_special (l : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hwin : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo hi))
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList l f) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne f = uPoly l * B) (huB : ¬ uPoly l ∣ B) :
    ∃ ξ₀ : Idx m₁ m₂ m₃ → ℤ → ℂ, ∀ Y : Idx m₁ m₂ m₃ → ℂ[X],
      (∀ a, listOf a ≠ l → Y a = 0) →
      (∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1) →
      jacPoly Q f l (digitFamily lo hi ξ₀) Y = 0 → ∀ a, Y a = 0 := by
  classical
  by_cases hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l
  swap
  · push Not at hl
    exact ⟨0, fun Y hYl _ _ a => hYl a (hl a)⟩
  set M := (digitSet l lo hi).card
  let W : Submodule ℂ (Idx m₁ m₂ m₃ → ℤ → ℂ) :=
    { carrier := {ξ | ∀ k < M, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (digitFamily lo hi ξ a).eval (zeta Q ^ k) = 0}
      add_mem' := fun {ξ η} hξ hη k hk => by
        simp only [Set.mem_setOf_eq, digitFamily_add, eval_add, Finset.sum_add_distrib] at *
        rw [hξ k hk, hη k hk, add_zero]
      zero_mem' := fun k _ => by simp [digitFamily_zero]
      smul_mem' := fun c ξ hξ k hk => by
        simp only [Set.mem_setOf_eq, digitFamily_smul, eval_mul, eval_C] at *
        rw [← Finset.mul_sum, hξ k hk, mul_zero] }
  let P : ℕ → (Idx m₁ m₂ m₃ → ℤ → ℂ) → ℂ := fun k ξ =>
    MvPolynomial.eval (evalFamily (digitFamily lo hi ξ) (zeta Q ^ k)) B
  have hpoly : ∀ k (ξ₀ ξ₁ : Idx m₁ m₂ m₃ → ℤ → ℂ), ∃ q : ℂ[X], ∀ t : ℂ,
      P k (ξ₀ + t • ξ₁) = q.eval t := by
    intro k ξ₀ ξ₁
    refine ⟨MvPolynomial.aeval (fun a => C ((digitFamily lo hi ξ₀ a).eval (zeta Q ^ k)) +
      C ((digitFamily lo hi ξ₁ a).eval (zeta Q ^ k)) * X) B, fun t => ?_⟩
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    change MvPolynomial.eval _ B = MvPolynomial.eval _ B
    congr 2
    funext a
    simp only [evalFamily, Pi.add_apply, digitFamily_add, digitFamily_smul, eval_add, eval_mul,
      eval_C, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  have hne : ∀ k ∈ Finset.range M, ∃ ξ ∈ W, P k ξ ≠ 0 := by
    intro k hk
    obtain ⟨v, hv, hvB⟩ := exists_ker_list l hl f hf B hB huB
    obtain ⟨ξ, hξW, hξv⟩ := exists_prescribed l lo hi hwin hres k (Finset.mem_range.mp hk) v hv
    refine ⟨ξ, hξW, ?_⟩
    have : evalFamily (digitFamily lo hi ξ) (zeta Q ^ k) =
        fun a => if listOf a = l then v a else 0 := funext hξv
    simp only [P, this]
    exact hvB
  obtain ⟨ξ₀, hξ₀W, hξ₀P⟩ := exists_common_ne W P hpoly (Finset.range M) hne
  exact ⟨ξ₀, fun Y hYl hYw hJ => final_step l lo hi hres f B hB _ hξ₀W
    (fun k hk => hξ₀P k (Finset.mem_range.mpr hk)) Y hYl hYw hJ⟩

end Circle.S5
