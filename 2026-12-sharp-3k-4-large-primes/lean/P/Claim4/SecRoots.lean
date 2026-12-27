import P.Claim4.FourierFacts

/-!
# The kernel equation of the sections at the roots of unity (paper Prop. bg "Upper bound", Lemma kerneleq)

At `T = ω = ζ^n`, `𝒯(ω)` is `J` rescaled by `ω^{Qb}` in each slot (`eval_gridTensor`), so the kernel equation
`𝖬_x(T) Y(T) = 0` gives `J(x̂, e_a, ŷ) = 0` for all `a` (`eval_gridKernel`), with `x̂_u = 𝐱_u(ω) ω^{Qb_u}`,
`ŷ_b = Y_b(ω) ω^{Qb_b}`; hence the list sums of `x̂` and `ŷ` are proportional (`cross_of_ker`). The list sums of `x̂`
are the input values `x_l(n)` (`listSum_inputHat`, from the digit reconstruction of FourierFacts.lean).

`GridOK T Q` collects the hypotheses on the order `Q`: integral `Qb`, `Qe`, `b ≤ e`, the triple inequality in the
form `Q K ≤ Qb_i + Qb_j + Qb_k`, and that the digits of each list have distinct residues (paper: "distinct arcs
have disjoint digit residues by (eq:order)").
-/

open Finset Polynomial Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- the digits of a list -/
def listDigs (l : Fin 3) : Finset ℤ := (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).biUnion (T.digs Q)

/-- their residues -/
def resDigs (l : Fin 3) : Finset (ZMod Q) := (T.listDigs Q l).image fun d : ℤ => (d : ZMod Q)

/-- **the hypotheses on the grid order** -/
structure GridOK : Prop where
  hb : ∀ a, (T.shiftOf Q a : ℝ) = Q * T.startOf a
  he : ∀ a, ((⌊(Q : ℝ) * T.endOf a⌋ : ℤ) : ℝ) = Q * T.endOf a
  hbe : ∀ a, T.startOf a ≤ T.endOf a
  hK : ∀ i j k, (Q : ℤ) * T.K i j k ≤
    T.shiftOf Q (Sum.inl i) + T.shiftOf Q (Sum.inr (Sum.inl j)) + T.shiftOf Q (Sum.inr (Sum.inr k))
  sep : ∀ a a' : Idx m₁ m₂ m₃, listOf a = listOf a' → ∀ d ∈ T.digs Q a, ∀ d' ∈ T.digs Q a',
    (d : ZMod Q) = d' → a = a' ∧ d = d'

/-- `ω = ζ^n` -/
def omg (n : ZMod Q) : ℂ := zeta Q ^ n.val

variable {Q}

theorem omg_ne_zero (n : ZMod Q) : omg Q n ≠ 0 := pow_ne_zero _ zeta_ne_zero'

theorem omg_zpow (n : ZMod Q) (d : ℤ) : omg Q n ^ d = zeta Q ^ ((n.val : ℤ) * d) := by
  rw [omg, ← zpow_natCast, ← _root_.zpow_mul]

theorem omg_zpow_Q_mul (n : ZMod Q) (k : ℤ) : omg Q n ^ ((Q : ℤ) * k) = 1 := by
  rw [omg_zpow, (zeta_zpow_eq_one_iff _).2]
  exact ⟨n.val * k, by ring⟩

/-- `altE` of a product -/
theorem altE_prod {A : Type*} [CommRing A] (φ : Idx m₁ m₂ m₃ → A) (u v w : Idx m₁ m₂ m₃) :
    altE (fun i j k => φ (Sum.inl i) * φ (Sum.inr (Sum.inl j)) * φ (Sum.inr (Sum.inr k))) u v w =
      φ u * φ v * φ w * altE (fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : A)) u v w := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;> simp [altE] <;> ring

variable (Q)

theorem eval_gridTensor (ok : T.GridOK Q) (n : ZMod Q) (u v w : Idx m₁ m₂ m₃) :
    (T.gridTensor Q u v w).eval (omg Q n) = omg Q n ^ T.shiftOf Q u * omg Q n ^ T.shiftOf Q v *
      omg Q n ^ T.shiftOf Q w * altE (fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : ℂ)) u v w := by
  rw [gridTensor, ← Polynomial.coe_evalRingHom, map_altE]
  simp only [map_pow, Polynomial.coe_evalRingHom, eval_X]
  rw [← altE_prod (fun a => omg Q n ^ T.shiftOf Q a)]
  congr 1
  funext i j k
  rw [gridEx, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [ok.hK i j k])]
  rw [sub_eq_add_neg, zpow_add₀ (omg_ne_zero n), zpow_add₀ (omg_ne_zero n), zpow_add₀ (omg_ne_zero n),
    ← mul_neg, omg_zpow_Q_mul, mul_one]

/-- **the kernel equation at a root** -/
theorem eval_gridKernel (ok : T.GridOK Q) (x Y : Idx m₁ m₂ m₃ → ℂ[X])
    (h : contr (T.gridTensor Q) x *ᵥ Y = 0) (n : ZMod Q) (a : Idx m₁ m₂ m₃) :
    ∑ b, contr (altE fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : ℂ))
        (fun u => (x u).eval (omg Q n) * omg Q n ^ T.shiftOf Q u) a b *
      ((Y b).eval (omg Q n) * omg Q n ^ T.shiftOf Q b) = 0 := by
  have h1 := congr_arg (Polynomial.eval (omg Q n)) (congr_fun h a)
  simp only [Matrix.mulVec, dotProduct, contr, Pi.zero_apply, eval_zero] at h1
  rw [← Polynomial.coe_evalRingHom, map_sum] at h1
  simp only [map_mul, map_sum, Polynomial.coe_evalRingHom, eval_gridTensor T Q ok] at h1
  have hne := zpow_ne_zero (T.shiftOf Q a) (omg_ne_zero n)
  apply (mul_left_injective₀ hne)
  simp only [zero_mul, Finset.sum_mul]
  rw [← h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [contr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- the inner sum at an arc of list `A` -/
theorem cross_A (x y : Idx m₁ m₂ m₃ → ℂ) (i : Fin m₁) :
    ∑ b, contr (altE fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : ℂ)) x (Sum.inl i) b * y b =
      listSum 2 x * listSum 1 y - listSum 1 x * listSum 2 y := by
  simp only [contr, listSum_one, listSum_two, Fintype.sum_sum_type, altE, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_one, mul_neg, mul_zero, zero_mul, neg_mul, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_neg_distrib]
  try simp only [Finset.sum_mul]
  try (first | (congr 1 <;> first | rfl | exact Finset.sum_comm) |
    (rw [neg_add_eq_sub]; congr 1 <;> first | rfl | exact Finset.sum_comm))
  try abel

theorem cross_B (x y : Idx m₁ m₂ m₃ → ℂ) (j : Fin m₂) :
    ∑ b, contr (altE fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : ℂ)) x (Sum.inr (Sum.inl j)) b * y b =
      listSum 0 x * listSum 2 y - listSum 2 x * listSum 0 y := by
  simp only [contr, listSum_zero, listSum_two, Fintype.sum_sum_type, altE, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_one, mul_neg, mul_zero, zero_mul, neg_mul, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_neg_distrib]
  try simp only [Finset.sum_mul]
  try (first | (congr 1 <;> first | rfl | exact Finset.sum_comm) |
    (rw [neg_add_eq_sub]; congr 1 <;> first | rfl | exact Finset.sum_comm))
  try abel

theorem cross_C (x y : Idx m₁ m₂ m₃ → ℂ) (k : Fin m₃) :
    ∑ b, contr (altE fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : ℂ)) x (Sum.inr (Sum.inr k)) b * y b =
      listSum 1 x * listSum 0 y - listSum 0 x * listSum 1 y := by
  simp only [contr, listSum_zero, listSum_one, Fintype.sum_sum_type, altE, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_one, mul_neg, mul_zero, zero_mul, neg_mul, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_neg_distrib]
  try simp only [Finset.sum_mul]
  try (first | (congr 1 <;> first | rfl | exact Finset.sum_comm) |
    (rw [neg_add_eq_sub]; congr 1 <;> first | rfl | exact Finset.sum_comm))
  try abel

/-- **proportional list sums** -/
theorem cross_of_ker (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (x y : Idx m₁ m₂ m₃ → ℂ)
    (h : ∀ a, ∑ b, contr (altE fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : ℂ)) x a b * y b = 0)
    (l l' : Fin 3) : listSum l x * listSum l' y = listSum l' x * listSum l y := by
  have hA := h (Sum.inl ⟨0, h₁⟩)
  have hB := h (Sum.inr (Sum.inl ⟨0, h₂⟩))
  have hC := h (Sum.inr (Sum.inr ⟨0, h₃⟩))
  rw [cross_A] at hA
  rw [cross_B] at hB
  rw [cross_C] at hC
  have e01 : listSum 0 x * listSum 1 y = listSum 1 x * listSum 0 y := by linear_combination -hC
  have e02 : listSum 0 x * listSum 2 y = listSum 2 x * listSum 0 y := by linear_combination hB
  have e12 : listSum 1 x * listSum 2 y = listSum 2 x * listSum 1 y := by linear_combination -hA
  fin_cases l <;> fin_cases l' <;>
    first | rfl | exact e01 | exact e02 | exact e12 | exact e01.symm | exact e02.symm | exact e12.symm

theorem shift_le_of_mem_digs {a : Idx m₁ m₂ m₃} {d : ℤ} (hd : d ∈ T.digs Q a) : T.shiftOf Q a ≤ d := by
  unfold digs digitsOfArc at hd
  unfold shiftOf
  split_ifs at hd
  · exact (Int.floor_le_ceil _).trans (Finset.mem_Icc.1 hd).1
  · exact (Finset.mem_Ioo.1 hd).1.le

theorem eval_arcPoly_mul (f : ZMod Q → ℂ) (a : Idx m₁ m₂ m₃) (n : ZMod Q) :
    (T.arcPoly Q f a).eval (omg Q n) * omg Q n ^ T.shiftOf Q a =
      ∑ d ∈ T.digs Q a, coefOf Q f d * zeta Q ^ ((n.val : ℤ) * d) := by
  rw [arcPoly, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, eval_C, eval_X]
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (T.shift_le_of_mem_digs Q hd)),
    ← zpow_add₀ (omg_ne_zero n), sub_add_cancel, omg_zpow]

theorem digs_disjoint (ok : T.GridOK Q) {a a' : Idx m₁ m₂ m₃} (hl : listOf a = listOf a') (h : a ≠ a') :
    Disjoint (T.digs Q a) (T.digs Q a') := by
  rw [Finset.disjoint_left]
  intro d hd hd'
  exact h (ok.sep a a' hl d hd d hd' rfl).1

theorem listDigs_injOn (ok : T.GridOK Q) (l : Fin 3) :
    Set.InjOn (fun d : ℤ => (d : ZMod Q)) (T.listDigs Q l) := by
  intro d hd d' hd' he
  simp only [listDigs, Finset.coe_biUnion, Finset.coe_filter, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_univ, true_and, Set.mem_setOf_eq] at hd hd'
  obtain ⟨a, ha, hda⟩ := hd
  obtain ⟨a', ha', hda'⟩ := hd'
  exact (ok.sep a a' (ha.trans ha'.symm) d hda d' hda' he).2

/-- **the list sums of `x̂` are the inputs** -/
theorem listSum_inputHat (ok : T.GridOK Q) (x : Fin 3 → ZMod Q → ℂ)
    (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l)) (n : ZMod Q) (l : Fin 3) :
    listSum l (fun u => (T.inputVec Q x (fun _ => True) u).eval (omg Q n) * omg Q n ^ T.shiftOf Q u) =
      x l n := by
  rw [listSum_apply]
  have h1 : ∀ u ∈ univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
      (T.inputVec Q x (fun _ => True) u).eval (omg Q n) * omg Q n ^ T.shiftOf Q u =
        ∑ d ∈ T.digs Q u, coefOf Q (x l) d * zeta Q ^ ((n.val : ℤ) * d) := by
    intro u hu
    rw [← (Finset.mem_filter.1 hu).2, ← eval_arcPoly_mul]
    simp [inputVec]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · exact sum_coefOf_eq _ _ (T.listDigs_injOn Q ok l) rfl (hx l) n
  · intro u hu u' hu' huu'
    exact T.digs_disjoint Q ok ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hu').2.symm) huu'

end Trio

end Circle
