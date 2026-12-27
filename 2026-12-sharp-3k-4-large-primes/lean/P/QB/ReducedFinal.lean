import P.QB.ArcSort
import P.Circle.S4Defs

/-!
# QB/ReducedFinal — the last step of Q39 (quarter/reduced.md l.86–97)

If the linear form `ℓ = Σ_{v ∈ l} w^{k_v} x_v` has scaled width `𝒲(ℓ) ≤ L`, then its spanning interval contains
every `k_v + d[b_v, e_v]`, so it projects to a closed arc of length `≤ L` covering `d X_l`.
-/

open Set MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the closed arc of list `l` with index `a` -/
lemma listSet_eq (T : Trio m₁ m₂ m₃) (l : Fin 3) :
    T.listSet l = ⋃ a ∈ {a : Idx m₁ m₂ m₃ | listOf a = l},
      ((↑) : ℝ → 𝕋) '' Icc (T.startOf a) (T.endOf a) := by
  ext y
  fin_cases l <;>
  simp only [Trio.listSet, ArcList.toSet, mem_iUnion, mem_ofPred_eq, exists_prop] <;>
  constructor
  · rintro ⟨i, h⟩; exact ⟨Sum.inl i, rfl, h⟩
  · rintro ⟨a, ha, h⟩
    rcases a with i | j | k
    · exact ⟨i, h⟩
    · exact absurd ha (by simp [listOf])
    · exact absurd ha (by simp [listOf])
  · rintro ⟨i, h⟩; exact ⟨Sum.inr (Sum.inl i), rfl, h⟩
  · rintro ⟨a, ha, h⟩
    rcases a with i | j | k
    · exact absurd ha (by simp [listOf])
    · exact ⟨j, h⟩
    · exact absurd ha (by simp [listOf])
  · rintro ⟨i, h⟩; exact ⟨Sum.inr (Sum.inr i), rfl, h⟩
  · rintro ⟨a, ha, h⟩
    rcases a with i | j | k
    · exact absurd ha (by simp [listOf])
    · exact absurd ha (by simp [listOf])
    · exact ⟨k, h⟩

/-- **Covering from integer shifts.** If each `k_a + d[b_a, e_a]` lies in `[c, c + L]`, then `d X_l` lies in
a closed arc of length `L`. -/
theorem inArc_of_shifts (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℤ) (c L : ℝ)
    (h : ∀ a, listOf a = l → c ≤ k a + d * T.startOf a ∧ k a + d * T.endOf a ≤ c + L) :
    InArc (dil d (T.listSet l)) L := by
  refine ⟨c, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [listSet_eq] at hy
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hy
  obtain ⟨a, ha, x, ⟨hx1, hx2⟩, rfl⟩ := hy
  obtain ⟨h1, h2⟩ := h a ha
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨k a + d * x, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [add_comm, coe_add_int]
  show _ = d • ((x : ℝ) : 𝕋)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- the linear form `Σ_{a ∈ l} w^{k_a} x_a` -/
def linForm (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), X none ^ k a * X (some a)

/-- its exponent vectors -/
def linExp (k : Idx m₁ m₂ m₃ → ℕ) (a : Idx m₁ m₂ m₃) : ZX m₁ m₂ m₃ →₀ ℕ :=
  Finsupp.single none (k a) + Finsupp.single (some a) 1

lemma linExp_injective (k : Idx m₁ m₂ m₃ → ℕ) : Function.Injective (linExp k) := by
  intro a a' h
  have := congrArg (fun f => f (some a)) h
  simp only [linExp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, if_false, zero_add,
    Option.some.injEq, if_true] at this
  by_contra hne
  rw [if_neg hne] at this
  exact one_ne_zero this

lemma linForm_eq (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ) :
    linForm l k = ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      monomial (linExp k a) (1 : ℂ) := by
  unfold linForm linExp
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]

lemma mem_support_linForm (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ) (a : Idx m₁ m₂ m₃) (ha : listOf a = l) :
    linExp k a ∈ (linForm l k).support := by
  rw [mem_support_iff, linForm_eq, coeff_sum]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (linExp_injective k h.symm)
  · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩) h

lemma monoWeight_linExp (p : Idx m₁ m₂ m₃ → ℝ) (d : ℕ) (k : Idx m₁ m₂ m₃ → ℕ) (a : Idx m₁ m₂ m₃) :
    monoWeight p d (linExp k a) = k a + d * p a := by
  classical
  simp only [monoWeight, linExp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, if_false,
    add_zero, if_true, zero_add, Option.some.injEq]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Q39, last step.** A linear form of scaled width `≤ L` puts `d X_l` in a closed arc of length `L`. -/
theorem inArc_of_linForm (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ) (L : ℝ)
    (hW : width T d (linForm l k) ≤ L) : InArc (dil d (T.listSet l)) L := by
  classical
  by_cases hne : (linForm l k).support.Nonempty
  · set lo := (linForm l k).support.inf' hne (monoWeight T.startOf d)
    set hi := (linForm l k).support.sup' hne (monoWeight T.endOf d)
    have hw : width T d (linForm l k) = hi - lo := by
      simp only [width, dif_pos hne, hi, lo]
    refine inArc_of_shifts T d l (fun a => k a) lo L fun a ha => ⟨?_, ?_⟩
    · have := Finset.inf'_le (monoWeight T.startOf d) (mem_support_linForm l k a ha)
      rw [monoWeight_linExp] at this
      push_cast; exact this
    · have := Finset.le_sup' (monoWeight T.endOf d) (mem_support_linForm l k a ha)
      rw [monoWeight_linExp] at this
      change _ ≤ hi at this
      push_cast; linarith
  · -- no arc in list `l`
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [listSet_eq] at hy
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hy
    obtain ⟨a, ha, -⟩ := hy
    exact absurd ⟨_, mem_support_linForm l k a ha⟩ hne

end Circle.QB
