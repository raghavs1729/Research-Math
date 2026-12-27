import P.QB.Euler
import P.Circle.S5Defs

/-!
# QB/KernelLine — Q36, last assertion: the evaluation rows at the roots have kernel exactly `ℂX`

quarter/roots.md l.141–147: "All powers of `J_X(Y)` lie between the two extreme powers of `P`, by
replacing one factor at a time. Thus vanishing at all the roots forces `J_X(Y)` to be a constant multiple
of `P` by the degree bound. Euler's identity `J_X(X) = bP` and injectivity show that all evaluation rows at
these roots together have kernel precisely `ℂX`."

* `eq_C_mul_of_window` — if `P ≠ 0` and `J` have all powers in `[L, U]` and `P` has at least `U − L`
  distinct nonzero roots, then `J` vanishing at the nonzero roots of `P` is a constant multiple of `P`.
  (Simplicity of the roots is not needed beyond their number.)
* `jacPoly_self` — Euler: `J_X(X) = b·P` for `f` on one list, `x`-homogeneous of degree `b`.
* `kernel_eq_line` — the assertion, for `Y` in any `ℂ`-subspace of admissible tuples containing `X` on
  which `J_X` is injective (Q35) and has powers in `[L, U]`: `Y = cX` on the list.
-/

open Polynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma mem_nzRoots {P : ℂ[X]} {r : ℂ} (h : r ∈ nzRoots P) : P ≠ 0 ∧ P.eval r = 0 ∧ r ≠ 0 := by
  classical
  simp only [nzRoots, Finset.mem_filter, Multiset.mem_toFinset] at h
  have hP : P ≠ 0 := fun h0 => by simp [h0] at h
  exact ⟨hP, (mem_roots hP).1 h.1, h.2⟩

lemma X_pow_dvd_of_window {P : ℂ[X]} {L U : ℕ} (hw : ∀ n, P.coeff n ≠ 0 → L ≤ n ∧ n ≤ U) :
    X ^ L ∣ P :=
  X_pow_dvd_iff.2 fun d hd => by
    by_contra h
    exact absurd (hw d h).1 (not_le.2 hd)

lemma natDegree_le_of_window {P : ℂ[X]} {L U : ℕ} (hw : ∀ n, P.coeff n ≠ 0 → L ≤ n ∧ n ≤ U)
    (hP : P ≠ 0) : P.natDegree ≤ U :=
  (hw _ (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hP)).2

/-- **degree bound**: vanishing at `U − L` distinct nonzero roots of `P` within the window `[L, U]`
forces a constant multiple of `P` -/
theorem eq_C_mul_of_window {P J : ℂ[X]} {L U : ℕ} (hP : P ≠ 0)
    (hPw : ∀ n, P.coeff n ≠ 0 → L ≤ n ∧ n ≤ U) (hJw : ∀ n, J.coeff n ≠ 0 → L ≤ n ∧ n ≤ U)
    (hcard : U - L ≤ (nzRoots P).card) (hvan : ∀ r ∈ nzRoots P, J.eval r = 0) :
    ∃ c : ℂ, J = C c * P := by
  classical
  obtain ⟨P₁, hP₁e⟩ := X_pow_dvd_of_window hPw
  obtain ⟨J₁, hJ₁e⟩ := X_pow_dvd_of_window hJw
  have hXL : (X ^ L : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul (hP₁e ▸ hP)
  set s := (nzRoots P).val with hs_def
  have hs : s.Nodup := (nzRoots P).nodup
  set M := (s.map fun a => X - C a).prod
  have hM : M.Monic := monic_multisetProd_X_sub_C s
  have hMdeg : M.natDegree = (nzRoots P).card := natDegree_multiset_prod_X_sub_C_eq_card s
  -- a factor vanishing at the nonzero roots of `P` is divisible by `M`
  have hdvd : ∀ g : ℂ[X], g ≠ 0 → (∀ r ∈ nzRoots P, (X ^ L * g).eval r = 0) → M ∣ g := by
    intro g hg h
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hg s).2 ((Multiset.le_iff_subset hs).2 ?_)
    intro r hr
    have hr' : r ∈ nzRoots P := hr
    have h1 := h r hr'
    rw [eval_mul, eval_pow, eval_X] at h1
    exact (mem_roots hg).2 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (mem_nzRoots hr').2.2))
  have hdeg : ∀ g : ℂ[X], g ≠ 0 → (∀ n, (X ^ L * g).coeff n ≠ 0 → L ≤ n ∧ n ≤ U) →
      g.natDegree ≤ M.natDegree := by
    intro g hg hw
    have h1 := natDegree_le_of_window hw (mul_ne_zero hXL hg)
    rw [natDegree_mul hXL hg, natDegree_X_pow] at h1
    omega
  have e1 := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hM
    (hdvd P₁ hP₁ fun r hr => hP₁e ▸ (mem_nzRoots hr).2.1) (hdeg P₁ hP₁ (hP₁e ▸ hPw))
  by_cases hJ₁ : J₁ = 0
  · exact ⟨0, by rw [hJ₁e, hJ₁, mul_zero, map_zero, zero_mul]⟩
  have e2 := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hM
    (hdvd J₁ hJ₁ fun r hr => hJ₁e ▸ hvan r hr) (hdeg J₁ hJ₁ (hJ₁e ▸ hJw))
  have hl : P₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP₁
  set a := J₁.leadingCoeff
  set b := P₁.leadingCoeff
  refine ⟨a / b, ?_⟩
  have hab : C (a / b) * C b = C a := by rw [← C_mul, div_mul_cancel₀ _ hl]
  rw [hJ₁e, hP₁e, e2, e1, ← hab]
  ring

/-- **Euler**: `J_X(X) = b · P` -/
theorem jacPoly_self (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hf : OnlyList l f)
    {n : ℕ} (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (Xf : Idx m₁ m₂ m₃ → ℂ[X]) :
    jacPoly Q f l Xf Xf = (n : ℂ[X]) * rootPoly Q f Xf := by
  have h := congrArg (MvPolynomial.aeval (fun o => Option.elim o (X ^ Q) Xf))
    (euler_list l f hf n hn)
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h
  simp only [map_mul, MvPolynomial.aeval_X, Option.elim] at h
  rw [jacPoly, rootPoly]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rootPoly, mul_comm]
  rfl

lemma jacPoly_sub_smul (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (Xf Y : Idx m₁ m₂ m₃ → ℂ[X]) (c : ℂ) :
    jacPoly Q f l Xf (Y - c • Xf) = jacPoly Q f l Xf Y - C c * jacPoly Q f l Xf Xf := by
  simp only [jacPoly, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply,
    smul_eq_C_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Q36, last assertion**: with `J_X` injective on an admissible space containing `X` (Q35) and with
powers in the window `[L, U]` of `P = f(T^Q, X(T))`, which has at least `U − L` distinct nonzero roots,
a tuple whose `J_X` vanishes at every nonzero root of `P` is a constant multiple of `X` on the list. -/
theorem kernel_eq_line (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hf : OnlyList l f)
    {n : ℕ} (hn0 : n ≠ 0) (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    {Xf : Idx m₁ m₂ m₃ → ℂ[X]} {L U : ℕ} (hP0 : rootPoly Q f Xf ≠ 0)
    (hPw : ∀ k, (rootPoly Q f Xf).coeff k ≠ 0 → L ≤ k ∧ k ≤ U)
    (hcard : U - L ≤ (nzRoots (rootPoly Q f Xf)).card)
    (Adm : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ[X])) (hX : Xf ∈ Adm)
    (hJw : ∀ Y ∈ Adm, ∀ k, (jacPoly Q f l Xf Y).coeff k ≠ 0 → L ≤ k ∧ k ≤ U)
    (hinj : ∀ Y ∈ Adm, jacPoly Q f l Xf Y = 0 → ∀ a, listOf a = l → Y a = 0)
    {Y : Idx m₁ m₂ m₃ → ℂ[X]} (hY : Y ∈ Adm)
    (hvan : ∀ t ∈ nzRoots (rootPoly Q f Xf), (jacPoly Q f l Xf Y).eval t = 0) :
    ∃ c : ℂ, ∀ a, listOf a = l → Y a = C c * Xf a := by
  obtain ⟨c, hc⟩ := eq_C_mul_of_window hP0 hPw (hJw Y hY) hcard hvan
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  refine ⟨c / n, fun a ha => ?_⟩
  have hmem : Y - (c / n) • Xf ∈ Adm := Adm.sub_mem hY (Adm.smul_mem _ hX)
  have hz : jacPoly Q f l Xf (Y - (c / n) • Xf) = 0 := by
    rw [jacPoly_sub_smul, jacPoly_self Q hf hn, hc, ← mul_assoc, ← map_natCast C n, ← C_mul,
      div_mul_cancel₀ _ hn', sub_self]
  have := hinj _ hmem hz a ha
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_C_mul, sub_eq_zero] at this
  exact this

end Circle.QB
