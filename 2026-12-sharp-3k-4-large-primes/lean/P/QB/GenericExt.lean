import P.S5.ExpWindow

/-!
# QB/GenericExt — Q36, first part (elementary half): generic extreme coefficients

quarter/roots.md l.103–106: "For `P` the least and greatest exponents are the two weight extrema of `f`
times `Q` by the exact endpoints and genericity of the extreme coefficients. Indeed distinct terms tying
for either weight have distinct input monomials."

For a family `X_a = Σ_{n ∈ [pl a, pu a]} ξ_{a,n} T^n` with independent coefficients `ξ`, the coefficient of
`T^L` in `P = f(T^Q, X(T))` (`L` the least weight `Q j + β·pl` over the terms of `f`) is the value at `ξ`
of `Σ_{ties} coeff_c f · ∏_a ξ_{a, pl a}^{β_a}`, a nonzero polynomial; likewise for `T^U` with `pu`.

* `coeff_prod_ext` — extreme coefficients of products of powers (both sides).
* `generic_low`, `generic_top` — `Generically`, the coefficient of `T^L` (resp. `T^U`) is nonzero.
-/

open Polynomial Finset

noncomputable section

namespace Circle.QB

open Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- the generic family on windows `[pl a, pu a]` -/
def gFam (pl pu : Idx m₁ m₂ m₃ → ℕ) (ξ : Idx m₁ m₂ m₃ × ℕ → ℂ) (a : Idx m₁ m₂ m₃) : ℂ[X] :=
  ∑ n ∈ Finset.Icc (pl a) (pu a), C (ξ (a, n)) * X ^ n

/-- a side (bottom: `X^n ∣ p`; top: `natDegree p ≤ n`) on which extreme coefficients multiply -/
structure Side where
  P : ℕ → ℂ[X] → Prop
  /-- `n` lies beyond the extreme `a` (below it for the bottom, above it for the top) -/
  beyond : ℕ → ℕ → Prop
  vanish : ∀ {a n p}, P a p → beyond a n → p.coeff n = 0
  one : P 0 1
  mul : ∀ {a b p q}, P a p → P b q → P (a + b) (p * q)
  coeff_mul : ∀ {a b p q}, P a p → P b q → (p * q).coeff (a + b) = p.coeff a * q.coeff b

lemma low_coeff_mul {a b : ℕ} {p q : ℂ[X]} (hp : X ^ a ∣ p) (hq : X ^ b ∣ q) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  rw [show X ^ a * p' * (X ^ b * q') = X ^ (a + b) * (p' * q') by ring, coeff_X_pow_mul',
    coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [le_refl, if_true, Nat.sub_self, mul_coeff_zero]

/-- the bottom side -/
def lowSide : Side where
  P n p := X ^ n ∣ p
  beyond a n := n < a
  vanish hp h := X_pow_dvd_iff.1 hp _ h
  one := by simp
  mul hp hq := by rw [pow_add]; exact mul_dvd_mul hp hq
  coeff_mul hp hq := low_coeff_mul hp hq

/-- the top side -/
def topSide : Side where
  P n p := p.natDegree ≤ n
  beyond a n := a < n
  vanish hp h := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h)
  one := by simp
  mul hp hq := (natDegree_mul_le).trans (add_le_add hp hq)
  coeff_mul hp hq := coeff_mul_add_eq_of_natDegree_le hp hq

lemma Side.pow (S : Side) {a : ℕ} {p : ℂ[X]} (h : S.P a p) (k : ℕ) :
    S.P (k * a) (p ^ k) ∧ (p ^ k).coeff (k * a) = p.coeff a ^ k := by
  induction k with
  | zero => simp only [zero_mul, pow_zero]; exact ⟨S.one, by simp⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, show (k + 1) * a = k * a + a by ring]
    exact ⟨S.mul ih.1 h, by rw [S.coeff_mul ih.1 h, ih.2]⟩

/-- **extreme coefficient of a product of powers** -/
theorem coeff_prod_ext (S : Side) {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) (k a : ι → ℕ)
    (hg : ∀ i ∈ s, S.P (a i) (g i)) :
    S.P (∑ i ∈ s, k i * a i) (∏ i ∈ s, g i ^ k i) ∧
      (∏ i ∈ s, g i ^ k i).coeff (∑ i ∈ s, k i * a i) = ∏ i ∈ s, (g i).coeff (a i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty]; exact ⟨S.one, by simp⟩
  | insert i s hi ih =>
    have ih' := ih fun j hj => hg j (mem_insert_of_mem hj)
    have hp := (S.pow (hg i (mem_insert_self i s)) (k i))
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact ⟨S.mul hp.1 ih'.1, by rw [S.coeff_mul hp.1 ih'.1, hp.2, ih'.2]⟩

lemma gFam_low (pl pu : Idx m₁ m₂ m₃ → ℕ) (ξ : Idx m₁ m₂ m₃ × ℕ → ℂ) (a : Idx m₁ m₂ m₃)
    (hle : pl a ≤ pu a) :
    lowSide.P (pl a) (gFam pl pu ξ a) ∧ (gFam pl pu ξ a).coeff (pl a) = ξ (a, pl a) := by
  refine ⟨dvd_sum fun n hn => ((pow_dvd_pow X (mem_Icc.1 hn).1).mul_left _), ?_⟩
  rw [gFam, finsetSum_coeff, sum_eq_single (pl a)]
  · simp
  · intro n _ hn; simp [coeff_X_pow, Ne.symm hn]
  · intro h; exact absurd (mem_Icc.2 ⟨le_refl _, hle⟩) h

lemma gFam_top (pl pu : Idx m₁ m₂ m₃ → ℕ) (ξ : Idx m₁ m₂ m₃ × ℕ → ℂ) (a : Idx m₁ m₂ m₃)
    (hle : pl a ≤ pu a) :
    topSide.P (pu a) (gFam pl pu ξ a) ∧ (gFam pl pu ξ a).coeff (pu a) = ξ (a, pu a) := by
  refine ⟨?_, ?_⟩
  · show (gFam pl pu ξ a).natDegree ≤ pu a
    refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le n).trans (mem_Icc.1 hn).2)
  · rw [gFam, finsetSum_coeff, sum_eq_single (pu a)]
    · simp
    · intro n _ hn; simp [coeff_X_pow, Ne.symm hn]
    · intro h; exact absurd (mem_Icc.2 ⟨hle, le_refl _⟩) h

lemma wt_eq_sum (Q : ℕ) (p : Idx m₁ m₂ m₃ → ℕ) (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    ∑ o ∈ c.support, c o * Option.elim o Q p = wt Q p c := by
  classical
  rw [Finset.sum_subset (Finset.subset_univ c.support) (fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]), Fintype.sum_option, wt]
  simp only [Option.elim]; ring

/-- **extreme coefficient of `f(T^Q, X(T))`**: only the terms of extreme weight contribute, each with the
product of the extreme coefficients of the `X_a` -/
theorem coeff_rootPoly_ext (S : Side) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (p : Idx m₁ m₂ m₃ → ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (val : Idx m₁ m₂ m₃ → ℂ)
    (hX : ∀ a, S.P (p a) (Xf a) ∧ (Xf a).coeff (p a) = val a) (hQ : S.P Q (X ^ Q)) (n : ℕ)
    (hn : ∀ c ∈ f.support, wt Q p c = n ∨ S.beyond (wt Q p c) n) :
    (rootPoly Q f Xf).coeff n =
      ∑ c ∈ f.support.filter (fun c => wt Q p c = n), f.coeff c * ∏ a, val a ^ c (some a) := by
  classical
  let h : ZX m₁ m₂ m₃ → ℂ[X] := fun o => Option.elim o (X ^ Q) Xf
  have hh : ∀ o ∈ (Finset.univ : Finset (ZX m₁ m₂ m₃)), S.P (Option.elim o Q p) (h o) := by
    intro o _; cases o with
    | none => exact hQ
    | some a => exact (hX a).1
  have hterm : ∀ c : ZX m₁ m₂ m₃ →₀ ℕ,
      S.P (wt Q p c) (c.prod fun o e => h o ^ e) ∧
      (c.prod fun o e => h o ^ e).coeff (wt Q p c) = ∏ a, val a ^ c (some a) := by
    intro c
    have := coeff_prod_ext S c.support h c (fun o => Option.elim o Q p)
      (fun o _ => hh o (Finset.mem_univ o))
    rw [wt_eq_sum] at this
    refine ⟨this.1, this.2.trans ?_⟩
    rw [Finset.prod_subset (Finset.subset_univ c.support) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fintype.prod_option]
    simp only [Option.elim, h, coeff_X_pow_self, one_pow, one_mul]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [(hX a).2]
  conv_lhs => rw [rootPoly, f.as_sum, map_sum, finsetSum_coeff]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, coeff_C_mul]
  split_ifs with hcn
  · rw [← hcn]; exact congrArg _ (hterm c).2
  · rw [S.vanish (hterm c).1 ((hn c hc).resolve_left hcn), mul_zero]

/-- the polynomial in the coefficients whose value is the extreme coefficient -/
def extPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (p : Idx m₁ m₂ m₃ → ℕ) (n : ℕ) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ c ∈ f.support.filter (fun c => wt Q p c = n), MvPolynomial.monomial (Finsupp.some c) (f.coeff c)

lemma eval_extPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (p : Idx m₁ m₂ m₃ → ℕ) (n : ℕ)
    (val : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval val (extPoly Q f p n) =
      ∑ c ∈ f.support.filter (fun c => wt Q p c = n), f.coeff c * ∏ a, val a ^ c (some a) := by
  rw [extPoly, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [Finsupp.some_apply]

/-- distinct terms tying for the extreme weight have distinct input monomials -/
lemma extPoly_ne_zero {Q : ℕ} (hQ : 0 < Q) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (p : Idx m₁ m₂ m₃ → ℕ) {n : ℕ} {c₀ : ZX m₁ m₂ m₃ →₀ ℕ} (hc₀ : c₀ ∈ f.support)
    (hw : wt Q p c₀ = n) : extPoly Q f p n ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (fun q : MvPolynomial (Idx m₁ m₂ m₃) ℂ => q.coeff (Finsupp.some c₀)) h0
  simp only [extPoly, MvPolynomial.coeff_sum] at h1
  rw [Finset.sum_eq_single c₀] at h1
  · have h2 : f.coeff c₀ = 0 := by simpa [MvPolynomial.coeff_monomial] using h1
    exact MvPolynomial.mem_support_iff.1 hc₀ h2
  · intro c hc hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro hs'
    have hs := hs'.symm
    apply hne
    have hcw := (Finset.mem_filter.1 hc).2
    have hsum : ∑ a, c (some a) * p a = ∑ a, c₀ (some a) * p a :=
      Finset.sum_congr rfl fun a _ => by rw [← Finsupp.some_apply, hs, Finsupp.some_apply]
    have hnone : c none = c₀ none := by
      have e : Q * c none + ∑ a, c (some a) * p a = Q * c₀ none + ∑ a, c₀ (some a) * p a := by
        have := hcw.trans hw.symm; simpa [wt] using this
      rw [hsum] at e
      exact Nat.eq_of_mul_eq_mul_left hQ (by omega)
    ext o
    cases o with
    | none => exact hnone
    | some a => rw [← Finsupp.some_apply, hs, Finsupp.some_apply]
  · intro h; exact absurd (Finset.mem_filter.2 ⟨hc₀, hw⟩) h

/-- **generic lowest coefficient**: for generic coefficients `ξ`, the coefficient of `T^L` in
`f(T^Q, X(T))` is nonzero, `L` the least weight `Q j + β·pl` over the terms of `f` -/
theorem generic_low {Q : ℕ} (hQ : 0 < Q) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (pl pu : Idx m₁ m₂ m₃ → ℕ) (hle : ∀ a, pl a ≤ pu a) {L : ℕ}
    (hL : ∀ c ∈ f.support, L ≤ wt Q pl c) (hL' : ∃ c ∈ f.support, wt Q pl c = L) :
    Generically (σ := Idx m₁ m₂ m₃ × ℕ) (K := ℂ) fun ξ =>
      (rootPoly Q f (gFam pl pu ξ)).coeff L ≠ 0 := by
  obtain ⟨c₀, hc₀, hw⟩ := hL'
  refine ⟨MvPolynomial.rename (fun a => (a, pl a)) (extPoly Q f pl L), ?_, fun ξ hξ => ?_⟩
  · intro h0
    apply extPoly_ne_zero hQ f pl hc₀ hw
    exact MvPolynomial.rename_injective _ (fun a b h => (Prod.mk.inj h).1) (by rw [h0, map_zero])
  · rw [MvPolynomial.eval_rename, eval_extPoly] at hξ
    rwa [coeff_rootPoly_ext lowSide Q f pl (gFam pl pu ξ) (fun a => ξ (a, pl a))
      (fun a => gFam_low pl pu ξ a (hle a)) (dvd_refl _) L
      (fun c hc => (eq_or_lt_of_le (hL c hc)).imp Eq.symm id)]

/-- **generic highest coefficient**: for generic `ξ`, the coefficient of `T^U` in `f(T^Q, X(T))` is
nonzero, `U` the greatest weight `Q j + β·pu` -/
theorem generic_top {Q : ℕ} (hQ : 0 < Q) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (pl pu : Idx m₁ m₂ m₃ → ℕ) (hle : ∀ a, pl a ≤ pu a) {U : ℕ}
    (hU : ∀ c ∈ f.support, wt Q pu c ≤ U) (hU' : ∃ c ∈ f.support, wt Q pu c = U) :
    Generically (σ := Idx m₁ m₂ m₃ × ℕ) (K := ℂ) fun ξ =>
      (rootPoly Q f (gFam pl pu ξ)).coeff U ≠ 0 := by
  obtain ⟨c₀, hc₀, hw⟩ := hU'
  refine ⟨MvPolynomial.rename (fun a => (a, pu a)) (extPoly Q f pu U), ?_, fun ξ hξ => ?_⟩
  · intro h0
    apply extPoly_ne_zero hQ f pu hc₀ hw
    exact MvPolynomial.rename_injective _ (fun a b h => (Prod.mk.inj h).1) (by rw [h0, map_zero])
  · rw [MvPolynomial.eval_rename, eval_extPoly] at hξ
    rwa [coeff_rootPoly_ext topSide Q f pu (gFam pl pu ξ) (fun a => ξ (a, pu a))
      (fun a => gFam_top pl pu ξ a (hle a)) (natDegree_X_pow_le Q) U
      (fun c hc => (eq_or_lt_of_le (hU c hc)))]

end Circle.QB
