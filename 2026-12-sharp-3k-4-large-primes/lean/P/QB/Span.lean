import P.QB.WidthMul
import P.QB.LeadEq

/-!
# QB/Span — spanning intervals of the terms of a polynomial in `(w, x)` (Q39, reduced.md l.5–14, 61–64)

`InSpan p lo hi`: every term `w^r x^β` of `p` has its interval `[r + dβ·b, r + dβ·e]` inside `[lo, hi]`.
Closed under sums, scalar multiples, products (intervals add) and `x_v ∂_v` (which keeps monomials).
`loP`, `hiP`: the ends of the spanning interval. They add in products of nonzero polynomials.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (d : ℕ)

/-- start weight `r + d β·b` and end weight `r + d β·e` of an exponent -/
abbrev sW (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℝ := monoWeight T.startOf d c
abbrev eW (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℝ := monoWeight T.endOf d c

/-- all term intervals of `p` lie in `[lo, hi]` -/
def InSpan (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (lo hi : ℝ) : Prop :=
  ∀ c ∈ p.support, lo ≤ sW T d c ∧ eW T d c ≤ hi

open Classical in
/-- left end of the spanning interval -/
def loP (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ℝ :=
  if h : p.support.Nonempty then p.support.inf' h (sW T d) else 0

open Classical in
/-- right end of the spanning interval -/
def hiP (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ℝ :=
  if h : p.support.Nonempty then p.support.sup' h (eW T d) else 0

variable {T d}

lemma inSpan_self (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : InSpan T d p (loP T d p) (hiP T d p) := by
  intro c hc
  have h : p.support.Nonempty := ⟨c, hc⟩
  simp only [loP, hiP, dif_pos h]
  exact ⟨Finset.inf'_le _ hc, Finset.le_sup' _ hc⟩

lemma width_eq_hiP_sub_loP (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    width T d p = hiP T d p - loP T d p := by
  classical
  unfold width hiP loP
  split_ifs <;> simp

lemma sW_le_eW (c : ZX m₁ m₂ m₃ →₀ ℕ) : sW T d c ≤ eW T d c := by
  unfold sW eW monoWeight
  have : ∀ a, (c (some a) : ℝ) * T.startOf a ≤ (c (some a) : ℝ) * T.endOf a := fun a => by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rcases a with i | j | k
    · exact (T.A.pos i).le
    · exact (T.B.pos j).le
    · exact (T.C.pos k).le
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => this a
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma InSpan.mono {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi lo' hi' : ℝ} (h : InSpan T d p lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : InSpan T d p lo' hi' := fun c hc =>
  ⟨h1.trans (h c hc).1, (h c hc).2.trans h2⟩

lemma InSpan.of_support_subset {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : ℝ}
    (h : InSpan T d p lo hi) (hs : q.support ⊆ p.support) : InSpan T d q lo hi := fun c hc =>
  h c (hs hc)

lemma InSpan.zero (lo hi : ℝ) : InSpan T d (0 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) lo hi := by
  intro c hc; simp at hc

lemma InSpan.add {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : ℝ} (hp : InSpan T d p lo hi)
    (hq : InSpan T d q lo hi) : InSpan T d (p + q) lo hi := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (support_add hc) with h | h
  · exact hp c h
  · exact hq c h

lemma InSpan.neg {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : ℝ} (hp : InSpan T d p lo hi) :
    InSpan T d (-p) lo hi := hp.of_support_subset (by rw [support_neg])

lemma InSpan.sub {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : ℝ} (hp : InSpan T d p lo hi)
    (hq : InSpan T d q lo hi) : InSpan T d (p - q) lo hi := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma InSpan.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {lo hi : ℝ}
    (h : ∀ i ∈ s, InSpan T d (f i) lo hi) : InSpan T d (∑ i ∈ s, f i) lo hi := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InSpan.zero lo hi
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma monoWeight_add' (p : Idx m₁ m₂ m₃ → ℝ) (c c' : ZX m₁ m₂ m₃ →₀ ℕ) :
    monoWeight p d (c + c') = monoWeight p d c + monoWeight p d c' := by
  rw [monoWeight_eq, monoWeight_eq, monoWeight_eq, map_add]

lemma InSpan.mul {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l₁ h₁ l₂ h₂ : ℝ} (hp : InSpan T d p l₁ h₁)
    (hq : InSpan T d q l₂ h₂) : InSpan T d (p * q) (l₁ + l₂) (h₁ + h₂) := by
  classical
  intro c hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul p q hc)
  simp only [sW, eW, monoWeight_add']
  exact ⟨add_le_add (hp c₁ hc₁).1 (hq c₂ hc₂).1, add_le_add (hp c₁ hc₁).2 (hq c₂ hc₂).2⟩

lemma InSpan.C_mul {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : ℝ} (hp : InSpan T d p lo hi) (a : ℂ) :
    InSpan T d (C a * p) lo hi := by
  intro c hc
  rw [mem_support_iff, coeff_C_mul] at hc
  exact hp c (mem_support_iff.2 (right_ne_zero_of_mul hc))

lemma InSpan.theta {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : ℝ} (hp : InSpan T d p lo hi)
    (o : ZX m₁ m₂ m₃) : InSpan T d (X o * pderiv o p) lo hi := by
  classical
  exact hp.of_support_subset (support_theta_subset o p)

lemma support_nonempty_of_ne {p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : p ≠ 0) : p.support.Nonempty :=
  Finset.ne_empty_iff_nonempty.1 fun h => hp (MvPolynomial.support_eq_empty.1 h)

lemma hiP_mul {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    hiP T d (p * q) = hiP T d p + hiP T d q := by
  have h1 := support_nonempty_of_ne hp
  have h2 := support_nonempty_of_ne hq
  have h12 := support_nonempty_of_ne (mul_ne_zero hp hq)
  have key : ∀ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : f.support.Nonempty),
      hiP T d f = f.support.sup' hf (Finsupp.weight (wvec T.endOf d)) := fun f hf => by
    simp only [hiP, dif_pos hf, eW]
    exact congrArg _ (funext fun c => monoWeight_eq _ _ c)
  rw [key _ h12, key _ h1, key _ h2, sup'_weight_mul _ p q h1 h2 h12]

lemma loP_mul {p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    loP T d (p * q) = loP T d p + loP T d q := by
  have h1 := support_nonempty_of_ne hp
  have h2 := support_nonempty_of_ne hq
  have h12 := support_nonempty_of_ne (mul_ne_zero hp hq)
  have key : ∀ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : f.support.Nonempty),
      loP T d f = -f.support.sup' hf (Finsupp.weight (-wvec T.startOf d)) := fun f hf => by
    simp only [loP, dif_pos hf, sW, inf'_eq_neg_sup']
    exact congrArg _ (congrArg _ (funext fun c => neg_monoWeight_eq _ _ c))
  rw [key _ h12, key _ h1, key _ h2, sup'_weight_mul _ p q h1 h2 h12]
  ring

end Circle.QB
