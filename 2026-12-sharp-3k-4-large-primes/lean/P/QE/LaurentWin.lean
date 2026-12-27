import P.QB.Q38Bundle

/-!
# QE/LaurentWin — Laurent polynomials on `ℂ^×` with an exponent window, in polynomial form

`LP g a b`: on `ℂ^×`, `g(t) = t^a P(t)` for a polynomial `P` whose nonzero coefficients sit in degrees `≤ b − a`.
Closed under sums (same window), products (windows add), powers, finite products; monotone in the window;
`X_v(t) = Σ_{u ∈ D_v} x_{v,u} t^u` has the window of the full digits `D_v`; `t^s g(t^Q, X(t))` has the window
given by termwise bounds (`lp_evalAt`); exact division by `∏ (t − t_ξ)` lowers the top by the number of
factors (`lp_div_prod`); `LP g a b → LaurentOn g a b` (`LP.laurentOn`).
-/

open Polynomial

noncomputable section

namespace Circle.QE

open Circle Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `g = t^a P(t)` on `ℂ^×`, `P` with nonzero coefficients in degrees `≤ b − a` -/
def LP (g : ℂ → ℂ) (a b : ℤ) : Prop :=
  ∃ P : ℂ[X], (∀ n, P.coeff n ≠ 0 → (n : ℤ) ≤ b - a) ∧ ∀ t : ℂ, t ≠ 0 → g t = t ^ a * P.eval t

namespace LP

lemma zero (a b : ℤ) : LP (fun _ => 0) a b := ⟨0, by simp, fun t _ => by simp⟩

lemma const (c : ℂ) : LP (fun _ => c) 0 0 := ⟨C c, fun n h => by
  rcases n with _ | n
  · simp
  · simp [coeff_C] at h, fun t _ => by simp⟩

lemma zpow' (k : ℤ) : LP (fun t => t ^ k) k k := ⟨1, fun n h => by
  rcases n with _ | n
  · simp
  · simp [coeff_one] at h, fun t _ => by simp⟩

lemma congr {g h : ℂ → ℂ} {a b : ℤ} (hg : LP g a b) (he : ∀ t, t ≠ 0 → g t = h t) : LP h a b := by
  obtain ⟨P, hP, hgP⟩ := hg
  exact ⟨P, hP, fun t ht => (he t ht).symm.trans (hgP t ht)⟩

lemma add {g h : ℂ → ℂ} {a b : ℤ} (hg : LP g a b) (hh : LP h a b) : LP (fun t => g t + h t) a b := by
  obtain ⟨P, hP, hgP⟩ := hg
  obtain ⟨P', hP', hhP⟩ := hh
  refine ⟨P + P', fun n hn => ?_, fun t ht => by beta_reduce; rw [hgP t ht, hhP t ht, eval_add]; ring⟩
  rw [coeff_add] at hn
  by_cases h1 : P.coeff n = 0
  · rw [h1, zero_add] at hn; exact hP' n hn
  · exact hP n h1

lemma sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {a b : ℤ} (hg : ∀ i ∈ s, LP (g i) a b) :
    LP (fun t => ∑ i ∈ s, g i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero a b
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun t _ => by rw [Finset.sum_insert hi]

lemma mul {g h : ℂ → ℂ} {a b a' b' : ℤ} (hg : LP g a b) (hh : LP h a' b') :
    LP (fun t => g t * h t) (a + a') (b + b') := by
  obtain ⟨P, hP, hgP⟩ := hg
  obtain ⟨P', hP', hhP⟩ := hh
  refine ⟨P * P', fun n hn => ?_, fun t ht => by
    beta_reduce; rw [hgP t ht, hhP t ht, eval_mul, zpow_add₀ ht]; ring⟩
  rw [coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.mem_antidiagonal] at hij
  have hi := hP i (left_ne_zero_of_mul hne)
  have hj := hP' j (right_ne_zero_of_mul hne)
  have : (n : ℤ) = i + j := by rw [← hij]; push_cast; ring
  omega

lemma mono {g : ℂ → ℂ} {a b a' b' : ℤ} (hg : LP g a b) (ha : a' ≤ a) (hb : b ≤ b') : LP g a' b' := by
  obtain ⟨P, hP, hgP⟩ := hg
  refine ⟨X ^ (a - a').toNat * P, fun n hn => ?_, fun t ht => ?_⟩
  · rw [coeff_X_pow_mul'] at hn
    split_ifs at hn with h
    · have := hP _ hn
      have h2 : ((a - a').toNat : ℤ) = a - a' := Int.toNat_of_nonneg (by omega)
      push_cast [Nat.cast_sub h] at this
      omega
    · exact absurd rfl hn
  · rw [hgP t ht, eval_mul, eval_pow, eval_X, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ a - a'), ← mul_assoc, ← zpow_add₀ ht]
    ring_nf

lemma pow {g : ℂ → ℂ} {a b : ℤ} (hg : LP g a b) (n : ℕ) : LP (fun t => g t ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) * a = n * a + a by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) * b = n * b + b by push_cast; ring]
    exact (ih.mul hg).congr fun t _ => (pow_succ (g t) n).symm

lemma prod {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {a b : ι → ℤ} (hg : ∀ i ∈ s, LP (g i) (a i) (b i)) :
    LP (fun t => ∏ i ∈ s, g i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    refine ((h1.mul h2).congr fun t _ => by rw [Finset.prod_insert hi]).mono ?_ ?_
    · rw [Finset.sum_insert hi]
    · rw [Finset.sum_insert hi]

/-- `LP` gives `LaurentOn` -/
lemma laurentOn {g : ℂ → ℂ} {a b : ℤ} (hg : LP g a b) : LaurentOn g a b := by
  classical
  obtain ⟨P, hP, hgP⟩ := hg
  refine ⟨fun k => P.coeff (k - a).toNat, fun t ht => ?_⟩
  rw [hgP t ht, eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  symm
  rw [← Finset.sum_subset (s₁ := (P.support).image fun n : ℕ => a + n)]
  · rw [Finset.sum_image (fun n _ m _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    beta_reduce
    rw [show a + (n : ℤ) - a = n by ring, Int.toNat_natCast, zpow_add₀ ht, zpow_natCast]
    ring
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
    have := hP n (mem_support_iff.1 hn)
    rw [Finset.mem_Icc]; omega
  · intro k hk hk'
    have hka : a ≤ k := (Finset.mem_Icc.1 hk).1
    have : P.coeff (k - a).toNat = 0 := by
      by_contra h
      apply hk'
      refine Finset.mem_image.2 ⟨(k - a).toNat, mem_support_iff.2 h, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; ring
    beta_reduce
    rw [this, zero_mul]

end LP

/-- `X_v(t)` has the window of the full digits -/
lemma lp_evalArr (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (v : Idx m₁ m₂ m₃) :
    LP (fun t => evalArr T Q x t v) ⌈(Q : ℝ) * T.startOf v⌉ ⌊(Q : ℝ) * T.endOf v⌋ := by
  classical
  set lo := ⌈(Q : ℝ) * T.startOf v⌉
  set hi := ⌊(Q : ℝ) * T.endOf v⌋
  have h : ∀ u ∈ fullDigits T Q v, LP (fun t => x v u * t ^ u) lo hi := by
    intro u hu
    rw [fullDigits, Finset.mem_Icc] at hu
    exact (((LP.const (x v u)).mul (LP.zpow' u)).congr fun t _ => rfl).mono (by omega) (by omega)
  exact (LP.sum _ h).congr fun t _ => rfl

/-- **window of `t^s g(t^Q, X(t))`** from termwise bounds -/
lemma lp_evalAt (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (G : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (s lo hi : ℤ)
    (h : ∀ c ∈ G.support, lo ≤ s + Q * (c none : ℤ) + ∑ a, (c (some a) : ℤ) * ⌈(Q : ℝ) * T.startOf a⌉ ∧
      s + Q * (c none : ℤ) + ∑ a, (c (some a) : ℤ) * ⌊(Q : ℝ) * T.endOf a⌋ ≤ hi) :
    LP (fun t => t ^ s * evalAt T Q x t G) lo hi := by
  classical
  have hterm : ∀ c ∈ G.support, LP (fun t => t ^ s * (G.coeff c * ((t ^ Q) ^ c none *
      ∏ a, evalArr T Q x t a ^ c (some a)))) lo hi := by
    intro c hc
    have h1 : LP (fun t => t ^ s * (G.coeff c * (t ^ Q) ^ c none)) (s + Q * (c none : ℤ))
        (s + Q * (c none : ℤ)) := by
      refine (((LP.zpow' s).mul ((LP.const (G.coeff c)).mul (LP.zpow' ((Q : ℤ) * c none)))).congr
        fun t ht => ?_).mono (by linarith) (by linarith)
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
    have h2 : LP (fun t => ∏ a, evalArr T Q x t a ^ c (some a))
        (∑ a, (c (some a) : ℤ) * ⌈(Q : ℝ) * T.startOf a⌉)
        (∑ a, (c (some a) : ℤ) * ⌊(Q : ℝ) * T.endOf a⌋) :=
      LP.prod _ fun a _ => (lp_evalArr T Q x a).pow _
    refine ((h1.mul h2).congr fun t _ => by ring).mono ?_ ?_
    · have := (h c hc).1; linarith
    · have := (h c hc).2; linarith
  refine (LP.sum G.support hterm).congr fun t _ => ?_
  rw [evalAt, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  rw [Finset.prod_subset (Finset.subset_univ c.support) (fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi, pow_zero]), Fintype.prod_option]
  simp

/-- **exact division by `∏ (t − t_ξ)`** -/
lemma lp_div_prod {R : ℕ} (tm : Fin R → ℂ) (hinj : Function.Injective tm) (h0 : ∀ ξ, tm ξ ≠ 0)
    {g : ℂ → ℂ} {a b : ℤ} (hg : LP g a (b + R)) (hz : ∀ ξ, g (tm ξ) = 0) :
    ∃ h : ℂ → ℂ, LP h a b ∧ ∀ t, t ≠ 0 → g t = (∏ ξ, (t - tm ξ)) * h t := by
  classical
  obtain ⟨P, hP, hgP⟩ := hg
  set D : ℂ[X] := ∏ ξ, (X - C (tm ξ)) with hD
  have hDm : D.Monic := monic_prod_of_monic _ _ fun ξ _ => monic_X_sub_C (tm ξ)
  have hDdeg : D.natDegree = R := by
    rw [hD, natDegree_prod_of_monic _ _ fun ξ _ => monic_X_sub_C (tm ξ)]; simp
  have hdvd : D ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun ξ _ ξ' _ h => ?_) (fun ξ _ => ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C hinj h
    · refine dvd_iff_isRoot.mpr ?_
      have := hgP (tm ξ) (h0 ξ)
      rw [hz ξ] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ (h0 ξ))
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨fun t => t ^ a * H.eval t, ⟨H, fun n hn => ?_, fun t _ => rfl⟩, fun t ht => ?_⟩
  · have hH0 : H ≠ 0 := by rintro rfl; simp at hn
    have hn' := le_natDegree_of_ne_zero hn
    have hP0 : P ≠ 0 := by rw [hH]; exact mul_ne_zero hDm.ne_zero hH0
    have hPd : P.natDegree = R + H.natDegree := by rw [hH, natDegree_mul hDm.ne_zero hH0, hDdeg]
    have := hP P.natDegree (by rw [Ne, ← leadingCoeff, leadingCoeff_eq_zero]; exact hP0)
    push_cast [hPd] at this
    have : (n : ℤ) ≤ H.natDegree := by exact_mod_cast hn'
    omega
  · rw [hgP t ht, hH, eval_mul, hD, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    ring

end Circle.QE
