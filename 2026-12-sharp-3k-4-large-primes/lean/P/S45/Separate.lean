import P.S45.Statements
import P.Poly.Euler
import P.Linalg.TensorFacts

/-!
# S45/Separate — B4.16: every factor of `S` depends on a single list (activesplit.md l.312–345)

For `u, v` on different lists put `M' = Σ_j e_j (∏_{i≠j} D_i)² (D_j ∂_u∂_v D_j − ∂_u D_j ∂_v D_j)`
(`= D² ∂_u∂_v log S`, the single-list factors `F_l` contributing nothing).
* `M'(1, x) = 0`: the operator `p ↦ (p ∂_u∂_v p − ∂_u p ∂_v p)/p²` is additive on products and kills
  single-list polynomials; apply it to `S(1,x) = u₀u₁u₂`.
* `x_u x_v M'` lies in the window of `D²`, of length `2𝒲(D) < 2a ≤ 1`, so distinct terms have distinct
  `x`-monomials and `M'(1, x) = 0` forces `M' = 0`.
* If `D_k` involves `u` and `v` then `D_k ∣ M'` gives `D_k ∣ ∂_u D_k ∂_v D_k`, impossible by degrees.
-/

open MvPolynomial Finsupp
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-! ### The second logarithmic derivative -/

section Hirota

variable {σ : Type*}

/-- `p ∂_u∂_v p − ∂_u p ∂_v p = p² ∂_u∂_v log p` -/
def hir (u v : σ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  p * pderiv u (pderiv v p) - pderiv u p * pderiv v p

theorem hir_mul (u v : σ) (p q : MvPolynomial σ ℂ) :
    hir u v (p * q) = q ^ 2 * hir u v p + p ^ 2 * hir u v q := by
  simp only [hir, Derivation.leibniz, map_add, smul_eq_mul]; ring

/-- `∂_u∂_v log p` in the fraction field -/
def hlog (u v : σ) (p : MvPolynomial σ ℂ) : FractionRing (MvPolynomial σ ℂ) :=
  algebraMap _ _ (hir u v p) / algebraMap _ _ p ^ 2

theorem algMap_ne {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) p ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hp

theorem hlog_mul (u v : σ) {p q : MvPolynomial σ ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    hlog u v (p * q) = hlog u v p + hlog u v q := by
  have h1 := algMap_ne hp
  have h2 := algMap_ne hq
  simp only [hlog, hir_mul, map_add, map_mul, map_pow]
  field_simp

theorem hlog_of_hir {u v : σ} {p : MvPolynomial σ ℂ} (h : hir u v p = 0) : hlog u v p = 0 := by
  simp [hlog, h]

theorem hlog_pow (u v : σ) {p : MvPolynomial σ ℂ} (hp : p ≠ 0) (n : ℕ) :
    hlog u v (p ^ n) = n * hlog u v p := by
  induction n with
  | zero => rw [pow_zero]; simp [hlog, hir]
  | succ n ih => rw [pow_succ, hlog_mul u v (pow_ne_zero n hp) hp, ih]; push_cast; ring

theorem hlog_prod (u v : σ) {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℂ)
    (hp : ∀ i ∈ s, p i ≠ 0) : hlog u v (∏ i ∈ s, p i) = ∑ i ∈ s, hlog u v (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hlog, hir]
  | insert a s ha ih =>
    have h1 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hlog_mul u v (hp a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.2 h1), ih h1]

theorem pderiv_eq_zero_of_support {u : σ} {p : MvPolynomial σ ℂ} (h : ∀ s ∈ p.support, s u = 0) :
    pderiv u p = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro hu
  obtain ⟨s, hs, hsu⟩ := (mem_vars_iff_mem_support u).1 hu
  exact (Finsupp.mem_support_iff.1 hsu) (h s hs)

theorem hir_eq_zero {u v : σ} {p : MvPolynomial σ ℂ}
    (h : (∀ s ∈ p.support, s u = 0) ∨ ∀ s ∈ p.support, s v = 0) : hir u v p = 0 := by
  rcases h with h | h
  · have h1 := pderiv_eq_zero_of_support h
    rw [hir, pderiv_comm, h1]; simp
  · rw [hir, pderiv_eq_zero_of_support h]; simp

/-- a prime involving `x_u` does not divide its derivative -/
theorem not_dvd_pderiv [Finite σ] {u : σ} {p : MvPolynomial σ ℂ} (hu : ∃ s ∈ p.support, s u ≠ 0) :
    ¬ p ∣ pderiv u p := by
  classical
  obtain ⟨s, hs, hsu⟩ := hu
  have hp : p ≠ 0 := by rintro rfl; simp at hs
  have hd : X u * pderiv u p ≠ 0 := by
    intro h
    have := coeff_X_mul_pderiv u p s
    rw [h, AddMonoidAlgebra.coeff_zero] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 hsu) (MvPolynomial.mem_support_iff.1 hs) this.symm
  have hd1 : pderiv u p ≠ 0 := right_ne_zero_of_mul hd
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by rintro rfl; exact hd1 (by rw [hq, mul_zero])
  set w : σ → ℝ := Pi.single u 1
  have hw : ∀ i, 0 ≤ w i := fun i => by
    by_cases h : i = u
    · subst h; simp [w]
    · simp [w, h]
  have hnn : ∀ t : σ →₀ ℕ, 0 ≤ weight w t := fun t => by
    rw [weight_apply]; exact Finset.sum_nonneg fun i _ => smul_nonneg (Nat.zero_le _) (hw i)
  have h1 : topWeight w (X u * pderiv u p) hd ≤ topWeight w p hp := by
    obtain ⟨t, ht, hte⟩ := exists_topWeight w hd
    rw [← hte]; exact weight_le_topWeight w hp (support_X_mul_pderiv_subset u p ht)
  have hX : topWeight w (X u : MvPolynomial σ ℂ) (X_ne_zero u) = 1 := by
    obtain ⟨t, ht, hte⟩ := exists_topWeight w (X_ne_zero (R := ℂ) u)
    rw [support_X, Finset.mem_singleton] at ht
    rw [← hte, ht, weight_single]; simp [w]
  rw [topWeight_mul w (X_ne_zero u) hd1, hX] at h1
  have h2 : topWeight w (pderiv u p) hd1 = topWeight w p hp + topWeight w q hq0 := by
    rw [← topWeight_mul w hp hq0]; congr 1
  have h3 : 0 ≤ topWeight w q hq0 := by
    obtain ⟨t, -, hte⟩ := exists_topWeight w hq0
    rw [← hte]; exact hnn t
  linarith

end Hirota

/-! ### Specialization at `w = 1` -/

theorem atOne_eq (f : Pwx m₁ m₂ m₃) : atOne f = CirclePlan.Poly.ReducedWidth.atOne f := rfl

theorem sub_atOne_dvd (f : Pwx m₁ m₂ m₃) :
    (X none - C 1 : Pwx m₁ m₂ m₃) ∣ f - rename Option.some (atOne f) := by
  rw [atOne_eq]
  induction f using MvPolynomial.induction_on with
  | C a => simp [CirclePlan.Poly.ReducedWidth.atOne]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p o hp =>
    rw [map_mul, map_mul]
    rcases o with _ | v
    · have : p * X none - rename Option.some (CirclePlan.Poly.ReducedWidth.atOne p) *
          rename Option.some (CirclePlan.Poly.ReducedWidth.atOne (X none)) =
          (p - rename Option.some (CirclePlan.Poly.ReducedWidth.atOne p)) * X none +
          rename Option.some (CirclePlan.Poly.ReducedWidth.atOne p) * (X none - C 1) := by
        rw [atOne_X_none, map_one, C_1]; ring
      rw [this]
      exact dvd_add (hp.mul_right _) (dvd_mul_left _ _)
    · have : (CirclePlan.Poly.ReducedWidth.atOne (X (some v) : Pwx m₁ m₂ m₃)) = X v := by
        simp [CirclePlan.Poly.ReducedWidth.atOne]
      rw [this, rename_X, ← sub_mul]
      exact hp.mul_right _

theorem atOne_ne_zero {f : Pwx m₁ m₂ m₃} (hf : LaurentPrimitive f) : atOne f ≠ 0 := by
  intro h
  have := sub_atOne_dvd f
  rw [h, map_zero, sub_zero] at this
  exact hf.2 1 one_ne_zero this

theorem atOne_onlyList {l : Fin 3} {f : Pwx m₁ m₂ m₃} (hf : OnlyList l f) :
    ∀ β ∈ (atOne f).support, ∀ a, β a ≠ 0 → listOf a = l := by
  intro β hβ a ha
  obtain ⟨s, hs, rfl⟩ := exists_of_coeff_atOne (MvPolynomial.mem_support_iff.1 hβ)
  exact hf s hs a (by simpa [Finsupp.some_apply] using ha)

theorem uPoly_onlyList (l : Fin 3) :
    ∀ β ∈ (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ).support, ∀ a, β a ≠ 0 → listOf a = l := by
  classical
  intro β hβ a ha
  obtain ⟨b, hb, hβb⟩ := Finset.mem_biUnion.1 (support_sum hβ)
  rw [support_X, Finset.mem_singleton] at hβb
  subst hβb
  by_cases h : b = a
  · subst h; exact (Finset.mem_filter.1 hb).2
  · exact absurd (Finsupp.single_eq_of_ne' h) ha

theorem hir_onlyList {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hp : ∀ β ∈ p.support, ∀ a, β a ≠ 0 → listOf a = l) {u v : Idx m₁ m₂ m₃}
    (huv : listOf u ≠ listOf v) : hir u v p = 0 := by
  apply hir_eq_zero
  by_cases h : listOf u = l
  · right; intro s hs; by_contra hc; exact huv (h.trans (hp s hs v hc).symm)
  · left; intro s hs; by_contra hc; exact h (hp s hs u hc)

theorem uPoly_ne_zero (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := by
  classical
  intro h
  have := congrArg (MvPolynomial.eval (Pi.single (rep h₁ h₂ h₃ l) (1 : ℂ))) h
  rw [uPoly, map_sum, map_zero, Finset.sum_eq_single (rep h₁ h₂ h₃ l)] at this
  · simp at this
  · intro b _ hb; simp [hb]
  · intro hn
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (rep h₁ h₂ h₃ l), listOf_rep h₁ h₂ h₃ l⟩ :
      rep h₁ h₂ h₃ l ∈ Finset.univ.filter fun a => listOf a = l) hn

theorem atOne_hir (u v : Idx m₁ m₂ m₃) (p : Pwx m₁ m₂ m₃) :
    atOne (hir (some u) (some v) p) = hir u v (atOne p) := by
  simp only [atOne_eq, hir, map_sub, map_mul, atOne_pderiv]

/-! ### The window of `M'` -/

theorem inWin_hir (T : Trio m₁ m₂ m₃) (d : ℕ) {u v : Idx m₁ m₂ m₃} (huv : u ≠ v)
    {p : Pwx m₁ m₂ m₃} {l h : ℝ} (hp : InWin (lo T d) (hi T d) l h p) :
    InWin (lo T d) (hi T d) (l + l) (h + h)
      (X (some u) * X (some v) * hir (some u) (some v) p) := by
  classical
  have h0 : X (some u) * X (some v) * hir (some u) (some v) p =
      p * (X (some u) * pderiv (some u) (X (some v) * pderiv (some v) p)) -
        (X (some u) * pderiv (some u) p) * (X (some v) * pderiv (some v) p) := by
    have hX : pderiv (some u) (X (some v) : Pwx m₁ m₂ m₃) = 0 :=
      pderiv_X_of_ne fun h => huv (Option.some_injective _ h).symm
    simp only [hir, Derivation.leibniz, hX, smul_eq_mul]; ring
  rw [h0]
  exact (hp.mul ((hp.X_mul_pderiv _).X_mul_pderiv _)).sub
    ((hp.X_mul_pderiv _).mul (hp.X_mul_pderiv _))

/-- a polynomial in a window shorter than one vanishing at `w = 1` is zero -/
theorem eq_zero_of_inWin (T : Trio m₁ m₂ m₃) (d : ℕ) {p : Pwx m₁ m₂ m₃} {l h : ℝ}
    (hp : InWin (lo T d) (hi T d) l h p) (hlt : h - l < 1) (h1 : atOne p = 0) : p = 0 := by
  by_contra hne
  obtain ⟨s, hs⟩ := support_nonempty.2 hne
  have := coeff_atOne_of_mem (fun s t hs ht hst => eq_of_some_eq d (start_le_end T) hp hlt hs ht hst)
    hs
  rw [← atOne_eq, h1, AddMonoidAlgebra.coeff_zero] at this
  exact MvPolynomial.mem_support_iff.1 hs this.symm

variable {T : Trio m₁ m₂ m₃} {a : ℝ} {f : Fin 3 → Pwx m₁ m₂ m₃} (cd : CoverData T a f)

/-- `M' = D² ∂_u∂_v log S` -/
def CoverData.M (u v : Idx m₁ m₂ m₃) : Pwx m₁ m₂ m₃ :=
  ∑ j, (cd.e j : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 *
    hir (some u) (some v) (cd.D j)

theorem CoverData.D_ne_zero (j : Fin cd.n) : cd.D j ≠ 0 := (cd.D_irr j).ne_zero

/-- `M'(1, x) = 0` -/
theorem CoverData.atOne_M (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {u v : Idx m₁ m₂ m₃}
    (huv : listOf u ≠ listOf v) : atOne (cd.M u v) = 0 := by
  set Db := fun j => atOne (cd.D j)
  have hDb : ∀ j, Db j ≠ 0 := fun j => atOne_ne_zero (cd.D_prim j)
  have hFb : ∀ l, atOne (cd.F l) ≠ 0 := fun l => atOne_ne_zero (cd.F_prim l)
  have hu := uPoly_ne_zero h₁ h₂ h₃
  obtain ⟨c, hc, hspec⟩ := cd.spec
  have h1 := congrArg (hlog u v) hspec
  rw [hlog_mul u v (Finset.prod_ne_zero_iff.2 fun l _ => hFb l)
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)),
    hlog_mul u v (mul_ne_zero (C_ne_zero.2 hc) (Finset.prod_ne_zero_iff.2 fun l _ => hu l))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)),
    hlog_mul u v (C_ne_zero.2 hc) (Finset.prod_ne_zero_iff.2 fun l _ => hu l),
    hlog_prod u v _ _ (fun l _ => hFb l), hlog_prod u v _ _ (fun l _ => hu l),
    hlog_prod u v _ _ (fun j _ => pow_ne_zero _ (hDb j)),
    hlog_prod u v _ _ (fun j _ => pow_ne_zero _ (hDb j)),
    Finset.sum_eq_zero fun l _ => hlog_of_hir (hir_onlyList (atOne_onlyList (cd.F_list l)) huv),
    Finset.sum_eq_zero fun l _ => hlog_of_hir (hir_onlyList (uPoly_onlyList l) huv),
    hlog_of_hir (p := C c) (by simp [hir])] at h1
  simp only [zero_add] at h1
  have h2 : ∑ j, (cd.e j : FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * hlog u v (Db j) = 0 := by
    have : ∀ j, (cd.e j : FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * hlog u v (Db j) =
        hlog u v (Db j ^ (cd.e j).toNat) - hlog u v (Db j ^ (-cd.e j).toNat) := fun j => by
      rw [hlog_pow u v (hDb j), hlog_pow u v (hDb j), ← sub_mul]
      congr 1
      have := Int.toNat_sub_toNat_neg (cd.e j)
      exact_mod_cast congrArg (Int.cast (R := FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ))) this.symm
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, h1, sub_self]
  apply (IsFractionRing.to_map_eq_zero_iff
    (K := FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ))).1
  have h3 : ∀ j, algebraMap _ (FractionRing (MvPolynomial (Idx m₁ m₂ m₃) ℂ))
      (atOne ((cd.e j : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 *
        hir (some u) (some v) (cd.D j))) =
      algebraMap _ _ (∏ i, Db i) ^ 2 * ((cd.e j : FractionRing _) * hlog u v (Db j)) := fun j => by
    have hj := algMap_ne (hDb j)
    have e1 : atOne ((cd.e j : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 *
        hir (some u) (some v) (cd.D j)) = (cd.e j : MvPolynomial _ ℂ) *
        (∏ i ∈ Finset.univ.erase j, Db i) ^ 2 * hir u v (Db j) := by
      rw [← atOne_hir]
      simp only [atOne_eq, map_mul, map_pow, map_prod, map_intCast, Db]
    rw [e1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hlog]
    simp only [map_mul, map_pow, map_intCast]
    field_simp
  have h4 : atOne (cd.M u v) = ∑ j, atOne ((cd.e j : Pwx m₁ m₂ m₃) *
      (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 * hir (some u) (some v) (cd.D j)) := by
    simp only [atOne_eq, CoverData.M, map_sum]
  rw [h4, map_sum, Finset.sum_congr rfl fun j _ => h3 j, ← Finset.mul_sum, h2, mul_zero]

/-- `M' = 0` -/
theorem CoverData.M_eq_zero (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {u v : Idx m₁ m₂ m₃} (huv : listOf u ≠ listOf v) : cd.M u v = 0 := by
  classical
  have hne : u ≠ v := fun h => huv (h ▸ rfl)
  have hD0 : ∏ j, cd.D j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => cd.D_ne_zero j
  set l := lowW (lo T cd.d) _ hD0
  set h := topWeight (hi T cd.d) _ hD0
  have hw : h - l < a := by rw [← width_eq T cd.d hD0]; exact cd.D_width
  have hwin : InWin (lo T cd.d) (hi T cd.d) (l + l) (h + h)
      (X (some u) * X (some v) * cd.M u v) := by
    rw [CoverData.M, Finset.mul_sum]
    refine inWin_sum _ _ fun j _ => ?_
    have hE0 : ∏ i ∈ Finset.univ.erase j, cd.D i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => cd.D_ne_zero i
    have hp := Finset.prod_erase_mul Finset.univ cd.D (Finset.mem_univ j)
    have wE := inWin_self (lo := lo T cd.d) (hi := hi T cd.d) hE0
    have wD := inWin_hir T cd.d hne (inWin_self (lo := lo T cd.d) (hi := hi T cd.d) (cd.D_ne_zero j))
    have w1 := ((wE.mul wE).mul wD).C_mul (cd.e j : ℂ)
    have hl : l = lowW (lo T cd.d) _ hE0 + lowW (lo T cd.d) _ (cd.D_ne_zero j) := by
      rw [← lowW_mul]; exact lowW_congr hp.symm _ _
    have hh : h = topWeight (hi T cd.d) _ hE0 + topWeight (hi T cd.d) _ (cd.D_ne_zero j) := by
      rw [← topWeight_mul]
      have key : ∀ (q : Pwx m₁ m₂ m₃) (hq : q ≠ 0), q = ∏ i, cd.D i →
          h = topWeight (hi T cd.d) q hq := by rintro _ _ rfl; rfl
      exact key _ _ hp
    have hc : (C (cd.e j : ℂ) : Pwx m₁ m₂ m₃) = (cd.e j : Pwx m₁ m₂ m₃) := by simp
    rw [hc] at w1
    have heq : X (some u) * X (some v) * ((cd.e j : Pwx m₁ m₂ m₃) *
        (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 * hir (some u) (some v) (cd.D j)) =
        (cd.e j : Pwx m₁ m₂ m₃) * ((∏ i ∈ Finset.univ.erase j, cd.D i) *
          (∏ i ∈ Finset.univ.erase j, cd.D i) *
          (X (some u) * X (some v) * hir (some u) (some v) (cd.D j))) := by ring
    rw [heq]
    exact w1.mono (by rw [hl]; linarith) (by rw [hh]; linarith)
  have h0 := eq_zero_of_inWin T cd.d hwin (by linarith) (by
    rw [atOne_eq, map_mul, ← atOne_eq, ← atOne_eq, cd.atOne_M h₁ h₂ h₃ huv, mul_zero])
  exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

/-- **B4.16**: no factor of `S` involves two lists -/
theorem CoverData.not_two_lists (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {u v : Idx m₁ m₂ m₃} (huv : listOf u ≠ listOf v) (k : Fin cd.n)
    (hu : ∃ s ∈ (cd.D k).support, s (some u) ≠ 0) (hv : ∃ s ∈ (cd.D k).support, s (some v) ≠ 0) :
    False := by
  classical
  have hprime : Prime (cd.D k) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (cd.D_irr k)
  have hM := cd.M_eq_zero ha h₁ h₂ h₃ huv
  rw [CoverData.M, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hM
  have hrest : cd.D k ∣ ∑ j ∈ Finset.univ.erase k, (cd.e j : Pwx m₁ m₂ m₃) *
      (∏ i ∈ Finset.univ.erase j, cd.D i) ^ 2 * hir (some u) (some v) (cd.D j) := by
    refine Finset.dvd_sum fun j hj => ?_
    have : cd.D k ∣ ∏ i ∈ Finset.univ.erase j, cd.D i := Finset.dvd_prod_of_mem _
      (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1.symm, Finset.mem_univ k⟩)
    exact ((this.pow two_ne_zero).trans (pow_dvd_pow_of_dvd dvd_rfl 2) |>.mul_left _ |>.mul_right _)
  have hk : cd.D k ∣ (cd.e k : Pwx m₁ m₂ m₃) * (∏ i ∈ Finset.univ.erase k, cd.D i) ^ 2 *
      hir (some u) (some v) (cd.D k) := (dvd_add_left hrest).1 (hM ▸ dvd_zero _)
  have hint : ¬ cd.D k ∣ (cd.e k : Pwx m₁ m₂ m₃) := fun h => by
    have hun : IsUnit (cd.e k : Pwx m₁ m₂ m₃) := by
      have : (cd.e k : Pwx m₁ m₂ m₃) = C (cd.e k : ℂ) := by simp
      rw [this]
      exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (cd.e_ne k))).map C
    exact hprime.not_isUnit (isUnit_of_dvd_unit h hun)
  rcases hprime.dvd_or_dvd hk with h | h
  · rcases hprime.dvd_or_dvd h with h | h
    · exact hint h
    · obtain ⟨i, hi, hdi⟩ := hprime.exists_mem_finset_dvd (hprime.dvd_of_dvd_pow h)
      exact cd.D_ne k i (Finset.mem_erase.1 hi).1.symm ((cd.D_irr k).associated_of_dvd (cd.D_irr i) hdi)
  · have h' : cd.D k ∣ pderiv (some u) (cd.D k) * pderiv (some v) (cd.D k) := by
      rw [hir] at h
      exact (dvd_sub_right (dvd_mul_right _ _)).1 h
    rcases hprime.dvd_or_dvd h' with h | h
    · exact not_dvd_pderiv hu h
    · exact not_dvd_pderiv hv h

/-- **B4.16**: every factor of `S` lies in one list -/
theorem CoverData.exists_list (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (k : Fin cd.n) : ∃ l, OnlyList l (cd.D k) := by
  by_cases h : ∃ u : Idx m₁ m₂ m₃, ∃ s ∈ (cd.D k).support, s (some u) ≠ 0
  · obtain ⟨u, hu⟩ := h
    refine ⟨listOf u, fun s hs v hv => ?_⟩
    by_contra hne
    exact cd.not_two_lists ha h₁ h₂ h₃ (Ne.symm hne) k hu ⟨s, hs, hv⟩
  · push Not at h
    exact ⟨0, fun s hs v hv => absurd (h v s hs) hv⟩

end S45

end Circle
