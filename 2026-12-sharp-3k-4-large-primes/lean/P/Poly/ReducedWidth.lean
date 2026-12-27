import P.Poly.LinearForm
import P.Poly.Connect

/-!
# B5.1: the reduced-width lemma

Source: reducedwidth.md l.3–99, with the hypothesis replaced as in PROOF.md l.334–344 and
minimuminputs.md l.198–206 ("`dX` fits no closed arc of length `1 - 2a`").

**Model.** The source works in `ℂ[w^{±1}][x_v : v ∈ X]`. All hypotheses and the conclusion are
invariant under multiplying by powers of `w`, so we work in `k[w][x] = MvPolynomial (Option V) k`
(`none` is `w`, `some v` is `x_v`), `k` any field of characteristic zero. A term `w^r x^β` has the
weight interval `[r + d β·b, r + d β·e]`; the width `𝒲(P)` is the greatest right end minus the least
left end over the support (`0` for `P = 0`).

**Statement** (`one_sub_two_mul_lt_width`). Let `F` and `D_j` (`j ∈ J`) be homogeneous in `x`, with
nonzero specializations at `w = 1`, and `F(1,x) = u(x) B(x)` with `u = Σ x_v` and
`B = C ∏ D_j(1,x)^{m_j}` a polynomial (`m_j ∈ ℤ`; written with the negative exponents moved to the
left). If `b ≤ e`, `D = ∏ D_j` has `𝒲(D) < a < 1/3` and `dX` fits no closed arc of length `1 - 2a`
(`hfit`, in terms of lifts), then `𝒲(F) > 1 - 2a`.

Compared with BLUEPRINT-35 B5.1: the total mass of `X`, disjointness of the arcs, `a > 1/4` and
distinctness of the `D_j` are not used by the proof, so they are dropped. The source's hypothesis (1)
says that `B` is a polynomial ("in particular the indicated product for `B` is polynomial"); this is
needed (it is not implied by the identity with integer exponents when `u` divides some `D_j(1,x)`)
and is the hypothesis `hB`. The arcs are lifted with `b_v ≤ e_v` (`hbe`), used where the source says
"two powers for one monomial would require length at least one".

Proof: reducedwidth.md, in the order: windows (`winG`), one term per monomial (`eq_of_some_eq`),
`G_v(1) = E` (`atOne_Gs`), connectivity (`reflTransGen_of_theta`), lifting the common scalar (`hK1`,
`hK2`, `hK4`: `G_v = w^{j_v} G_{v₁}`), Euler (`sum_X_mul_Gs`), and the prime linear form
(`irreducible_linForm`, `width_linForm_gt`).
-/

open MvPolynomial Finsupp

namespace CirclePlan.Poly.ReducedWidth

open Window

variable {k V : Type*} [Field k] [Fintype V] [DecidableEq V]

/-- the scaled width `𝒲(P) = max (r + dβ·e) − min (r + dβ·b)` over the terms `w^r x^β` of `P` -/
noncomputable def width (d : ℕ) (b e : V → ℝ) (P : MvPolynomial (Option V) k) : ℝ := by
  classical
  exact if h : P = 0 then 0 else topWeight (wt d e) P h - lowW (wt d b) P h

theorem width_of_ne_zero {d : ℕ} {b e : V → ℝ} {P : MvPolynomial (Option V) k} (hP : P ≠ 0) :
    width d b e P = topWeight (wt d e) P hP - lowW (wt d b) P hP := by
  unfold width; rw [dif_neg hP]

theorem lowW_congr {σ : Type*} {w : σ → ℝ} {f g : MvPolynomial σ k} (h : f = g) (hf : f ≠ 0)
    (hg : g ≠ 0) : lowW w f hf = lowW w g hg := by
  subst h; rfl

theorem weight_wt' (d : ℕ) (c : V → ℝ) (s : Option V →₀ ℕ) :
    weight (wt d c) s = (s none : ℝ) + weight (fun v => (d : ℝ) * c v) s.some := by
  rw [weight_wt, weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.some_apply, nsmul_eq_mul]; ring

theorem atOne_monomial (s : Option V →₀ ℕ) (a : k) : atOne (monomial s a) = monomial s.some a := by
  rw [atOne, aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), monomial_eq]
  simp [Option.elim]

theorem coeff_atOne (P : MvPolynomial (Option V) k) (β : V →₀ ℕ) :
    (atOne P).coeff β = ∑ s ∈ P.support.filter (fun s => s.some = β), P.coeff s := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [atOne_monomial, coeff_monomial]
  simp only [eq_comm]

theorem exists_of_coeff_atOne {P : MvPolynomial (Option V) k} {β : V →₀ ℕ}
    (h : (atOne P).coeff β ≠ 0) : ∃ s ∈ P.support, s.some = β := by
  classical
  rw [coeff_atOne] at h
  obtain ⟨s, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩

theorem coeff_atOne_of_mem {P : MvPolynomial (Option V) k}
    (huniq : ∀ s t, s ∈ P.support → t ∈ P.support → s.some = t.some → s = t)
    {s : Option V →₀ ℕ} (hs : s ∈ P.support) : (atOne P).coeff s.some = P.coeff s := by
  classical
  rw [coeff_atOne]
  refine Finset.sum_eq_single_of_mem s (Finset.mem_filter.mpr ⟨hs, rfl⟩) ?_
  intro t ht hts
  exact absurd (huniq _ _ (Finset.mem_filter.mp ht).1 hs (Finset.mem_filter.mp ht).2) hts

/-- one term per monomial in `x`, in a window shorter than one -/
theorem eq_of_some_eq (d : ℕ) {b e : V → ℝ} (hbe : ∀ v, b v ≤ e v) {l h : ℝ}
    {P : MvPolynomial (Option V) k} (hP : InWin (wt d b) (wt d e) l h P) (hlt : h - l < 1)
    {s t : Option V →₀ ℕ} (hs : s ∈ P.support) (ht : t ∈ P.support) (hst : s.some = t.some) :
    s = t := by
  have key : ∀ s t : Option V →₀ ℕ, s ∈ P.support → t ∈ P.support → s.some = t.some →
      s none ≤ t none := by
    intro s t hs ht hst
    by_contra hlt'
    push Not at hlt'
    have h1 := (hP s hs).2
    have h2 := (hP t ht).1
    rw [weight_wt'] at h1 h2
    rw [hst] at h1
    have h3 : weight (fun v => (d : ℝ) * b v) t.some ≤ weight (fun v => (d : ℝ) * e v) t.some :=
      weight_mono (fun v => mul_le_mul_of_nonneg_left (hbe v) (Nat.cast_nonneg d)) _
    have h4 : (t none : ℝ) + 1 ≤ s none := by exact_mod_cast hlt'
    linarith
  ext o
  rcases o with _ | v
  · exact le_antisymm (key s t hs ht hst) (key t s ht hs hst.symm)
  · have := congrArg (fun f => f v) hst
    simpa [Finsupp.some_apply] using this

theorem inWin_of_mul_X {σ : Type*} {lo hi : σ → ℝ} {l h : ℝ} {P : MvPolynomial σ k} {i : σ}
    (hP : InWin lo hi l h (P * X i)) : InWin lo hi (l - lo i) (h - hi i) P := by
  intro s hs
  have hs' : s + single i 1 ∈ (P * X i).support := by
    rw [MvPolynomial.mem_support_iff, coeff_mul_X]; exact MvPolynomial.mem_support_iff.mp hs
  have := hP _ hs'
  rw [map_add, map_add, weight_single, weight_single, one_smul, one_smul] at this
  constructor <;> linarith [this.1, this.2]

theorem exists_pos_of_inWin (d : ℕ) {b e : V → ℝ} (hbe : ∀ v, b v ≤ e v) {l h : ℝ}
    {Q : MvPolynomial (Option V) k} (hQ : InWin (wt d b) (wt d e) l h Q) {γ : V →₀ ℕ}
    (hγ : γ ∈ (atOne Q).support) :
    ∃ r : ℤ, l ≤ r + weight (fun v => (d : ℝ) * b v) γ ∧
      r + weight (fun v => (d : ℝ) * b v) γ ≤ h := by
  obtain ⟨s, hs, rfl⟩ := exists_of_coeff_atOne (MvPolynomial.mem_support_iff.mp hγ)
  refine ⟨s none, ?_, ?_⟩
  · have := (hQ s hs).1
    rw [weight_wt'] at this
    push_cast; linarith
  · have h1 := (hQ s hs).2
    have h2 := weight_mono (wt_mono d hbe) s
    rw [weight_wt'] at h2
    push_cast; linarith

/-- **Reduced-width lemma** (B5.1). -/
theorem one_sub_two_mul_lt_width [CharZero k] {J : Type*} [Fintype J] [DecidableEq J]
    (d : ℕ) (b e : V → ℝ) (hbe : ∀ v, b v ≤ e v) (a : ℝ) (ha : a < 1 / 3)
    (hfit : ∀ (t : ℝ) (κ : V → ℤ), ∃ v, ¬ (t ≤ κ v + d * b v ∧ κ v + d * e v ≤ t + (1 - 2 * a)))
    (F : MvPolynomial (Option V) k) (D : J → MvPolynomial (Option V) k) (m : J → ℤ)
    (C0 : k) (B : MvPolynomial V k) (nF : ℕ) (nD : J → ℕ)
    (hFhom : IsWeightedHomogeneous xWeight F nF)
    (hDhom : ∀ j, IsWeightedHomogeneous xWeight (D j) (nD j))
    (hF1 : atOne F ≠ 0) (hD1 : ∀ j, atOne (D j) ≠ 0)
    (hB : atOne F = (∑ v, X v) * B)
    (hBD : B * ∏ j, atOne (D j) ^ (-m j).toNat = C C0 * ∏ j, atOne (D j) ^ (m j).toNat)
    (hD : width d b e (∏ j, D j) < a) :
    1 - 2 * a < width d b e F := by
  classical
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    apply hF1
    rw [hB, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
  set lo := wt d b with hlo
  set hi := wt d e with hhi
  have hlohi : ∀ o, lo o ≤ hi o := wt_mono d hbe
  have hF0 : F ≠ 0 := by rintro rfl; exact hF1 (map_zero _)
  have hD0 : ∀ j, D j ≠ 0 := fun j h => hD1 j (by rw [h, map_zero])
  set Dp := ∏ j, D j with hDpdef
  have hDp0 : Dp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hD0 j
  set lF := lowW lo F hF0
  set hF := topWeight hi F hF0
  set lD := lowW lo Dp hDp0
  set hD' := topWeight hi Dp hDp0
  have hWF : width d b e F = hF - lF := width_of_ne_zero hF0
  have hWD : width d b e Dp = hD' - lD := width_of_ne_zero hDp0
  by_contra hcon
  push Not at hcon
  have hWc : (hF - lF) + 2 * (hD' - lD) < 1 := by rw [hWF] at hcon; rw [hWD] at hD; linarith
  have winF := inWin_self (lo := lo) (hi := hi) hF0
  have winDp := inWin_self (lo := lo) (hi := hi) hDp0
  -- windows
  have winTerm : ∀ (v : V) (j : J), InWin lo hi lD hD'
      ((∏ i ∈ Finset.univ.erase j, D i) * (X (Option.some v) * pderiv (Option.some v) (D j))) := by
    intro v j
    have hE0 : ∏ i ∈ Finset.univ.erase j, D i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hD0 i
    have hprod : (∏ i ∈ Finset.univ.erase j, D i) * D j = Dp :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)
    have h1 := (inWin_self (lo := lo) (hi := hi) hE0).mul
      ((inWin_self (lo := lo) (hi := hi) (hD0 j)).X_mul_pderiv (Option.some v))
    rw [← lowW_mul hE0 (hD0 j), ← topWeight_mul hi hE0 (hD0 j), lowW_congr hprod _ hDp0,
      topWeight_congr hprod _ hDp0] at h1
    exact h1
  have winLs : ∀ v : V, InWin lo hi lD hD' (X (Option.some v) * Ls D m v) := by
    intro v
    rw [Ls, Finset.mul_sum]
    apply inWin_sum
    intro j _
    have h1 := (winTerm v j).C_mul (m j : k)
    have h2 : X (Option.some v) * ((m j : MvPolynomial (Option V) k) * (∏ i ∈ Finset.univ.erase j, D i) *
        pderiv (Option.some v) (D j)) = C (m j : k) * ((∏ i ∈ Finset.univ.erase j, D i) *
        (X (Option.some v) * pderiv (Option.some v) (D j))) := by
      rw [map_intCast]; ring
    rw [h2]; exact h1
  have winG : ∀ v : V, InWin lo hi (lF + lD) (hF + hD') (Gs F D m v * X (Option.some v)) := by
    intro v
    have h1 : Gs F D m v * X (Option.some v) = Dp * (X (Option.some v) * pderiv (Option.some v) F) -
        F * (X (Option.some v) * Ls D m v) := by
      simp only [Gs]; ring
    rw [h1]
    refine InWin.sub ?_ (winF.mul (winLs v))
    exact (winDp.mul (winF.X_mul_pderiv (Option.some v))).mono (by linarith) (by linarith)
  have winGs : ∀ v : V, InWin lo hi (lF + lD - lo (Option.some v)) (hF + hD' - hi (Option.some v)) (Gs F D m v) :=
    fun v => inWin_of_mul_X (winG v)
  have hc0 : 0 ≤ hD' - lD := sub_nonneg.mpr (lowW_le_topWeight hDp0 hlohi)
  have hlen : ∀ v : V, (hF + hD' - hi (Option.some v)) - (lF + lD - lo (Option.some v)) < 1 := by
    intro v; have := hlohi (Option.some v); linarith
  -- `E = D(1) B` and `G_v(1) = E`
  set P1 := ∏ j, atOne (D j) with hP1def
  have hP10 : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hD1 j
  have hB0 : B ≠ 0 := by rintro rfl; apply hF1; rw [hB, mul_zero]
  set E := P1 * B with hEdef
  have hE0 : E ≠ 0 := mul_ne_zero hP10 hB0
  have hGs1 : ∀ v : V, atOne (Gs F D m v) = E := fun v => atOne_Gs F D m B C0 hD1 hBD hB v
  -- one term per monomial
  have huniq : ∀ (v : V) (s t : Option V →₀ ℕ), s ∈ (Gs F D m v).support → t ∈ (Gs F D m v).support →
      s.some = t.some → s = t :=
    fun v s t hs ht hst => eq_of_some_eq d hbe (winGs v) (hlen v) hs ht hst
  have hcoeff : ∀ (v : V) (s : Option V →₀ ℕ), s ∈ (Gs F D m v).support → E.coeff s.some = (Gs F D m v).coeff s := by
    intro v s hs; rw [← hGs1 v]; exact coeff_atOne_of_mem (huniq v) hs
  have hex : ∀ (v : V) (β : V →₀ ℕ), β ∈ E.support → ∃ s ∈ (Gs F D m v).support, s.some = β := by
    intro v β hβ
    rw [← hGs1 v] at hβ
    exact exists_of_coeff_atOne (MvPolynomial.mem_support_iff.mp hβ)
  choose sv hsv hsvβ using hex
  -- positions
  set pos : (V →₀ ℕ) →+ ℝ := weight (fun v => (d : ℝ) * b v) with hpos
  have hK1 : ∀ (v : V) (β γ : V →₀ ℕ) (hβ : β ∈ E.support) (hγ : γ ∈ E.support) (n : ℤ),
      |pos β - pos γ - n| ≤ hD' - lD →
      ((sv v β hβ none : ℕ) : ℤ) - (sv v γ hγ none : ℕ) = -n := by
    intro v β γ hβ hγ n hn
    have h1 := winGs v _ (hsv v β hβ)
    have h2 := winGs v _ (hsv v γ hγ)
    have h1' := weight_mono hlohi (sv v β hβ)
    have h2' := weight_mono hlohi (sv v γ hγ)
    rw [hlo, weight_wt', hsvβ] at h1 h1' h2 h2'
    have hlov := hlohi (Option.some v)
    have hz : |(((sv v β hβ none : ℕ) : ℤ) - (sv v γ hγ none : ℕ) + n : ℤ)| < 1 := by
      have : |((((sv v β hβ none : ℕ) : ℤ) - (sv v γ hγ none : ℕ) + n : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [abs_lt]
        rw [abs_le] at hn
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h1', h2', hn.1, hn.2]
      exact_mod_cast this
    have := Int.abs_lt_one_iff.mp hz
    linarith
  -- connectivity
  obtain ⟨β₀, hβ₀⟩ := support_nonempty.mpr hE0
  have hP1Dp : atOne Dp = P1 := by rw [hDpdef, map_prod]
  have hΓ : ∀ v : V, ∀ γ ∈ P1.support ∪ (theta v P1 + Lam D m v).support,
      ∃ r : ℤ, lD ≤ r + pos γ ∧ r + pos γ ≤ lD + (hD' - lD) := by
    intro v γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · rw [← hP1Dp] at h
      obtain ⟨r, hr1, hr2⟩ := exists_pos_of_inWin d hbe winDp h
      exact ⟨r, hr1, by linarith⟩
    · have hY : atOne (X (Option.some v) * pderiv (Option.some v) Dp + X (Option.some v) * Ls D m v) =
          theta v P1 + Lam D m v := by
        rw [map_add, map_mul, map_mul, atOne_X_some, atOne_pderiv, X_mul_atOne_Ls, hP1Dp,
          theta_apply]
      rw [← hY] at h
      obtain ⟨r, hr1, hr2⟩ :=
        exists_pos_of_inWin d hbe ((winDp.X_mul_pderiv (Option.some v)).add (winLs v)) h
      exact ⟨r, hr1, by linarith⟩
  have hconn := reflTransGen_of_theta E P1 (fun v => theta v P1 + Lam D m v) hE0 hP10
    (fun v => theta_E D m B C0 hD1 hBD v) pos lD (hD' - lD) hΓ hβ₀
  -- lifting the common scalar
  have hK2 : ∀ β : V →₀ ℕ, Relation.ReflTransGen
      (fun x y => x ∈ E.support ∧ y ∈ E.support ∧ ∃ n : ℤ, |pos x - pos y - n| ≤ hD' - lD) β₀ β →
      ∀ (hβ : β ∈ E.support) (v v' : V), ((sv v β hβ none : ℕ) : ℤ) - (sv v β₀ hβ₀ none : ℕ) =
        ((sv v' β hβ none : ℕ) : ℤ) - (sv v' β₀ hβ₀ none : ℕ) := by
    intro β hrt
    induction hrt with
    | refl => intro hβ v v'; simp
    | @tail x z _ hyz ih =>
      intro hz v v'
      obtain ⟨hx, -, n, hn⟩ := hyz
      have i1 := ih hx v v'
      have e1 := hK1 v x z hx hz n hn
      have e2 := hK1 v' x z hx hz n hn
      linarith
  obtain ⟨v₁, -, hv₁⟩ := Finset.exists_min_image Finset.univ (fun v => sv v β₀ hβ₀ none)
    Finset.univ_nonempty
  set jn : V → ℕ := fun v => sv v β₀ hβ₀ none - sv v₁ β₀ hβ₀ none with hjn
  have hK3 : ∀ (β : V →₀ ℕ) (hβ : β ∈ E.support) (v : V), sv v β hβ none = sv v₁ β hβ none + jn v := by
    intro β hβ v
    have h1 := hK2 β (hconn β hβ) hβ v v₁
    have h2 := hv₁ v (Finset.mem_univ v)
    simp only [hjn]
    omega
  have hK4 : ∀ v : V, Gs F D m v = X none ^ jn v * Gs F D m v₁ := by
    intro v
    ext s
    rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]
    by_cases hs : s ∈ (Gs F D m v).support
    · have hβ : s.some ∈ E.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff v s hs]
        exact MvPolynomial.mem_support_iff.mp hs
      have hs' : s = sv v s.some hβ := huniq v _ _ hs (hsv v _ hβ) (hsvβ v _ hβ).symm
      set t := sv v₁ s.some hβ with ht
      have hst : s = t + single none (jn v) := by
        ext o
        rcases o with _ | w
        · rw [Finsupp.add_apply, single_eq_same, ht, ← hK3 _ hβ v, ← hs']
        · rw [Finsupp.add_apply, single_eq_of_ne (by simp), add_zero, ht,
            ← Finsupp.some_apply, ← Finsupp.some_apply, hsvβ]
      have hle : single none (jn v) ≤ s := by rw [hst]; exact le_add_self
      rw [if_pos hle, show s - single none (jn v) = t by rw [hst, add_tsub_cancel_right],
        ← hcoeff v s hs, ← hcoeff v₁ t (hsv v₁ _ hβ), ht, hsvβ]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
      split_ifs with hle
      · by_contra hne
        set t := s - single none (jn v) with htdef
        have htm : t ∈ (Gs F D m v₁).support :=
          MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
        have hβ : t.some ∈ E.support := by
          rw [MvPolynomial.mem_support_iff, hcoeff v₁ t htm]
          exact MvPolynomial.mem_support_iff.mp htm
        have ht' : t = sv v₁ t.some hβ := huniq v₁ _ _ htm (hsv v₁ _ hβ) (hsvβ v₁ _ hβ).symm
        have hjle : jn v ≤ s none := by
          have := hle none; simpa using this
        have hs2 : sv v t.some hβ = s := by
          ext o
          rcases o with _ | w
          · rw [hK3 _ hβ v, ← ht', htdef, Finsupp.tsub_apply, single_eq_same]
            omega
          · rw [← Finsupp.some_apply, hsvβ, Finsupp.some_apply, htdef, Finsupp.tsub_apply,
              single_eq_of_ne (by simp), Nat.sub_zero]
        exact hs (hs2 ▸ hsv v _ hβ)
      · rfl
  -- Euler: `F D = ℓ G_{v₁}`
  have hfac : F * Dp = linForm jn * Gs F D m v₁ := by
    rw [← sum_X_mul_Gs F D m B C0 hD1 hBD hB hF1 nF nD hFhom hDhom, linForm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hK4 v]; ring
  have hjn1 : jn v₁ = 0 := Nat.sub_self _
  have hℓirr := irreducible_linForm (k := k) jn v₁ hjn1
  have hℓprime : Prime (linForm (k := k) jn) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓirr
  have hℓw := width_linForm_gt (k := k) d b e a hfit jn
  have hdivw : ∀ (P : MvPolynomial (Option V) k) (hP : P ≠ 0), linForm (k := k) jn ∣ P →
      topWeight hi (linForm (k := k) jn) (linForm_ne_zero jn) -
        lowW lo (linForm (k := k) jn) (linForm_ne_zero jn) ≤ topWeight hi P hP - lowW lo P hP := by
    intro P hP ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP hQ
    have h1 := topWeight_mul hi (linForm_ne_zero (k := k) jn) hQ0
    have h2 := lowW_mul (lo := lo) (linForm_ne_zero (k := k) jn) hQ0
    rw [topWeight_congr hQ.symm _ hP] at h1
    rw [lowW_congr hQ.symm _ hP] at h2
    have h3 := lowW_le_topWeight (lo := lo) (hi := hi) hQ0 hlohi
    linarith
  have hdvd : linForm (k := k) jn ∣ F * Dp := ⟨_, hfac⟩
  rcases hℓprime.dvd_or_dvd hdvd with h | h
  · have := hdivw F hF0 h
    rw [hWF] at hcon
    linarith
  · have := hdivw Dp hDp0 h
    rw [hWD] at hD
    linarith

end CirclePlan.Poly.ReducedWidth
