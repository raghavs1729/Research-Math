import P.S5.IrredAux
import P.S5.FourierDigits
import P.Circle.S5Statements

/-!
# S5/IrredMain — B5.4(a): `f(z^Q, x)` irreducible (focalroots.md l.68–76)

The two cases of the orbit argument (see S5/IrredSubst) and the theorem `irreducible_substTQ`.
-/

open MvPolynomial

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

variable {Q : ℕ} [hQ : Fact Q.Prime]

theorem zeta_ne_zero' : zeta Q ≠ 0 := (zeta_isPrimitiveRoot Q).ne_zero hQ.out.ne_zero

/-- semi-invariant case: `σg ~ g` forces `g ~ F` -/
theorem assoc_of_rot_assoc (f : R) (hf : Irreducible f) (hLP : LaurentPrimitive f) (g : R)
    (hg : Irreducible g) (hgF : g ∣ substTQ Q f) (hS : Associated (rot (zeta Q) g) g) :
    Associated g (substTQ Q f) := by
  have hQpos : 0 < Q := hQ.out.pos
  have hζ := zeta_isPrimitiveRoot Q
  obtain ⟨u, hu⟩ := hS
  obtain ⟨r, -, hur⟩ := (isUnit_iff_eq_C_of_isReduced).mp u.isUnit
  have hcoef : ∀ m, zeta Q ^ (m none) * g.coeff m * r = g.coeff m := by
    intro m
    have := congrArg (fun p : R => p.coeff m) hu
    rw [hur, mul_comm, coeff_C_mul, coeff_rot] at this
    linear_combination this
  by_cases h0 : ∃ m ∈ g.support, Q ∣ m none
  · obtain ⟨m₀, hm₀, hd⟩ := h0
    have hr1 : r = 1 := by
      have h1 := hcoef m₀
      obtain ⟨k, hk⟩ := hd
      rw [hk, pow_mul, hζ.pow_eq_one, one_pow, one_mul] at h1
      exact mul_left_cancel₀ (mem_support_iff.mp hm₀) (h1.trans (mul_one _).symm)
    have hall : ∀ m ∈ g.support, Q ∣ m none := by
      intro m hm
      have h1 := hcoef m
      rw [hr1, mul_one] at h1
      have h2 : zeta Q ^ (m none) = 1 := by
        have := mem_support_iff.mp hm
        have h3 : zeta Q ^ (m none) * g.coeff m = 1 * g.coeff m := by rw [h1, one_mul]
        exact mul_right_cancel₀ this h3
      exact (hζ.pow_eq_one_iff_dvd _).mp h2
    obtain ⟨g₀, hg₀⟩ := exists_substTQ_eq hQpos g hall
    obtain ⟨h, hh⟩ := hgF
    have hproj : substTQ Q f = g * projQ Q h := by
      calc substTQ Q f = projQ Q (substTQ Q f) := (projQ_substTQ Q f).symm
        _ = projQ Q (substTQ Q g₀ * h) := by rw [hh, hg₀]
        _ = substTQ Q g₀ * projQ Q h := projQ_substTQ_mul Q g₀ h
        _ = g * projQ Q h := by rw [hg₀]
    obtain ⟨h₀, hh₀⟩ := exists_substTQ_eq hQpos (projQ Q h) (fun n hn => by
      rw [mem_support_iff, coeff_projQ] at hn
      split_ifs at hn with h1
      · exact h1
      · exact absurd rfl hn)
    have hf' : f = g₀ * h₀ :=
      substTQ_injective hQpos (by rw [substTQ_mul, hg₀, hh₀]; exact hproj)
    let ψ : R →ₐ[ℂ] R := aeval fun o => Option.elim o (X none ^ Q) (fun a => X (some a))
    rcases hf.isUnit_or_isUnit hf' with hu0 | hu0
    · exact absurd (by rw [← hg₀]; exact hu0.map ψ) hg.not_isUnit
    · refine ⟨(hu0.map ψ).unit, ?_⟩
      change g * substTQ Q h₀ = substTQ Q f
      rw [hh₀]; exact hproj.symm
  · push Not at h0
    have hX := X_dvd_of_exponents g (fun m hm h => h0 m hm (h ▸ dvd_zero Q))
    exact absurd (by simpa using hX.trans hgF) (not_linear_dvd_substTQ Q f hLP 0)

/-- `g ~ σ^e g` with `0 < e < Q` forces `σg ~ g` -/
theorem rot_assoc_of_pow (g : R) {e : ℕ} (he : 0 < e) (heQ : e < Q)
    (h : Associated g (rot (zeta Q ^ e) g)) : Associated (rot (zeta Q) g) g := by
  have iter : ∀ s : ℕ, Associated g (rot (zeta Q ^ (e * s)) g) := by
    intro s
    induction s with
    | zero => rw [mul_zero, pow_zero, rot_one]
    | succ s ih =>
      have h1 := ih.map (rotEquiv (zeta Q ^ e) (pow_ne_zero _ zeta_ne_zero'))
      change Associated (rot _ g) (rot _ (rot _ g)) at h1
      rw [rot_rot, ← pow_add, show e + e * s = e * (s + 1) by ring] at h1
      exact h.trans h1
  have hcop : Nat.Coprime e Q :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ.out).mpr
      (fun hd => absurd (Nat.le_of_dvd he hd) (by omega))))
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hQ.out.one_lt
  have := iter s
  rw [zeta_pow_mod, hs, pow_one] at this
  exact this.symm


omit hQ in
theorem degreeOf_prod_range (P : ℕ → R) (hP : ∀ k, P k ≠ 0) (i : ZX m₁ m₂ m₃) (n : ℕ) :
    degreeOf i (∏ k ∈ Finset.range n, P k) = ∑ k ∈ Finset.range n, degreeOf i (P k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, degreeOf_mul_eq
      (Finset.prod_ne_zero_iff.mpr fun k _ => hP k) (hP n), ih]

/-- **B5.4(a)** (focalroots.md l.68–76): for `f` irreducible and Laurent-primitive, `Q` prime above
every `x`-degree of `f`, the polynomial `f(z^Q, x)` is irreducible. -/
theorem irreducible_substTQ (f : R) (hf : Irreducible f) (hLP : LaurentPrimitive f)
    (hdeg : ∀ a, degreeOf (some a) f < Q) : Irreducible (substTQ Q f) := by
  have hQpos : 0 < Q := hQ.out.pos
  have hs0 : substTQ Q (0 : R) = 0 := by simp [substTQ]
  have hs1 : substTQ Q (1 : R) = 1 := by simp [substTQ]
  set F := substTQ Q f with hFdef
  have hF0 : F ≠ 0 := fun h => hf.ne_zero (substTQ_injective hQpos (by rw [← hFdef, h, hs0]))
  have hFu : ¬ IsUnit F := by
    intro hu
    obtain ⟨G, hG⟩ := hu.exists_right_inv
    have h1 : F * projQ Q G = 1 := by
      have := congrArg (projQ Q) hG
      rw [hFdef, projQ_substTQ_mul, ← hs1, projQ_substTQ] at this
      rw [hFdef, this, hs1]
    obtain ⟨G₀, hG₀⟩ := exists_substTQ_eq hQpos (projQ Q G) (fun n hn => by
      rw [mem_support_iff, coeff_projQ] at hn
      split_ifs at hn with h1
      · exact h1
      · exact absurd rfl hn)
    have : f * G₀ = 1 := substTQ_injective hQpos (by rw [substTQ_mul, hG₀, hs1]; exact h1)
    exact hf.not_isUnit (isUnit_iff_exists_inv.mpr ⟨G₀, this⟩)
  have key : ∀ g, Irreducible g → g ∣ F → Associated g F := by
    intro g hg hgF
    by_cases hS : Associated (rot (zeta Q) g) g
    · exact assoc_of_rot_assoc f hf hLP g hg hgF hS
    · exfalso
      have hz : ∀ k : ℕ, zeta Q ^ k ≠ 0 := fun k => pow_ne_zero k zeta_ne_zero'
      let P : ℕ → R := fun k => rot (zeta Q ^ k) g
      have hPirr : ∀ k, Irreducible (P k) := fun k =>
        (MulEquiv.irreducible_iff (rotEquiv (zeta Q ^ k) (hz k))).mpr hg
      have hPdvd : ∀ k ∈ Finset.range Q, P k ∣ F := by
        intro k _
        have := map_dvd (rotEquiv (zeta Q ^ k) (hz k)) hgF
        change rot _ g ∣ rot _ (substTQ Q f) at this
        rwa [rot_substTQ (by rw [← pow_mul, mul_comm, pow_mul,
          (zeta_isPrimitiveRoot Q).pow_eq_one, one_pow])] at this
      have hshift : ∀ j k, j < k → k < Q → ¬ Associated (P j) (P k) := by
        intro j k hjk hkQ hass
        have h1 := hass.map (rotEquiv (zeta Q ^ j)⁻¹ (inv_ne_zero (hz j)))
        change Associated (rot _ (rot _ g)) (rot _ (rot _ g)) at h1
        rw [rot_rot, rot_rot, inv_mul_cancel₀ (hz j), rot_one, mul_comm, ← pow_sub₀ _ zeta_ne_zero' hjk.le]
          at h1
        exact hS (rot_assoc_of_pow g (by omega) (by omega) h1)
      have hpair : (↑(Finset.range Q) : Set ℕ).Pairwise (Function.onFun IsRelPrime P) := by
        intro j hj k hk hjk
        simp only [Function.onFun]
        rw [(hPirr j).isRelPrime_iff_not_dvd]
        intro hd
        have hass : Associated (P j) (P k) := (hPirr j).associated_of_dvd (hPirr k) hd
        have hjQ := Finset.mem_range.mp hj
        have hkQ := Finset.mem_range.mp hk
        rcases lt_or_gt_of_ne hjk with h | h
        · exact hshift j k h hkQ hass
        · exact hshift k j h hjQ hass.symm
      have hprod := Finset.prod_dvd_of_isRelPrime hpair hPdvd
      have hP0 : ∀ k, P k ≠ 0 := fun k => (hPirr k).ne_zero
      have hdeg0 : ∀ a, degreeOf (some a) g = 0 := by
        intro a
        obtain ⟨t, ht⟩ := hprod
        have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hF0 ht
        have h1 := degreeOf_mul_eq (n := some a)
          (Finset.prod_ne_zero_iff.mpr fun k (_ : k ∈ Finset.range Q) => hP0 k) ht0
        rw [← ht, degreeOf_prod_range P hP0] at h1
        have h2 : ∑ k ∈ Finset.range Q, degreeOf (some a) (P k) = Q * degreeOf (some a) g := by
          simp [P, degreeOf_rot (hz _)]
        have h3 := degreeOf_substTQ_lt hQpos f a (hdeg a)
        rw [← hFdef, h1, h2] at h3
        by_contra hd
        have : Q ≤ Q * degreeOf (some a) g := Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero hd)
        omega
      obtain ⟨c, hc⟩ := exists_linear_factor g hdeg0 hg.ne_zero hg.not_isUnit
      exact not_linear_dvd_substTQ Q f hLP c (hc.trans hgF)
  rw [irreducible_iff]
  refine ⟨hFu, fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hF0 hab
  obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  have hgF : g ∣ F := hga.trans (Dvd.intro b hab.symm)
  obtain ⟨t, ht⟩ := (key g hg hgF).symm.dvd.trans hga
  have h1 : F * (t * b) = F * 1 := by rw [mul_one, ← mul_assoc, ← ht, ← hab]
  have htb := mul_left_cancel₀ hF0 h1
  exact hb (isUnit_iff_exists_inv.mpr ⟨t, by rw [mul_comm]; exact htb⟩)

/-- **B5.4(a) in form**: the first conclusion of `roots_count`. -/
theorem roots_count_irreducible {T : Trio m₁ m₂ m₃} {l : Fin 3} {f : R} (hf : RootHyp T l f)
    (hQf : f.totalDegree < Q) : Irreducible (substTQ Q f) :=
  irreducible_substTQ f hf.2.2.1 hf.2.1 fun a => lt_of_le_of_lt (degreeOf_le_totalDegree f _) hQf

end Circle.S5
