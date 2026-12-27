import P.S3.InKernel
import P.S3.LogDeriv
import P.Circle.ActiveStatements

/-!
# S3/OrbitReduce — the field `orbit` (`Circle.IsPositiveActive`, outline `positivePlane_orbit`) from named inputs

`IsPositiveActive MM S3 ED Δ` has five conjuncts for every large admissible `Q`. Here:
* `𝒰 ≤ Hgen` is proved (`S3.IK.posPlane_le_Hgen`, B3.13), after enlarging `q₀` by a common denominator of the
  endpoints and `Q₀` so that `k ≥ ηQ ≥ L`;
* the trace identity is proved from the product formula with multiplicity one on `Δ` (`S3.trace_of_product`) and
  the vanishing of the other eigenforms on `𝒰` (which is the conjunct `active 𝒰 = Δ`);
* the remaining conjuncts, degree gap, `𝒰 ≠ ⊥`, `active 𝒰 = Δ` (with `Δ` one orbit of two-dimensional joint spaces),
  are the input `PosActiveCore` (B3.11, B3.12, B3.14–B3.16), and multiplicity one is the input `MultOne` (B3.17(b),
  Proposition `w2-planes`(b)).
-/

open MvPolynomial Circle

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- **input (B3.11, B3.12, B3.14–B3.16)**: the conjuncts of `IsPositiveActive` other than `𝒰 ≤ H` and the trace
identity, with a band `L ≥ 2m₃ + 1` (the source's `L > 3s`) -/
def PosActiveCore (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 0 < η ∧ 0 < q₀ ∧ 2 * m₃ + 1 ≤ L ∧ ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k ∧
      MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ ∧
      ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) = ↑Δ

/-- **input (B3.17(b))**: the product formula of B3.10 with multiplicity one on `Δ` -/
def MultOne (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (Δ : Finset (Fin ED.n)) :
    Prop :=
  ∃ mult : Fin 3 → Fin ED.n → ℕ,
    (∀ l, ∀ h ∈ Hgen MM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec (S3.f l) h) =
      polyBar (S3.f l) * ∏ s, ED.lam s (toBar h) ^ mult l s) ∧ ∀ l, ∀ s ∈ Δ, mult l s = 1

theorem startRat (MM : MatchedMinimum m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) :
    (∃ q : ℚ, MM.T.startOf a = q) ∧ ∃ q : ℚ, MM.T.endOf a = q := by
  obtain ⟨hA, hB, hC⟩ := MM.rational
  rcases a with i | i | i
  exacts [hA i, hB i, hC i]

theorem qint_of_dvd (r : ℚ) (Q : ℕ) (h : r.den ∣ Q) : ∃ z : ℤ, (Q : ℝ) * (r : ℝ) = z := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * r.num, ?_⟩
  have : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  push_cast
  rw [← this]; ring

/-- a common denominator of all endpoints -/
theorem exists_denom (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ D : ℕ, 0 < D ∧ ∀ Q : ℕ, D ∣ Q → IK.QInt MM.T Q := by
  classical
  have h1 : ∀ a, ∃ q : ℚ, MM.T.startOf a = q := fun a => (startRat MM a).1
  have h2 : ∀ a, ∃ q : ℚ, MM.T.endOf a = q := fun a => (startRat MM a).2
  choose qs hqs using h1
  choose qe hqe using h2
  refine ⟨∏ a, (qs a).den * (qe a).den, Finset.prod_pos fun a _ => Nat.mul_pos (qs a).den_pos (qe a).den_pos,
    fun Q hQ a => ⟨?_, ?_⟩⟩
  · have : (qs a).den ∣ Q := dvd_trans (dvd_trans (dvd_mul_right _ _)
      (Finset.dvd_prod_of_mem (fun a => (qs a).den * (qe a).den) (Finset.mem_univ a))) hQ
    obtain ⟨z, hz⟩ := qint_of_dvd _ Q this
    exact ⟨z, by rw [hqs a, hz]⟩
  · have : (qe a).den ∣ Q := dvd_trans (dvd_trans (dvd_mul_left _ _)
      (Finset.dvd_prod_of_mem (fun a => (qs a).den * (qe a).den) (Finset.mem_univ a))) hQ
    obtain ⟨z, hz⟩ := qint_of_dvd _ Q this
    exact ⟨z, by rw [hqe a, hz]⟩

/-- **the field `orbit` from `PosActiveCore` and `MultOne`** -/
theorem isPositiveActive_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hcore : PosActiveCore MM S3 ED Δ) (hm : MultOne MM S3 ED Δ) :
    IsPositiveActive MM S3 ED Δ := by
  classical
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq₀, hL, horb, hd, H⟩ := hcore
  obtain ⟨mult, hprod, hone⟩ := hm
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  refine ⟨dF, L, q₀ * D, max Q₀ ⌈(L : ℝ) / η⌉₊, η, hη, Nat.mul_pos hq₀ hD, horb, hd, fun Q _ hQ hA => ?_⟩
  have hA' : Admissible q₀ Q := ⟨hA.1, dvd_trans (dvd_mul_right _ _) hA.2⟩
  obtain ⟨k, hk, hgap, hne, hact⟩ := H Q (le_trans (le_max_left _ _) hQ) hA'
  have hQint : IK.QInt MM.T Q := hDQ Q (dvd_trans (dvd_mul_left _ _) hA.2)
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  have hle := IK.posPlane_le_Hgen MM.T Q S3.Rsp L dF k hQint MM.balanced MM.liftAvoid hL hLk
  refine ⟨k, hk, hgap, hne, hle, hact, fun Y hY hYU l => ?_⟩
  refine trace_of_product ED (S3.f l) (S3.hf l).1.1 (mult l) (hprod l) Δ (hone l) Y hY fun s hs => ?_
  by_contra h0
  have : s ∈ ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) := ⟨_, hYU, h0⟩
  rw [hact] at this
  exact hs (by simpa using this)

end S3
