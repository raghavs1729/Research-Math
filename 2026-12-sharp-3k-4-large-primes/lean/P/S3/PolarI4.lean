import P.S3.PolarI3
import P.S3.SpecField

/-!
# S3/PolarI4 — B3.14, conclusion (i) of `PolarAt`, proved

`polar_i`: for `𝒰 ⊆ H`, every regular section `Y'` (in the `ℂ(s,v,t)`-span of the substituted fields of `𝒰`,
entries regular) has list sums reducing to `r_l g` with one `g ∈ ℂ(v,t)`, `r_l = t_l + α_l(π v)` (`rRespE`).
From `Mbar_reduction` (reductions lie in `ker M̄`) and `kernel_sums` (`IsLineResponse`, transferred
to the generic point). Source: w2-a6.tex, proof of Lemma `lem:w2-polar`(b), "for `r` generic this has rank `2r`
and its kernel has sums proportional to `p + F(v)`" (Lemma `w2-response`).

`polar_i_posPlane`: the same for the positive plane `posPlane` at a twist `k ≥ L`, band `L ≥ 2m₃ + 1`, `Q` with all
endpoints in `Q⁻¹ℤ` (via `IK.posPlane_le_Hgen`).
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PI

open PV

variable {m₁ m₂ m₃ : ℕ}

theorem regRed_zero : RegRed (0 : Kst m₁ m₂ m₃) 0 :=
  ⟨0, 1, by simp [red0], by simp, by simp⟩

theorem regRed_add {f f' : Kst m₁ m₂ m₃} {g g' : Kvt m₁ m₂ m₃} (h : RegRed f g) (h' : RegRed f' g') :
    RegRed (f + f') (g + g') := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  refine ⟨N * D' + N' * D, D * D', by rw [map_mul]; exact mul_ne_zero hD hD', ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← h1, ← h1']; ring
  · simp only [map_mul, map_add, ← h2, ← h2']; ring

theorem regRed_sum {ι : Type*} (s : Finset ι) (f : ι → Kst m₁ m₂ m₃) (g : ι → Kvt m₁ m₂ m₃)
    (h : ∀ i ∈ s, RegRed (f i) (g i)) : RegRed (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regRed_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact regRed_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **B3.14 (i)** -/
theorem polar_i (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen MM.T) :
    ∀ Y', RegSecE 𝒰 Y' → ∃ g : Kvt m₁ m₂ m₃, ∀ l, RegRed (usumE Y' l) (rRespE MM.T S3.Rsp l * g) := by
  intro Y' ⟨hspan, hreg⟩
  choose yb hyb using hreg
  obtain ⟨g, hg⟩ := kernel_sums MM.T S3.Rsp S3.hR (exists_arc_of_MM MM) yb
    (Mbar_reduction MM.T 𝒰 hU Y' hspan yb hyb)
  refine ⟨g, fun l => ?_⟩
  rw [← hg l]
  exact regRed_sum _ _ _ fun a _ => hyb a

/-- **B3.14 (i) on the positive plane** -/
theorem polar_i_posPlane (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (Q : ℕ) [NeZero Q]
    (L dF k : ℕ) (hQ : IK.QInt MM.T Q) (hL : 2 * m₃ + 1 ≤ L) (hLk : L ≤ k) :
    ∀ Y', RegSecE (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) Y' →
      ∃ g : Kvt m₁ m₂ m₃, ∀ l, RegRed (usumE Y' l) (rRespE MM.T S3.Rsp l * g) :=
  polar_i MM S3 _ (IK.posPlane_le_Hgen MM.T Q S3.Rsp L dF k hQ MM.balanced MM.liftAvoid hL hLk)

end PI

end S3

namespace S3

open PV PI

variable {m₁ m₂ m₃ : ℕ}

/-- conclusions (ii)–(iii) of `PolarAt` (the part of B3.14 still open) -/
def PolarII (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∃ Y', RegSecE 𝒰 Y' ∧ ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ (∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) ∧
    ∃ J : Finset (Idx m₁ m₂ m₃),
      J.card = (contract (T.tauZ zsE) xsE).rank ∧ (omJ T J).det ≠ 0 ∧ 2 ≤ J.card ∧
      (∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE T Y' J).coeff i / (omJ T J).det)
        ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff i)) ∧
      (∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃, RegRed (svE ^ 2 * (chiE T Y' J).coeff i / (omJ T J).det) g')

/-- **the open part of B3.14, in the gap frame of `PolarGap`** -/
def PolarIIGap (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
      MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
      MM.T.posPlane Rsp Q ![true, true, false] L dF k ≠ ⊥ →
      PolarII MM.T Rsp (MM.T.posPlane Rsp Q ![true, true, false] L dF k)

/-- **`PolarGap` from its open part**: conclusion (i) is `polar_i` -/
theorem polarGap_of_II (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (h : PolarIIGap MM S3.Rsp) :
    PolarGap MM S3.Rsp := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := h dF L q₀ hq hL η hη
  refine ⟨max Q₁ ⌈(L : ℝ) / η⌉₊, fun Q _ hQ hA hQint k hk hgap hne => ?_⟩
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  exact ⟨polar_i_posPlane MM S3 Q L dF k hQint hL hLk,
    hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hQint k hk hgap hne⟩

/-- the field `specialization` from the open part of B3.14 and the orbit inputs -/
theorem specialization_field_II
    (hED : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), Nonempty (EigenData MM.T))
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), PolarIIGap MM S3.Rsp)
    (hOrb : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ Δ, PosActiveCore MM S3 ED Δ ∧ MultOne MM S3 ED Δ) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3),
      ¬ uPoly l ^ 2 ∣ atOne (S3.f l) :=
  specialization_field hED (fun MM S3 => polarGap_of_II MM S3 (hP MM S3)) hOrb

end S3
