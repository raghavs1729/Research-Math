import P.QB.Q37Strong
import P.QB.KernelLaurent

/-!
# QB/Q37Generic2 — Q36's last assertion inside `Q37Generic` from Q35 and the phase counts

`GenericRows2` is `GenericRows` with the field `kernel_all` (Q36, last assertion) replaced by `inj` (Q35:
`J_X` injective on the full digits of list `l`, Laurent convention). `genericRows_of2` derives `kernel_all`
from `inj`, the phase counts and the cover relation (`kernel_all_of_inj`: the phases are disjoint with
`Q·W/d` roots each, so `P` has `Q·W` nonzero roots, `W = w(f_l)`).

`Q37Generic2` is `Q37Generic` with `GenericRows2`; `q37Generic_of2 : Q37Generic2 → Q37Generic`.
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

open Classical in
/-- generic root rows with Q35 in place of Q36's last assertion -/
structure GenericRows2 (T : Trio m₁ m₂ m₃) (Q d : ℕ) (f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (W : ℝ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop where
  fin : ∀ j, (phSet T Q d F j x).Finite
  card : ∀ j, ((phSet T Q d F j x).ncard : ℝ) = Q * W / d
  disj : ∀ j j' t, j ≠ j' → t ∈ phSet T Q d F j x → t ∉ phSet T Q d F j' x
  /-- Q35 at `x` -/
  inj : ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ,
    (∀ t : ℂ, t ≠ 0 → ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
      evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v = 0) →
    ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = 0
  sym : ∀ S S' : Finset ℂ, (∀ t ∈ S, t ≠ 0 ∧ evalAt T Q x t f = 0) →
    (∀ t ∈ S', t ≠ 0 ∧ evalAt T Q x t f = 0) →
    (∀ j, (S.filter (· ∈ phSet T Q d F j x)).card = (S'.filter (· ∈ phSet T Q d F j x)).card) →
    LinearIndepOn ℂ (rowAt T Q f l x) (S : Set ℂ) → LinearIndepOn ℂ (rowAt T Q f l x) (S' : Set ℂ)

/-- **`GenericRows` from `GenericRows2`** -/
theorem genericRows_of2 (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hd : 0 < d) (hdQ : d ∣ Q)
    {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hf : OnlyList l f) {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) (h7 : CoverRel d f F)
    {v₀ : Idx m₁ m₂ m₃} (hv₀ : listOf v₀ = l) {u₀ : ℤ} (hu₀ : u₀ ∈ fullDigits T Q v₀)
    {x : Idx m₁ m₂ m₃ → ℤ → ℂ} (hG : GenericRows2 T Q d f F l (width T 1 f) x) :
    GenericRows T Q d f F l (width T 1 f) x := by
  classical
  refine ⟨hG.fin, hG.card, hG.disj, ?_, hG.sym⟩
  set rs : Finset ℂ := Finset.univ.biUnion fun j => (hG.fin j).toFinset with hrs
  have mem_rs : ∀ t, t ∈ rs ↔ t ≠ 0 ∧ evalAt T Q x t f = 0 := by
    intro t
    simp only [hrs, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, phSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, ht, hj⟩
      exact ⟨ht, (cover_root_iff T hdQ h7 x ht).2 ⟨j, hj⟩⟩
    · rintro ⟨ht, h0⟩
      obtain ⟨j, hj⟩ := (cover_root_iff T hdQ h7 x ht).1 h0
      exact ⟨j, ht, hj⟩
  have hcard : (rs.card : ℝ) = Q * width T 1 f := by
    rw [hrs, Finset.card_biUnion]
    · push_cast
      have : ∀ j : Fin d, (((hG.fin j).toFinset.card : ℕ) : ℝ) = Q * width T 1 f / d := fun j => by
        rw [← Set.ncard_eq_toFinset_card _ (hG.fin j)]; exact hG.card j
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    · intro j _ j' _ hjj'
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht ht'
      rw [Set.Finite.mem_toFinset] at ht ht'
      exact hG.disj j j' t hjj' ht ht'
  exact kernel_all_of_inj T hf hn hG.inj hv₀ hu₀ rs mem_rs hcard.ge

/-- **Q35, the phase counts of Q36 and the monodromy, generically** -/
def Q37Generic2 : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        GenericRows2 QM.T Q d (S3.f l) F l (width QM.T 1 (S3.f l)) fun a u => ξ (a, u)

/-- **`Q37Generic` from `Q37Generic2`** -/
theorem q37Generic_of2 (h : Q37Generic2) : Q37Generic := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₀, Q₀, hq₀, hG⟩ := h hQU QM S3 l hW d F hCD
  have hm3 := three_le_mL QM l
  obtain ⟨v₀, hv₀⟩ : ∃ v, listOf v = l := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l by omega)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  have hlen : 0 < QM.T.endOf v₀ - QM.T.startOf v₀ := by
    rcases v₀ with i | i | i
    · exact sub_pos.2 (QM.T.A.pos i)
    · exact sub_pos.2 (QM.T.B.pos i)
    · exact sub_pos.2 (QM.T.C.pos i)
  set Q₄ := ⌈1 / (QM.T.endOf v₀ - QM.T.startOf v₀)⌉₊
  refine ⟨q₀, Q₀ + Q₄, hq₀, fun Q hQ h4d hQ0 => ?_⟩
  have hQ4 : (Q₄ : ℝ) ≤ Q := by exact_mod_cast (show Q₄ ≤ Q by omega)
  have hdig : ⌈(Q : ℝ) * QM.T.startOf v₀⌉ ∈ fullDigits QM.T Q v₀ := by
    refine exists_digit QM.T v₀ ?_
    have h1 := Nat.le_ceil (1 / (QM.T.endOf v₀ - QM.T.startOf v₀))
    have h2 : 1 / (QM.T.endOf v₀ - QM.T.startOf v₀) ≤ Q := le_trans h1 hQ4
    rw [div_le_iff₀ hlen] at h2
    linarith
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  exact (hG Q hQ h4d (by omega)).mono fun ξ hξ =>
    genericRows_of2 QM.T hCD.1 hdQ (S3.hf l).1.1 hn hCD.2.2.2.2.2.1 hv₀ hdig hξ

end Circle.QB
