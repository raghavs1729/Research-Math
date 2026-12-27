import P.S3.OrdOneProof
import P.S3.GapPigeon

/-!
# S3/SpecField — the assembler's field `specialization` from named inputs

Field (`CirclePlan.Assemble.CircleOpenHyps.specialization`):

    ∀ {m₁ m₂ m₃} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3), ¬ uPoly l ^ 2 ∣ atOne (S3.f l)

`specialization_field` proves it from three named inputs:
* `hED`: every trio has eigen data (`EigenData MM.T`); proved by the assembler (`Assemble.exists_eigenData`,
  EigenData.lean on lean-circle-assemble);
* `hP`: `PolarGap MM S3.Rsp` (B3.14, corrected; this block's item, not yet proved);
* `hOrb`: for every `ED`, some `Δ` with `PosActiveCore MM S3 ED Δ` and `MultOne MM S3 ED Δ` (the orbit argument's
  inputs, statements of `S3/OrbitReduce.lean` verbatim; `PosActiveCore` follows from `ManySections`,
  `DescentHyp`, `OrbitHyp` by `posActiveCore_of`, see `specialization_field'`).
Steps: prune `ED` to the forms with `d ≥ 1` (`pruneED`, the identities do not see `d = 0`); take a
large admissible `Q` divisible by a common denominator of the endpoints and the gap twist of `PosActiveCore`;
there `𝒰 ⊆ H` (`IK.posPlane_le_Hgen`), the polar pair holds (`hP`) and `active 𝒰 = Δ`; `ordOne_core` gives
`OrdOne`, and `specialization_of_ordOne` the field.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- **eigen data without the forms of multiplicity `0`** -/
def pruneED {T : Trio m₁ m₂ m₃} (ED : EigenData T) : EigenData T :=
  let e := Fintype.equivFin {s : Fin ED.n // 1 ≤ ED.d s}
  { n := Fintype.card {s : Fin ED.n // 1 ≤ ED.d s}
    lam := fun i => ED.lam (e.symm i).1
    d := fun i => ED.d (e.symm i).1
    distinct := fun i i' h => ED.distinct _ _ fun h' => h (e.symm.injective (Subtype.ext h'))
    at_x := fun i => ED.at_x _
    sum_d := by
      rw [← ED.sum_d, e.symm.sum_comp (fun s => 2 * ED.d s.1)]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun s => 1 ≤ ED.d s)) (by simp) (fun s => 2 * ED.d s),
        Finset.sum_filter]
      · refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with h
        · rfl
        · simp only [not_le, Nat.lt_one_iff] at h; rw [h]; rfl
    factor := fun J hJ h hh => by
      rw [ED.factor J hJ h hh]
      congr 1
      rw [e.symm.prod_comp (fun s => ED.lam s.1 (toBar h) ^ (2 * ED.d s.1))]
      rw [← Finset.prod_subtype (Finset.univ.filter (fun s => 1 ≤ ED.d s)) (by simp)
        (fun s => ED.lam s (toBar h) ^ (2 * ED.d s)), Finset.prod_filter]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with h'
      · rfl
      · simp only [not_le, Nat.lt_one_iff] at h'; rw [h', mul_zero, pow_zero] }

theorem pruneED_d {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i : Fin (pruneED ED).n) : 1 ≤ (pruneED ED).d i :=
  ((Fintype.equivFin {s : Fin ED.n // 1 ≤ ED.d s}).symm i).2

/-- **`OrdOne` for every list** from the polar pair at gap twists and the orbit inputs for one `ED` with
`d ≥ 1` -/
theorem ordOne_of_inputs (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (Δ : Finset (Fin ED.n)) (hP : PolarGap MM S3.Rsp)
    (hcore : PosActiveCore MM S3 ED Δ) (hm : MultOne MM S3 ED Δ) (l : Fin 3) : OrdOne l (S3.f l) := by
  classical
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq₀, hL, -, -, H⟩ := hcore
  obtain ⟨mult, hprod, hone⟩ := hm
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  obtain ⟨Q₁, hQ₁⟩ := hP dF L q₀ hq₀ hL η hη
  set M : ℕ := max (max Q₀ Q₁) ⌈(L : ℝ) / η⌉₊
  set Q : ℕ := q₀ * D * (M + 1)
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hD) (Nat.succ_pos _)
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hMQ : M ≤ Q := by
    have h1 : 1 ≤ q₀ * D := Nat.mul_pos hq₀ hD
    calc M ≤ M + 1 := Nat.le_succ _
      _ = 1 * (M + 1) := (one_mul _).symm
      _ ≤ q₀ * D * (M + 1) := Nat.mul_le_mul_right _ h1
  have hA : Admissible q₀ Q := ⟨hQpos, ⟨D * (M + 1), by ring⟩⟩
  have hQ0 : Q₀ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMQ
  have hQ1 : Q₁ ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMQ
  obtain ⟨k, hk, hgap, hne, hact⟩ := H Q hQ0 hA
  have hQint : IK.QInt MM.T Q := hDQ Q ⟨q₀ * (M + 1), by ring⟩
  have hLk : L ≤ k := by
    have h1 : (L : ℝ) / η ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hMQ)
    have h2 : (L : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  have hle := IK.posPlane_le_Hgen MM.T Q S3.Rsp L dF k hQint MM.balanced MM.liftAvoid hL hLk
  exact PV.ordOne_core MM S3 ED hd _ hle (hQ₁ Q hQ1 hA hQint k hk hgap hne) Δ hact l (mult l) (hprod l) (hone l)

/-- **the field `specialization` for one trio** -/
theorem specialization_of_inputs (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hED : Nonempty (EigenData MM.T)) (hP : PolarGap MM S3.Rsp)
    (hOrb : ∀ ED : EigenData MM.T, ∃ Δ, PosActiveCore MM S3 ED Δ ∧ MultOne MM S3 ED Δ) (l : Fin 3) :
    ¬ uPoly l ^ 2 ∣ atOne (S3.f l) := by
  obtain ⟨ED⟩ := hED
  obtain ⟨Δ, hc, hm⟩ := hOrb (pruneED ED)
  exact specialization_of_ordOne MM S3 l
    (ordOne_of_inputs MM S3 (pruneED ED) (pruneED_d ED) Δ hP hc hm l)

/-- **the assembler's field `specialization`**, exactly in its form, from the named inputs -/
theorem specialization_field
    (hED : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), Nonempty (EigenData MM.T))
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), PolarGap MM S3.Rsp)
    (hOrb : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ Δ, PosActiveCore MM S3 ED Δ ∧ MultOne MM S3 ED Δ) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3),
      ¬ uPoly l ^ 2 ∣ atOne (S3.f l) :=
  fun MM S3 l => specialization_of_inputs MM S3 (hED MM) (hP MM S3) (hOrb MM S3) l

/-- the same with the raw inputs (`ManySections`, `DescentHyp`, `OrbitHyp`, `MultOne`) -/
theorem specialization_field'
    (hED : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), Nonempty (EigenData MM.T))
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), PolarGap MM S3.Rsp)
    (hOrb : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ (Δ : Finset (Fin ED.n)) (dF L q₀ Q₀ : ℕ) (ε : ℝ), 0 < ε ∧ 0 < q₀ ∧ 2 * m₃ + 1 ≤ L ∧
        ManySections MM S3 dF L q₀ Q₀ ε ∧ DescentHyp MM S3 dF L q₀ ∧ OrbitHyp MM S3 ED Δ dF L q₀ ∧
        MultOne MM S3 ED Δ) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3),
      ¬ uPoly l ^ 2 ∣ atOne (S3.f l) :=
  specialization_field hED hP fun MM S3 ED => by
    obtain ⟨Δ, dF, L, q₀, Q₀, ε, hε, hq, hL, h1, h2, h3, h4⟩ := hOrb MM S3 ED
    exact ⟨Δ, posActiveCore_of MM S3 ED Δ dF L q₀ Q₀ ε hε hq hL h1 h2 h3, h4⟩

end S3
