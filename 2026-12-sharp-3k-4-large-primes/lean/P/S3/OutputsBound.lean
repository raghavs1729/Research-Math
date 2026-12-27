import P.S3.OutputsGeneric

/-!
# S3/OutputsBound — the rank clause of (O) at every input of `W₁ × W₂ × W₃`

w1-rank.tex, Proposition `prop:outputs`: `dim 𝒪 ≥ dim P ≥ (4a−1)Q − O(1)` at generic inputs (the injection,
`S3.Out.finrank_multipliers_le`, on the generic set of claim (2), `x₁ ≠ 0` on `Ω` and the line property at every
`s ∈ 𝒮`), hence at **every** input of `Π W_l` (upper semicontinuity, `S3.Out.finrank_OptG_ge`).

`optG_bound`: for every band `L ≥ L₀` there are `q₀ > 0` and `C` with `(4a−1)Q − C ≤ dim OptG(gIn c)` for every
admissible `Q` and **every** coefficient vector `c`.
-/

open Finset Module MvPolynomial Matrix Circle Circle.OGrid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace S3.Out

variable {m₁ m₂ m₃ : ℕ}

theorem lists_nonempty (MM : MatchedMinimum m₁ m₂ m₃) (l : Fin 3) :
    (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).Nonempty := by
  have h := MM.counts
  fin_cases l
  · exact ⟨Sum.inl ⟨0, by omega⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), mem_filter.2 ⟨mem_univ _, rfl⟩⟩

/-- `simultaneous_generic` at one frequency of a shorter run -/
theorem simulAt_of {m : ℕ} (X : ArcList m) (closed : Bool) (qX LX : ℕ)
    (hX : ∀ Q, ∀ [NeZero Q], Admissible qX Q → 1 ≤ Q →
      let R := ⌊X.mass * Q⌋₊ - LX
      ∀ (T : Finset (ZMod Q)), (∀ s ∈ T, s ∈ Srun Q R) → T.card ≤ 1 →
      ∀ (w : ZMod Q → Fin m → ℂ) (ρ : ZMod Q → ℂ), (∀ s ∈ T, ∑ i, w s i = 0) →
        ∃ a : ZMod Q → ℂ,
          (∀ u, (∀ i, u ∉ (arcReps Q X closed i).image ((↑) : ℤ → ZMod Q)) → a u = 0) ∧
          (∀ s ∈ Srun Q R, transformOf Q a s = 0) ∧
          ∀ s ∈ T, vData Q (fun i => arcReps Q X closed i) a s = w s ∧
            pData Q X (fun i => arcReps Q X closed i) a s = ρ s)
    (Q : ℕ) [NeZero Q] (hQ : Admissible qX Q) (R : ℕ) (hR : R ≤ ⌊X.mass * Q⌋₊ - LX) (s : ZMod Q)
    (hs : s ∈ Srun Q R) : SimulAt Q X closed R s := by
  intro w ρ hw
  have hsub : ∀ t ∈ Srun Q R, t ∈ Srun Q (⌊X.mass * Q⌋₊ - LX) := fun t ht => ⟨ht.1, ht.2.trans hR⟩
  obtain ⟨a, h1, h2, h3⟩ := hX Q hQ (Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)) {s}
    (fun t ht => by rw [mem_singleton.1 ht]; exact hsub s hs) (by simp) (fun _ => w) (fun _ => ρ)
    (fun _ _ => hw)
  exact ⟨a, h1, fun t ht => h2 t (hsub t ht), (h3 s (mem_singleton_self s)).1, (h3 s (mem_singleton_self s)).2⟩

/-- **the rank clause of (O) on `Π W_l`**: the lower bound at every input -/
theorem optG_bound (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      ∀ c : InV MM Q L → ℂ, (4 * MM.T.A.mass - 1) * Q - C ≤ finrank ℂ (OptG MM.T Rsp Q L (gIn MM Q L c)) := by
  set M := m₁ + m₂ + m₃
  obtain ⟨qA, LA, hqA, hsA⟩ := OGrid.simultaneous_generic MM.T.A true 1
  obtain ⟨qB, LB, hqB, hsB⟩ := OGrid.simultaneous_generic MM.T.B true 1
  obtain ⟨qC, LC, hqC, hsC⟩ := OGrid.simultaneous_generic MM.T.C false 1
  refine ⟨2 * M + LA + LB + LC, fun L hL => ⟨12 * (M + 1) * qA * qB * qC, (M : ℝ) + 1 + L,
    by positivity, fun Q _ hadm c => ?_⟩⟩
  have hQ0 := hadm.1
  have adm : ∀ q, q ∣ 12 * (M + 1) * qA * qB * qC → Admissible q Q := fun q hq =>
    ⟨hQ0, dvd_trans hq hadm.2⟩
  have hadm2 : Admissible (12 * (M + 1)) Q := adm _ ⟨qA * qB * qC, by ring⟩
  have hL2 : 2 * M ≤ L := by omega
  set R := RG MM Q L
  have hRA : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LA := by show ⌊MM.T.A.mass * Q⌋₊ - L ≤ _; omega
  have hRB : R ≤ ⌊MM.T.B.mass * Q⌋₊ - LB := by
    rw [← MM.balanced.1]; show ⌊MM.T.A.mass * Q⌋₊ - L ≤ _; omega
  have hRC : R ≤ ⌊MM.T.C.mass * Q⌋₊ - LC := by
    rw [← MM.balanced.2, ← MM.balanced.1]; show ⌊MM.T.A.mass * Q⌋₊ - L ≤ _; omega
  obtain ⟨hRQ, hsmall, hgood⟩ := claim2_facts MM L hL2 Q hadm2
  have h2 := claim2_L MM L hL2 Q hadm2
  have h0 := generic_ne_zero Q R (digits MM Q) hgood
  have hline : Generically (σ := InV MM Q L) (K := ℂ) fun c => ∀ s ∈ SG MM.T Q L,
      LineAt MM.T Rsp (vG MM.T Q (gIn MM Q L c) s) (pG MM.T Q (gIn MM Q L c) s) := by
    refine generically_finset _ fun s hs => ?_
    have hS := mem_Srun_of_SG MM Q L hRQ hs
    refine line_generic MM Rsp Q L hR s (surj_data MM Q L s ?_ ?_ ?_) (fun c l => ?_) (lists_nonempty MM)
    · exact simulAt_of MM.T.A true qA LA hsA Q (adm _ ⟨12 * (M + 1) * qB * qC, by ring⟩) R hRA _ hS
    · exact simulAt_of MM.T.B true qB LB hsB Q (adm _ ⟨12 * (M + 1) * qA * qC, by ring⟩) R hRB _ hS
    · exact simulAt_of MM.T.C false qC LC hsC Q (adm _ ⟨12 * (M + 1) * qA * qB, by ring⟩) R hRC _ hS
    · rw [vG, listSum_Vz Q MM _ (gIn_supp MM Q L c) l]
      exact gIn_vanish MM Q L c l _ hS
  set k := ⌈(4 * MM.T.A.mass - 1) * Q - ((M : ℝ) + 1 + L)⌉₊
  have hgen : Generically (σ := InV MM Q L) (K := ℂ) fun c => k ≤ finrank ℂ (OptG MM.T Rsp Q L (gIn MM Q L c)) := by
    refine ((h2.and h0).and hline).mono fun c hc => ?_
    obtain ⟨⟨hb, hx0⟩, hl⟩ := hc
    have hle := finrank_multipliers_le MM Rsp Q L c hRQ hsmall hx0 hl
    refine Nat.ceil_le.2 ?_
    have : (finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c)) : ℝ) ≤
        finrank ℂ (OptG MM.T Rsp Q L (gIn MM Q L c)) := by exact_mod_cast hle
    exact (show (4 * MM.T.A.mass - 1) * Q - ((M : ℝ) + 1 + L) ≤ _ from hb).trans this
  have hk := finrank_OptG_ge MM.T Rsp Q L (gIn MM Q L) (gIn_poly MM Q L) k hgen c
  have h1 : (k : ℝ) ≤ finrank ℂ (OptG MM.T Rsp Q L (gIn MM Q L c)) := by exact_mod_cast hk
  exact (Nat.le_ceil _).trans h1

end S3.Out
