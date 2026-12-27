import P.S3.OrbitReduce

/-!
# S3/GapPigeon — the degree gap of B3.12 by pigeonhole; `PosActiveCore` from three smaller inputs

Source: w2-a6.tex, Proposition `lem:w2-posfields`, "Splitting": "In the sequence `d₁, …, d_J, 0` … the total descent
is `d₁` in at most `𝖻` steps, so some step `d_{j₀} − d_{j₀+1}` is at least `d₁/𝖻`."

In objects the twisted spans `V_k = GammaSpan(k)` form a decreasing chain of `ℂ(T,x)`-subspaces of
`ℂ(T,x)^{Idx}`, of dimension at most `s = m₁ + m₂ + m₃`. If `V_{k₁} ≠ 0` with `k₁ ≈ εQ`, among the `s + 1` twists
`k₁, k₁ − g, …, k₁ − s g` (`g = ⌈ηQ⌉`) two consecutive spans have equal dimension, hence are equal: that is the
gap condition, at a twist `k ≥ ηQ` (`exists_gap`). No splitting theorem is needed for
form of the gap.

`posActiveCore_of`: `PosActiveCore` (the input of `isPositiveActive_of`) from
* `ManySections` (B3.11 and the first line of "Splitting": a nonzero span at twist `⌈εQ⌉`);
* `DescentHyp` (B3.12, transport and descent: at a gap, a nonzero span gives a nonzero positive plane);
* `OrbitHyp` (B3.14–B3.16: one orbit `Δ`, active exactly on the positive plane at every gap twist `k ≥ ηQ`).
-/

open Circle

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- **pigeonhole on a decreasing chain of subspaces** -/
theorem exists_gap_chain {K ι : Type*} [Field K] [Fintype ι] (V : ℕ → Submodule K (ι → K))
    (hV : ∀ k k', k ≤ k' → V k' ≤ V k) (g k₁ : ℕ) (hk₁ : Fintype.card ι * g ≤ k₁) (hne : V k₁ ≠ ⊥) :
    ∃ k, k₁ - (Fintype.card ι - 1) * g ≤ k ∧ k ≤ k₁ ∧ g ≤ k ∧ V (k - g) = V k ∧ V k ≠ ⊥ := by
  classical
  set s := Fintype.card ι
  have hs : 1 ≤ s := by
    by_contra h
    have h0 : s = 0 := by omega
    apply hne
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    exact Subsingleton.elim _ _
  -- dimensions along `k₁ − j g`
  set d : ℕ → ℕ := fun j => Module.finrank K (V (k₁ - j * g))
  have hmono : ∀ j, d j ≤ d (j + 1) := fun j =>
    Submodule.finrank_mono (hV _ _ (by rw [Nat.succ_mul]; omega))
  have hle : ∀ j, d j ≤ s := fun j => (Submodule.finrank_le _).trans (by simp [s])
  have hpos : 1 ≤ d 0 := by
    show 1 ≤ Module.finrank K (V (k₁ - 0 * g))
    rw [zero_mul, Nat.sub_zero]
    exact Submodule.one_le_finrank_iff.2 hne
  -- some step does not increase
  have hex : ∃ j < s, d j = d (j + 1) := by
    by_contra h
    push_neg at h
    have hstep : ∀ j ≤ s, j + 1 ≤ d j := by
      intro j hj
      induction j with
      | zero => simpa using hpos
      | succ j ih =>
        have := ih (by omega)
        have h1 := hmono j
        have h2 := h j (by omega)
        omega
    have := hstep s le_rfl
    have := hle s
    omega
  obtain ⟨j, hj, hdj⟩ := hex
  refine ⟨k₁ - j * g, ?_, by omega, ?_, ?_, ?_⟩
  · have : j * g ≤ (s - 1) * g := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : (j + 1) * g ≤ s * g := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  · have e : k₁ - j * g - g = k₁ - (j + 1) * g := by rw [Nat.succ_mul]; omega
    rw [e]
    symm
    exact Submodule.eq_of_le_of_finrank_eq (hV _ _ (by rw [Nat.succ_mul]; omega)) hdj
  · intro h0
    apply hne
    exact le_bot_iff.1 (h0 ▸ hV _ _ (Nat.sub_le _ _))

theorem gammaSet_anti (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (closed : Fin 3 → Bool) (L dF : ℕ) {k k' : ℕ} (hkk : k ≤ k') :
    T.GammaSet Rsp Q closed L dF k' ⊆ T.GammaSet Rsp Q closed L dF k := by
  rintro c ⟨h1, h2, h3, h4⟩
  refine ⟨fun a u hu => ?_, h2, h3, h4⟩
  obtain ⟨hd, u', hu', hle⟩ := h1 a u hu
  exact ⟨hd, u', hu', by omega⟩

theorem gammaSpan_anti (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (closed : Fin 3 → Bool) (L dF : ℕ) (k k' : ℕ) (hkk : k ≤ k') :
    T.GammaSpan Rsp Q closed L dF k' ≤ T.GammaSpan Rsp Q closed L dF k :=
  Submodule.span_mono (Set.image_mono (gammaSet_anti T Rsp Q closed L dF hkk))

/-- **input (B3.11 + "Splitting", first line)**: a nonzero twisted span at twist `⌈εQ⌉` -/
def ManySections (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (dF L q₀ Q₀ : ℕ) (ε : ℝ) : Prop :=
  ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF ⌈ε * Q⌉₊ ≠ ⊥

/-- **input (B3.12, transport and cyclic descent)**: at a gap of length `⌈ηQ⌉`, a nonzero twisted span gives a
nonzero positive plane, for every `η > 0` and large `Q` -/
def DescentHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (dF L q₀ : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ, ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → ∀ k : ℕ, L ≤ k →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
      MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ →
    MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥

/-- **input (B3.14–B3.16)**: one Galois orbit `Δ` with two-dimensional joint spaces, active exactly on the positive
plane at every gap twist `k ≥ ηQ`, for every `η > 0` and large `Q` -/
def OrbitHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (Δ : Finset (Fin ED.n))
    (dF L q₀ : ℕ) : Prop :=
  ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
  ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ, ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → ∀ k : ℕ, η * Q ≤ k →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
      MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k →
    MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ →
    ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) = ↑Δ

/-- **`PosActiveCore` from the three inputs** -/
theorem posActiveCore_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (dF L q₀ Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hL : 2 * m₃ + 1 ≤ L)
    (hmany : ManySections MM S3 dF L q₀ Q₀ ε) (hdesc : DescentHyp MM S3 dF L q₀)
    (horb : OrbitHyp MM S3 ED Δ dF L q₀) : PosActiveCore MM S3 ED Δ := by
  classical
  set s := Fintype.card (Idx m₁ m₂ m₃) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := MM.counts; omega
  set η : ℝ := ε / (2 * s) with hη
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hη0 : 0 < η := div_pos hε (by positivity)
  obtain ⟨Q₁, hQ₁⟩ := hdesc η hη0
  obtain ⟨horbit, hd, horb'⟩ := horb
  obtain ⟨Q₂, hQ₂⟩ := horb' η hη0
  -- `Q` large enough for the arithmetic
  set Q₃ : ℕ := ⌈(2 * (s : ℝ) + 2 * (L : ℝ) + 2) / ε⌉₊ with hQ₃
  refine ⟨dF, L, q₀, max (max Q₀ Q₁) (max Q₂ Q₃), η, hη0, hq₀, hL, horbit, hd, fun Q _ hQ hA => ?_⟩
  have hQ0 : Q₀ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQ1 : Q₁ ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQ2 : Q₂ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQ3 : Q₃ ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hQr : (2 * (s : ℝ) + 2 * (L : ℝ) + 2) / ε ≤ Q := le_trans (Nat.le_ceil _) (by rw [← hQ₃]; exact_mod_cast hQ3)
  have hQr' : 2 * (s : ℝ) + 2 * (L : ℝ) + 2 ≤ ε * Q := by
    rw [div_le_iff₀ hε] at hQr; linarith
  set g := ⌈η * Q⌉₊ with hg
  set k₁ := ⌈ε * Q⌉₊ with hk₁
  have hηQ : η * Q * (2 * s) = ε * Q := by rw [hη]; field_simp
  have hg1 : (g : ℝ) < η * Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk₁1 : ε * Q ≤ k₁ := Nat.le_ceil _
  have hsg : s * g ≤ k₁ := by
    have : (s : ℝ) * g ≤ k₁ := by
      have h1 : (s : ℝ) * g ≤ s * (η * Q + 1) := mul_le_mul_of_nonneg_left hg1.le hs0.le
      nlinarith
    exact_mod_cast this
  obtain ⟨k, hk1, hk2, hgk, hgap, hne⟩ :=
    exists_gap_chain (fun k => MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k)
      (gammaSpan_anti MM.T S3.Rsp Q _ L dF) g k₁ hsg (hmany Q hQ0 hA)
  -- `k ≥ ηQ` and `k ≥ L`
  have hkηQ : η * Q + L ≤ k := by
    have h1 : ((k₁ - (s - 1) * g : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
    have h2 : ((s - 1) * g : ℕ) ≤ k₁ := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hsg
    have h3 : ((k₁ - (s - 1) * g : ℕ) : ℝ) = k₁ - ((s : ℝ) - 1) * g := by
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub hs1]; push_cast; ring
    rw [h3] at h1
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have h4 : ((s : ℝ) - 1) * g ≤ ((s : ℝ) - 1) * (η * Q + 1) :=
      mul_le_mul_of_nonneg_left hg1.le (by linarith)
    nlinarith
  have hLk : L ≤ k := by
    have : (L : ℝ) ≤ k := by nlinarith [hη0]
    exact_mod_cast this
  have hU := hQ₁ Q hQ1 hA k hLk hgap hne
  exact ⟨k, by linarith, hgap, hU, hQ₂ Q hQ2 hA k (by linarith) hgap hU⟩

/-- **the field `orbit` (`IsPositiveActive`) from the four inputs** `ManySections`, `DescentHyp`, `OrbitHyp`,
`MultOne` -/
theorem isPositiveActive_of_inputs (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (dF L q₀ Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hL : 2 * m₃ + 1 ≤ L)
    (hmany : ManySections MM S3 dF L q₀ Q₀ ε) (hdesc : DescentHyp MM S3 dF L q₀)
    (horb : OrbitHyp MM S3 ED Δ dF L q₀) (hm : MultOne MM S3 ED Δ) : IsPositiveActive MM S3 ED Δ :=
  isPositiveActive_of MM S3 ED Δ (posActiveCore_of MM S3 ED Δ dF L q₀ Q₀ ε hε hq₀ hL hmany hdesc horb) hm

end S3
