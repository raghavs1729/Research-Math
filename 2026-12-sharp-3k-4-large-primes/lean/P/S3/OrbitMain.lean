import P.S3.OrbitTransport

/-!
# S3/OrbitMain — the field `orbit` (`Circle.IsPositiveActive`): B3.12 discharged

the spectral argument (`S3.isPositiveActive_of_inputs`, GapPigeon.lean) reduced the field to `ManySections` (B3.11), `DescentHyp`
(B3.12), `OrbitHyp` (B3.14–B3.16) and `MultOne` (B3.17(b)). Here B3.12 is proved:

* `descentHyp'`: for a band `L ≥ 2m₃ + 1` and every `q₀` that clears the denominators of the endpoints, at every gap
  twist `k ≥ ηQ` (`V_{k−⌈ηQ⌉} = V_k`) of large admissible order, `V_k ≠ ⊥` implies `𝒰_Q ≠ ⊥`. Proof: transport
  (`OrbitTransport.stable_of_gap`: `V_k` is `σ`-stable once `⌈ηQ⌉ ≥ 9 d_F + 8`) and cyclic descent
  (`OrbitDescent.posPlane_ne_bot_of_stable`).
* `DescentHyp'` differs from `DescentHyp` only in asking `k ≥ ηQ` instead of `k ≥ L`: for `L ≤ k < 9d_F + 8`
  the transport does not apply (the twist would become negative); `posActiveCore_of'` (`posActiveCore_of` with
  `DescentHyp'`) only uses gap twists `k ≥ ηQ + L`.
* `isPositiveActive_of_three`: the field from `ManySections`, `OrbitHyp`, `MultOne`.
-/

open Circle

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.12 (transport and cyclic descent)**, at gap twists `k ≥ ηQ` -/
def DescentHyp' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (dF L q₀ : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ, ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → ∀ k : ℕ, η * Q ≤ k →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
      MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k →
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k ≠ ⊥ →
    MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥

/-- every arc has a digit once `Q (e_a − s_a) > 1` -/
theorem digits_nonempty (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool) (hQ : IK.QInt T Q)
    (hbig : ∀ a, 2 ≤ (Q : ℝ) * (T.endOf a - T.startOf a)) (a : Idx m₁ m₂ m₃) :
    (T.digitsOfArc Q closed a).Nonempty := by
  have h := IK.card_digitsOfArc T Q closed hQ a
  have h2 := hbig a
  have : (0 : ℝ) < (T.digitsOfArc Q closed a).card := by
    rw [h]; split_ifs <;> linarith
  exact Finset.card_pos.1 (by exact_mod_cast this)

/-- a bound `Q₂` with `Q (e_a − s_a) ≥ 2` for all `Q ≥ Q₂` -/
theorem exists_big (T : Trio m₁ m₂ m₃) : ∃ Q₂ : ℕ, ∀ Q : ℕ, Q₂ ≤ Q → ∀ a, 2 ≤ (Q : ℝ) * (T.endOf a - T.startOf a) := by
  classical
  refine ⟨Finset.univ.sup fun a => ⌈2 / (T.endOf a - T.startOf a)⌉₊, fun Q hQ a => ?_⟩
  have hpos : 0 < T.endOf a - T.startOf a := sub_pos.2 (IK.startOf_lt_endOf T a)
  have h1 : ⌈2 / (T.endOf a - T.startOf a)⌉₊ ≤ Q :=
    le_trans (Finset.le_sup (f := fun a => ⌈2 / (T.endOf a - T.startOf a)⌉₊) (Finset.mem_univ a)) hQ
  have h2 : 2 / (T.endOf a - T.startOf a) ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  rw [div_le_iff₀ hpos] at h2
  linarith

/-- **B3.12 proved**: `DescentHyp'` for every band `L ≥ 2m₃ + 1` and every `q₀` clearing the denominators -/
theorem descentHyp' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (dF L q₀ : ℕ) (hL : 2 * m₃ + 1 ≤ L)
    (hq : ∀ Q, q₀ ∣ Q → IK.QInt MM.T Q) : DescentHyp' MM S3 dF L q₀ := by
  intro η hη
  obtain ⟨Q₂, hQ₂⟩ := exists_big MM.T
  refine ⟨max ⌈((9 * dF + 8 : ℕ) : ℝ) / η⌉₊ Q₂, fun Q _ hQ hA k hk hgap hne => ?_⟩
  have hQint := hq Q hA.2
  have hdig := digits_nonempty MM.T Q ![true, true, false] hQint (hQ₂ Q (le_trans (le_max_right _ _) hQ))
  have hin : ∀ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∀ l,
      lsum l (MM.T.xAt Q ![true, true, false] n) = 0 :=
    fun n hn l => IK.inputs_vanish MM.T Q hQint MM.balanced hL hn l
  have hηQ : ((9 * dF + 8 : ℕ) : ℝ) ≤ η * Q := by
    have h1 : ((9 * dF + 8 : ℕ) : ℝ) / η ≤ Q :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hQ)
    rw [div_le_iff₀ hη] at h1; linarith
  have hg : 9 * dF + 8 ≤ ⌈η * Q⌉₊ := by
    have := le_trans hηQ (Nat.le_ceil (η * Q)); exact_mod_cast this
  have hgk : ⌈η * Q⌉₊ ≤ k := Nat.ceil_le.2 hk
  exact posPlane_ne_bot_of_stable Q MM.T S3.Rsp _ L dF k
    (stable_of_gap MM.T Q _ hdig S3.Rsp hg hgk hin hgap) hne

/-- `posActiveCore_of`, with `DescentHyp'` -/
theorem posActiveCore_of' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (dF L q₀ Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hL : 2 * m₃ + 1 ≤ L)
    (hmany : ManySections MM S3 dF L q₀ Q₀ ε) (hdesc : DescentHyp' MM S3 dF L q₀)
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
  have hU := hQ₁ Q hQ1 hA k (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hgap hne
  exact ⟨k, by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)], hgap, hU,
    hQ₂ Q hQ2 hA k (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hgap hU⟩

theorem manySections_mono {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {dF L q₀ Q₀ : ℕ} {ε : ℝ} (D : ℕ)
    (h : ManySections MM S3 dF L q₀ Q₀ ε) : ManySections MM S3 dF L (q₀ * D) Q₀ ε :=
  fun Q _ hQ hA => h Q hQ ⟨hA.1, dvd_trans (dvd_mul_right _ _) hA.2⟩

theorem orbitHyp_mono {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {dF L q₀ : ℕ} (D : ℕ) (h : OrbitHyp MM S3 ED Δ dF L q₀) :
    OrbitHyp MM S3 ED Δ dF L (q₀ * D) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun η hη => ?_⟩
  obtain ⟨Q₁, hQ₁⟩ := h3 η hη
  exact ⟨Q₁, fun Q _ hQ hA => hQ₁ Q hQ ⟨hA.1, dvd_trans (dvd_mul_right _ _) hA.2⟩⟩

/-- **the field `orbit` from three inputs**: `ManySections` (B3.11), `OrbitHyp` (B3.14–B3.16), `MultOne` (B3.17(b));
B3.12 is proved (`descentHyp'`) -/
theorem isPositiveActive_of_three (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (dF L q₀ Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hL : 2 * m₃ + 1 ≤ L)
    (hmany : ManySections MM S3 dF L q₀ Q₀ ε) (horb : OrbitHyp MM S3 ED Δ dF L q₀) (hm : MultOne MM S3 ED Δ) :
    IsPositiveActive MM S3 ED Δ := by
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  have hdesc := descentHyp' MM S3 dF L (q₀ * D) hL (fun Q h => hDQ Q (dvd_trans (dvd_mul_left _ _) h))
  exact isPositiveActive_of MM S3 ED Δ
    (posActiveCore_of' MM S3 ED Δ dF L (q₀ * D) Q₀ ε hε (Nat.mul_pos hq₀ hD) hL (manySections_mono D hmany)
      hdesc (orbitHyp_mono D horb)) hm

/-! ## the field `orbit` in the assembler's form -/

/-- **input B3.11** (many sections): for some band `L ≥ 2m₃ + 1`, degree `d_F`, admissible orders and `ε > 0`, the
twisted span at twist `⌈εQ⌉` is nonzero (w2-a6.tex, Proposition `lem:w2-posfields`, "Global sections" and the first line
of "Splitting") -/
def ManySectionsInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ∃ (L dF q₀ Q₀ : ℕ) (ε : ℝ),
    0 < ε ∧ 0 < q₀ ∧ 2 * m₃ + 1 ≤ L ∧ ManySections MM S3 dF L q₀ Q₀ ε

/-- **input B3.14–B3.17** (the active orbit): one orbit `Δ` of eigenforms, independent of `d_F`, `L`, `q₀` and `Q`,
active exactly on the positive plane at every gap twist (Lemma `w2-polar`, Proposition `w2-orbit`, the eigenform of the
graph chart), with multiplicity one in the projected equations (Proposition `w2-planes`(b)) -/
def ActiveOrbitInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    ∃ Δ : Finset (Fin ED.n), (∀ dF L q₀ : ℕ, 2 * m₃ + 1 ≤ L → 0 < q₀ → OrbitHyp MM S3 ED Δ dF L q₀) ∧
      MultOne MM S3 ED Δ

/-- **the assembler's field `orbit`** (`CirclePlan.Assemble.CircleOpenHyps.orbit`) from the two inputs; B3.12 and the
rest of B3.13 and B3.17 are proved -/
theorem orbit_field (hmany : ManySectionsInput) (hact : ActiveOrbitInput) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ Δ : Finset (Fin ED.n), IsPositiveActive MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED
  obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hm⟩ := hmany MM S3
  obtain ⟨Δ, horb, hone⟩ := hact MM S3 ED
  exact ⟨Δ, isPositiveActive_of_three MM S3 ED Δ dF L q₀ Q₀ ε hε hq₀ hL hm (horb dF L q₀ hL hq₀) hone⟩

end S3.Orb
