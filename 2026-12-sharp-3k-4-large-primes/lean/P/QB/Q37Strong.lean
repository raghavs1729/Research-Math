import P.QB.SumNe
import P.QB.ItemProps

/-!
# QB/Q37Strong — `Q37Strong` from two named inputs and `quarter_cover`

Source: paper part w3-roots (`lem:w3-inj`, `lem:w3-phases`, `lem:w3-incidence`, `lem:w3-unmarked`);
quarter/roots.md l.30–243.

Named inputs (analytic and monodromy content, not formalized here):
* `Q37Generic` (Q35, Q36, monodromy): for admissible `Q` with `4d ∣ Q`, generic full-digit coefficients of
  list `l` have `GenericRows` (phase root counts `Q·W/d`, distinct phases, kernel of all root rows `ℂX`,
  independence of root rows depends only on phase counts).
* `Q37Incidence` (Lemma `lem:w3-incidence` and the genericity of a point of the incidence near the start):
  for every generic property `G` of the coefficients there is a point `(x, t_ξ)` with `G(x)`, the marked
  equations (2), the rank drop off the grid, full generic rank, maximal rank and tangency at unmarked
  roots, independent marked rows and `Q/(4d)` marked roots in each phase.

Proved here: (3) of Q37 (`eq3_of_genericRows`, the row replacement), (d) (`generic_sumNe`), the counts
(`2·Q/(4d) + m_l − 1 ≤ Q·W/d` for large `Q`, since `W > 1/2`), the dimension bound, and the assembly
**`q37Strong_of`**.
-/

open MvPolynomial Module Matrix

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the cover data of list `l` as given by `quarter_cover` -/
def CoverData1 (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) (d : ℕ)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  0 < d ∧ OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧ CoverRel d (S3.f l) F ∧
    width QM.T d F = width QM.T 1 (S3.f l)

/-- **Q35, Q36 and the monodromy of the root covering, generically** -/
def Q37Generic : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        GenericRows QM.T Q d (S3.f l) F l (width QM.T 1 (S3.f l)) fun a u => ξ (a, u)

open Classical in
/-- a point of the incidence of Q37 with what Q37 and Q38 use (all fields of `QuarterMarkedData` except
(3) and (d), plus independent marked rows and `Q/(4d)` marked roots per phase) -/
structure IncidencePoint (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) (Q d : ℕ)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ) : Prop where
  inj : Function.Injective tm
  ne_zero : ∀ ξ, tm ξ ≠ 0
  eq2 : ∀ ξ i, evalAt QM.T Q x (tm ξ) (S3.f i) = 0
  off_grid : ∀ ξ, tm ξ ^ Q ≠ 1
  rank_drop : ∀ ξ, (omegaAt QM.T (tm ξ ^ Q) (evalArr QM.T Q x (tm ξ))).rank < twoR QM.T
  generic_rank : ∃ t₀ : ℂ, t₀ ≠ 0 ∧ (omegaAt QM.T (t₀ ^ Q) (evalArr QM.T Q x t₀)).rank = twoR QM.T
  unmarked : ∀ t : ℂ, t ≠ 0 → evalAt QM.T Q x t (S3.f l) = 0 → t ∉ Set.range tm →
    (omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t)).rank = twoR QM.T ∧
    ∀ h : Idx m₁ m₂ m₃ → ℂ, omegaAt QM.T (t ^ Q) (evalArr QM.T Q x t) *ᵥ h = 0 →
      ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt QM.T Q x t (pderiv (some v) (S3.f l)) * h v = 0
  marked_indep : LinearIndepOn ℂ (rowAt QM.T Q (S3.f l) l x)
    ((Finset.univ.image tm : Finset ℂ) : Set ℂ)
  marked_phase : ∀ j, (Finset.univ.filter (fun ξ => tm ξ ∈ phSet QM.T Q d F j x)).card = Q / (4 * d)

/-- **Lemma `lem:w3-incidence`**, with the genericity of a point of the incidence near the start -/
def Q37Incidence : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ G : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop, Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) G →
        ∃ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ),
          G (fun p => x p.1 p.2) ∧ IncidencePoint QM S3 l Q d F x tm

lemma mL_eq (l : Fin 3) : mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l = ![m₁, m₂, m₃] l := by
  rw [mL, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases l <;> simp [listOf]

lemma three_le_mL (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) :
    3 ≤ mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l := by
  rw [mL_eq]
  obtain ⟨h1, h2, h3⟩ := QM.counts
  fin_cases l <;> simpa

lemma listMass (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) :
    ![QM.T.A.mass, QM.T.B.mass, QM.T.C.mass] l = 1 / 4 := by
  fin_cases l
  · exact QM.massA
  · exact QM.massB
  · exact QM.massC

/-- an arc of list `l` has a full digit once `Q (e − b) ≥ 1` -/
lemma exists_digit (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃) {Q : ℕ}
    (hQ : 1 ≤ (Q : ℝ) * (T.endOf v - T.startOf v)) :
    ⌈(Q : ℝ) * T.startOf v⌉ ∈ fullDigits T Q v := by
  rw [fullDigits, Finset.mem_Icc]
  refine ⟨le_rfl, Int.le_floor.2 ?_⟩
  have := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf v)
  nlinarith

lemma restr_ne_zero_of_sum {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3} {x : Idx m₁ m₂ m₃ → ℤ → ℂ}
    (h : listSum l (evalArr T Q x 1) ≠ 0) : restr T Q l x ≠ 0 := by
  intro h0
  refine h ?_
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, evalArr]
  refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => ?_
  have := congrFun h0 ⟨⟨v, u⟩, mem_digIdx.2 ⟨(Finset.mem_filter.1 hv).2, hu⟩⟩
  simp only [restr, Pi.zero_apply] at this
  rw [this, zero_mul]

/-- **Q37 (strengthened) from `Q37Generic`, `Q37Incidence` and `quarter_cover`** -/
theorem q37Strong_of (hcov : CoverItem) (hgen : Q37Generic) (hinc : Q37Incidence) : Q37Strong := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨d, hd, hF⟩ := hcov hQU QM S3
  obtain ⟨F, hF1, hF2, hF3, hF4, h7, hwid, -⟩ := hF l
  have hCD : CoverData1 QM S3 l d F := ⟨hd, hF1, hF2, hF3, hF4, h7, hwid⟩
  obtain ⟨q₁, Q₁, hq₁, hG⟩ := hgen hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, hI⟩ := hinc hQU QM S3 l hW d F hCD
  set W := width QM.T 1 (S3.f l) with hWdef
  have hm3 := three_le_mL QM l
  set m := mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l with hmdef
  obtain ⟨v₀, hv₀⟩ : ∃ v, listOf v = l := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < m by omega)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  have hlen : 0 < QM.T.endOf v₀ - QM.T.startOf v₀ := by
    have := startOf_le_endOf QM.T v₀
    rcases v₀ with i | i | i
    · exact sub_pos.2 (QM.T.A.pos i)
    · exact sub_pos.2 (QM.T.B.pos i)
    · exact sub_pos.2 (QM.T.C.pos i)
  have hW2 : 0 < W - 1 / 2 := by linarith
  set Q₃ := ⌈((d : ℝ) * m) / (W - 1 / 2)⌉₊
  set Q₄ := ⌈1 / (QM.T.endOf v₀ - QM.T.startOf v₀)⌉₊
  refine ⟨4 * d * q₁ * q₂, Q₁ + Q₂ + Q₃ + Q₄, by positivity, fun Q hQ hQ0 => ?_⟩
  obtain ⟨hQpos, hdvd⟩ := hQ
  have h4d : 4 * d ∣ Q := dvd_trans (Dvd.intro (q₁ * q₂) (by ring)) hdvd
  have hA1 : Admissible q₁ Q := ⟨hQpos, dvd_trans (Dvd.intro (4 * d * q₂) (by ring)) hdvd⟩
  have hA2 : Admissible q₂ Q := ⟨hQpos, dvd_trans (Dvd.intro (4 * d * q₁) (by ring)) hdvd⟩
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have h4Q : 4 ∣ Q := dvd_trans (Dvd.intro d rfl) h4d
  have hQ3 : (Q₃ : ℝ) ≤ Q := by exact_mod_cast (show Q₃ ≤ Q by omega)
  have hQ4 : (Q₄ : ℝ) ≤ Q := by exact_mod_cast (show Q₄ ≤ Q by omega)
  have hdig : ⌈(Q : ℝ) * QM.T.startOf v₀⌉ ∈ fullDigits QM.T Q v₀ := by
    refine exists_digit QM.T v₀ ?_
    have h1 := Nat.le_ceil (1 / (QM.T.endOf v₀ - QM.T.startOf v₀))
    have h2 : 1 / (QM.T.endOf v₀ - QM.T.startOf v₀) ≤ Q := le_trans h1 hQ4
    rw [div_le_iff₀ hlen] at h2
    linarith
  obtain ⟨x, tm, ⟨hGx, hsum⟩, hP⟩ := hI Q hA2 h4d (by omega) _
    ((hG Q hA1 h4d (by omega)).and (generic_sumNe QM.T hQpos l hv₀ hdig))
  have hsum' : ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr QM.T Q x ζ) ≠ 0 := hsum
  refine ⟨x, tm, ⟨hP.inj, hP.ne_zero, hP.eq2, hP.off_grid, hP.rank_drop, hP.generic_rank,
    hP.unmarked, hsum', ?_⟩⟩
  -- (3)
  have hf : OnlyList l (S3.f l) := (S3.hf l).1.1
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set j0 : Fin d := ⟨0, hd⟩
  set N := (phSet QM.T Q d F j0 x).ncard with hNdef
  have hNr : (N : ℝ) = Q * W / d := hGx.card j0
  have hN : ∀ j, (phSet QM.T Q d F j x).ncard = N := fun j => by
    have := hGx.card j
    exact_mod_cast this.trans hNr.symm
  have hxne : restr QM.T Q l x ≠ 0 := restr_ne_zero_of_sum (hsum' 1 (one_pow Q))
  have hQ4r : ((Q / 4 : ℕ) : ℝ) = Q / 4 := by
    rw [Nat.cast_div h4Q (by norm_num)]; norm_num
  have hQ4dr : ((Q / (4 * d) : ℕ) : ℝ) = Q / (4 * d) := by
    rw [Nat.cast_div h4d (by positivity)]; push_cast; ring
  have hdim : finrank ℂ (DV QM.T Q l) ≤ Q / 4 + m := by
    have h := finrank_DV_le QM.T Q l
    rw [listMass] at h
    have : (finrank ℂ (DV QM.T Q l) : ℝ) ≤ ((Q / 4 + m : ℕ) : ℝ) := by
      push_cast; rw [hQ4r]; linarith
    exact_mod_cast this
  have hcount : 2 * (Q / (4 * d)) + (m - 1) ≤ N := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hQd : (d : ℝ) * m ≤ Q * (W - 1 / 2) := by
      have h1 := Nat.le_ceil (((d : ℝ) * m) / (W - 1 / 2))
      have h2 : ((d : ℝ) * m) / (W - 1 / 2) ≤ Q := le_trans h1 hQ3
      rwa [div_le_iff₀ hW2] at h2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have : ((2 * (Q / (4 * d)) + (m - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      rw [hQ4dr, hm1, hNr]
      have : (Q : ℝ) / d * W - 2 * (Q / (4 * d)) = Q * (W - 1 / 2) / d := by field_simp; ring
      have h3 : (m : ℝ) ≤ Q * (W - 1 / 2) / d := by
        rw [le_div_iff₀ hdpos]; linarith
      have : (Q : ℝ) * W / d = Q / d * W := by ring
      linarith
    exact_mod_cast this
  exact eq3_of_genericRows QM.T hdQ hf hn h7 hGx tm hP.inj hP.ne_zero (fun ξ => hP.eq2 ξ l)
    hP.marked_indep hP.marked_phase hN hxne (by omega) hdim hcount

end Circle.QB
