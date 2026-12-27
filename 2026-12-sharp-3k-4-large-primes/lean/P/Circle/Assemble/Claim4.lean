import P.Claim4.Interface
import P.Claim4.Planner
import P.Claim4.UpperProof
import P.Claim4.GenMax
import P.QA.Pts

/-!
# Circle/Assemble/Claim4 — claim (4) from claim (1) and the two section bounds

* `scalarTest_of`: the named input `Trio.ScalarTest` of the claim (4) block, from claim (1), the local test formula
  (B2.1) and the maximality of the generic point (`isMax_simFamily`).
* `leafFacts_of`: the named input `Trio.LeafFacts`, from the first identities at a point of maximal rank
  (`QA.MaxPt`, proved by the quarter's first argument over any trio).
* `SectionBounds MM`: what is left (inequality `six` and assertion `count` of `Claim4Grid`), for the section
  dimension `secDim` that the claim (4) block defines and for which `upper` is proved.
* `claim4_of_sections`: claim (4) in form `bDs = bEs`.
-/

open Module Matrix

noncomputable section

namespace CirclePlan.Assemble

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- **the scalar test at the generic point** -/
theorem scalarTest_of (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hc : twoR T = twoK T + 2 ∧ jOf T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) : T.ScalarTest := by
  have hv := genE_mem h₁ h₂ h₃
  have hloc := localTest_rank_proof T genE hv h₁ h₂ h₃
  set S : Set ℕ := {n | ∃ p, n = (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE + contract Jform p).rank} with hS
  have hk : restrictRank (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE) zeroSum = twoK T := rfl
  rw [hc.2, hk] at hloc
  have hsup : sSup S = twoR T := by rw [hloc, hc.1]
  have hbdd : BddAbove S := ⟨twoR T, by
    rintro n ⟨p, rfl⟩; exact localTest_le_twoR_gen_proof T genE p hv⟩
  obtain ⟨p, hp⟩ : sSup S ∈ S := Nat.sSup_mem ⟨_, 0, rfl⟩ hbdd
  have hfam : ∀ w : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃,
      finrank (KE m₁ m₂ m₃) (LinearMap.range (T.simFamily ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃), w))) =
        (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform w).rank := by
    intro w
    rw [← Claim4.finrank_range_toLinearMap₂', map_add]
    rfl
  have hmax := T.isMax_simFamily ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃), p)
  rw [hfam, hfam] at hmax
  have h1 : (contract (T.tauZ (Circle.zGen : K1 m₁ m₂ m₃)) xGen).rank = twoR T := rfl
  show (contract (T.tauZ (Circle.zGen : K1 m₁ m₂ m₃)) xGen).rank ≤ _
  rw [h1, ← hsup, hp]
  exact hmax

/-- **the leaf facts at the generic point** -/
theorem leafFacts_of (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hr : twoR T ≤ twoK T + 2) : T.LeafFacts := by
  have M : QA.MaxPt T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) := ⟨h₁, h₂, h₃, hr, genE_mem h₁ h₂ h₃, rfl⟩
  refine ⟨QA.KL T genE, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨l, hl, hs⟩ := M.exists_sum fun i => listSum i z
    have hzl : z - l ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) := by
      simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
      intro i
      rw [map_sub, hs i, sub_self]
    have : z = (z - l) + l := by abel
    rw [this]
    exact Submodule.add_mem_sup hzl hl
  · intro e he k hk
    have h := hk e he
    have h' : QA.S3 T genE e k = 0 := by rw [QA.S_swap23, h, neg_zero]
    exact h'
  · intro v hv h hh hH k hk
    have hhH : h ∈ QA.HL T genE := by
      refine ⟨hh, fun w hw => ?_⟩
      have h0 : QA.S3 T genE h w = 0 := hH w hw
      have h1 : QA.S3 T genE w h = 0 := by rw [QA.S_swap23, h0, neg_zero]
      rwa [QA.tri_apply] at h1
    have h2 := M.HKE hhH hk hv
    have h3 : QA.S3 T v h k = 0 := by
      rw [QA.S_swap12, QA.S_swap23, h2]; simp
    exact h3

/-- the index of the input coefficients at order `Q`: `none` for the base input, `some (j, k)` for the direction
`k` of pair `j` -/
abbrev CoefIdx (MM : MatchedMinimum m₁ m₂ m₃) (n₀ L Q : ℕ) [NeZero Q] :=
  Option (Fin n₀ × Fin 2) ×
    (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (digits MM Q l) (⌊MM.T.A.mass * Q⌋₊ - L))))

/-- `n_L + n_R` for the inputs with coefficients `c` -/
def secOf (MM : MatchedMinimum m₁ m₂ m₃) (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (L Q : ℕ) [NeZero Q]
    (c : CoefIdx MM n₀ L Q → ℂ) : ℕ :=
  MM.T.secDim Q n₀ lj (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) fun i => c (none, i))
    fun j k => inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) (fun i => c (some (j, k), i)) (lj j)

/-- **the two open section bounds of claim (4)** (`six` and `count` of `Claim4Grid`; paper Prop. bg, lower bound,
and Prop. gbE): for some choice of direction pairs, every large band `L`, admissible orders and generic inputs,
`n_L + n_R ≥ ν Q (2(4a − 1) + (b_D − g) a) − C`, and `n_L + n_R ≤ C` if `g = b_D` and `b_E < g`. -/
def SectionBounds (MM : MatchedMinimum m₁ m₂ m₃) : Prop :=
  ∃ (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (L₀ : ℕ), ∀ L ≥ L₀, ∃ (q : ℕ) (C : ℝ), 0 < q ∧
    ∀ Q, ∀ [NeZero Q], q ∣ Q → Generically fun c : CoefIdx MM n₀ L Q → ℂ =>
      ((2 ^ n₀ : ℕ) : ℝ) * Q * (2 * (4 * MM.T.A.mass - 1) + ((MM.T.bGen : ℝ) - MM.T.gGen) * MM.T.A.mass) - C ≤
          secOf MM n₀ lj L Q c ∧
        (MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen → (secOf MM n₀ lj L Q c : ℝ) ≤ C)

/-- **claim (4)** `b_D = b_E` from the unitary rank bound and the section bounds -/
theorem claim4_of_sections (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃) (hS : SectionBounds MM) :
    bDs MM.T = bEs MM.T := by
  have hc1 := claim1_proof hU MM
  have hm := MM.counts
  have h₁ : 0 < m₁ := by omega
  have h₂ : 0 < m₂ := by omega
  have h₃ : 0 < m₃ := by omega
  obtain ⟨n₀, lj, L₁, hS⟩ := hS
  obtain ⟨L₂, hup⟩ := upper_of_claim1' MM hc1
  obtain ⟨q₁, C₁, hq₁, h1⟩ := hS (max L₁ L₂) (le_max_left _ _)
  obtain ⟨q₂, C₂, hq₂, h2⟩ := hup (max L₁ L₂) (le_max_right _ _)
  set L := max L₁ L₂
  set ν : ℕ := 2 ^ n₀
  have key : ∀ Q : ℕ, 0 < Q → q₁ * q₂ ∣ Q → ∃ n : ℕ,
      ((ν : ℝ) * Q * (2 * (4 * MM.T.A.mass - 1) + ((MM.T.bGen : ℝ) - MM.T.gGen) * MM.T.A.mass) - C₁ ≤ n) ∧
      ((n : ℝ) ≤ ν * Q * MM.T.A.mass + ν * C₂) ∧
      (MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen → (n : ℝ) ≤ C₁) := by
    intro Q hQ hd
    have : NeZero Q := ⟨hQ.ne'⟩
    have g1 := h1 Q (dvd_trans (dvd_mul_right _ _) hd)
    have g2 := (h2 Q (dvd_trans (dvd_mul_left _ _) hd)).2.comp
      (fun i => ((none, i) : CoefIdx MM n₀ L Q)) fun i j h => (Prod.ext_iff.1 h).2
    obtain ⟨c, hc, hc'⟩ := (g1.and g2).exists
    exact ⟨secOf MM n₀ lj L Q c, hc.1, hc' n₀ lj _, hc.2⟩
  choose! n hn using key
  refine bDs_eq_bEs_of_data MM.T MM.quarter_lt
    { leaf := leafFacts_of MM.T h₁ h₂ h₃ (hU MM)
      g_le_b := MM.T.gGen_le_bGen (scalarTest_of MM.T h₁ h₂ h₃ hc1)
      N := ν
      N_pos := by positivity
      S := {Q | 0 < Q ∧ q₁ * q₂ ∣ Q}
      S_unbounded := fun M => ⟨q₁ * q₂ * (M + 1), ⟨by positivity, dvd_mul_right _ _⟩, by
        have : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁ hq₂
        nlinarith⟩
      n := n
      six := ⟨C₁, fun Q hQ => (hn Q hQ.1 hQ.2).1⟩
      upper := ⟨ν * C₂, fun Q hQ => (hn Q hQ.1 hQ.2).2.1⟩
      count := fun hg hb => ⟨C₁, fun Q hQ => (hn Q hQ.1 hQ.2).2.2 hg hb⟩ }

end CirclePlan.Assemble
