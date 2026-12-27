import P.Bridge.HalfB.PlanHyps
import P.Bridge.FiniteStatements
import P.Bridge.HalfB.Facts
import P.Bridge.HalfB.Chain

/-!
# Block `HalfB`: a contact on every pair (SEAM l.35, HIGHINTERVAL l.21, QUARTERTRANSFER l.79)

On a clean cut (`CleanCut k` with `k ≥ 16`) call a point `s` of side `i` *high* if
`16 (L_i − s) ≤ N`, else *core*. On every pair of distinct sides some core–core sum equals a sum with
exactly one high point ("a contact"). Otherwise the height `2s − p·[s high]` respects every modular
equality on the pair (core–core sums lie in `[0, p/2 + N/16]`, mixed sums in `[p/2 − N, 3p/4 + N]`,
high–high sums in `[p − N, p + N]`), so by RIGID it is constant on each side, but it takes the values
`0` and `2N` on core points.

RIGID enters through `rigid_rationalStatement` (`FiniteStatements.lean`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

set_option linter.unusedSectionVars false

/-- High points of side `i` for the cut `N`. -/
def Hi (c : HalfAI.LiftCfg p) (N : ℤ) (i : Fin 3) (s : ℤ) : Prop := 16 * (c.L i - s) ≤ N

instance (c : HalfAI.LiftCfg p) (N : ℤ) (i : Fin 3) (s : ℤ) : Decidable (Hi c N i s) := by
  unfold Hi; infer_instance

/-- Linear consequences of a clean cut with `k ≥ 16`. -/
structure CutFacts (c : HalfAI.LiftCfg p) (N : ℤ) : Prop where
  N_pos : 0 < N
  Np : 16 * N ≤ p
  L_lo : ∀ i, 32 * c.L i + N ≥ 16 * p
  L_hi : ∀ i, 32 * c.L i ≤ 16 * p + N
  core : ∀ i, ∀ s ∈ c.S i, ¬ Hi c N i s → 64 * s ≤ 16 * p + N
  mid : (N : ℤ) ∈ c.S 0 ∧ (N : ℤ) ∈ c.S 1 ∧ (N : ℤ) ∈ c.S 2

theorem cutFacts {c : HalfAI.LiftCfg p} {k : ℕ} (hk : 16 ≤ k) {N : ℤ}
    (h : CleanCut k c.toConfig N) : CutFacts c N := by
  obtain ⟨hN, hkN, -, hL, hcore, hmid⟩ := h
  have hk' : (16 : ℤ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hNp : 16 * N ≤ p := le_trans (mul_le_mul_of_nonneg_right hk' hN.le) hkN
  refine ⟨hN, hNp, fun i => ?_, fun i => ?_, fun i s hs hhi => ?_, ?_⟩
  · have h1 := hL i
    simp only [HalfAI.LiftCfg.toConfig] at h1
    have hab : (p : ℤ) - 2 * c.L i ≤ |2 * c.L i - p| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : (16 : ℤ) * |2 * c.L i - p| ≤ k * |2 * c.L i - p| :=
      mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
    linarith
  · have h1 := hL i
    simp only [HalfAI.LiftCfg.toConfig] at h1
    have hab : 2 * c.L i - p ≤ |2 * c.L i - p| := le_abs_self _
    have h2 : (16 : ℤ) * |2 * c.L i - p| ≤ k * |2 * c.L i - p| :=
      mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
    linarith
  · rcases hcore i s hs with h1 | h1
    · -- `4 k s ≤ k p + N` gives `64 s ≤ 16 p + N` (as `k ≥ 16`, `s ≥ 0`, `N ≤ p/16`)
      have hs0 := (c.sub i s hs).1
      by_contra hcon
      push Not at hcon
      -- `4 k s ≤ k p + N` with `64 s > 16 p + N`: multiply by `k / 16`
      have e1 : (k : ℤ) * (64 * s) > k * (16 * p + N) := mul_lt_mul_of_pos_left hcon (by omega)
      have e2 : (16 : ℤ) * N ≤ k * N := mul_le_mul_of_nonneg_right hk' hN.le
      ring_nf at h1 e1 e2
      linarith
    · exfalso; apply hhi
      simp only [HalfAI.LiftCfg.toConfig] at h1 hs
      have hsL := (c.sub i s hs).2
      have : (16 : ℤ) * (c.L i - s) ≤ k * (c.L i - s) :=
        mul_le_mul_of_nonneg_right hk' (by omega)
      unfold Hi; linarith
  · have hmem : ∀ i, (N : ℤ) ∈ c.S i := fun i => by
      have := hmid i N (le_trans (le_of_eq (one_mul N).symm)
        (mul_le_mul_of_nonneg_right (by omega) hN.le))
        (by
          have e2 : (16 : ℤ) * p ≤ k * p := mul_le_mul_of_nonneg_right hk' hp0
          have e3 : N ≤ k * N := le_trans (le_of_eq (one_mul N).symm)
            (mul_le_mul_of_nonneg_right (by omega) hN.le)
          ring_nf at hkN e2 e3 ⊢
          linarith)
      simpa [HalfAI.LiftCfg.toConfig] using this
    exact ⟨hmem 0, hmem 1, hmem 2⟩

/-- The height `2s − p·[s high]`. -/
def ht (c : HalfAI.LiftCfg p) (N : ℤ) (i : Fin 3) (s : ℤ) : ℤ := 2 * s - (if Hi c N i s then (p : ℤ) else 0)

/-- A contact on the pair `(j, l)`. -/
def Contact (c : HalfAI.LiftCfg p) (N : ℤ) (j l : Fin 3) : Prop :=
  ∃ y ∈ c.S j, ∃ z ∈ c.S l, ∃ y' ∈ c.S j, ∃ z' ∈ c.S l,
    ¬ Hi c N j y ∧ ¬ Hi c N l z ∧ (Hi c N j y' ↔ ¬ Hi c N l z') ∧ y + z = y' + z'

set_option maxHeartbeats 1600000 in
/-- Without a contact the height respects all modular equalities on the pair. -/
theorem ht_respects (c : HalfAI.LiftCfg p) (N : ℤ) (hf : CutFacts c N) (j l : Fin 3)
    (hno : ¬ Contact c N j l) {y y' z z' : ℤ} (hy : y ∈ c.S j) (hy' : y' ∈ c.S j) (hz : z ∈ c.S l)
    (hz' : z' ∈ c.S l) (hd : (p : ℤ) ∣ (y + z) - (y' + z')) :
    ht c N j y + ht c N l z = ht c N j y' + ht c N l z' := by
  obtain ⟨m, hm⟩ := hd
  have by0 := c.sub j y hy; have by1 := c.sub j y' hy'
  have bz0 := c.sub l z hz; have bz1 := c.sub l z' hz'
  have hLj := hf.L_hi j; have hLl := hf.L_hi l; have hLj' := hf.L_lo j; have hLl' := hf.L_lo l
  have hN := hf.N_pos; have hNp := hf.Np
  have cy := hf.core j y hy; have cy' := hf.core j y' hy'
  have cz := hf.core l z hz; have cz' := hf.core l z' hz'
  -- contact exclusion, both orientations
  have nc1 : ¬ (¬ Hi c N j y ∧ ¬ Hi c N l z ∧ (Hi c N j y' ↔ ¬ Hi c N l z') ∧ y + z = y' + z') :=
    fun h => hno ⟨y, hy, z, hz, y', hy', z', hz', h⟩
  have nc2 : ¬ (¬ Hi c N j y' ∧ ¬ Hi c N l z' ∧ (Hi c N j y ↔ ¬ Hi c N l z) ∧ y' + z' = y + z) :=
    fun h => hno ⟨y', hy', z', hz', y, hy, z, hz, h⟩
  have hp : (16 : ℤ) ≤ p := by omega
  -- `m ∈ {-1, 0, 1}`
  have hm1 : -1 ≤ m ∧ m ≤ 1 := by
    constructor
    · by_contra h; push Not at h
      have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · by_contra h; push Not at h
      have : (p : ℤ) * 2 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  unfold ht
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  all_goals simp only [mul_neg, mul_one, mul_zero] at hm
  all_goals
    by_cases a1 : Hi c N j y <;> by_cases a2 : Hi c N l z <;> by_cases a3 : Hi c N j y' <;>
      by_cases a4 : Hi c N l z' <;>
      simp only [a1, a2, a3, a4, ↓reduceIte, not_true, not_false_eq_true, true_and,
        false_and, and_false, iff_true, iff_false, forall_const,
        IsEmpty.forall_iff] at nc1 nc2 cy cy' cz cz' ⊢ <;>
      unfold Hi at a1 a2 a3 a4 <;> omega

/-- `trioR` is unchanged when the sides are listed as `(third, j, l)`. -/
theorem trioR_pair (A B C : Finset (ZMod p)) (j l : Fin 3) (hjl : j ≠ l) :
    trioR (side A B C (3 - j - l)) (side A B C j) (side A B C l) = trioR A B C := by
  fin_cases j <;> fin_cases l <;> simp at hjl <;>
    (unfold trioR; rw [show ∀ i : Fin 3, side A B C i = side A B C i from fun _ => rfl]) <;>
    first
    | (show (p : ℤ) - (C.card) - (A.card) - (B.card) = _; ring)
    | (show (p : ℤ) - (B.card) - (A.card) - (C.card) = _; ring)
    | (show (p : ℤ) - (C.card) - (B.card) - (A.card) = _; ring)
    | (show (p : ℤ) - (A.card) - (B.card) - (C.card) = _; ring)
    | (show (p : ℤ) - (B.card) - (C.card) - (A.card) = _; ring)
    | (show (p : ℤ) - (A.card) - (C.card) - (B.card) = _; ring)

/-- **Contact on every pair.** -/
theorem contact [PlanHyps] (h : Extremal A B C) (hr : 1 ≤ trioR A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N) (j l : Fin 3) (hjl : j ≠ l) :
    Contact c N j l := by
  classical
  by_contra hno
  obtain ⟨d, hd, t, hX, -⟩ := hl
  -- heights on residues
  let f : ZMod p → ℚ := fun x =>
    if hx : ∃ s ∈ c.S j, d * (s : ZMod p) + t j = x then (ht c N j (Classical.choose hx) : ℚ) else 0
  let g : ZMod p → ℚ := fun x =>
    if hx : ∃ s ∈ c.S l, d * (s : ZMod p) + t l = x then (ht c N l (Classical.choose hx) : ℚ) else 0
  have inj : ∀ i, ∀ s ∈ c.S i, ∀ s' ∈ c.S i, d * (s : ZMod p) + t i = d * (s' : ZMod p) + t i →
      s = s' := by
    intro i s hs s' hs' he
    have b := c.sub i s hs; have b' := c.sub i s' hs'
    exact eq_of_cast_eq b.1 (lt_of_le_of_lt b.2 (c.L_lt i)) b'.1 (lt_of_le_of_lt b'.2 (c.L_lt i))
      (mul_left_cancel₀ hd (add_right_cancel he))
  have hfv : ∀ s ∈ c.S j, f (d * (s : ZMod p) + t j) = ht c N j s := by
    intro s hs
    have hx : ∃ s' ∈ c.S j, d * (s' : ZMod p) + t j = d * (s : ZMod p) + t j := ⟨s, hs, rfl⟩
    simp only [f, dif_pos hx]
    have := Classical.choose_spec hx
    rw [inj j _ this.1 s hs this.2]
  have hgv : ∀ s ∈ c.S l, g (d * (s : ZMod p) + t l) = ht c N l s := by
    intro s hs
    have hx : ∃ s' ∈ c.S l, d * (s' : ZMod p) + t l = d * (s : ZMod p) + t l := ⟨s, hs, rfl⟩
    simp only [g, dif_pos hx]
    have := Classical.choose_spec hx
    rw [inj l _ this.1 s hs this.2]
  have hpair := extremal_pair A B C h j l hjl
  have hr' : 1 ≤ trioR (side A B C (3 - j - l)) (side A B C j) (side A B C l) := by
    rw [trioR_pair A B C j l hjl]; exact hr
  have hrig := rigid_rational hpair hr' f g (by
    intro x hx x' hx' y hy y' hy' he
    rw [hX j] at hx hx'; rw [hX l] at hy hy'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hy'
    rw [hfv s hs, hfv s' hs', hgv u hu, hgv u' hu']
    have hdv : (p : ℤ) ∣ (s + u) - (s' + u') := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : d * (((s + u) - (s' + u') : ℤ) : ZMod p) = 0 := by
        push_cast; linear_combination he
      exact (mul_eq_zero.1 this).resolve_left hd
    exact_mod_cast ht_respects c N hf j l hno hs hs' hu hu' hdv)
  -- `f` takes the values `0` and `2N` on the core points `0, N` of side `j`
  have h0 := c.zero_mem j
  have hNm : (N : ℤ) ∈ c.S j := by
    fin_cases j
    · exact hf.mid.1
    · exact hf.mid.2.1
    · exact hf.mid.2.2
  have e := hrig.1 (d * ((0 : ℤ) : ZMod p) + t j) (by rw [hX j]; exact Finset.mem_image_of_mem _ h0)
    (d * ((N : ℤ) : ZMod p) + t j) (by rw [hX j]; exact Finset.mem_image_of_mem _ hNm)
  rw [hfv 0 h0, hfv N hNm] at e
  have hLj := hf.L_lo j; have hN := hf.N_pos; have hNp := hf.Np
  have : ht c N j 0 ≠ ht c N j N := by
    unfold ht Hi; split_ifs <;> omega
  exact this (by exact_mod_cast e)

end BridgePlan.HalfB
